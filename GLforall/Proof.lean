import GLforall.Normalize
namespace GL
abbrev Hyper := List Row
def shift (i : Nat) := Term.var (i+1)
def inst (A : Form) (t : Term) := A.sub (push t Term.var)

-- A fresh variable is introduced by moving the entire old context up one level.
inductive Derivation {I : Type} (index : I → Nat) : Hyper → Type where
  | id (A : Form) : Derivation index [[(A,-1),(A,1)]]
  | empty : Derivation index [[]]
  | bot (A : Form) : Derivation index [[(.bot,-1),(A,1)]]
  | perm {H K} : H.Perm K → Derivation index H → Derivation index K
  | exchange {G : Hyper} {x y : Row} : x.Perm y → Derivation index (x::G) → Derivation index (y::G)
  | ec {G x} : Derivation index (x::x::G) → Derivation index (x::G)
  | ew {G} (x) : Derivation index G → Derivation index (x::G)
  | wl {G x} (A) : Derivation index (x::G) → Derivation index (((A,-1)::x)::G)
  | mix {G x y} : Derivation index (x::G) → Derivation index (y::G) → Derivation index ((x++y)::G)
  | split {G x y} : Derivation index ((x++y)::G) → Derivation index (x::y::G)
  | impR {G x A B} : Derivation index (((A,-1)::(B,1)::x)::G) → Derivation index (x::G) →
      Derivation index (((.imp A B,1)::x)::G)
  | impL {G x A B} : Derivation index (((B,-1)::(A,1)::x)::x::G) →
      Derivation index (((.imp A B,-1)::x)::G)
  | exR {G x A} (t) : Derivation index (((inst A t,1)::x)::G) → Derivation index (((.ex A,1)::x)::G)
  | exL {G x A} : Derivation index (((A,-1)::substRow shift x)::G.map (substRow shift)) →
      Derivation index (((.ex A,-1)::x)::G)
  | cancel {G x} (A) : Derivation index (((A,-1)::(A,1)::x)::G) → Derivation index (x::G)
  | approx {H : Hyper} : (∀ i : I, Derivation index (H.map (apx (index i+1)))) → Derivation index H

abbrev Proof := Derivation (fun n : Nat => n)
abbrev FiniteProof (q : Nat) := Derivation (fun _ : Unit => q)

def specialize {H} (π : Proof H) (q : Nat) : FiniteProof q H :=
  match π with
  | .id A => .id A
  | .empty => .empty
  | .bot A => .bot A
  | .perm h p => .perm h (specialize p q)
  | .exchange h p => .exchange h (specialize p q)
  | .ec p => .ec (specialize p q)
  | .ew x p => .ew x (specialize p q)
  | .wl A p => .wl A (specialize p q)
  | .mix p r => .mix (specialize p q) (specialize r q)
  | .split p => .split (specialize p q)
  | .impR p r => .impR (specialize p q) (specialize r q)
  | .impL p => .impL (specialize p q)
  | .exR t p => .exR t (specialize p q)
  | .exL p => .exL (specialize p q)
  | .cancel A p => .cancel A (specialize p q)
  | .approx p => .approx (fun _ => specialize (p q) q)
termination_by structural π

variable {D : Type} [Nonempty D] {q : Nat}
def wins (w : Form → Int) (H : Hyper) := ∃ x ∈ H, total w x ≤ 0

theorem wins_cons (w : Form → Int) (x : Row) (G : Hyper) :
    wins w (x::G) ↔ total w x ≤ 0 ∨ wins w G := by
  simp [wins,or_and_right,exists_or]

theorem perm_total (w : Form → Int) {x y : Row} (h : x.Perm y) :
    total w x = total w y := by
  induction h with
  | nil => rfl
  | cons a _ ih => cases a; simp [total,ih]
  | swap a b _ => cases a; cases b; simp [total]; omega
  | trans _ _ h k => exact h.trans k

theorem min_spec (f : Func D) (v : Values D q) (ρ : Nat → D) (A : Form) :
    (∃ x, weight f v (push x ρ) A = weight f v ρ (.ex A)) ∧
    ∀ x, weight f v ρ (.ex A) ≤ weight f v (push x ρ) A := by
  let P := fun j => ∃ x, value f v (push x ρ) A = j
  have e : ∃ j, P j := by obtain ⟨x⟩ := ‹Nonempty D›; exact ⟨_,x,rfl⟩
  have h := Classical.choose_spec (leastExists P e)
  obtain ⟨x,hx⟩ := h.1
  constructor
  · exact ⟨x,by unfold weight; rw [hx,value]; rfl⟩
  · intro y
    unfold weight
    rw [value]
    exact Int.ofNat_le.mpr (h.2 _ ⟨y,rfl⟩)

theorem wins_shift (f : Func D) (v : Values D q) (ρ : Nat → D) (x : D) (G : Hyper) :
    wins (weight f v (push x ρ)) (G.map (substRow shift)) ↔ wins (weight f v ρ) G := by
  induction G with
  | nil => simp [wins]
  | cons a G ih =>
    rw [List.map_cons,wins_cons,wins_cons,ih,subst_total]
    rfl

theorem finite_sound {H} (π : FiniteProof q H) (f : Func D) (v : Values D q) (ρ : Nat → D) :
    wins (weight f v ρ) H := by
  induction π generalizing ρ with
  | id A => simp [wins,total]; omega
  | empty => simp [wins,total]
  | bot A =>
    have := (value f v ρ A).isLt
    simp [wins,total,weight,value,topIndex]
    omega
  | perm h _ ih => simpa only [wins,h.mem_iff] using ih ρ
  | exchange h _ ih => simpa only [wins_cons,perm_total _ h] using ih ρ
  | ec _ ih => simpa only [wins_cons,← or_assoc,or_self] using ih ρ
  | ew _ _ ih => exact (wins_cons ..).mpr (Or.inr (ih ρ))
  | wl A _ ih =>
    have h := ih ρ
    have ha : 0 ≤ weight f v ρ A := Int.natCast_nonneg _
    simp only [wins_cons,total] at *
    grind
  | mix _ _ ih ik =>
    have h := ih ρ
    have k := ik ρ
    simp only [wins_cons,total_append] at *
    grind
  | split _ ih =>
    have h := ih ρ
    simp only [wins_cons,total_append] at *
    grind
  | impR _ _ ih ik =>
    have h := ih ρ
    have k := ik ρ
    simp only [wins_cons,total,weight,value] at *
    grind
  | impL _ ih =>
    have h := ih ρ
    simp only [wins_cons,total,weight,value] at *
    grind
  | @exR G z A t _ ih =>
    have h := ih ρ
    have k := (min_spec f v ρ A).2 (t.eval f ρ)
    have he : weight f v ρ (inst A t) = weight f v (push (t.eval f ρ) ρ) A := by
      unfold weight inst
      rw [value_sub]
      have e : (fun i => (push t Term.var i).eval f ρ) = push (t.eval f ρ) ρ := by
        funext i; cases i <;> rfl
      rw [e]
    simp only [wins_cons,total,he] at h ⊢
    grind
  | @exL G z A _ ih =>
    obtain ⟨x,hx⟩ := (min_spec f v ρ A).1
    have h := ih (push x ρ)
    rw [wins_cons,total,hx,subst_total,wins_shift] at h
    rw [wins_cons,total]
    exact h
  | cancel A _ ih =>
    have h := ih ρ
    simp only [wins_cons,total] at h ⊢
    grind
  | approx _ ih =>
    obtain ⟨y,hy,h⟩ := ih () ρ
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,hx,by simpa [apx_total,selector] using h⟩

theorem translated_sound {H} (π : Proof H) (f : Func D) (m : Marks D q) (ρ : Nat → D) :
    holds f m ρ (hyper q H) := (hyper_correct ..).mpr (finite_sound (specialize π q) f (decode m) ρ)
end GL
