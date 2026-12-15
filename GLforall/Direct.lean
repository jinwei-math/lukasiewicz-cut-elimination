import GLforall.Lift
namespace GL.Direct
open Atomic
variable {q n : Nat} {G H : Hyper} {w : Form → Int} {r : Int}

def rounded (q : Nat) (hw : Box r w) : Paint q :=
  fun A => ⟨(w A).toNat * q / r.toNat, Nat.lt_succ_of_le (Nat.div_le_of_le_mul
    (Nat.mul_le_mul_right q (Int.toNat_le_toNat (hw.2 A).2)))⟩

theorem err (q : Nat) (hr : 0 < r) (hw : Box r w) (A : Form) :
    let e := (q : Int)*w A - r*score (rounded q hw) A
    0 ≤ e ∧ e ≤ r := by
  by_cases b : A = .bot
  · subst A; simp only [score,hw.1,Int.mul_comm (q : Int) r,Int.sub_self]
    exact ⟨Int.le_refl _,Int.le_of_lt hr⟩
  have eq : score (rounded q hw) A = (((w A).toNat*q/r.toNat : Nat) : Int) := by
    cases A <;> first | rfl | contradiction
  have u := Nat.lt_div_mul_add (a := (w A).toNat*q) (show 0 < r.toNat by omega)
  have l := Nat.div_mul_le_self ((w A).toNat*q) r.toNat
  have k := (hw.2 A).1
  dsimp only
  rw [eq,Int.mul_comm (q : Int),Int.mul_comm r _,
      ← Int.toNat_of_nonneg k,← Int.toNat_of_nonneg (Int.le_of_lt hr)]
  simp only [Int.toNat_natCast,← Int.natCast_mul]
  constructor <;> omega

theorem errorRow (q : Nat) (hr : 0 < r) (hw : Box r w) (x : Row) :
    (q : Int)*total w x - r*total (score (rounded q hw)) x ≤ (mass x : Int)*r := by
  induction x with
  | nil => simp only [mass,total,Int.natCast_zero,Int.mul_zero,Int.zero_mul,Int.sub_self]; exact Int.le_refl _
  | cons a xs ih =>
    obtain ⟨A,c⟩ := a
    have h := err q hr hw A
    let e := (q : Int)*w A - r*score (rounded q hw) A
    have z : c * e ≤ (c.natAbs : Int) * r := by
      have u := Int.mul_le_mul_of_nonneg_right (show c ≤ (c.natAbs : Int) by omega) h.1
      exact Int.le_trans u (Int.mul_le_mul_of_nonneg_left h.2 (by omega))
    unfold e at z
    rw [Int.mul_sub,Int.mul_left_comm c,Int.mul_left_comm c] at z
    rw [total,total,mass,Int.natCast_add,Int.add_mul,Int.mul_add,Int.mul_add]
    omega

theorem transfer (hr : 0 < r) (hw : Box r w) (x : Row) (hq : 0 < q)
    (size : n * mass x ≤ q) (h : total (score (rounded q hw)) x ≤ 0) :
    total w (apx n x) ≤ 0 := by
  rw [apx,total,total_copies,hw.1]
  have e := errorRow q hr hw x
  have z := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hr) h
  have b : (q : Int) * total w x ≤ (mass x : Int) * r := by omega
  have l := Int.mul_le_mul_of_nonneg_left b (Int.natCast_nonneg n)
  rw [Int.mul_left_comm,← Int.mul_assoc (n : Int) (mass x),← Int.natCast_mul] at l
  have u := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr size) (Int.le_of_lt hr)
  have := Int.le_of_mul_le_mul_left (Int.le_trans l u) (by omega)
  omega

def isAtom : Form → Bool
  | .atom .. | .bot => true
  | _ => false

theorem atom_iff (A : Form) : isAtom A = true ↔ atomic A := by cases A <;> simp [isAtom,atomic]

def usable (x : Row) : Bool := (x.all fun p => decide (p.2 = -1 ∨ p.2 = 1)) && x.all fun p => isAtom p.1
theorem usable_iff (x : Row) : usable x = true ↔ ordinary x ∧ atomicRow x := by
  simp only [usable,List.all_eq_true,decide_eq_true_eq,ordinary,Bool.and_eq_true,atom_iff,atomicRow]

-- A row that already wins at every vertex needs no projection.
def ceiling : Row → Int
  | [] => 0
  | (A,c)::x => (if A = .bot then c else max c 0) + ceiling x

theorem upper (x : Row) (w : Form → Int) (hw : Vertex w) : total w x ≤ ceiling x := by
  induction x with
  | nil => exact Int.le_refl _
  | cons p x ih =>
    obtain ⟨A,c⟩ := p
    rw [total,ceiling]
    apply Int.add_le_add _ ih
    split
    · subst A; rw [hw.1,Int.mul_one]; exact Int.le_refl _
    · have h := hw.2 A
      have e : w A = 0 ∨ w A = 1 := by omega
      rcases e with e | e <;> rw [e] <;> omega

def closeRows (H : Hyper) (o : ordinaryH H) (h : Valid H) : Good H :=
  match selectMem (fun x => ceiling x ≤ 0) H with
  | .inl ⟨x,m,b⟩ => subset (G := [x]) (by simpa using m)
      (single x (o _ m) (fun w hw => Int.le_trans (upper x w hw) b))
  | .inr _ => complete H o h

def leaf (hq : 0 < q) (h : ∀ v : Paint q, Hit n G v) : Good (G.map (apx n)) := by
  let L := G.filter usable
  apply subset (G := L.map (apx n))
  · intro y m
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp m
    exact List.mem_map_of_mem (List.mem_filter.mp a).1
  apply closeRows
  · intro y m
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp m
    exact ordinary_apx ((usable_iff x).mp (List.mem_filter.mp a).2).1 _
  · intro r hr w hw
    obtain ⟨x,m,o,atx,size,k⟩ := h (rounded q hw)
    exact ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨m,(usable_iff x).mpr ⟨o,atx⟩⟩),
      transfer hr hw x hq size k⟩

def compile {G : Hyper} (hn : 0 < n) (hq : 0 < q) (t : Tree n q G) : Good (G.map (apx n)) :=
  match t with
  | .leaf h => leaf hq h
  | .focus m p a => drop (List.mem_map_of_mem m)
      (exchange ((copies_perm n p.symm).cons _) (compile hn hq a))
  | .ir a b => scaled_impR _ _ hn (compile hn hq a) (compile hn hq b)
  | .il a => scaled_impL _ _ (compile hn hq a)
  | .er t a => scaled_exR _ t (compile hn hq a)
  | @Tree.el _ _ _ x A t σ eq ex eg a => by
    have d := substitute (compile hn hq a) σ
    rw [List.map_cons,List.map_cons,sub_apx,row_cons_sub,eq,ex] at d
    have k (K : Hyper) : (K.map (apx n)).map (substRow σ) = (K.map (substRow σ)).map (apx n) := by
      simp only [List.map_map,Function.comp_def,sub_apx]
    rw [k,eg] at d
    exact scaled_exL A d
termination_by structural t

def approximant (π : Proof H) (o : ordinaryH H) (n : Nat) (hn : 0 < n) :
    Good (H.map (apx n)) :=
  let q := max 1 (n * Saturation.limit H)
  compile hn (show 0 < q from Nat.le_max_left _ _) (expand π o n q (Nat.le_max_right _ _))

def eliminate (S : List Sequent) (π : Proof (signed S)) :
    {d : Proof (signed S) // ∃ f : ∀ i : Nat, Proof ((signed S).map (apx (i+1))),
      d = Derivation.approx f ∧ ∀ i, finitary (f i)} :=
  let f := fun i : Nat => approximant π (signed_ordinary S) (i+1) (Nat.succ_pos _)
  ⟨.approx (fun i => (f i).val),_,rfl,fun i => (f i).property⟩

theorem cut_elimination (S : List Sequent) (π : Proof (signed S)) (n : Nat) (hn : 0 < n) :
    ∃ d : Proof ((signed S).map (apx n)), finitary d :=
  let d := approximant π (signed_ordinary S) n hn
  ⟨d.val,d.property⟩
end GL.Direct
