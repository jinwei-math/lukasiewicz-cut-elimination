import GLforall.Fourier
namespace GL
variable {G H : Hyper} {F K : Frontier} {k n : Nat}

theorem ordinary_sub (σ : Subst) {x : Row} (h : ordinary x) : ordinary (substRow σ x) := by
  intro p m
  obtain ⟨y,a,rfl⟩ := List.mem_map.mp m
  exact h y a

theorem ordinary_up (h : ordinaryH H) : ordinaryH (up H) := by
  intro x m
  obtain ⟨y,a,rfl⟩ := List.mem_map.mp m
  exact ordinary_sub _ (h _ a)

def ordinaryF (F : Frontier) := ∀ G ∈ F, ordinaryH G
theorem ord_cons (x : Row) (G : Hyper) :
    ordinaryH (x::G) ↔ ordinary x ∧ ordinaryH G := List.forall_mem_cons
theorem ord_front (G : Hyper) (F : Frontier) :
    ordinaryF (G::F) ↔ ordinaryH G ∧ ordinaryF F := List.forall_mem_cons
theorem ord_pair (A : Form) (c : Int) (x : Row) :
    ordinary ((A,c)::x) ↔ (c = -1 ∨ c = 1) ∧ ordinary x := List.forall_mem_cons

theorem level_ordinary {s} (l : Level s F K) (h : ordinaryF F) : ordinaryF K := by
  induction l with
  | nil => exact h
  | @keep s F K H _ ih =>
    rw [ord_front] at h ⊢
    refine ⟨?_,ih h.2⟩
    cases s
    · exact h.1
    · exact ordinary_up h.1
  | perm e _ ih =>
    rw [ord_front] at h ⊢
    exact ⟨fun _ m => h.1 _ (e.mem_iff.mpr m),ih h.2⟩
  | exchange e _ ih =>
    rw [ord_front,ord_cons] at h ⊢
    exact ⟨⟨fun _ m => h.1.1 _ (e.mem_iff.mpr m),h.1.2⟩,ih h.2⟩
  | exR _ ih =>
    simp only [ord_front,ord_cons,ord_pair] at h ⊢
    exact ⟨⟨⟨Or.inr trivial,ordinary_sub _ h.1.1.2⟩,ordinary_up h.1.2⟩,ih h.2⟩
  | _ => simp only [ord_front,ord_cons,ord_pair] at *; grind

theorem route_ordinary (r : Route F K k) (h : ordinaryF F) : ordinaryF K := by
  induction r with
  | done => exact h
  | plain l _ ih | witness l _ ih => exact ih (level_ordinary l h)

def instanceH (n : Nat) (u : List Term) (G : Hyper) : Hyper :=
  G.map (fun x => apx n (substRow (LK.assign u Term.var) x))

-- Each occurrence of a tuple makes an independent choice, even for equal tuples.
inductive Selection (n : Nat) (F : Frontier) : List (List Term) → Hyper → Prop where
  | nil : Selection n F [] []
  | cons {u us G H} : G ∈ F → Selection n F us H →
      Selection n F (u::us) (instanceH n u G ++ H)

theorem selection_ordinary {us} (h : ordinaryF F) (s : Selection n F us H) : ordinaryH H := by
  induction s with
  | nil => simp [ordinaryH]
  | cons m _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with a | b
    · obtain ⟨y,b,rfl⟩ := List.mem_map.mp a
      exact ordinary_apx (ordinary_sub _ (h _ m _ b)) _
    · exact ih _ b

theorem selection_member {us u} (s : Selection n F us H) (m : u ∈ us) :
    ∃ G ∈ F, instanceH n u G ⊆ H := by
  induction s with
  | nil => contradiction
  | @cons v vs J L a _ ih =>
    rcases List.mem_cons.mp m with rfl | b
    · exact ⟨J,a,fun _ e => List.mem_append_left _ e⟩
    obtain ⟨G,g,h⟩ := ih b
    exact ⟨G,g,fun _ e => List.mem_append_right _ (h e)⟩

namespace Atomic
local instance : Nonempty Term := ⟨.var 0⟩

theorem term_model (t : Term) : t.eval Term.app Term.var = t := by
  induction t with
  | var => rfl
  | app r f a ih => simp [Term.eval,ih]

def freeValues {r : Int} (w : Form → Int) (hw : Box r w) : Values Term r.toNat :=
  fun a p t => ⟨(w (.atom a p t)).toNat,by have := hw.2 (.atom a p t); omega⟩

theorem free_atom {r : Int} (w : Form → Int) (hw : Box r w) (A : Form) (ha : atomic A) :
    weight Term.app (freeValues w hw) Term.var A = w A := by
  cases A with
  | bot =>
    simp only [weight,value,topIndex,hw.1]
    have := hw.2 .bot; omega
  | atom a p t =>
    simp only [weight,value,freeValues,term_model]
    exact Int.toNat_of_nonneg (hw.2 _).1
  | _ => contradiction

theorem free_row {r : Int} (w : Form → Int) (hw : Box r w) (x : Row) (ha : atomicRow x) :
    total (weight Term.app (freeValues w hw) Term.var) x = total w x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    obtain ⟨A,c⟩ := a
    rw [total,total,free_atom w hw A (ha _ List.mem_cons_self),
        ih (fun _ m => ha _ (List.mem_cons_of_mem _ m))]

theorem atomic_apx {x : Row} (h : atomicRow x) (n : Nat) : atomicRow (apx n x) := by
  intro p m
  rcases List.mem_cons.mp m with rfl | k
  · trivial
  obtain ⟨y,a,b⟩ := List.mem_flatten.mp k
  rw [(List.mem_replicate.mp a).2] at b
  exact h _ b

theorem leaf_proofs (π : Proof H) (o : ordinaryH H) (r : Route [H] F k)
    (a : atomicFront F) (n : Nat) (hn : 0 < n) :
    ∃ us : List (List Term), us ≠ [] ∧ (∀ u ∈ us, u.length = k) ∧
      ∀ J, Selection n F us J → CF J := by
  obtain ⟨us,ne,len,win⟩ := approximate_witnesses π r a n hn
  refine ⟨us,ne,len,?_⟩
  intro J s
  apply completeness (selection_ordinary (route_ordinary r (by simpa [ordinaryF] using o)) s)
  intro b hb w hw
  obtain ⟨u,m,h⟩ := win Term b.toNat (by omega) Term.app (freeValues w hw) Term.var
  obtain ⟨G,g,sub⟩ := selection_member s m
  obtain ⟨x,hx,t⟩ := h G g
  rw [free_row w hw _ (atomic_apx (subst_atomic _ x (a _ g _ hx)) _)] at t
  exact ⟨_,sub (List.mem_map_of_mem hx),t⟩
end Atomic
end GL
