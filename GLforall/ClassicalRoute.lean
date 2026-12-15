import GLforall.Countermodel
namespace GL
namespace Saturation
open Search
local instance : Nonempty Term := ⟨.var 0⟩
variable {q n M : Nat} {H : Hyper}

-- Charging one unit per connective pays for the extra occurrence created by →.
def budget (x : Row) := mass x + rowCost x
def limit (H : Hyper) := (H.map budget).foldr max 0

theorem limit_le {x : Row} (m : x ∈ H) : budget x ≤ limit H := by
  induction H with
  | nil => contradiction
  | cons y H ih =>
    change budget x ≤ max (budget y) (limit H)
    rcases List.mem_cons.mp m with rfl | a
    · omega
    · have := ih a; omega

theorem perm_cost {x y : Row} (e : x.Perm y) :
    rowCost x = rowCost y ∧ mass x = mass y := by
  induction e with
  | nil => exact ⟨rfl,rfl⟩
  | cons p _ ih =>
    cases p; rw [row_cons,row_cons,mass,mass,ih.1,ih.2]; simp
  | swap p r l =>
    cases p; cases r
    simp only [row_cons,mass]
    omega
  | trans _ _ h k => exact ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem inst_cost (A : Form) (t : Term) : complexity (inst A t) = complexity A :=
  sub_complexity .. 

theorem eval_inst (w : Assignment q) (A : Form) (t : Term) :
    eval w (inst A t) = weight Term.app (interpret w) (push t Term.var) A := by
  have e : (fun i => (push t Term.var i).eval Term.app Term.var) = push t Term.var := by
    funext i; exact Atomic.term_model _
  unfold eval weight inst
  rw [value_sub,e]

theorem eval_imp (w : Assignment q) (A B : Form) :
    eval w (.imp A B) = max (eval w B - eval w A) 0 := by
  simp only [eval,weight,value]
  omega

theorem refute (c : Chain n H) (w : Assignment q)
    (base : ∀ x, Seen c x → bounded M x → 0 < total (eval w) x)
    (x : Row) (m : Seen c x) (o : ordinary x) (b : budget x ≤ M) :
    0 < total (eval w) x := by
  induction h : rowCost x using Nat.strongRecOn generalizing x with
  | ind k ih =>
    by_cases atom : atomicRow x
    · exact base x m ⟨o,atom,by unfold budget at b; omega⟩
    have d (t : Term) := closed c x m t o atom
    unfold Done at *
    generalize eq : pick x atom = f at d
    obtain ⟨A,s,y,p,u⟩ := f
    change ∀ t, next (Seen c) t y A s at d
    have a : s = -1 ∨ s = 1 := o _ (p.mem_iff.mpr List.mem_cons_self)
    have oy : ordinary y := fun _ e => o _ (p.mem_iff.mpr (List.mem_cons_of_mem _ e))
    rw [perm_total _ p]
    obtain ⟨e,z⟩ := perm_cost p
    unfold budget at b
    rw [e,z] at b
    rw [e] at h
    have go (r : Row) (seen : Seen c r) (ord : ordinary r) (lt : rowCost r < k)
        (small : mass r + rowCost r ≤ M) : 0 < total (eval w) r :=
      ih (rowCost r) lt r seen ord small rfl
    cases A with
    | atom | bot => exact False.elim (u trivial)
    | imp A B =>
      rcases a with rfl | rfl
      · have d' := d (.var 0)
        simp [next] at d'
        simp only [row_cons,complexity,mass,show (-1 : Int).natAbs = 1 by rfl] at h b
        have v := go _ d'.1 (List.forall_mem_cons.mpr ⟨Or.inl rfl,
          List.forall_mem_cons.mpr ⟨Or.inr rfl,oy⟩⟩)
          (by simp only [row_cons]; omega) (by simp [mass,row_cons]; omega)
        have g := go y d'.2 oy (by omega) (by omega)
        simp only [total,eval_imp] at v ⊢
        omega
      · have d' := d (.var 0)
        simp [next] at d'
        simp only [row_cons,complexity,mass,show (1 : Int).natAbs = 1 by rfl] at h b
        rcases d' with r | r
        · have v := go _ r (List.forall_mem_cons.mpr ⟨Or.inl rfl,
            List.forall_mem_cons.mpr ⟨Or.inr rfl,oy⟩⟩)
            (by simp only [row_cons]; omega) (by simp [mass,row_cons]; omega)
          simp only [total,eval_imp] at v ⊢
          omega
        · have g := go y r oy (by omega) (by omega)
          rw [total,eval_imp]; omega
    | ex A =>
      have spec := min_spec Term.app (interpret w) Term.var A
      rcases a with rfl | rfl
      · have d' := d (.var 0)
        simp [next] at d'
        obtain ⟨t,r⟩ := d'
        simp only [row_cons,complexity,mass] at h b
        have v := go _ r (List.forall_mem_cons.mpr ⟨Or.inl rfl,oy⟩)
          (by rw [row_cons,inst_cost]; omega) (by rw [mass,row_cons,inst_cost]; omega)
        have l : eval w (.ex A) ≤ eval w (inst A t) := by rw [eval_inst]; exact spec.2 t
        rw [total] at v ⊢
        omega
      · obtain ⟨t,ht⟩ := spec.1
        have r := d t
        simp [next] at r
        simp only [row_cons,complexity,mass] at h b
        have v := go _ r (List.forall_mem_cons.mpr ⟨Or.inr rfl,oy⟩)
          (by rw [row_cons,inst_cost]; omega) (by rw [mass,row_cons,inst_cost]; omega)
        have l : eval w (inst A t) = eval w (.ex A) := by rw [eval_inst]; exact ht
        rw [total,l] at v
        exact v

theorem countermodel (o : ordinaryH H) (hn : 0 < n) (bad : Bad n H)
    (hq : 0 < q) (size : n * limit H ≤ q) :
    ∃ v : Values Term q, ¬ wins (weight Term.app v Term.var) H := by
  let c := saturate hn bad
  obtain ⟨w,base⟩ := limit_model c hq size
  refine ⟨interpret w,?_⟩
  rintro ⟨x,m,h⟩
  have seen : Seen c x := ⟨0,by rwa [c.start]⟩
  exact Int.not_lt.mpr h (refute c w base x seen (o _ m) (limit_le m))

end Saturation

theorem classical_approximate_elimination {H : Hyper} (π : Proof H) (o : ordinaryH H)
    (n : Nat) (hn : 0 < n) : CF (H.map (apx n)) := by
  let q := max 1 (n * Saturation.limit H)
  apply Classical.byContradiction
  intro bad
  obtain ⟨v,h⟩ := Saturation.countermodel (q := q) o hn bad
    (by unfold q; omega) (by unfold q; omega)
  letI : Nonempty Term := ⟨.var 0⟩
  exact h (finite_sound (specialize π q) Term.app v Term.var)

end GL
