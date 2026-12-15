import GLforall.Invert
namespace GL

-- Along a path, negative existential occurrences may precede positive ones.
def strat (A : Form) (c : Int) : Prop :=
  match A with
  | .atom .. | .bot => True
  | .imp B C => strat B (-c) ∧ strat C c
  | .ex B => if c = 1 then positive B 1 else strat B c

def stratRow (x : Row) := ∀ p ∈ x, (p.2 = -1 ∨ p.2 = 1) ∧ strat p.1 p.2
def stratified (H : Hyper) := ∀ x ∈ H, stratRow x

theorem strat_sub (A : Form) (σ : Subst) (c : Int) : strat (A.sub σ) c ↔ strat A c := by
  induction A generalizing σ c <;> simp_all [strat,Form.sub,Search.sub_positive]

theorem strat_shift {x : Row} (a : stratRow x) : stratRow (substRow shift x) := by
  intro p h
  obtain ⟨z,d,rfl⟩ := List.mem_map.mp h
  exact ⟨(a z d).1,(strat_sub ..).mpr (a z d).2⟩

theorem strat_up {G : Hyper} (a : stratified G) : stratified (up G) := by
  intro x m
  obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
  exact strat_shift (a _ h)

def Elim (H : Hyper) := Prov H → ∀ n : Nat, 0 < n → CF (H.map (apx n))

theorem move_perm {H J : Hyper} (h : H.Perm J) (e : Elim J) : Elim H :=
  fun p n hn => CF.perm (h.symm.map _) (e (Prov.perm h p) n hn)

theorem move_exchange {G : Hyper} {x y : Row} (h : x.Perm y) (e : Elim (y::G)) :
    Elim (x::G) :=
  fun p n hn => CF.exchange ((copies_perm n h.symm).cons _)
    (e (Prov.exchange h p) n hn)

namespace Search

theorem open_focus (G : Hyper) (x : Row) (A : Form) (c : Int)
    (g : stratified G) (z : stratRow x) (e : c = -1 ∨ c = 1) (p : strat A c)
    (u : ¬ positive A c)
    (ih : ∀ J, hyperCost J < hyperCost (((A,c)::x)::G) → stratified J → Elim J) :
    Elim (((A,c)::x)::G) := by
  intro d n hn
  cases A with
  | atom | bot => contradiction
  | imp A B =>
    rcases e with rfl | rfl
    · have h := Prov.inverseL d
      apply CF.scaled_impL A B (x := x) (G := G.map (apx n))
      apply ih _ _ _ h n hn
      · simp only [hyper_cons,row_cons,complexity]
        have := smaller (a := complexity B + (complexity A + rowCost x))
          (b := rowCost x) (c := complexity A + complexity B + 1 + rowCost x) (by omega) (by omega)
        omega
      · simp [strat] at p
        simp only [stratified,stratRow,List.forall_mem_cons,or_true,true_or,true_and]
        exact ⟨⟨p.2,p.1,z⟩,z,g⟩
    · obtain ⟨h,k⟩ := Prov.inverseR d
      apply CF.scaled_impR A B (x := x) (G := G.map (apx n)) hn
      · apply ih _ _ _ h n hn
        · simp only [hyper_cons,row_cons,complexity]
          apply Nat.add_lt_add_right
          apply Nat.pow_lt_pow_right (by decide)
          omega
        · simp [strat] at p
          simp only [stratified,stratRow,List.forall_mem_cons,or_true,true_or,true_and]
          exact ⟨⟨p.1,p.2,z⟩,g⟩
      · apply ih _ _ _ k n hn
        · simp only [hyper_cons,row_cons,complexity]
          apply Nat.add_lt_add_right
          apply Nat.pow_lt_pow_right (by decide)
          omega
        · exact List.forall_mem_cons.mpr ⟨z,g⟩
  | ex A =>
    rcases e with rfl | rfl
    · have h := Prov.inverseEx d
      apply CF.scaled_exL A (x := x) (G := G)
      apply ih _ _ _ h n hn
      · simp only [hyper_cons,row_cons,complexity,sub_cost,up_cost]
        apply Nat.add_lt_add_right
        apply Nat.pow_lt_pow_right (by decide)
        omega
      · simp [strat] at p
        simp only [stratified,stratRow,List.forall_mem_cons,true_or,true_and]
        exact ⟨⟨p,strat_shift z⟩,strat_up g⟩
    · simp [positive,strat] at u p
      contradiction

theorem strat_plan (H : Hyper) (a : stratified H) : Elim H := by
  induction h : hyperCost H using Nat.strongRecOn generalizing H with
  | ind n ih =>
    by_cases b : allowed H
    · intro p k hk
      obtain ⟨d⟩ := p
      exact positive_elimination d b k hk
    have find : ∃ x ∈ H, ∃ p ∈ x, ¬ positive p.1 p.2 := by
      unfold allowed allowedRow at b
      unfold stratified stratRow at a
      grind
    obtain ⟨x,t,⟨A,c⟩,u,j⟩ := find
    obtain ⟨U,V,rfl⟩ := List.append_of_mem t
    obtain ⟨P,Q,rfl⟩ := List.append_of_mem u
    obtain ⟨gu,gv⟩ := List.forall_mem_append.mp a
    obtain ⟨xx,vv⟩ := List.forall_mem_cons.mp gv
    obtain ⟨xp,xq⟩ := List.forall_mem_append.mp xx
    obtain ⟨ap,qq⟩ := List.forall_mem_cons.mp xq
    apply move_perm List.perm_middle
    apply move_exchange List.perm_middle
    apply open_focus (U++V) (P++Q) A c (List.forall_mem_append.mpr ⟨gu,vv⟩)
      (List.forall_mem_append.mpr ⟨xp,qq⟩) ap.1 ap.2 j
    intro J lt al
    apply ih (hyperCost J) _ J al rfl
    rw [← h]
    simp only [hyperCost,rowCost,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at lt ⊢
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using lt
end Search

theorem stratified_elimination {H : Hyper} (π : Proof H) (h : stratified H)
    (n : Nat) (hn : 0 < n) : CF (H.map (apx n)) :=
  Search.strat_plan H h ⟨π⟩ n hn

noncomputable def stratified_normalize {H : Hyper} (π : Proof H) (h : stratified H) :
    {d : Proof H // ∃ f : ∀ i : Nat, Proof (H.map (apx (i+1))),
      d = Derivation.approx f ∧ ∀ i, finitary (f i)} := by
  let f := fun i : Nat => (stratified_elimination π h (i+1) (by omega)).choose
  exact ⟨.approx f,f,rfl,fun i => (stratified_elimination π h (i+1) (by omega)).choose_spec⟩
end GL
