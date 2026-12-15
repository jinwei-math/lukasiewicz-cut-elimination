import GLforall.Backwards
namespace GL
variable {F K : Frontier} {s : Option Form} {k n m : Nat} {H : Hyper}

def Family (n : Nat) (F : Frontier) (us : List (List Term)) (D : Hyper) :=
  ∀ J, Selection n F us J → CF (J ++ D)

theorem family_cons (u : List Term) (us : List (List Term)) (D : Hyper) :
    Family n F (u::us) D ↔ ∀ G ∈ F, Family n F us (instanceH n u G ++ D) := by
  constructor
  · intro h G g J j
    have d := h _ (.cons g j)
    rw [List.append_assoc] at d
    exact CF.perm (List.perm_append_comm_assoc _ _ _) d
  · intro h J j
    cases j with
    | cons g a =>
      rw [List.append_assoc]
      exact CF.perm (List.perm_append_comm_assoc _ _ _) (h _ g _ a)

theorem back_family (l : Level s F K) (ok : simpleLevel l) (hn : 0 < n)
    (us : List (List Term)) (hu : ∀ u ∈ us, s ≠ none → u ≠ [])
    (D : Hyper) (h : Family n K us D) : Family n F (us.map (previous s)) D := by
  induction us generalizing D with
  | nil =>
    intro J j; cases j; exact h _ .nil
  | cons u us ih =>
    rw [List.map_cons,family_cons]
    rw [family_cons] at h
    intro G g J j
    apply CF.perm (List.perm_append_comm_assoc _ _ _)
    apply back_level l ok hn u (hu u List.mem_cons_self) (J++D) _ G g
    intro Y y
    have d := ih (fun _ m => hu _ (List.mem_cons_of_mem _ m)) _ (h Y y) J j
    exact CF.perm (List.perm_append_comm_assoc _ _ _) d

def Ready (n : Nat) (F : Frontier) (m : Nat) :=
  ∃ us : List (List Term), us ≠ [] ∧ (∀ u ∈ us, u.length = m) ∧ Family n F us []

theorem back_route (r : Route F K k) (ok : simpleRoute r) (hn : 0 < n)
    (a : Ready n K (m+k)) : Ready n F m := by
  induction r generalizing m with
  | done => exact a
  | plain l r ih =>
    rw [simpleRoute] at ok
    obtain ⟨us,ne,len,h⟩ := ih ok.2 a
    refine ⟨us,ne,len,?_⟩
    simpa [previous] using back_family l ok.1 hn us (by simp) [] h
  | witness l r ih =>
    rw [simpleRoute] at ok
    rw [← Nat.add_assoc,Nat.add_right_comm] at a
    obtain ⟨us,ne,len,h⟩ := ih ok.2 a
    refine ⟨us.map List.dropLast,by simpa using ne,?_,?_⟩
    · intro u e
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp e
      rw [List.length_dropLast,len v hv]; omega
    · apply back_family l ok.1 hn us _ [] h
      intro u e _ a
      have := len u e
      simp [a] at this

theorem instance_empty (n : Nat) (H : Hyper) : instanceH n [] H = H.map (apx n) := by
  have e (x : Row) : substRow Term.var x = x := by
    induction x with
    | nil => rfl
    | cons a xs ih => cases a; simp [substRow] at ih ⊢
  simp [instanceH,LK.assign,e]

theorem finish_root (a : Ready n [H] 0) : CF (H.map (apx n)) := by
  obtain ⟨us,_,len,h⟩ := a
  have choose (vs : List (List Term)) (e : ∀ v ∈ vs, v.length = 0) :
      ∃ J, Selection n [H] vs J ∧ J ⊆ H.map (apx n) := by
    induction vs with
    | nil => exact ⟨[],.nil,by simp⟩
    | cons v vs ih =>
      have hv := List.eq_nil_of_length_eq_zero (e v List.mem_cons_self)
      subst v
      obtain ⟨J,b,c⟩ := ih (fun _ m => e _ (List.mem_cons_of_mem _ m))
      refine ⟨_,.cons (G := H) List.mem_cons_self b,?_⟩
      rw [instance_empty]
      intro x m; exact (List.mem_append.mp m).elim id (@c x)
  obtain ⟨J,j,b⟩ := choose us len
  exact CF.subset b (by simpa using h J j)

theorem reconstruct (π : Proof H) (o : ordinaryH H) (r : Route [H] F k)
    (ok : simpleRoute r) (a : atomicFront F) (n : Nat) (hn : 0 < n) :
    CF (H.map (apx n)) := by
  obtain ⟨us,ne,len,h⟩ := Atomic.leaf_proofs π o r a n hn
  apply finish_root
  apply back_route r ok hn
  rw [Nat.zero_add]
  exact ⟨us,ne,len,fun J j => by simpa using h J j⟩
end GL
