import GLforall.Saturate
namespace GL.Saturation
variable {q : Nat}
abbrev Assignment (q : Nat) := Form → Grid q

-- A family is persistent when it meets every finite stage.
def Persistent (good : Nat → Assignment q → Prop) (P : Assignment q → Prop) :=
  ∀ i, ∃ w, good i w ∧ P w

theorem finite_choice {good : Nat → Assignment q → Prop}
    (down : ∀ i j, i ≤ j → ∀ w, good j w → good i w)
    (P : Assignment q → Prop) (h : Persistent good P) (L : List Form) :
    ∃ w : Assignment q, Persistent good (fun v => P v ∧ ∀ A ∈ L, v A = w A) := by
  induction L generalizing P with
  | nil =>
    obtain ⟨w,_,_⟩ := h 0
    exact ⟨w,by simpa using h⟩
  | cons A L ih =>
    have pick : ∃ j : Grid q, Persistent good (fun v => P v ∧ v A = j) := by
      apply Classical.byContradiction
      intro bad
      have fail (j : Grid q) : ∃ n, ∀ k ≥ n, ∀ w, good k w → P w → w A ≠ j := by
        have no : ¬ Persistent good (fun v => P v ∧ v A = j) := fun e => bad ⟨j,e⟩
        obtain ⟨n,b⟩ := Classical.not_forall.mp no
        exact ⟨n,fun k m w g a e => b ⟨w,down n k m w g,a,e⟩⟩
      obtain ⟨n,d⟩ := all_fin (fun j k => ∀ w, good k w → P w → w A ≠ j) fail
      obtain ⟨w,g,a⟩ := h n
      exact d n (Nat.le_refl _) (w A) w g a rfl
    obtain ⟨j,e⟩ := pick
    obtain ⟨w,b⟩ := ih _ e
    obtain ⟨u,_,⟨_,hu⟩,k⟩ := b 0
    refine ⟨u,?_⟩
    intro i
    obtain ⟨v,g,⟨p,hv⟩,f⟩ := b i
    exact ⟨v,g,p,List.forall_mem_cons.mpr ⟨hv.trans hu.symm,fun B m => (f B m).trans (k B m).symm⟩⟩

theorem diagonal (good : Nat → Assignment q → Prop)
    (down : ∀ i j, i ≤ j → ∀ w, good j w → good i w)
    (possible : ∀ i, ∃ w, good i w)
    (keys : Nat → List Form) (inc : ∀ i j, i ≤ j → keys i ⊆ keys j)
    (locality : ∀ i v w, (∀ A ∈ keys i, v A = w A) → good i v → good i w) :
    ∃ w, ∀ i, good i w := by
  let W := fun i => { w : Assignment q // Persistent good (fun v => ∀ A ∈ keys i, v A = w A) }
  have initial : Nonempty (W 0) := by
    obtain ⟨w,h⟩ := finite_choice down (fun _ => True) (by simpa [Persistent] using possible) (keys 0)
    exact ⟨w,by simpa using h⟩
  have step (i : Nat) (w : W i) : ∃ u : W (i+1), ∀ A ∈ keys i, w.val A = u.val A := by
    obtain ⟨u,h⟩ := finite_choice down _ w.property (keys (i+1))
    have p : Persistent good (fun v => ∀ A ∈ keys (i+1), v A = u A) := by
      intro j
      obtain ⟨v,g,_,b⟩ := h j
      exact ⟨v,g,b⟩
    obtain ⟨v,_,a,b⟩ := h i
    exact ⟨⟨u,p⟩,fun A m => (a A m).symm.trans (b A (inc i (i+1) (by omega) m))⟩
  let w : ∀ i, W i := Nat.rec (motive := W) (Classical.choice initial)
    (fun i z => (step i z).choose)
  have consistent (A : Form) (i j : Nat) (m : A ∈ keys i) (e : i ≤ j) :
      (w i).val A = (w j).val A := by
    induction e with
    | refl => rfl
    | @step j h ih => exact ih.trans ((step j (w j)).choose_spec A (inc i j h m))
  classical
  let v : Assignment q := fun A => if h : ∃ i, A ∈ keys i then (w h.choose).val A else topIndex q
  refine ⟨v,?_⟩
  intro i
  obtain ⟨u,g,a⟩ := (w i).property i
  apply locality i u v _ g
  intro A m
  rw [a A m]
  unfold v
  split
  · rename_i h
    exact (consistent A i (max i h.choose) m (by omega)).trans
      (consistent A h.choose (max i h.choose) h.choose_spec (by omega)).symm
  · exact False.elim (by grind)
end GL.Saturation
