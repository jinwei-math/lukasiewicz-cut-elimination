import GLforall.Direct
namespace GL

/-- Compute a finite derivation, relative to the premise functions in the source. -/
def approximant {H : Hyper} (π : Proof H) (o : ordinaryH H)
    (n : Nat) (hn : 0 < n) : {p : Proof (H.map (apx n)) // finitary p} :=
  Direct.approximant π o n hn

theorem approximate_elimination {H : Hyper} (π : Proof H) (o : ordinaryH H)
    (n : Nat) (hn : 0 < n) : CF (H.map (apx n)) :=
  let d := approximant π o n hn
  ⟨d.val,d.property⟩

def normalize {H : Hyper} (π : Proof H) (o : ordinaryH H) :
    {d : Proof H // ∃ f : ∀ i : Nat, Proof (H.map (apx (i+1))),
      d = Derivation.approx f ∧ ∀ i, finitary (f i)} := by
  let f := fun i : Nat => (approximant π o (i+1) (by omega)).val
  exact ⟨.approx f,f,rfl,fun i => (approximant π o (i+1) (by omega)).property⟩
end GL
