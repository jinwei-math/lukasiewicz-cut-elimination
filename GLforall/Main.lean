import GLforall.Elimination
namespace GL

/-- No restriction on quantifier polarity, nesting, or the choice of cut formulas. -/
theorem cut_elimination (S : List Sequent) (π : Proof (signed S)) (n : Nat) (hn : 0 < n) :
    ∃ d : Proof ((signed S).map (apx n)), finitary d :=
  approximate_elimination π (signed_ordinary S) n hn

/-- The selected finite trees are precisely the immediate premises of one final apx. -/
def eliminate (S : List Sequent) (π : Proof (signed S)) :
    {d : Proof (signed S) // ∃ f : ∀ i : Nat, Proof ((signed S).map (apx (i+1))),
      d = Derivation.approx f ∧ ∀ i, finitary (f i)} :=
  normalize π (signed_ordinary S)

end GL
