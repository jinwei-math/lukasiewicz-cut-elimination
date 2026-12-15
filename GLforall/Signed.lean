import GLforall.ClassicalRoute
namespace GL

/-- Conventional antecedent and succedent lists. Every entry counts once. -/
abbrev Sequent := List Form × List Form

def signed (S : List Sequent) : Hyper := S.map fun x => row x.1 x.2

theorem signed_ordinary (S : List Sequent) : ordinaryH (signed S) := by
  intro x m
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
  intro p h
  rcases List.mem_append.mp h with a | b
  · obtain ⟨A,_,rfl⟩ := List.mem_map.mp a
    exact Or.inl rfl
  · obtain ⟨A,_,rfl⟩ := List.mem_map.mp b
    exact Or.inr rfl

end GL
