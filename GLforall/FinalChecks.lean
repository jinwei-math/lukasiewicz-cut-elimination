import GLforall.Elimination
import GLforall.LKChecks
namespace GL
namespace FinalChecks
local instance : Nonempty Term := ⟨.var 0⟩

def neg (A : Form) := Form.imp A .bot
def relation := Form.imp (unary 1) (unary 0)
def allY := neg (.ex (neg relation))
def target : Hyper := [[(.ex allY,1)]]

-- This is the alternating pattern that the positive/stratified route does not cover.
theorem outside_fragment : ¬ stratified target := by
  intro h
  have a : strat (.ex allY) 1 := (h _ List.mem_cons_self _ List.mem_cons_self).2
  simp [allY,neg,strat,positive] at a

theorem ordinary_target : ordinaryH target := by
  intro x m p k
  obtain rfl := List.mem_singleton.mp m
  obtain rfl := List.mem_singleton.mp k
  exact Or.inr rfl

theorem maximum {q : Nat} (v : Values Term q) :
    ∃ x : Term, ∀ y : Term, (v 1 0 (fun _ => y)).val ≤ (v 1 0 (fun _ => x)).val := by
  obtain ⟨x,hx⟩ := (min_spec Term.app v Term.var (neg (unary 0))).1
  refine ⟨x,?_⟩
  intro y
  have k := (min_spec Term.app v Term.var (neg (unary 0))).2 y
  rw [← hx] at k
  simp only [neg,unary,weight,value,Term.eval,push,topIndex] at k
  omega

theorem valid_target {q : Nat} (v : Values Term q) :
    wins (weight Term.app v Term.var) target := by
  obtain ⟨x,hx⟩ := maximum v
  obtain ⟨y,hy⟩ := (min_spec Term.app v (push x Term.var) (neg relation)).1
  have e : weight Term.app v (push x Term.var) (.ex (neg relation)) = q := by
    rw [← hy]
    simp only [neg,relation,unary,weight,value,Term.eval,push,topIndex]
    have := hx y
    omega
  have a : weight Term.app v (push x Term.var) allY = 0 := by
    unfold weight at e
    change ((value Term.app v (push x Term.var) (.imp (.ex (neg relation)) .bot)).val : Int) = 0
    rw [value]
    change ((q - (value Term.app v (push x Term.var) (.ex (neg relation))).val : Nat) : Int) = 0
    omega
  have k := (min_spec Term.app v Term.var allY).2 x
  rw [a] at k
  exact ⟨_,List.mem_cons_self,by simp [total]; exact k⟩

-- A closed benchmark proof for every n, independently of any input proof.
theorem benchmark_approximant (n : Nat) (hn : 0 < n) :
    CF (target.map (apx n)) := by
  apply Classical.byContradiction
  intro bad
  let q := max 1 (n * Saturation.limit target)
  obtain ⟨v,h⟩ := Saturation.countermodel (q := q) ordinary_target hn bad
    (by unfold q; omega) (by unfold q; omega)
  exact h (valid_target v)

noncomputable def benchmark_input : Proof target :=
  .cancel .bot (.mix (x := [(.bot,-1),(.bot,1)])
    (y := [(.ex allY,1)]) (.id .bot)
    (.approx (H := target) (fun i => (benchmark_approximant (i+1) (by omega)).choose)))

noncomputable def benchmark_output :=
  GL.normalize benchmark_input ordinary_target

example (n : Nat) (hn : 0 < n) :
    finitary (approximant benchmark_input ordinary_target n hn).val :=
  (approximant benchmark_input ordinary_target n hn).property

example (n : Nat) (hn : 0 < n) : CF (Examples.root.map (apx n)) := by
  apply positive_elimination Examples.input _ n hn
  simp only [Examples.root,Examples.I,Examples.X,Examples.B,Examples.P,unary,allowed,allowedRow,
    List.forall_mem_cons,positive]
  simp

-- Each single component can fail. The two opposite rows together require a split.
def opposite : Hyper := [[(unary 0,-1),(unary 1,1)],[(unary 1,-1),(unary 0,1)]]
theorem opposite_cf : CF opposite := by
  apply Atomic.completeness
  · simp only [opposite,ordinaryH,ordinary,List.forall_mem_cons]; simp
  · intro r hr w hw
    simp [opposite,wins,total]
    omega
end FinalChecks
end GL
