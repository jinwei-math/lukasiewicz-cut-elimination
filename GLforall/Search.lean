import GLforall.Reconstruct
namespace GL
-- Signed polarity reverses in the antecedent of implication.
def positive : Form → Int → Prop
  | .atom .., _ | .bot, _ => True
  | .imp A B, c => positive A (-c) ∧ positive B c
  | .ex A, c => c = 1 ∧ positive A 1

def allowedRow (x : Row) := ∀ p ∈ x, (p.2 = -1 ∨ p.2 = 1) ∧ positive p.1 p.2
def allowed (H : Hyper) := ∀ x ∈ H, allowedRow x
def allowedF (F : Frontier) := ∀ H ∈ F, allowed H

def complexity : Form → Nat
  | .atom .. | .bot => 0
  | .imp A B => complexity A + complexity B + 1
  | .ex A => complexity A + 1

def rowCost (x : Row) := (x.map fun p => complexity p.1).sum
def hyperCost (H : Hyper) := (H.map fun x => 3 ^ rowCost x : List Nat).sum
def cost (F : Frontier) := (F.map fun H => 3 ^ hyperCost H : List Nat).sum

namespace Search
variable {F K : Frontier} {H G : Hyper} {x y : Row} {s : Option Form}

theorem smaller {a b c : Nat} (h : a < c) (k : b < c) : 3^a + 3^b < (3:Nat)^c := by
  cases c with
  | zero => omega
  | succ c =>
    have u := Nat.pow_le_pow_right (n := 3) (by decide) (show a ≤ c by omega)
    have v := Nat.pow_le_pow_right (n := 3) (by decide) (show b ≤ c by omega)
    have w : 0 < (3:Nat)^c := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]; omega

theorem sub_complexity (A : Form) (σ : Subst) : complexity (A.sub σ) = complexity A := by
  induction A generalizing σ <;> simp_all [complexity,Form.sub]

theorem sub_positive (A : Form) (σ : Subst) (c : Int) :
    positive (A.sub σ) c ↔ positive A c := by
  induction A generalizing σ c <;> simp_all [positive,Form.sub]

theorem sub_cost (σ : Subst) (x : Row) : rowCost (substRow σ x) = rowCost x := by
  simp [rowCost,substRow,List.map_map,Function.comp_def,sub_complexity]

theorem up_cost (H : Hyper) : hyperCost (up H) = hyperCost H := by
  simp [hyperCost,up,List.map_map,Function.comp_def,sub_cost]

theorem old_cost (s : Option Form) (F : Frontier) : cost (F.map (old s)) = cost F := by
  cases s <;> simp [cost,old,List.map_map,Function.comp_def,up_cost]

theorem up_allowed (a : allowed H) : allowed (up H) := by
  intro x m p h
  obtain ⟨y,b,rfl⟩ := List.mem_map.mp m
  obtain ⟨z,d,rfl⟩ := List.mem_map.mp h
  exact ⟨(a y b z d).1,(sub_positive ..).mpr (a y b z d).2⟩

theorem old_allowed (s : Option Form) (a : allowedF F) : allowedF (F.map (old s)) := by
  intro G m
  obtain ⟨J,b,rfl⟩ := List.mem_map.mp m
  cases s
  · exact a J b
  · exact up_allowed (a J b)

theorem sub_allowed (a : allowedRow x) (σ : Subst) : allowedRow (substRow σ x) := by
  intro p h
  obtain ⟨z,d,rfl⟩ := List.mem_map.mp h
  exact ⟨(a z d).1,(sub_positive ..).mpr (a z d).2⟩

def Plan (F : Frontier) :=
  ∃ K k, ∃ r : Route F K k, simpleRoute r ∧ atomicFront K

theorem prepend (l : Level s F K) (a : simpleLevel l) (p : Plan K) : Plan F := by
  obtain ⟨J,k,r,h,b⟩ := p
  cases s with
  | none => exact ⟨J,k,.plain l r,⟨a,h⟩,b⟩
  | some A => exact ⟨J,k+1,.witness l r,⟨a,h⟩,b⟩

theorem surround (L R : Frontier) (l : Level s F K) (a : simpleLevel l)
    (p : Plan (L.map (old s) ++ K ++ R.map (old s))) : Plan (L ++ F ++ R) := by
  have pads (s : Option Form) (T : Frontier) : ∃ r : Level s T (T.map (old s)), simpleLevel r := by
    induction T with
    | nil => exact ⟨.nil,trivial⟩
    | cons H T ih =>
      obtain ⟨d,h⟩ := ih
      exact ⟨.keep H d,h⟩
  have tail : ∃ r : Level s (F ++ R) (K ++ R.map (old s)), simpleLevel r := by
    clear p
    induction l with
    | nil => exact pads _ R
    | exL => contradiction
    | keep H _ ih =>
      obtain ⟨d,h⟩ := ih a
      exact ⟨.keep H d,h⟩
    | impR A B _ ih =>
      obtain ⟨d,h⟩ := ih a
      exact ⟨.impR A B d,h⟩
    | impL A B _ ih =>
      obtain ⟨d,h⟩ := ih a
      exact ⟨.impL A B d,h⟩
    | exR _ ih =>
      obtain ⟨d,h⟩ := ih a
      exact ⟨.exR d,h⟩
    | perm e _ ih =>
      obtain ⟨d,h⟩ := ih a
      exact ⟨.perm e d,h⟩
    | exchange e _ ih =>
      obtain ⟨d,h⟩ := ih a
      exact ⟨.exchange e d,h⟩
  rw [List.append_assoc] at p ⊢
  have full : ∃ r : Level s (L ++ (F ++ R)) (L.map (old s) ++ (K ++ R.map (old s))),
      simpleLevel r := by
    clear p
    induction L with
    | nil => exact tail
    | cons G L ih =>
      obtain ⟨d,h⟩ := ih
      exact ⟨.keep G d,h⟩
  obtain ⟨d,h⟩ := full
  exact prepend d h p
end Search
end GL
