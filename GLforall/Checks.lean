import GLforall.Proof
namespace GL

def unary (i : Nat) : Form := .atom 1 0 (fun _ => .var i)

example (q : Nat) (bs : List Form) :
    let A := Form.ex (unary 0)
    test q (collect bs (row [A,A,A] [A,A])) 0 =
      test q (collect bs (row [A] [])) 0 := by
  dsimp only
  rw [cancel_syntax,cancel_syntax]

example (v : Form → Int) :
    total v (substRow (fun _ => .var 3) (row [unary 0] [unary 1])) = 0 := by
  change total v (row [unary 3] [unary 3]) = 0
  rw [cancel]; rfl

example : (Form.ex (unary 1)).sub (fun _ => .var 0) = Form.ex (unary 1) := rfl

def samplePremise (n : Nat) : Proof ([([] : Row)].map (apx (n+1))) := by
  simp [apx,copies]
  exact .wl .bot (.cancel (unary 0) (.id _))

def sample : Proof [[]] := .approx samplePremise

example (q : Nat) : specialize sample q =
    Derivation.approx (index := fun _ : Unit => q) (H := [[]])
      (fun _ => specialize (samplePremise q) q) := rfl

-- For a grid-valued path p i = P(f^i(c)), one of the first n steps
-- has truncated difference at most q/n. No divisibility assumption is needed.
theorem benchmark (n q : Nat) (hn : 0 < n) (p : Nat → Grid q) :
    ∃ i < n, n * ((p (i+1)).val - (p i).val) ≤ q := by
  apply Classical.byContradiction
  intro h
  have grow (k : Nat) (hk : k ≤ n) : k * (q+1) ≤ n * (p k).val := by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := ih (by omega)
      have b : q < n * ((p (k+1)).val - (p k).val) := by
        exact Nat.lt_of_not_ge (fun e => h ⟨k,hk,e⟩)
      rw [Nat.mul_sub] at b
      rw [Nat.succ_mul]
      omega
  have a := grow n (Nat.le_refl _)
  have b := Nat.mul_le_mul_left n (show (p n).val ≤ q by omega)
  rw [Nat.mul_add,Nat.mul_one] at a
  omega
end GL
