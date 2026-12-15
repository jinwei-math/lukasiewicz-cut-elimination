import GLforall.Substitution
namespace GL
variable {D : Type} {q : Nat}

def exactAt (q : Nat) (A : Form) (j : Grid q) : FO q :=
  .all 2 fun i => if i.val = 0 then tr q j.val A
    else .imp (threshold q ((j.val : Int)-1) A) (.lit false)

variable [Nonempty D]
theorem exact_correct (f : Func D) (m : Marks D q) (ρ : Nat → D) (A : Form) (j : Grid q) :
    holds f m ρ (exactAt q A j) ↔ (value f (decode m) ρ A).val = j.val := by
  simp only [exactAt,holds]
  constructor
  · intro h
    have a := h 0
    have b := h 1
    simp [holds,threshold_correct,correct] at a b
    omega
  · intro h i
    split <;> simp [holds,threshold_correct,correct] <;> omega

abbrev Row := List (Form × Int)
def total (v : Form → Int) : Row → Int
  | [] => 0
  | (A,c)::xs => c * v A + total v xs

-- The accumulator is the signed contribution of the already assigned formulas.
def test (q : Nat) : Row → Int → FO q
  | [], d => .lit (decide (d ≤ 0))
  | (A,c)::xs, d => if c = 0 then test q xs d else
      .all (q+1) fun j => .imp (exactAt q A j) (test q xs (d + c * j.val))

noncomputable def weight (f : Func D) (v : Values D q) (ρ : Nat → D) (A : Form) : Int :=
  (value f v ρ A).val

theorem test_correct (f : Func D) (m : Marks D q) (ρ : Nat → D) (xs : Row) (d : Int) :
    holds f m ρ (test q xs d) ↔ d + total (weight f (decode m) ρ) xs ≤ 0 := by
  induction xs generalizing d with
  | nil => simp [test,holds,total]
  | cons x xs ih =>
    obtain ⟨A,c⟩ := x
    rw [test,total]
    split
    · subst c; simp [ih]
    simp only [holds,exact_correct,ih,weight]
    constructor
    · intro h
      have := h (value f (decode m) ρ A) rfl
      omega
    · intro h j hj
      rw [← hj]
      omega

def side (c : Int) (xs : List Form) : Row := xs.map fun A => (A,c)
def row (L R : List Form) := side (-1) L ++ side 1 R

theorem total_append (v : Form → Int) (x y : Row) :
    total v (x ++ y) = total v x + total v y := by
  induction x with
  | nil => simp [total]
  | cons a xs ih => cases a; simp [total,ih,Int.add_assoc]

theorem cancel (v : Form → Int) (A : Form) (L R : List Form) :
    total v (row (A::L) (A::R)) = total v (row L R) := by
  simp [row,total_append,side,total]
  omega

def copies (n : Nat) (xs : Row) : Row := (List.replicate n xs).flatten

theorem total_copies (v : Form → Int) (n : Nat) (xs : Row) :
    total v (copies n xs) = (n : Int) * total v xs := by
  induction n with
  | zero => simp [copies,total]
  | succ n ih =>
    unfold copies at *
    simp [List.replicate_succ,total_append,ih,Int.add_mul,Int.add_comm]

def apx (n : Nat) (xs : Row) : Row := (.bot,-1)::copies n xs

theorem apx_total (f : Func D) (v : Values D q) (ρ : Nat → D) (n : Nat) (xs : Row) :
    total (weight f v ρ) (apx n xs) = (n : Int) * total (weight f v ρ) xs - q := by
  rw [apx,total,total_copies]
  have h : weight f v ρ .bot = q := by simp [weight,value,topIndex]
  rw [h]; omega

theorem selector (q : Nat) (d : Int) : ((q : Int)+1)*d - q ≤ 0 ↔ d ≤ 0 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hp
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by omega)
      (show 0 ≤ (q : Int)+1 by omega)
    omega
  · intro h
    have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ (q : Int)+1 by omega)
    omega

example (q : Nat) : (q : Int)*1 - q ≤ 0 ∧ ¬ ((q : Int)+1)*1 - q ≤ 0 := by omega

def hyper (q : Nat) (H : List Row) : FO q :=
  .any H.length fun i => test q H[i] 0

theorem hyper_correct (f : Func D) (m : Marks D q) (ρ : Nat → D) (H : List Row) :
    holds f m ρ (hyper q H) ↔ ∃ xs ∈ H, total (weight f (decode m) ρ) xs ≤ 0 := by
  simp only [hyper,holds,test_correct,Int.zero_add]
  constructor
  · exact fun ⟨i,h⟩ => ⟨_,List.getElem_mem i.isLt,h⟩
  · rintro ⟨xs,h,hx⟩
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem h
    exact ⟨⟨i,hi⟩,hx⟩

theorem hyper_apx (f : Func D) (m : Marks D q) (ρ : Nat → D) (H : List Row) :
    holds f m ρ (hyper q (H.map (apx (q+1)))) ↔ holds f m ρ (hyper q H) := by
  rw [hyper_correct,hyper_correct]
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,hx,by simpa [apx_total,selector] using h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_,List.mem_map_of_mem hx,by simpa [apx_total,selector] using h⟩
end GL
