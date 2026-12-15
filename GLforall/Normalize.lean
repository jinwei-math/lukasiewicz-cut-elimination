import GLforall.Components
namespace GL
open scoped Classical
noncomputable section

def indicator (A B : Form) : Int := if A = B then 1 else 0
def collect (basis : List Form) (xs : Row) : Row :=
  basis.map fun A => (A,total (indicator A) xs)

theorem cancel_syntax (q : Nat) (basis : List Form) (L R : List Form) (A : Form) :
    test q (collect basis (row (A::L) (A::R))) 0 =
    test q (collect basis (row L R)) 0 := by
  simp only [collect,cancel]

def restrictTo (bs : List Form) (v : Form → Int) (A : Form) : Int :=
  if A ∈ bs then v A else 0

private theorem peel (A : Form) (bs : List Form) (v : Form → Int) (hn : A ∉ bs)
    (xs : Row) : total (restrictTo (A::bs) v) xs =
      total (indicator A) xs * v A + total (restrictTo bs v) xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨B,c⟩ := x
    rw [total,ih,total,total,Int.add_mul]
    by_cases h : A = B
    · subst B; simp [indicator,restrictTo,hn]; omega
    · simp [indicator,restrictTo,h,Ne.symm h]; omega

theorem collect_total (v : Form → Int) (bs : List Form) (xs : Row) (hn : bs.Nodup) :
    total v (collect bs xs) = total (restrictTo bs v) xs := by
  induction bs with
  | nil =>
    simp [collect,total]
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x; simp [total,restrictTo] at ih ⊢; exact ih
  | cons A bs ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp hn
    rw [peel A bs v ha]
    exact congrArg (total (indicator A) xs * v A + ·) (ih hb)

def Covers (bs : List Form) (xs : Row) := ∀ x ∈ xs, x.1 ∈ bs

theorem collect_correct (v : Form → Int) (bs : List Form) (xs : Row)
    (hn : bs.Nodup) (hc : Covers bs xs) : total v (collect bs xs) = total v xs := by
  rw [collect_total v bs xs hn]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨A,c⟩ := x
    have h : A ∈ bs := hc (A,c) (by simp)
    rw [total,total,ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))]
    simp [restrictTo,h]

def basisOf : Row → List Form
  | [] => []
  | (A,_)::xs => let bs := basisOf xs; if A ∈ bs then bs else A::bs

theorem basis_spec (xs : Row) : (basisOf xs).Nodup ∧ Covers (basisOf xs) xs := by
  induction xs with
  | nil => simp [basisOf,Covers]
  | cons x xs ih =>
    obtain ⟨A,c⟩ := x
    obtain ⟨hn,hc⟩ := ih
    simp only [basisOf,Covers,List.mem_cons] at *
    split <;> simp_all [List.nodup_cons] <;> grind

variable {D : Type} [Nonempty D] {q : Nat}
theorem canonical_correct (f : Func D) (m : Marks D q) (ρ : Nat → D)
    (bs : List Form) (xs : Row) (hn : bs.Nodup) (hc : Covers bs xs) :
    holds f m ρ (test q (collect bs xs) 0) ↔ total (weight f (decode m) ρ) xs ≤ 0 := by
  rw [test_correct,collect_correct _ bs xs hn hc,Int.zero_add]

def substRow (σ : Nat → Term) (xs : Row) : Row := xs.map fun x => (x.1.sub σ,x.2)

theorem subst_total (f : Func D) (v : Values D q) (ρ : Nat → D)
    (σ : Nat → Term) (xs : Row) :
    total (weight f v ρ) (substRow σ xs) =
      total (weight f v (fun i => (σ i).eval f ρ)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x
    simp [substRow,total,weight,value_sub] at ih ⊢
    exact ih

theorem recollect_sub (f : Func D) (m : Marks D q) (ρ : Nat → D) (σ : Nat → Term)
    (xs : Row) (bs cs : List Form) (hb : bs.Nodup) (hc : cs.Nodup)
    (h : Covers bs xs) (k : Covers cs (substRow σ xs)) :
    holds f m ρ ((test q (collect bs xs) 0).sub σ) ↔
      holds f m ρ (test q (collect cs (substRow σ xs)) 0) := by
  rw [holds_sub,canonical_correct _ _ _ _ _ hb h,canonical_correct _ _ _ _ _ hc k,subst_total]
end
end GL
