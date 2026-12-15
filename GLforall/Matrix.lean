import GLforall.Synchronize
namespace GL

def atomic : Form → Prop
  | .atom .. | .bot => True
  | _ => False

def atomicRow (x : Row) := ∀ p ∈ x, atomic p.1
def atomicHyper (H : Hyper) := ∀ x ∈ H, atomicRow x
def atomicFront (F : Frontier) := ∀ H ∈ F, atomicHyper H

def qfree {q} : FO q → Prop
  | .mark .. | .lit _ => True
  | .ex _ => False
  | .imp a b => qfree a ∧ qfree b
  | .all _ a | .any _ a => ∀ i, qfree (a i)

theorem tr_qfree (q n : Nat) (A : Form) (h : atomic A) : qfree (tr q n A) := by
  cases A <;> simp only [atomic] at h <;> try contradiction
  · rw [tr]; split
    · trivial
    rw [qfree]; intro i; split <;> trivial
  · rw [tr]; split <;> trivial

theorem exact_qfree {q : Nat} (j : Grid q) (A : Form) (h : atomic A) :
    qfree (exactAt q A j) := by
  rw [exactAt,qfree]; intro i; split
  · exact tr_qfree _ _ _ h
  · rw [qfree]; refine ⟨?_,by trivial⟩
    unfold threshold; split
    · trivial
    · exact tr_qfree _ _ _ h

theorem row_qfree (q : Nat) (x : Row) (d : Int) (h : atomicRow x) :
    qfree (test q x d) := by
  induction x generalizing d with
  | nil => trivial
  | cons p xs ih =>
    obtain ⟨A,c⟩ := p
    have a : atomic A := h (A,c) (by simp)
    have b : atomicRow xs := fun _ h' => h _ (List.mem_cons_of_mem _ h')
    rw [test]; split
    · exact ih _ b
    rw [qfree]; intro i; rw [qfree]
    exact ⟨exact_qfree _ _ a,ih _ b⟩

theorem matrix_qfree (q : Nat) (F : Frontier) (h : atomicFront F) : qfree (conj q F) := by
  induction F with
  | nil => trivial
  | cons H F ih =>
    rw [conj,qfree]; intro i; split
    · rw [hyper,qfree]; intro j
      exact row_qfree _ _ _ (h H (by simp) _ (List.getElem_mem j.isLt))
    · exact ih (fun _ m => h _ (List.mem_cons_of_mem _ m))

structure MatrixProof (q n : Nat) (F : Frontier) where
  quantifierFree : qfree (conj q F)
  proof : LK [] [close n (conj q F)]

noncomputable def compileMatrix {H F n} (π : Proof H) (r : Route [H] F n)
    (h : atomicFront F) (q : Nat) : MatrixProof q n F :=
  ⟨matrix_qfree q F h,LK.frontierProof π r q⟩

end GL
