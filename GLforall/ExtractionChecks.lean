import GLforall.Extract
namespace GL.ExtractionChecks
open LK

def c : Term := .app 0 0 Fin.elim0
def f (t : Term) : Term := .app 1 1 (fun _ => t)
def atom (s t : Term) : FO 1 :=
  .mark 2 0 (fun i => if i.val = 0 then s else t) (topIndex 1)
def matrix : FO 1 :=
  let a := atom (.var 1) (.var 0)
  .imp a a

def two : LK [] [close 2 matrix] :=
  .exR c (.exR (f c) (.impR (.ax List.mem_cons_self List.mem_cons_self)))

theorem free : cutFree two := by trivial
theorem quantifierFree : qfree matrix := ⟨trivial,trivial⟩

example : pool two = [c,f c] := rfl
example : (tuples (pool two) 2).length = 4 := rfl
example : openTerms [c,f c] (close 2 matrix) = .imp (atom c (f c)) (atom c (f c)) := by
  simp only [openTerms,close,matrix,FO.sub,atom]
  congr 2 <;> funext i <;> split <;> first | rfl | (simp [Term.sub,liftSub,push,c]; congr 1; funext j; exact Fin.elim0 j)

noncomputable def expanded : LK [] (instances (pool two) 2 matrix) :=
  extract two free quantifierFree

example (B : FO 1) (h : B ∈ instances (pool two) 2 matrix) : qfree B := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  exact instance_qfree quantifierFree u (tuple_length hu)
end GL.ExtractionChecks
