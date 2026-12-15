import GLforall.LKRows
namespace GL
variable {q : Nat}
theorem exact_sub (σ : Nat → Term) (A : Form) (j : Grid q) :
    (exactAt q A j).sub σ = exactAt q (A.sub σ) j := by
  simp only [exactAt,FO.sub]
  congr 1
  funext i
  split
  · exact tr_sub .. 
  · unfold threshold
    split <;> simp [FO.sub,tr_sub]

theorem test_sub (q : Nat) (σ : Nat → Term) (xs : Row) (d : Int) :
    (test q xs d).sub σ = test q (substRow σ xs) d := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    cases x
    simp only [substRow,List.map_cons,test] at *
    split <;> simp [FO.sub,exact_sub,ih]

theorem hyper_sub (q : Nat) (σ : Nat → Term) (H : Hyper) :
    (hyper q H).sub σ = hyper q (H.map (substRow σ)) := by
  unfold hyper
  rw [FO.sub]
  generalize e : H.map (substRow σ) = K
  have l : K.length = H.length := by simp [← e]
  have g (n : Nat) (hn : K.length = n) :
      FO.any (q := q) n (fun i => test q (K.get ⟨i.val,hn.symm ▸ i.isLt⟩) 0) =
      FO.any K.length (fun i => test q K[i] 0) := by
    subst n; rfl
  rw [← g H.length l]
  congr 1
  funext i
  simp [← e,test_sub]

namespace LK
open scoped Classical
noncomputable section

-- Generalize a fresh instance, keeping all old free variables shifted.
def generalizeEx {A D : FO q} (p : Theorem (.imp A (D.sub shift))) :
    Theorem (.imp (.ex A) D) :=
  .impR (.exL (unimp p))

def openBound (A : Form) (j : Grid q) :
    Theorem (.imp (tr q j.val (.ex A)) (.ex (tr q j.val A))) := by
  rw [tr.eq_def q j.val (.ex A)]
  split
  · rename_i h
    apply LK.impR
    apply LK.exR (.var 0)
    rw [tr.eq_def,ite_eq_left h]
    exact .top
  · exact .impR (.ax (by simp : FO.ex (tr q j.val A) ∈ [_]) (by simp))

def exBranch {A : Form} {x : Row} {G : Hyper}
    (p : WinCert q (((A,-1)::substRow shift x)::G.map (substRow shift)))
    (j : Grid q) :
    Theorem (.imp (.ex (tr q j.val A))
      (.imp (exactAt q (.ex A) j) (hyper q (((.ex A,-1)::x)::G)))) := by
  apply generalizeEx
  rw [FO.sub,exact_sub,hyper_sub]
  let B := (Form.ex A).sub shift
  let K := ((B,-1)::substRow shift x)::G.map (substRow shift)
  apply (p.both ((goodCert q B).both (hyperCert q K))).finish
  rintro v ⟨hp,hb,hk⟩
  rw [propEval,propEval]
  intro ht he
  apply hk.mpr
  have eq := (exact_prop v B hb j).mp he
  have le : wt v A ≤ j.val := Int.ofNat_le.mpr ((idx_spec v A).2 j ht)
  unfold K
  simp only [wins_cons,total] at hp ⊢
  grind

def exLeft {A : Form} {x : Row} {G : Hyper}
    (p : WinCert q (((A,-1)::substRow shift x)::G.map (substRow shift))) :
    WinCert q (((.ex A,-1)::x)::G) := by
  apply fromLK
  have b := every (n := q+1) (fun j =>
    (fact (openBound A j)).both (fact (exBranch (A := A) (x := x) (G := G) p j)))
  apply (b.both (goodCert q (.ex A))).finish
  rintro v ⟨h,hg⟩
  let i := idx v (.ex A)
  exact (h i).2 ((h i).1 (idx_spec v (.ex A)).1) ((exact_prop v (.ex A) hg i).mpr rfl)
end
end LK
end GL
