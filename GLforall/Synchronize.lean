import GLforall.Frontier
namespace GL

def close : Nat → FO q → FO q
  | 0, A => A
  | n+1, A => .ex (close n A)

inductive Route : Frontier → Frontier → Nat → Type where
  | done {F} : Route F F 0
  | plain {F J K n} : Level none F J → Route J K n → Route F K n
  | witness {F J K n A} : Level (some A) F J → Route J K n → Route F K (n+1)

namespace LK
noncomputable section
variable {q n : Nat} {F J K : Frontier} {A : Form}

def plainStep (l : Level none F K) (q : Nat) :
    Theorem (.imp (conj q F) (conj q K)) := by
  apply ((levelCert l q).both ((conjCert q F).both (conjCert q K))).finish
  rintro v ⟨step,a,b⟩
  rw [propEval,a,b]
  intro h
  exact step trivial (by simpa [old] using h)

def freshIntro (B : FO q) : Theorem (.imp B ((FO.ex B).sub shift)) := by
  rw [FO.sub]
  apply LK.impR
  apply LK.exR (.var 0)
  rw [fo_cancel _ _ (fun i => by cases i <;> rfl)]
  exact .ax (by simp : B ∈ [B]) (by simp)

def sharedBranch (l : Level (some A) F K) (j : Grid q) :
    Theorem (.imp (.ex (tr q j.val A))
      (.imp (exactAt q (.ex A) j) (.imp (conj q F) (.ex (conj q K))))) := by
  apply generalizeEx
  rw [FO.sub,FO.sub,exact_sub,conj_shift]
  let B := (Form.ex A).sub shift
  have c := (levelCert l q).both ((conjCert q (F.map up)).both (conjCert q K))
  apply (c.both ((goodCert q B).both (fact (freshIntro (conj q K))))).finish
  rintro v ⟨⟨step,a,b⟩,hg,hi⟩
  rw [propEval,propEval,propEval]
  intro ht he hf
  have eq := (exact_prop v B hg j).mp he
  have le : wt v A ≤ j.val := Int.ofNat_le.mpr ((idx_spec v A).2 j ht)
  have bd : bound v (some A) := Int.le_trans le (Int.le_of_eq eq.symm)
  exact hi (b.mpr (step bd (a.mp hf)))

def sharedStep (l : Level (some A) F K) (q : Nat) :
    Theorem (.imp (conj q F) (.ex (conj q K))) := by
  have b := every (n := q+1) (fun j =>
    (fact (openBound A j)).both (fact (sharedBranch l j)))
  apply (b.both (goodCert q (.ex A))).finish
  rintro v ⟨h,hg⟩
  let i := idx v (.ex A)
  exact (h i).2 ((h i).1 (idx_spec v (.ex A)).1) ((exact_prop v (.ex A) hg i).mpr rfl)

def transImp {X Y Z : FO q} (p : Theorem (.imp X Y)) (r : Theorem (.imp Y Z)) :
    Theorem (.imp X Z) := ((fact p).both (fact r)).finish (fun _ h a => h.2 (h.1 a))

def synchronize (r : Route F K n) (q : Nat) :
    Theorem (.imp (conj q F) (close n (conj q K))) := by
  induction r with
  | @done F => exact .impR (.ax (by simp : conj q F ∈ [conj q F]) (by simp [close]))
  | plain l _ ih => exact transImp (plainStep l q) ih
  | witness l _ ih => exact transImp (sharedStep l q) (existMono ih)

def frontierProof {H : Hyper} (π : Proof H) (r : Route [H] K n) (q : Nat) :
    LK [] [close n (conj q K)] := by
  apply modus (synchronize r q)
  apply (fact (compile π q)).finish
  intro v h
  rw [conj,propEval]
  intro i
  split
  · exact h
  · rfl
end
end LK
end GL
