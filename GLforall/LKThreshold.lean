import GLforall.Certificate
namespace GL
variable {q : Nat}
theorem term_cancel (σ τ : Nat → Term) (h : ∀ i, (σ i).sub τ = .var i) (t : Term) :
    (t.sub σ).sub τ = t := by
  induction t with
  | var i => exact h i
  | app r g a ih => simp [Term.sub,ih]

theorem term_comp (σ τ : Nat → Term) (t : Term) :
    (t.sub σ).sub τ = t.sub (fun i => (σ i).sub τ) := by
  induction t with
  | var i => rfl
  | app r g a ih => simp [Term.sub,ih]

theorem lift_cancel (σ τ : Nat → Term) (h : ∀ i, (σ i).sub τ = .var i) (i : Nat) :
    (liftSub σ i).sub (liftSub τ) = .var i := by
  cases i with
  | zero => rfl
  | succ i =>
    change ((σ i).sub shift).sub (liftSub τ) = _
    rw [term_comp]
    change (σ i).sub (fun j => (τ j).sub shift) = _
    rw [← term_comp,h]
    rfl

theorem fo_cancel (σ τ : Nat → Term) (h : ∀ i, (σ i).sub τ = .var i) (A : FO q) :
    (A.sub σ).sub τ = A := by
  induction A generalizing σ τ with
  | ex A ih => simp [FO.sub,ih _ _ (lift_cancel σ τ h)]
  | mark => simp [FO.sub,term_cancel σ τ h]
  | _ => simp_all [FO.sub]

namespace LK
open scoped Classical
noncomputable section
variable {A B : FO q}

def unimp (p : Theorem (.imp A B)) : LK [A] [B] :=
  .cut (A := .imp A B) (.struct (by simp) (by simp) p)
    (.impL (.ax (by simp : A ∈ [A]) (by simp)) (.ax (by simp : B ∈ [B,A]) (by simp)))

def existMono (p : Theorem (.imp A B)) : Theorem (.imp (.ex A) (.ex B)) := by
  apply LK.impR
  apply LK.exL
  change LK [A] [.ex (B.sub (liftSub shift))]
  apply LK.exR (.var 0)
  rw [fo_cancel _ _ (fun i => by cases i <;> rfl)]
  exact unimp p

def trMono (q : Nat) (A : Form) (i j : Nat) (h : i ≤ j) :
    Theorem (.imp (tr q i A) (tr q j A)) := by
  induction A generalizing i j with
  | atom r p a =>
    apply reflect
    intro v _
    rw [propEval,tr,tr]
    by_cases t : q ≤ j
    · simp [t,propEval]
    simp only [ite_eq_right t,ite_eq_right (show ¬ q ≤ i by omega),propEval]
    rintro ⟨k,hk⟩
    exact ⟨k,by split at hk <;> split <;> simp_all [propEval] <;> omega⟩
  | bot =>
    apply reflect
    intro v _
    rw [propEval,tr,tr]
    split <;> split <;> simp [propEval] <;> omega
  | imp A B _ ih =>
    rw [tr,tr]
    by_cases t : q ≤ j
    · simp only [ite_eq_left t]; exact .impR .top
    simp only [ite_eq_right t,ite_eq_right (show ¬ q ≤ i by omega)]
    have u := every (n := q+1) (fun k => fact (ih (k.val+i) (k.val+j) (by omega)))
    apply u.finish
    intro v hv
    simp only [propEval] at hv ⊢
    exact fun g k x => hv k (g k x)
  | ex A ih =>
    rw [tr,tr]
    by_cases t : q ≤ j
    · simp only [ite_eq_left t]; exact .impR .top
    simp only [ite_eq_right t,ite_eq_right (show ¬ q ≤ i by omega)]
    exact existMono (ih i j h)

def trInst (q n : Nat) (A : Form) (t : Term) :
    Theorem (.imp (tr q n (inst A t)) (tr q n (.ex A))) := by
  rw [inst,← tr_sub,tr.eq_def q n (.ex A)]
  split
  · exact .impR .top
  · exact existIntro _ _

def idx (v : Val q) (A : Form) : Grid q :=
  least (fun j => propEval v (tr q j.val A))
    ⟨topIndex q,by rw [tr.eq_def]; simp [topIndex,propEval]⟩

def wt (v : Val q) (A : Form) : Int := (idx v A).val

theorem idx_spec (v : Val q) (A : Form) :
    propEval v (tr q (idx v A).val A) ∧
    ∀ j : Grid q, propEval v (tr q j.val A) → (idx v A).val ≤ j.val :=
  Classical.choose_spec (leastExists (fun j : Grid q => propEval v (tr q j.val A))
    ⟨topIndex q,by rw [tr.eq_def]; simp [topIndex,propEval]⟩)

def good (v : Val q) (A : Form) :=
  ∀ n : Nat, propEval v (tr q n A) ↔ (idx v A).val ≤ n

def goodCert (q : Nat) (A : Form) : Cert (q := q) (fun v => good v A) := by
  have p := every (n := q+1) (fun i => every (n := q+1) (fun j =>
    fact (trMono q A i.val (max i.val j.val) (by omega))))
  apply p.map
  intro v hv n
  by_cases t : q ≤ n
  · rw [tr.eq_def,ite_eq_left t]; simp [propEval]; omega
  let j : Grid q := ⟨n,by omega⟩
  refine ⟨(idx_spec v A).2 j,fun h => ?_⟩
  have u := hv (idx v A) j
  simp only [j,Nat.max_eq_right h,propEval] at u
  exact u (idx_spec v A).1

end
end LK
end GL
