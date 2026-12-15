import GLforall.Grid
namespace GL

def Term.sub (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .app r g a => .app r g (fun i => (a i).sub σ)

def liftSub (σ : Nat → Term) : Nat → Term :=
  push (.var 0) (fun i => (σ i).sub (fun j => .var (j+1)))

def Form.sub (σ : Nat → Term) : Form → Form
  | .atom r p a => .atom r p (fun i => (a i).sub σ)
  | .bot => .bot
  | .imp A B => .imp (A.sub σ) (B.sub σ)
  | .ex A => .ex (A.sub (liftSub σ))

def FO.sub {q} (σ : Nat → Term) : FO q → FO q
  | .mark r p a j => .mark r p (fun i => (a i).sub σ) j
  | .lit b => .lit b
  | .imp A B => .imp (A.sub σ) (B.sub σ)
  | .ex A => .ex (A.sub (liftSub σ))
  | .all n a => .all n (fun i => (a i).sub σ)
  | .any n a => .any n (fun i => (a i).sub σ)

theorem tr_sub (q n : Nat) (σ : Nat → Term) (A : Form) :
    (tr q n A).sub σ = tr q n (A.sub σ) := by
  induction A generalizing σ n with
  | atom r p a =>
    rw [tr,Form.sub,tr]
    split
    · rfl
    simp only [FO.sub]
    congr 1
    funext j
    split <;> rfl
  | bot => rw [tr,Form.sub,tr]; split <;> rfl
  | imp A B ha hb => rw [tr,Form.sub,tr]; split <;> simp [FO.sub,ha,hb]
  | ex A ih => rw [tr,Form.sub,tr]; split <;> simp [FO.sub,ih]

variable {D : Type} {q : Nat}
theorem eval_sub (f : Func D) (ρ : Nat → D) (σ : Nat → Term) (t : Term) :
    (t.sub σ).eval f ρ = t.eval f (fun i => (σ i).eval f ρ) := by
  induction t with
  | var => rfl
  | app r g a ih => simp [Term.sub,Term.eval,ih]

theorem lift_eval (f : Func D) (ρ : Nat → D) (σ : Nat → Term) (x : D) :
    (fun i => (liftSub σ i).eval f (push x ρ)) = push x (fun i => (σ i).eval f ρ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [liftSub,push,eval_sub,Term.eval]

theorem holds_sub (f : Func D) (m : Marks D q) (ρ : Nat → D) (σ : Nat → Term) (A : FO q) :
    holds f m ρ (A.sub σ) ↔ holds f m (fun i => (σ i).eval f ρ) A := by
  induction A generalizing ρ σ <;> simp_all [FO.sub,holds,eval_sub,lift_eval]

theorem value_sub [Nonempty D] (f : Func D) (v : Values D q) (ρ : Nat → D)
    (σ : Nat → Term) (A : Form) :
    value f v ρ (A.sub σ) = value f v (fun i => (σ i).eval f ρ) A := by
  have h (n : Nat) := holds_sub f (encode v) ρ σ (tr q n A)
  simp only [tr_sub,correct,decode_encode] at h
  apply Fin.ext
  exact Nat.le_antisymm ((h _).mpr (Nat.le_refl _)) ((h _).mp (Nat.le_refl _))
end GL
