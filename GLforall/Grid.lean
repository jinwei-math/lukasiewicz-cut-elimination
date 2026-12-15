import Std

namespace GL
abbrev Grid (q : Nat) := Fin (q+1)

private theorem leastAux (P : Nat → Prop) (n : Nat) (h : ∃ k ≤ n, P k) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  induction n with
  | zero =>
    obtain ⟨k, hk, hp⟩ := h
    exact ⟨k, hp, by intros; omega⟩
  | succ n ih =>
    by_cases e : ∃ k ≤ n, P k
    · exact ih e
    obtain ⟨k, hk, hp⟩ := h
    refine ⟨k, hp, fun j hj => ?_⟩
    have : ¬ j ≤ n := fun a => e ⟨j,a,hj⟩
    omega

variable {q : Nat} {D : Type}

theorem leastExists (P : Grid q → Prop) (h : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i.val ≤ j.val := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨_,⟨k,hk,rfl⟩,hm⟩ := leastAux (fun n => ∃ j, P j ∧ j.val = n)
    q ⟨i.val, by omega, i, hi, rfl⟩
  exact ⟨k,hk,fun j hj => hm _ ⟨j,hj,rfl⟩⟩

noncomputable def least (P : Grid q → Prop) (h : ∃ i, P i) :=
  Classical.choose (leastExists P h)

theorem least_le (P : Grid q → Prop) (h : ∃ i, P i) (n : Nat) :
    (least P h).val ≤ n ↔ ∃ j, P j ∧ j.val ≤ n := by
  obtain ⟨a,b⟩ := Classical.choose_spec (leastExists P h)
  exact ⟨fun l => ⟨_,a,l⟩, fun ⟨j,hj,l⟩ => Nat.le_trans (b j hj) l⟩

def topIndex (q : Nat) : Grid q := ⟨q,by omega⟩
abbrev Args (D : Type) (r : Nat) := Fin r → D
abbrev Marks (D : Type) (q : Nat) := (r : Nat) → Nat → Args D r → Grid q → Prop
abbrev Values (D : Type) (q : Nat) := (r : Nat) → Nat → Args D r → Grid q
abbrev Func (D : Type) := (r : Nat) → Nat → Args D r → D

noncomputable def decode (m : Marks D q) : Values D q :=
  fun r p a => least (fun j => m r p a j ∨ j.val = q) ⟨topIndex q, Or.inr rfl⟩

def encode (v : Values D q) : Marks D q := fun r p a j => v r p a = j

theorem decode_encode (v : Values D q) : decode (encode v) = v := by
  funext r p a
  apply Fin.ext
  unfold decode encode least
  have s := Classical.choose_spec (leastExists (fun j : Grid q => v r p a = j ∨ j.val = q) ⟨topIndex q, Or.inr rfl⟩)
  have := s.2 (v r p a) (Or.inl rfl)
  rcases s.1 with e | e
  · exact congrArg Fin.val e.symm
  · omega

inductive Term where
  | var (i : Nat)
  | app (r f : Nat) (a : Args Term r)

inductive Form where
  | atom (r p : Nat) (a : Args Term r)
  | bot
  | imp (A B : Form)
  | ex (A : Form)

-- Finite conjunction and disjunction are classical syntax constructors.
inductive FO (q : Nat) where
  | mark (r p : Nat) (a : Args Term r) (j : Grid q)
  | lit (b : Bool)
  | imp (A B : FO q)
  | ex (A : FO q)
  | all (n : Nat) (a : Fin n → FO q)
  | any (n : Nat) (a : Fin n → FO q)

def push {α : Type} (x : α) (ρ : Nat → α) : Nat → α
  | 0 => x
  | i+1 => ρ i

def Term.eval (f : Func D) (ρ : Nat → D) : Term → D
  | .var i => ρ i
  | .app r g a => f r g (fun i => (a i).eval f ρ)

def holds (f : Func D) (m : Marks D q) (ρ : Nat → D) : FO q → Prop
  | .mark r p a j => m r p (fun i => (a i).eval f ρ) j
  | .lit b => b = true
  | .imp A B => holds f m ρ A → holds f m ρ B
  | .ex A => ∃ x, holds f m (push x ρ) A
  | .all _ a => ∀ i, holds f m ρ (a i)
  | .any _ a => ∃ i, holds f m ρ (a i)

variable [Nonempty D]
noncomputable def value (f : Func D) (v : Values D q) (ρ : Nat → D) : Form → Grid q
  | .atom r p a => v r p (fun i => (a i).eval f ρ)
  | .bot => topIndex q
  | .imp A B => ⟨(value f v ρ B).val - (value f v ρ A).val, by
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (value f v ρ B).isLt⟩
  | .ex A => least (fun j => ∃ x, value f v (push x ρ) A = j)
      (by obtain ⟨x⟩ := ‹Nonempty D›; exact ⟨_,x,rfl⟩)

def tr (q : Nat) (n : Nat) (A : Form) : FO q :=
  if q ≤ n then .lit true else
  match A with
  | .atom r p a => .any (q+1) fun j => if j.val ≤ n then .mark r p a j else .lit false
  | .bot => .lit false
  | .imp B C => .all (q+1) fun j => .imp (tr q j.val B) (tr q (j.val+n) C)
  | .ex B => .ex (tr q n B)
termination_by structural A

theorem correct (f : Func D) (m : Marks D q) (ρ : Nat → D) (A : Form) (n : Nat) :
    holds f m ρ (tr q n A) ↔ (value f (decode m) ρ A).val ≤ n := by
  induction A generalizing ρ n <;> rw [tr] <;> split
  all_goals try (simp [holds]; omega)
  case atom r p a =>
    simp only [holds, value, decode, least_le]
    apply exists_congr
    intro j
    split <;> simp [holds] <;> grind
  case bot => simp [holds,value,topIndex]; omega
  case imp A B ha hb _ =>
    simp only [holds,ha,hb,value]
    constructor
    · intro h
      have := h (value f (decode m) ρ A) (Nat.le_refl _)
      omega
    · intros; omega
  case ex A ih _ =>
    simp only [holds,ih,value,least_le]
    exact ⟨fun ⟨x,h⟩ => ⟨_,⟨x,rfl⟩,h⟩, fun ⟨_,⟨x,e⟩,h⟩ => ⟨x,e.symm ▸ h⟩⟩

theorem monotone (f : Func D) (m : Marks D q) (ρ : Nat → D) (A : Form)
    {i j : Nat} (h : i ≤ j) :
    holds f m ρ (tr q i A) → holds f m ρ (tr q j A) := by
  rw [correct, correct]
  exact fun a => Nat.le_trans a h

def threshold (q : Nat) (i : Int) (A : Form) : FO q :=
  if i < 0 then .lit false else tr q i.toNat A

theorem threshold_correct (f : Func D) (m : Marks D q) (ρ : Nat → D) (A : Form) (i : Int) :
    holds f m ρ (threshold q i A) ↔ ((value f (decode m) ρ A).val : Int) ≤ i := by
  unfold threshold
  split <;> simp [holds,correct] <;> omega

end GL
