import GLforall.Extract
namespace GL
abbrev Subst := Nat → Term
def seqSub (σ τ : Subst) : Subst := fun i => (σ i).sub τ

@[simp] theorem term_id (t : Term) : t.sub Term.var = t := by
  induction t with
  | var => rfl
  | app r g a ih => simp [Term.sub,ih]

@[simp] theorem seq_id (σ : Subst) : seqSub σ Term.var = σ := by
  funext i; simp [seqSub]

theorem seq_assoc (σ τ υ : Subst) : seqSub (seqSub σ τ) υ = seqSub σ (seqSub τ υ) := by
  funext i; exact term_comp τ υ _

theorem lift_comp (σ τ : Subst) : seqSub (liftSub σ) (liftSub τ) = liftSub (seqSub σ τ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change ((σ i).sub shift).sub (liftSub τ) = ((σ i).sub τ).sub shift
    rw [term_comp,term_comp]; rfl

theorem push_comp (σ τ : Subst) (t : Term) :
    seqSub (liftSub σ) (push t τ) = push t (seqSub σ τ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change ((σ i).sub shift).sub (push t τ) = (σ i).sub τ
    rw [term_comp]; rfl

variable {q : Nat}
@[simp] theorem fo_id (A : FO q) : A.sub Term.var = A := by
  have e : liftSub Term.var = Term.var := by funext i; cases i <;> rfl
  induction A <;> simp_all [FO.sub]

theorem fo_comp (A : FO q) (σ τ : Subst) : (A.sub σ).sub τ = A.sub (seqSub σ τ) := by
  induction A generalizing σ τ with
  | mark => simp [FO.sub,term_comp]; rfl
  | ex A ih => simp [FO.sub,ih,lift_comp]
  | _ => simp_all [FO.sub]

namespace LK
structure World (q : Nat) where
  left : Ctx q
  right : Ctx q

def Ext (w u : World q) (τ : Subst) : Prop :=
  (∀ A ∈ w.left, A.sub τ ∈ u.left) ∧ (∀ A ∈ w.right, A.sub τ ∈ u.right)

variable {w u z : World q} {τ υ : Subst}

theorem Ext.refl (w : World q) : Ext w w Term.var := by simp [Ext]
theorem Ext.trans (h : Ext w u τ) (k : Ext u z υ) : Ext w z (seqSub τ υ) :=
  ⟨fun A a => by rw [← fo_comp]; exact k.1 _ (h.1 A a),
   fun A a => by rw [← fo_comp]; exact k.2 _ (h.2 A a)⟩

abbrev L (w : World q) (A : FO q) : World q := ⟨A::w.left,w.right⟩
abbrev R (w : World q) (A : FO q) : World q := ⟨w.left,A::w.right⟩
theorem extL (w : World q) (A : FO q) : Ext w (L w A) Term.var := by
  simp [Ext]; grind
theorem extR (w : World q) (A : FO q) : Ext w (R w A) Term.var := by
  simp [Ext]; grind

def Solved (w : World q) := ∃ d : LK w.left w.right, cutFree d

theorem dropL {A : FO q} (h : A ∈ w.left) (d : Solved (L w A)) : Solved w := by
  obtain ⟨p,hp⟩ := d
  refine ⟨LK.struct (Γ' := w.left) (Δ' := w.right) (Γ := A::w.left) (Δ := w.right) (by simpa using h) (List.Subset.refl _) p,?_⟩
  rw [cutFree]; exact hp

theorem dropR {A : FO q} (h : A ∈ w.right) (d : Solved (R w A)) : Solved w := by
  obtain ⟨p,hp⟩ := d
  refine ⟨LK.struct (Γ' := w.left) (Δ' := w.right) (Γ := w.left) (Δ := A::w.right) (List.Subset.refl _) (by simpa using h) p,?_⟩
  rw [cutFree]; exact hp

abbrev Pred (q : Nat) := World q → Subst → Prop
def Against (p : Pred q) (w : World q) (σ : Subst) :=
  ∀ u τ, Ext w u τ → p u (seqSub σ τ) → Solved u

def Pos : FO q → Pred q
  | .mark r p a j => fun w σ => (FO.mark r p a j).sub σ ∈ w.left
  | .lit true => fun _ _ => True
  | .lit false => fun w _ => ∀ u τ, Ext w u τ → Solved u
  | .imp A B => fun w σ => ∀ u τ, Ext w u τ → Pos A u (seqSub σ τ) →
      Against (Pos B) u (seqSub σ τ) → Solved u
  | .all _ a => fun w σ => ∀ u τ, Ext w u τ → ∀ i, Against (Pos (a i)) u (seqSub σ τ) → Solved u
  | .any _ a => fun w σ => ∀ u τ, Ext w u τ → (∀ i, Against (Pos (a i)) u (seqSub σ τ)) → Solved u
  | .ex A => fun w σ => ∀ u τ, Ext w u τ → (∀ z υ, Ext u z υ → ∀ t, Pos A z (push t (seqSub (seqSub σ τ) υ)) → Solved z) → Solved u

abbrev Neg (A : FO q) := Against (Pos A)

theorem pos_ext {A : FO q} {σ : Subst} (p : Pos A w σ) (e : Ext w u τ) :
    Pos A u (seqSub σ τ) := by
  cases A with
  | mark =>
    simp only [Pos,← fo_comp]; exact e.1 _ p
  | lit b =>
    cases b
    · exact fun z υ h => p z _ (e.trans h)
    · trivial
  | _ =>
    rw [Pos] at p ⊢
    intro z υ h
    rw [seq_assoc]
    exact p z _ (e.trans h)

theorem neg_ext {A : FO q} {σ : Subst} (p : Neg A w σ) (e : Ext w u τ) :
    Neg A u (seqSub σ τ) := by
  intro z υ h
  rw [seq_assoc]
  exact p z _ (e.trans h)

theorem use_neg {A : FO q} {σ : Subst} (p : Neg A w σ) (a : Pos A w σ) : Solved w :=
  p w _ (.refl w) (by simpa using a)

end LK
end GL
