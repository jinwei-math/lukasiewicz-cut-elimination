import GLforall.LK
namespace GL.LK
open scoped Classical
noncomputable section
variable {q : Nat} {A B : FO q} {P Q R : Val q → Prop}

structure Cert (P : Val q → Prop) where
  facts : Ctx q
  proofs : ∀ F ∈ facts, Theorem F
  valid : ∀ v, (∀ F ∈ facts, propEval v F) → P v

def pureC (p : ∀ v, P v) : Cert P :=
  ⟨[],fun _ h => False.elim (by simp at h),fun v _ => p v⟩

def fact (p : Theorem A) : Cert (fun v => propEval v A) :=
  ⟨[A],fun F h => (show F = A by simpa using h).symm ▸ p,fun v h => h _ (by simp)⟩

def Cert.map (p : Cert P) (h : ∀ v, P v → Q v) : Cert Q :=
  ⟨p.facts,p.proofs,fun v e => h v (p.valid v e)⟩

def Cert.join (p : Cert P) (r : Cert Q) (h : ∀ v, P v → Q v → R v) : Cert R where
  facts := p.facts ++ r.facts
  proofs := fun F m => if a : F ∈ p.facts then p.proofs F a
    else r.proofs F ((List.mem_append.mp m).resolve_left a)
  valid := fun v e => h v (p.valid v (fun F m => e F (List.mem_append_left _ m)))
    (r.valid v (fun F m => e F (List.mem_append_right _ m)))

def Cert.both (p : Cert P) (r : Cert Q) : Cert (fun v => P v ∧ Q v) :=
  p.join r (fun _ a b => ⟨a,b⟩)

def gather {α : Type} (L : List α) (S : α → Val q → Prop)
    (p : ∀ i, Cert (S i)) : Cert (fun v => ∀ i ∈ L, S i v) := by
  induction L with
  | nil => exact pureC (by simp)
  | cons a L ih =>
    refine (p a).join ih ?_
    intro v h k i hi
    rcases List.mem_cons.mp hi with rfl | m
    · exact h
    · exact k i m

def every {n : Nat} {S : Fin n → Val q → Prop} (p : ∀ i, Cert (S i)) :
    Cert (fun v => ∀ i, S i v) :=
  (gather (List.ofFn id) S p).map (fun _ h i => h i (List.mem_ofFn.mpr ⟨i,rfl⟩))

def discharge (Γ : Ctx q) (p : ∀ F ∈ Γ, Theorem F) (d : LK Γ [A]) : Theorem A := by
  induction Γ with
  | nil => exact d
  | cons a Γ ih =>
    apply ih (fun F h => p F (List.mem_cons_of_mem _ h))
    exact .cut (.struct (by simp) (by simp) (p a (by simp))) d

def Cert.finish (p : Cert P) (h : ∀ v, P v → propEval v A) : Theorem A :=
  discharge p.facts p.proofs (reflect _ _ (fun v e => h v (p.valid v e)))

def Cert.prove (p : Cert (fun v => propEval v A)) : Theorem A := p.finish (fun _ h => h)

def modus (p : Theorem (.imp A B)) (a : Theorem A) : Theorem B :=
  ((fact p).both (fact a)).finish (fun _ h => h.1 h.2)

def existIntro (A : FO q) (t : Term) :
    Theorem (.imp (A.sub (push t Term.var)) (.ex A)) :=
  .impR (.exR t (.ax (by simp) (by simp : A.sub (push t Term.var) ∈ [_])))

end
end GL.LK
