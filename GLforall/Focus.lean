import GLforall.Simulate
namespace GL.Direct
open Saturation

def chooseFocus (x : Row) : Sum (PLift (atomicRow x)) (Focus x) :=
  match x with
  | [] => .inl ⟨by simp [atomicRow]⟩
  | (A,c)::xs =>
    let step (h : atomic A) : Sum (PLift (atomicRow ((A,c)::xs))) (Focus ((A,c)::xs)) :=
      match chooseFocus xs with
      | .inl a => .inl ⟨List.forall_mem_cons.mpr ⟨h,a.down⟩⟩
      | .inr p => .inr ⟨p.A,p.c,(A,c)::p.y,(p.perm.cons _).trans (.swap _ _ _),p.compound⟩
    match ha : A with
    | .atom .. => by subst A; exact step trivial
    | .bot => by subst A; exact step trivial
    | .imp B C => .inr ⟨.imp B C,c,xs,.refl _,fun h => h⟩
    | .ex B => .inr ⟨.ex B,c,xs,.refl _,fun h => h⟩

def maxList (l : List Nat) := l.foldr max 0

theorem maxMem {a : Nat} {l : List Nat} (h : a ∈ l) : a ≤ maxList l := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    change a ≤ max b (maxList l)
    rcases List.mem_cons.mp h with e | e
    · omega
    · have := ih e; omega

def termBound : Term → Nat
  | .var i => i+1
  | .app _ _ a => maxList (List.ofFn fun i => termBound (a i))

def formBound : Form → Nat
  | .atom _ _ a => maxList (List.ofFn fun i => termBound (a i))
  | .bot => 0
  | .imp A B => max (formBound A) (formBound B)
  | .ex A => formBound A

def rowBound (x : Row) := maxList (x.map fun p => formBound p.1)
def hyperBound (G : Hyper) := maxList (G.map rowBound)

theorem sub_bound (t : Term) (σ τ : Subst) (a : Agree (termBound t) σ τ) : t.sub σ = t.sub τ := by
  induction t with
  | var i => exact a i (Nat.lt_succ_self _)
  | app r f b ih =>
    rw [Term.sub,Term.sub]
    apply congrArg; funext i
    exact ih i (fun j e => a j (Nat.lt_of_lt_of_le e (maxMem (List.mem_ofFn.mpr ⟨i,rfl⟩))))

theorem form_bound (A : Form) (σ τ : Subst) (a : Agree (formBound A) σ τ) :
    A.sub σ = A.sub τ := by
  induction A generalizing σ τ with
  | bot => rfl
  | atom r p b =>
    rw [Form.sub,Form.sub]; apply congrArg; funext i
    exact sub_bound _ _ _ (fun j e => a j (Nat.lt_of_lt_of_le e (maxMem (List.mem_ofFn.mpr ⟨i,rfl⟩))))
  | imp B C hb hc =>
    rw [Form.sub,Form.sub,hb σ τ (fun i h => a i (Nat.lt_of_lt_of_le h (Nat.le_max_left _ _))),
      hc σ τ (fun i h => a i (Nat.lt_of_lt_of_le h (Nat.le_max_right _ _)))]
  | ex B ih =>
    rw [Form.sub,Form.sub]; apply congrArg
    apply ih
    intro i h
    cases i with
    | zero => rfl
    | succ i => simp [liftSub,push,a i (Nat.lt_of_succ_lt h)]

theorem row_bound (x : Row) (σ τ : Subst) (a : Agree (rowBound x) σ τ) :
    substRow σ x = substRow τ x := by
  apply List.map_congr_left
  intro p m
  exact congrArg (fun A => (A,p.2)) (form_bound p.1 σ τ
    (fun j e => a j (Nat.lt_of_lt_of_le e (maxMem (List.mem_map_of_mem m)))))

def freshIndex (A : Form) (x : Row) (G : Hyper) := formBound A + rowBound x + hyperBound G
def rename (j : Nat) : Subst := fun i => if i = j then .var 0 else shift i

theorem fresh_spec (A : Form) (x : Row) (G : Hyper) :
    let j := freshIndex A x G
    let σ := rename j
    (inst A (.var j)).sub σ = A ∧ substRow σ x = substRow shift x ∧ G.map (substRow σ) = up G := by
  intro j σ
  have eq (i : Nat) (h : i < j) : σ i = shift i := by
    simp [σ,rename,show i ≠ j by omega]
  refine ⟨?_,row_bound _ _ _ (fun i e => eq i (by unfold j freshIndex; omega)),?_⟩
  · rw [inst,form_comp]
    apply Eq.trans _ (form_id A)
    apply form_bound
    intro i h
    cases i with
    | zero => simp [seqSub,push,Term.sub,σ,rename]
    | succ i => exact eq i (by unfold j freshIndex; omega)
  · apply List.map_congr_left
    intro y m
    have d : rowBound y ≤ hyperBound G := maxMem (List.mem_map_of_mem m)
    exact row_bound _ _ _ (fun i e => eq i (by unfold j freshIndex; omega))

end GL.Direct
