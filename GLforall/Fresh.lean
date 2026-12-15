import GLforall.Stratified
namespace GL.Saturation

def Agree (N : Nat) (σ τ : Subst) := ∀ i, i < N → σ i = τ i

theorem finite_bound {α : Type} (L : List α) (P : α → Nat → Prop)
    (h : ∀ a ∈ L, ∃ n, ∀ k ≥ n, P a k) : ∃ n, ∀ k ≥ n, ∀ a ∈ L, P a k := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons a L ih =>
    obtain ⟨m,e⟩ := h a List.mem_cons_self
    obtain ⟨n,d⟩ := ih (fun _ x => h _ (List.mem_cons_of_mem _ x))
    exact ⟨max m n,fun k b => List.forall_mem_cons.mpr ⟨e k (by omega),d k (by omega)⟩⟩

theorem all_fin {r : Nat} (P : Fin r → Nat → Prop) (h : ∀ i, ∃ n, ∀ k ≥ n, P i k) :
    ∃ n, ∀ k ≥ n, ∀ i, P i k := by
  obtain ⟨n,e⟩ := finite_bound (List.ofFn id) P (fun i _ => h i)
  exact ⟨n,fun k m i => e k m i (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩

def SupportedBy {α : Type} (f : Subst → α) := ∃ n, ∀ σ τ, Agree n σ τ → f σ = f τ

theorem tuple_support {r : Nat} (a : Fin r → Term)
    (h : ∀ i, SupportedBy (fun σ => (a i).sub σ)) :
    SupportedBy (fun σ => fun i => (a i).sub σ) := by
  obtain ⟨n,k⟩ := all_fin (fun i n => ∀ σ τ, Agree n σ τ → (a i).sub σ = (a i).sub τ)
    (fun i => by
      obtain ⟨m,b⟩ := h i
      exact ⟨m,fun j l σ τ e => b σ τ (fun z hz => e z (by omega))⟩)
  exact ⟨n,fun σ τ e => funext (fun i => k n (Nat.le_refl _) i σ τ e)⟩

theorem term_support (t : Term) : SupportedBy (fun σ => t.sub σ) := by
  induction t with
  | var i => exact ⟨i+1,fun _ _ h => h i (by omega)⟩
  | app r f a ih =>
    obtain ⟨n,h⟩ := tuple_support a ih
    exact ⟨n,fun σ τ e => congrArg (Term.app r f) (h σ τ e)⟩

theorem form_support (A : Form) : SupportedBy (fun σ => A.sub σ) := by
  induction A with
  | bot => exact ⟨0,fun _ _ _ => rfl⟩
  | atom r p a =>
    obtain ⟨n,h⟩ := tuple_support a (fun i => term_support (a i))
    exact ⟨n,fun σ τ e => congrArg (Form.atom r p) (h σ τ e)⟩
  | imp A B ha hb =>
    obtain ⟨n,h⟩ := ha
    obtain ⟨m,k⟩ := hb
    refine ⟨max n m,?_⟩
    intro σ τ e
    simp only [Form.sub]
    rw [show A.sub σ = A.sub τ from h σ τ (fun i b => e i (by omega)),
        show B.sub σ = B.sub τ from k σ τ (fun i b => e i (by omega))]
  | ex A ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n,fun σ τ e => congrArg Form.ex (h _ _ ?_)⟩
    intro i hi
    cases i with
    | zero => rfl
    | succ i => simp [liftSub,push,e i (by omega)]

theorem list_support {α β : Type} (L : List α) (f : Subst → α → β)
    (h : ∀ x, SupportedBy (fun σ => f σ x)) : SupportedBy (fun σ => L.map (f σ)) := by
  obtain ⟨n,k⟩ := finite_bound L (fun x n => ∀ σ τ, Agree n σ τ → f σ x = f τ x)
    (fun x _ => by
      obtain ⟨m,b⟩ := h x
      exact ⟨m,fun j l σ τ e => b σ τ (fun z hz => e z (by omega))⟩)
  exact ⟨n,fun σ τ e => List.map_congr_left (fun x m => k n (Nat.le_refl _) x m σ τ e)⟩

theorem row_support (x : Row) : SupportedBy (fun σ => substRow σ x) := by
  apply list_support x (fun σ p => (p.1.sub σ,p.2))
  intro p
  obtain ⟨n,h⟩ := form_support p.1
  exact ⟨n,fun σ τ e => congrArg (fun A => (A,p.2)) (h σ τ e)⟩

theorem fresh (A : Form) (x : Row) (G : Hyper) :
    ∃ t : Term, ∃ σ : Subst, (inst A t).sub σ = A ∧ substRow σ x = substRow shift x ∧
      G.map (substRow σ) = up G := by
  obtain ⟨a,ha⟩ := form_support A
  obtain ⟨b,hb⟩ := row_support x
  obtain ⟨c,hc⟩ := list_support G substRow row_support
  let j := a+b+c
  let σ : Subst := fun i => if i = j then .var 0 else shift i
  have eq (i : Nat) (h : i < j) : σ i = shift i := by simp [σ,show i ≠ j by omega]
  refine ⟨.var j,σ,?_,hb _ _ (fun i h => eq i (by unfold j; omega)),
    hc _ _ (fun i h => eq i (by unfold j; omega))⟩
  rw [inst,form_comp]
  apply Eq.trans _ (form_id A)
  apply ha
  intro i h
  cases i with
  | zero => simp [seqSub,push,Term.sub,σ]
  | succ i => exact eq i (by unfold j; omega)

-- Finite batches exhaust the free term algebra.
def vectors (L : List Term) : (r : Nat) → List (Args Term r)
  | 0 => [Fin.elim0]
  | r+1 => L.flatMap fun t => (vectors L r).map fun a => fun i => Fin.cases t a i

theorem vectors_mem {r} (L : List Term) (a : Args Term r) (h : ∀ i, a i ∈ L) :
    a ∈ vectors L r := by
  induction r with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ r ih =>
    apply List.mem_flatMap.mpr
    refine ⟨a 0,h 0,List.mem_map.mpr ⟨fun i => a i.succ,ih _ (fun i => h _),?_⟩⟩
    funext i; exact Fin.cases rfl (fun _ => rfl) i

def batch : Nat → List Term
  | 0 => []
  | n+1 => (List.range (n+1)).map Term.var ++
      (List.range (n+1)).flatMap fun r => (List.range (n+1)).flatMap fun f =>
        (vectors (batch n) r).map (Term.app r f)

theorem eventually (t : Term) : ∃ n, ∀ k ≥ n, t ∈ batch k := by
  induction t with
  | var i =>
    refine ⟨i+1,?_⟩
    rintro (_|k) h
    · omega
    · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr h))
  | app r f a ih =>
    obtain ⟨n,h⟩ := all_fin (fun i k => a i ∈ batch k) ih
    refine ⟨n+r+f+1,?_⟩
    rintro (_|k) e
    · omega
    · rw [batch]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,List.mem_range.mpr (by omega),
        List.mem_flatMap.mpr ⟨f,List.mem_range.mpr (by omega),
          List.mem_map_of_mem (vectors_mem _ a (h k (by omega)))⟩⟩)
end GL.Saturation
