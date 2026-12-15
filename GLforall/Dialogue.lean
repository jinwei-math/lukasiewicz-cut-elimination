import GLforall.Decision
namespace GL.Direct
abbrev Paint (q : Nat) := Form → Grid q

def score {q} (v : Paint q) (A : Form) : Int :=
  match A with
  | .bot => q
  | A => (v A).val

def Hit {q} (n : Nat) (G : Hyper) (v : Paint q) : Prop :=
  ∃ x ∈ G, ordinary x ∧ atomicRow x ∧ n * mass x ≤ q ∧ total (score v) x ≤ 0

-- Proof-relevant finite expansion tree. The atomic condition is a proof field.
inductive Tree (n q : Nat) : Hyper → Type where
  | leaf {G} : (∀ v : Paint q, Hit n G v) → Tree n q G
  | focus {G x y} : x ∈ G → x.Perm y → Tree n q (y::G) → Tree n q G
  | ir {G x A B} : Tree n q (((A,-1)::(B,1)::x)::G) → Tree n q (x::G) →
      Tree n q (((.imp A B,1)::x)::G)
  | il {G x A B} : Tree n q (((B,-1)::(A,1)::x)::x::G) →
      Tree n q (((.imp A B,-1)::x)::G)
  | er {G x A} (t) : Tree n q (((inst A t,1)::x)::G) → Tree n q (((.ex A,1)::x)::G)
  | el {G x A} (t : Term) (σ : Subst) : (inst A t).sub σ = A →
      substRow σ x = substRow shift x → G.map (substRow σ) = up G →
      Tree n q (((inst A t,-1)::x)::G) → Tree n q (((.ex A,-1)::x)::G)

structure World (n q : Nat) where
  rows : Hyper
  mask : Paint q → Prop

variable {n q : Nat} {w u z : World n q}

structure Ext (w u : World n q) : Prop where
  more : w.rows ⊆ u.rows
  tight : ∀ v, u.mask v → w.mask v

theorem Ext.refl (w : World n q) : Ext w w := ⟨List.Subset.refl _,fun _ p => p⟩
theorem Ext.trans (h : Ext w u) (k : Ext u z) : Ext w z :=
  ⟨h.more.trans k.more,fun v p => h.tight v (k.tight v p)⟩

-- A continuation is invoked only after old rows have been retained.
def Solve (w : World n q) :=
  ∀ K : Hyper, w.rows ⊆ K →
    (∀ J : Hyper, K ⊆ J → (∀ v, w.mask v → Hit n J v) → Tree n q J) → Tree n q K

def absurdMask (h : ∀ v, w.mask v → False) : Solve w :=
  fun K _ k => k K (List.Subset.refl _) (fun v a => (h v a).elim)

def narrow (w : World n q) (P : Paint q → Prop) : World n q :=
  ⟨w.rows,fun v => w.mask v ∧ P v⟩

theorem narrow_ext (w : World n q) (P : Paint q → Prop) : Ext w (narrow w P) :=
  ⟨List.Subset.refl _,fun _ h => h.1⟩

theorem hit_more {G K : Hyper} {v : Paint q} (s : G ⊆ K) (h : Hit n G v) : Hit n K v := by
  obtain ⟨x,m,a⟩ := h
  exact ⟨x,s m,a⟩

def fork (w : World n q) (P : Paint q → Prop) [∀ v, Decidable (P v)]
    (a : Solve (narrow w P)) (b : Solve (narrow w (fun v => ¬ P v))) : Solve w :=
  fun K h k => a K h fun J e p => b J (h.trans e) fun L d r =>
    k L (e.trans d) (fun v t => if g : P v then hit_more d (p v ⟨t,g⟩) else r v ⟨t,g⟩)

def casesGrid (w : World n q) (A : Form)
    (k : ∀ u, Ext w u → ∀ i : Grid q, (∀ v, u.mask v → v A = i) → Solve u)
    (i : Nat) (h : ∀ v, w.mask v → (v A).val < i) : Solve w :=
  match i with
  | 0 => absurdMask (fun v m => Nat.not_lt_zero _ (h v m))
  | i+1 =>
    if b : i < q+1 then
      fork w (fun v => v A = ⟨i,b⟩)
        (k _ (narrow_ext w _) ⟨i,b⟩ (fun _ m => m.2))
        (casesGrid (narrow w (fun v => v A ≠ ⟨i,b⟩)) A
          (fun u e => k u ((narrow_ext w _).trans e)) i
          (fun v m => by
            have := h v m.1
            have d := m.2
            exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ this) (fun a => d (Fin.ext a))))
    else casesGrid w A k i (fun v _ => Nat.lt_of_lt_of_le (v A).isLt (Nat.le_of_not_gt b))
termination_by structural i

def extendRows (w : World n q) (K : Hyper) : World n q := ⟨K,w.mask⟩
theorem extRows (w : World n q) (K : Hyper) (s : w.rows ⊆ K) : Ext w (extendRows w K) :=
  ⟨s,fun _ a => a⟩

end GL.Direct
