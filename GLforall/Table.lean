import GLforall.Realize
namespace GL.Direct
variable {n q : Nat} {w u z : World n q}

structure Table (w : World n q) where
  keys : List Form
  val : Paint q
  evidence : ∀ A, A ∈ keys → At A w (val A)

namespace Table
variable {e : Table w} {f : Table u} {g : Table z}

def empty (w : World n q) : Table w :=
  ⟨[],fun _ => topIndex q,fun _ m => False.elim (by simp at m)⟩

def move (e : Table w) (a : Ext w u) : Table u :=
  ⟨e.keys,e.val,fun A m => keep a (e.evidence A m)⟩

structure Extends (e : Table w) (f : Table u) : Prop where
  world : Ext w u
  keys : e.keys ⊆ f.keys
  same : ∀ A ∈ e.keys, f.val A = e.val A

theorem Extends.refl (e : Table w) : Extends e e :=
  ⟨.refl _,List.Subset.refl _,fun _ _ => rfl⟩
theorem Extends.trans (h : Extends e f) (k : Extends f g) : Extends e g :=
  ⟨h.world.trans k.world,h.keys.trans k.keys,fun A m => (k.same A (h.keys m)).trans (h.same A m)⟩
theorem moved (e : Table w) (a : Ext w u) : Extends e (e.move a) :=
  ⟨a,List.Subset.refl _,fun _ _ => rfl⟩

def insert (e : Table w) (A : Form) (i : Grid q) (p : At A w i) (_h : A ∉ e.keys) :
    Table w where
  keys := A::e.keys
  val := fun B => if B = A then i else e.val B
  evidence := fun B m => if b : B = A then by subst B; simpa using p
    else by
      rw [ite_eq_right b]
      exact e.evidence B ((List.mem_cons.mp m).resolve_left b)

def add (e : Table w) (A : Form) (i : Grid q) (p : At A w i)
    (k : ∀ f : Table w, Extends e f → A ∈ f.keys → f.val A = i → Solve w) : Solve w :=
  if m : A ∈ e.keys then
    if a : e.val A = i then k e (.refl _) m a else conflict (e.evidence A m) p a
  else k (e.insert A i p m)
    ⟨.refl _,fun _ t => List.mem_cons_of_mem _ t,
     fun B b => by simp [insert,show B ≠ A from fun d => m (d ▸ b)]⟩
    List.mem_cons_self (by simp [insert])

def ask (e : Table w) (A : Form)
    (k : ∀ u (f : Table u), Extends e f → A ∈ f.keys → Solve u) : Solve w :=
  if m : A ∈ e.keys then k w e (.refl _) m
  else cover A w fun u a i p =>
    (e.move a).add A i p fun f d b _ => k u f ((moved e a).trans d) b

def load {w : World n q} (e : Table w) (L : List Form)
    (k : ∀ u (f : Table u), Extends e f → L ⊆ f.keys → Solve u) : Solve w :=
  match L with
  | [] => k w e (.refl _) (by simp)
  | A::L => e.ask A fun _ f a m => f.load L fun z g b h =>
    k z g (a.trans b) (fun _ x => (List.mem_cons.mp x).elim (fun y => y ▸ b.keys m) (fun v => h v))
termination_by structural L

def atSub (e : Table w) (σ : Subst) (A : Form) : Int := (e.val (A.sub σ)).val
def Has (e : Table w) (σ : Subst) (x : Row) :=
  ∀ p ∈ x, p.1.sub σ ∈ e.keys
def Reject (e : Table w) (σ : Subst) (x : Row) :=
  Has e σ x ∧ 0 < total (e.atSub σ) x
def Deny (e : Table w) (σ : Subst) (H : Hyper) := ∀ x ∈ H, Reject e σ x

variable {σ : Subst} {x : Row} {H : Hyper}

theorem Has.raise (h : Has e σ x) (a : Extends e f) : Has f σ x :=
  fun _ m => a.keys (h _ m)

theorem same_total (h : Has e σ x) (a : Extends e f) :
    total (f.atSub σ) x = total (e.atSub σ) x := by
  induction x with
  | nil => rfl
  | cons p x ih =>
    obtain ⟨A,c⟩ := p
    have d : f.atSub σ A = e.atSub σ A := by
      unfold atSub; rw [a.same _ (h _ List.mem_cons_self)]
    rw [total,total,d,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]

theorem Reject.raise (h : Reject e σ x) (a : Extends e f) : Reject f σ x :=
  ⟨h.1.raise a,by rw [same_total h.1 a]; exact h.2⟩
theorem Deny.raise (h : Deny e σ H) (a : Extends e f) : Deny f σ H :=
  fun _ m => (h _ m).raise a

theorem has_cons (e : Table w) (σ : Subst) (A : Form) (c : Int) (x : Row) :
    Has e σ ((A,c)::x) ↔ A.sub σ ∈ e.keys ∧ Has e σ x := List.forall_mem_cons
theorem deny_cons (e : Table w) (σ : Subst) (x : Row) (G : Hyper) :
    Deny e σ (x::G) ↔ Reject e σ x ∧ Deny e σ G := List.forall_mem_cons

theorem bot_val (e : Table w) (σ : Subst) (m : Form.bot ∈ e.keys) :
    e.atSub σ .bot = q := by
  have p := e.evidence _ m
  rw [At] at p
  change ((e.val .bot).val : Int) = q
  rw [p.down]; rfl

theorem shifted (e : Table w) (t : Term) (σ : Subst) (x : Row) :
    Has e (push t σ) (substRow shift x) ↔ Has e σ x := by
  induction x with
  | nil => simp [Has,substRow]
  | cons p xs ih =>
    cases p; rw [row_cons_sub,has_cons,has_cons,form_comp,ih]; rfl

theorem shifted_total (e : Table w) (t : Term) (σ : Subst) (x : Row) :
    total (e.atSub (push t σ)) (substRow shift x) = total (e.atSub σ) x := by
  induction x with
  | nil => rfl
  | cons p xs ih =>
    cases p; rw [row_cons_sub,total,total,ih]; unfold atSub; rw [form_comp]; rfl

theorem Deny.shifted (h : Deny e σ H) (t : Term) :
    Deny e (push t σ) (up H) := by
  intro y m
  obtain ⟨x,a,rfl⟩ := List.mem_map.mp m
  exact ⟨(Table.shifted ..).mpr (h x a).1,by rw [shifted_total]; exact (h x a).2⟩
end Table
end GL.Direct
