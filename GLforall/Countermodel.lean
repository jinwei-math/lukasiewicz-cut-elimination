import GLforall.Diagonal
namespace GL.Saturation
open scoped Classical
local instance : Nonempty Term := ⟨.var 0⟩
variable {q n M : Nat} {H G : Hyper}

def bounded (M : Nat) (x : Row) := ordinary x ∧ atomicRow x ∧ mass x ≤ M

def interpret (w : Assignment q) : Values Term q := fun a p t => w (.atom a p t)
noncomputable def eval (w : Assignment q) := weight Term.app (interpret w) Term.var

def Good (M : Nat) (G : Hyper) (w : Assignment q) :=
  ∀ x ∈ G, bounded M x → 0 < total (eval w) x

theorem finite_model (bad : Bad n G) (hq : 0 < q) (size : n*M ≤ q) :
    ∃ w : Assignment q, Good M G w := by
  let J := G.filter (fun x => decide (bounded M x))
  have mem (x : Row) : x ∈ J ↔ x ∈ G ∧ bounded M x := by simp [J]
  have no : ¬ Atomic.Valid (J.map (apx n)) := by
    intro h
    apply bad
    apply CF.subset _ (Atomic.completeness _ h)
    · intro z m
      obtain ⟨x,a,rfl⟩ := List.mem_map.mp m
      exact List.mem_map_of_mem ((mem x).mp a).1
    · intro z m
      obtain ⟨x,a,rfl⟩ := List.mem_map.mp m
      exact ordinary_apx ((mem x).mp a).2.1 _
  unfold Atomic.Valid at no
  obtain ⟨r,b⟩ := Classical.not_forall.mp no
  have hr : 0 < r := Classical.byContradiction (fun h => b (fun e => False.elim (h e)))
  obtain ⟨v,u⟩ := Classical.not_forall.mp (show ¬ ∀ v, Atomic.Box r v → wins v (J.map (apx n))
    from fun h => b (fun _ => h))
  have hv : Atomic.Box r v := Classical.byContradiction (fun h => u (fun e => False.elim (h e)))
  let z := Atomic.freeValues v hv
  let w : Assignment q := fun A => value Term.app (roundGrid q z) Term.var A
  have eq : interpret w = roundGrid q z := by
    funext a p t
    simp [interpret,w,value,Atomic.term_model]
  refine ⟨w,?_⟩
  intro x m a
  apply Int.lt_of_not_ge
  intro fail
  unfold eval at fail
  rw [eq] at fail
  have k := transfer (n := n) Term.app z Term.var (by omega) x a.2.1 hq
    (Nat.le_trans (Nat.mul_le_mul_left n a.2.2) size) fail
  rw [Atomic.free_row v hv _ (Atomic.atomic_apx a.2.1 _)] at k
  exact u (fun _ => ⟨apx n x,List.mem_map_of_mem ((mem x).mpr ⟨m,a⟩),k⟩)

def keys (G : Hyper) : List Form := G.flatten.map Prod.fst

theorem keyed {x : Row} (m : x ∈ G) {p : Form × Int} (a : p ∈ x) : p.1 ∈ keys G :=
  List.mem_map_of_mem (List.mem_flatten.mpr ⟨x,m,a⟩)

theorem agree_total (v w : Assignment q) (x : Row) (a : atomicRow x)
    (e : ∀ p ∈ x, v p.1 = w p.1) : total (eval v) x = total (eval w) x := by
  induction x with
  | nil => rfl
  | cons p x ih =>
    obtain ⟨A,c⟩ := p
    have d : eval v A = eval w A := by
      have h : atomic A := a _ List.mem_cons_self
      have t : v A = w A := e _ List.mem_cons_self
      cases A with
      | bot => rfl
      | atom => simp [eval,weight,value,interpret,Atomic.term_model,t]
      | _ => contradiction
    rw [total,total,d,ih (fun _ m => a _ (List.mem_cons_of_mem _ m))
      (fun _ m => e _ (List.mem_cons_of_mem _ m))]

theorem limit_model (c : Chain n H) (hq : 0 < q) (size : n*M ≤ q) :
    ∃ w : Assignment q, ∀ x, Seen c x → bounded M x → 0 < total (eval w) x := by
  have down (i j : Nat) (h : i ≤ j) (w : Assignment q) (g : Good M (c.stage j) w) :
      Good M (c.stage i) w := fun x m => g x (later c h m)
  have inc (i j : Nat) (h : i ≤ j) : keys (c.stage i) ⊆ keys (c.stage j) := by
    intro A a
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp a
    obtain ⟨x,t,b⟩ := List.mem_flatten.mp m
    exact keyed (later c h t) b
  have loc (i) (v w : Assignment q) (e : ∀ A ∈ keys (c.stage i), v A = w A)
      (g : Good M (c.stage i) v) : Good M (c.stage i) w := by
    intro x h b
    rw [← agree_total v w x b.2.1 (fun _ m => e _ (keyed h m))]
    exact g x h b
  obtain ⟨w,k⟩ := diagonal _ down (fun i => finite_model (c.fails i) hq size) _ inc loc
  exact ⟨w,fun x ⟨i,m⟩ => k i x m⟩

end GL.Saturation
