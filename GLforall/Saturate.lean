import GLforall.Fresh
namespace GL.Saturation
variable {n : Nat} {H G J : Hyper} {x y : Row} {t : Term}

def Bad (n : Nat) (G : Hyper) := ¬ CF (G.map (apx n))

-- Notation S records membership in the accumulated set of failed components.
def next (S : Row → Prop) (t : Term) (y : Row) (A : Form) (c : Int) : Prop :=
  match A with
  | .atom .. | .bot => False
  | .imp B C => if c = 1 then S ((B,-1)::(C,1)::y) ∨ S y
      else S ((C,-1)::(B,1)::y) ∧ S y
  | .ex B => if c = 1 then S ((inst B t,1)::y) else ∃ b, S ((inst B b,-1)::y)

structure Focus (x : Row) where
  A : Form
  c : Int
  y : Row
  perm : x.Perm ((A,c)::y)
  compound : ¬ atomic A

noncomputable def pick (x : Row) (a : ¬ atomicRow x) : Focus x := by
  have f : ∃ p ∈ x, ¬ atomic p.1 := by unfold atomicRow at a; grind
  let p := f.choose
  have b : p ∈ x := f.choose_spec.1
  let s := List.append_of_mem b
  refine ⟨p.1,p.2,s.choose ++ s.choose_spec.choose,?_,f.choose_spec.2⟩
  exact (show x.Perm (s.choose ++ p :: s.choose_spec.choose) from
    List.Perm.of_eq s.choose_spec.choose_spec).trans List.perm_middle

def Done (S : Row → Prop) (x : Row) (t : Term) :=
  ordinary x → ∀ a : ¬ atomicRow x,
    next S t (pick x a).y (pick x a).A (pick x a).c

theorem done_mono {S T : Row → Prop} (h : ∀ x, S x → T x) (p : Done S x t) : Done T x t := by
  intro o a
  have b := p o a
  cases e : (pick x a).A <;> rw [e] at b <;> simp only [next] at b ⊢ <;> grind

theorem bad_focus (bad : Bad n G) (m : x ∈ G) (p : x.Perm y) : Bad n (y::G) := by
  intro a
  exact bad (CF.drop (List.mem_map_of_mem m) (CF.exchange ((copies_perm n p.symm).cons _) a))

theorem grow (hn : 0 < n) (bad : Bad n G) (m : x ∈ G) (t : Term) :
    ∃ J : Hyper, G ⊆ J ∧ Bad n J ∧ Done (fun z => z ∈ J) x t := by
  by_cases a : ordinary x ∧ ¬ atomicRow x
  · generalize eq : pick x a.2 = z
    obtain ⟨A,c,y,p,k⟩ := z
    have e : c = -1 ∨ c = 1 := a.1 _ (p.mem_iff.mpr List.mem_cons_self)
    have d := bad_focus bad m p
    have finish (J : Hyper) (s : G ⊆ J) (u : Bad n J) (v : next (fun z => z ∈ J) t y A c) :
        ∃ K : Hyper, G ⊆ K ∧ Bad n K ∧ Done (fun z => z ∈ K) x t :=
      ⟨J,s,u,fun _ b => by rw [show pick x b = _ from eq]; exact v⟩
    cases A with
    | atom | bot => exact False.elim (k trivial)
    | imp B C =>
      rcases e with rfl | rfl
      · refine finish (((C,-1)::(B,1)::y)::y::G) (by intro z h; simp [h]) ?_ (by simp [next])
        intro w
        exact d (CF.scaled_impL B C w)
      · by_cases s : Bad n (y::G)
        · exact finish _ (by intro z h; simp [h]) s (by simp [next])
        · refine finish (((B,-1)::(C,1)::y)::G) (by intro z h; simp [h]) ?_ (by simp [next])
          intro w
          exact d (CF.scaled_impR B C hn w (Classical.byContradiction s))
    | ex B =>
      rcases e with rfl | rfl
      · obtain ⟨u,σ,ha,hx,hg⟩ := fresh B y G
        refine finish (((inst B u,-1)::y)::G) (by intro z h; simp [h]) ?_ ?_
        · intro w
          have v := CF.substitute w σ
          have eq' : (G.map (apx n)).map (substRow σ) = (up G).map (apx n) := by
            rw [← hg]; simp [List.map_map,Function.comp_def,sub_apx]
          rw [List.map_cons,List.map_cons,eq',sub_apx,row_cons_sub,ha,hx] at v
          exact d (CF.scaled_exL B v)
        · simp only [next]; exact ⟨u,List.mem_cons_self⟩
      · refine finish (((inst B t,1)::y)::G) (by intro z h; simp [h]) ?_ (by simp [next])
        intro w
        exact d (CF.scaled_exR B t w)
  · exact ⟨G,List.Subset.refl _,bad,fun o b => False.elim (a ⟨o,b⟩)⟩

theorem grow_many (hn : 0 < n) (bad : Bad n G) (jobs : List (Row × Term))
    (h : ∀ p ∈ jobs, p.1 ∈ G) :
    ∃ J : Hyper, G ⊆ J ∧ Bad n J ∧ ∀ p ∈ jobs, Done (fun z => z ∈ J) p.1 p.2 := by
  induction jobs generalizing G with
  | nil => exact ⟨G,List.Subset.refl _,bad,by simp⟩
  | cons p jobs ih =>
    obtain ⟨U,u,b,d⟩ := grow hn bad (h _ List.mem_cons_self) p.2
    obtain ⟨V,v,c,e⟩ := ih b (fun _ m => u (h _ (List.mem_cons_of_mem _ m)))
    exact ⟨V,u.trans v,c,List.forall_mem_cons.mpr ⟨done_mono (fun _ a => v a) d,e⟩⟩

structure Chain (n : Nat) (H : Hyper) where
  stage : Nat → Hyper
  start : stage 0 = H
  grows : ∀ i, stage i ⊆ stage (i+1)
  fails : ∀ i, Bad n (stage i)
  expands : ∀ i x, x ∈ stage i → ∀ t ∈ batch i, Done (fun y => y ∈ stage (i+1)) x t

noncomputable def saturate (hn : 0 < n) (bad : Bad n H) : Chain n H := by
  let W := {G : Hyper // Bad n G}
  have step (i : Nat) (w : W) : ∃ J : Hyper, w.val ⊆ J ∧ Bad n J ∧
      ∀ p ∈ w.val.flatMap (fun x => (batch i).map (fun t => (x,t))),
        Done (fun y => y ∈ J) p.1 p.2 := by
    apply grow_many hn w.property
    intro p m
    obtain ⟨x,hx,a⟩ := List.mem_flatMap.mp m
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp a
    exact hx
  let w : Nat → W := Nat.rec (motive := fun _ => W) ⟨H,bad⟩
    (fun i z => ⟨(step i z).choose,(step i z).choose_spec.2.1⟩)
  refine ⟨fun i => (w i).val,rfl,fun i => (step i (w i)).choose_spec.1,
    fun i => (w i).property,?_⟩
  intro i x m t b
  exact (step i (w i)).choose_spec.2.2 (x,t)
    (List.mem_flatMap.mpr ⟨x,m,List.mem_map.mpr ⟨t,b,rfl⟩⟩)

def Seen (c : Chain n H) (x : Row) := ∃ i, x ∈ c.stage i

theorem later (c : Chain n H) {i j : Nat} (h : i ≤ j) : c.stage i ⊆ c.stage j := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact ih.trans (c.grows _)

theorem closed (c : Chain n H) (x : Row) (m : Seen c x) (t : Term) : Done (Seen c) x t := by
  obtain ⟨i,a⟩ := m
  obtain ⟨j,b⟩ := eventually t
  exact done_mono (fun _ e => ⟨max i j + 1,e⟩)
    (c.expands (max i j) x (later c (by omega : i ≤ max i j) a) t (b _ (by omega)))
end GL.Saturation
