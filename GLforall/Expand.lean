import GLforall.Focus
namespace GL.Direct
open Table Search Saturation
variable {n q M : Nat} {w : World n q}

theorem agree (e : Table w) (x : Row) (a : atomicRow x) (h : e.Has Term.var x)
    (v : Paint q) (b : w.mask v) : total (score v) x = total (e.atSub Term.var) x := by
  induction x with
  | nil => rfl
  | cons p x ih =>
    obtain ⟨A,c⟩ := p
    have d := (has_cons ..).mp h
    have r := List.forall_mem_cons.mp a
    have z : score v A = e.atSub Term.var A := by
      have m := d.1
      rw [form_id] at m
      cases A with
      | atom i j t =>
        have u := e.evidence _ m
        rw [At] at u
        unfold atSub; rw [form_id]; exact congrArg (fun i : Grid q => (i.val : Int)) (u.down v b)
      | bot => exact (bot_val e Term.var m).symm
      | imp | ex => exact False.elim r.1
    rw [total,total,z,ih r.2 d.2]

def resume (w : World n q) {K J : Hyper} (d : K ⊆ J)
    (k : ∀ L, K ⊆ L → (∀ v, w.mask v → Hit n L v) → Tree n q L)
    (p : Solve (extendRows w J)) : Tree n q J :=
  p J (List.Subset.refl _) (fun L a h => k L (d.trans a) h)

theorem costs {x y : Row} (p : x.Perm y) : rowCost x = rowCost y ∧ mass x = mass y := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons p _ ih =>
    cases p; rw [row_cons,row_cons,mass,mass,ih.1,ih.2]; exact ⟨rfl,rfl⟩
  | swap p r l =>
    cases p; cases r
    simp only [row_cons,mass]
    exact ⟨Nat.add_left_comm ..,Nat.add_left_comm ..⟩
  | trans _ _ h k => exact ⟨h.1.trans k.1,h.2.trans k.2⟩

def Win (n q M fuel : Nat) := ∀ (u : World n q) (f : Table u) (x : Row),
  x ∈ u.rows → ordinary x → budget x ≤ M → rowCost x < fuel →
  f.Has Term.var x → total (f.atSub Term.var) x ≤ 0 → Solve u

def winStep (size : n*M ≤ q) (fuel : Nat) (go : Win n q M fuel) : Win n q M (fuel+1) := by
  intro w e x m o b l a h
  match chooseFocus x with
    | .inl r =>
      exact fun K s k => k K (List.Subset.refl _) fun v mask =>
        ⟨x,s m,o,r.down,Nat.le_trans (Nat.mul_le_mul_left n
          (show mass x ≤ M by unfold budget at b; omega)) size,by rw [agree e x r.down a v mask]; exact h⟩
    | .inr ⟨A,c,y,p,u⟩ =>
      have oc : c = -1 ∨ c = 1 := o _ (p.mem_iff.mpr List.mem_cons_self)
      have oy : ordinary y := fun _ j => o _ (p.mem_iff.mpr (List.mem_cons_of_mem _ j))
      have d := (has_cons e Term.var A c y).mp (fun _ j => a _ (p.mem_iff.mpr j))
      rw [perm_total _ p,total] at h
      have pc := costs p
      unfold budget at b
      rw [pc.1,pc.2,row_cons,mass] at b
      rw [pc.1,row_cons] at l
      cases A with
      | bot | atom => exact False.elim (u trivial)
      | imp A B =>
        rw [complexity] at l b
        apply readImp e Term.var d.1
        intro f ext ma mb eq K s k
        have sy := same_total d.2 ext
        have ay := d.2.raise ext
        apply Tree.focus (s m) p
        if pos : c = 1 then
          subst c
          apply Tree.ir
          · apply resume w (List.subset_cons_of_subset _ (List.Subset.refl _)) k
            refine go _ (f.move (extRows w _ (s.trans (List.subset_cons_of_subset _ (List.Subset.refl _))))) _
              List.mem_cons_self (List.forall_mem_cons.mpr ⟨Or.inl rfl,List.forall_mem_cons.mpr ⟨Or.inr rfl,oy⟩⟩)
              (by simp [budget,mass,row_cons] at b ⊢; omega) (by rw [row_cons,row_cons]; omega)
              (by rw [has_cons,has_cons]; exact ⟨ma,mb,ay⟩) ?_
            change total (f.atSub Term.var) _ ≤ 0
            rw [total,total,sy]; omega
          · apply resume w (List.subset_cons_of_subset _ (List.Subset.refl _)) k
            exact go _ (f.move (extRows w _ (s.trans (List.subset_cons_of_subset _ (List.Subset.refl _))))) y
              List.mem_cons_self oy (by unfold budget; omega) (by omega) ay (by
                change total (f.atSub Term.var) y ≤ 0; omega)
        else
          have neg := oc.resolve_right pos
          subst c
          apply Tree.il
          have sub : K ⊆ ((B,-1)::(A,1)::y)::y::K := by simp
          apply resume w sub k
          let g := f.move (extRows w _ (s.trans sub))
          if t : total (f.atSub Term.var) y ≤ 0 then
            exact go _ g y (List.mem_cons_of_mem _ List.mem_cons_self) oy
              (by unfold budget; omega) (by omega) ay t
          else
            refine go _ g _ List.mem_cons_self
              (List.forall_mem_cons.mpr ⟨Or.inl rfl,List.forall_mem_cons.mpr ⟨Or.inr rfl,oy⟩⟩)
              (by simp [budget,mass,row_cons] at b ⊢; omega) (by rw [row_cons,row_cons]; omega)
              (by rw [has_cons,has_cons]; exact ⟨mb,ma,ay⟩) ?_
            change total (f.atSub Term.var) _ ≤ 0
            rw [total,total,sy]; omega
      | ex A =>
        rw [complexity] at l b
        have ma := d.1
        rw [form_id] at ma
        have r := e.evidence _ ma
        rw [At] at r
        unfold atSub at h
        rw [form_id] at h
        if pos : c = 1 then
          subst c
          let t := r.1.1
          apply e.add (inst A t) _ r.1.2
          intro f ext mt eq K s k
          apply Tree.focus (s m) p
          apply Tree.er t
          have sub : K ⊆ ((inst A t,1)::y)::K := by simp
          apply resume w sub k
          refine go _ (f.move (extRows w _ (s.trans sub))) _ List.mem_cons_self
            (List.forall_mem_cons.mpr ⟨Or.inr rfl,oy⟩)
            (by rw [budget,mass,row_cons,inst_cost]; omega) (by rw [row_cons,inst_cost]; omega)
            (by rw [has_cons,form_id]; exact ⟨mt,Has.raise (f := f) d.2 ext⟩) ?_
          change total (f.atSub Term.var) _ ≤ 0
          rw [total,same_total d.2 ext]; unfold atSub; rw [form_id,eq]; exact h
        else
          have neg := oc.resolve_right pos
          subst c
          intro K s k
          let t := Term.var (freshIndex A y K)
          have spec := fresh_spec A y K
          apply Tree.focus (s m) p
          apply Tree.el t _ spec.1 spec.2.1 spec.2.2
          have sub : K ⊆ ((inst A t,-1)::y)::K := by simp
          apply resume w sub k
          have a₀ := extRows w _ (s.trans sub)
          apply (e.move a₀).ask (inst A t)
          intro z f ext mt
          have ef := (moved e a₀).trans ext
          if small : (f.val (inst A t)).val < (e.val (.ex A)).val then
            exact r.2 z ef.world t _ small (f.evidence _ mt)
          else
            refine go z f _ (ext.world.more List.mem_cons_self)
              (List.forall_mem_cons.mpr ⟨Or.inl rfl,oy⟩)
              (by rw [budget,mass,row_cons,inst_cost]; omega) (by rw [row_cons,inst_cost]; omega)
              (by rw [has_cons,form_id]; exact ⟨mt,d.2.raise ef⟩) ?_
            rw [total,same_total d.2 ef]; unfold atSub; rw [form_id]; omega
def win (size : n*M ≤ q) : (fuel : Nat) → Win n q M fuel
  | 0 => fun _ _ _ _ _ _ l => False.elim (Nat.not_lt_zero _ l)
  | fuel+1 => winStep size fuel (win size fuel)
def scan (size : n*M ≤ q) (e : Table w) (H : Hyper) (s : H ⊆ w.rows)
    (o : ordinaryH H) (b : ∀ x ∈ H, budget x ≤ M) (a : ∀ x ∈ H, e.Has Term.var x)
    (k : e.Deny Term.var H → Solve w) : Solve w :=
  match H with
  | [] => k (by simp [Deny])
  | x::xs =>
    if h : total (e.atSub Term.var) x ≤ 0 then
      win size (rowCost x+1) w e x (s List.mem_cons_self) (o _ List.mem_cons_self)
        (b _ List.mem_cons_self) (Nat.lt_succ_self _) (a _ List.mem_cons_self) h
    else scan size e xs (fun _ m => s (List.mem_cons_of_mem _ m))
      (fun _ m => o _ (List.mem_cons_of_mem _ m)) (fun _ m => b _ (List.mem_cons_of_mem _ m))
      (fun _ m => a _ (List.mem_cons_of_mem _ m)) fun d =>
        k ((deny_cons ..).mpr ⟨⟨a _ List.mem_cons_self,Int.lt_of_not_ge h⟩,d⟩)

def expand {H : Hyper} (π : Proof H) (o : ordinaryH H) (n q : Nat) (size : n*limit H ≤ q) :
    Tree n q H :=
  let w : World n q := ⟨H,fun _ => True⟩
  let sol : Solve w := (Table.empty w).load (keys H) fun u e d a =>
    scan size e H d.world.more o (fun _ m => limit_le m)
      (fun _ m _ b => by rw [form_id]; exact a (keyed m b)) (simulate (specialize π q) n u e Term.var)
  sol H (List.Subset.refl _) (fun _ _ h => .leaf (fun v => h v trivial))
end GL.Direct
