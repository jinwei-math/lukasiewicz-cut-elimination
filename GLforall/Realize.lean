import GLforall.Dialogue
namespace GL.Direct
variable {n q : Nat} {w u z : World n q}

def arrow (i j : Grid q) : Grid q := ⟨j.val-i.val,Nat.lt_of_le_of_lt (Nat.sub_le ..) j.isLt⟩

-- A realized existential provides a term plus an operation refuting every lower instance.
def At (A : Form) (w : World n q) (i : Grid q) : Type :=
  match A with
  | .atom a p t => PLift (∀ v, w.mask v → v (.atom a p t) = i)
  | .bot => PLift (i = topIndex q)
  | .imp B C => Σ j k : Grid q, PLift (i = arrow j k) × At B w j × At C w k
  | .ex B => (Σ t : Term, At (inst B t) w i) ×
      (∀ u, Ext w u → ∀ t j, j.val < i.val → At (inst B t) u j → Solve u)
termination_by complexity A
decreasing_by all_goals subst_vars; simp only [complexity,Saturation.inst_cost]; omega

def keep {A : Form} {i : Grid q} (e : Ext w u) (p : At A w i) : At A u i := by
  cases A with
  | atom a b t =>
    rw [At] at p ⊢
    exact ⟨fun v m => p.down v (e.tight v m)⟩
  | bot => rw [At] at p ⊢; exact p
  | imp B C =>
    rw [At] at p ⊢
    exact ⟨p.1,p.2.1,p.2.2.1,keep e p.2.2.2.1,keep e p.2.2.2.2⟩
  | ex B =>
    rw [At] at p ⊢
    exact ⟨⟨p.1.1,keep e p.1.2⟩,fun z d => p.2 z (e.trans d)⟩
termination_by complexity A
decreasing_by all_goals subst_vars; simp only [complexity,Saturation.inst_cost]; omega

def conflict {A : Form} {i j : Grid q} (p : At A w i) (r : At A w j) (ne : i ≠ j) :
    Solve w := by
  cases A with
  | atom a b t =>
    rw [At] at p r
    exact absurdMask (fun v m => ne ((p.down v m).symm.trans (r.down v m)))
  | bot =>
    rw [At] at p r
    exact False.elim (ne (p.down.trans r.down.symm))
  | imp B C =>
    rw [At] at p r
    if a : p.1 = r.1 then
      if b : p.2.1 = r.2.1 then
        exact False.elim (ne (p.2.2.1.down.trans ((show arrow p.1 p.2.1 = arrow r.1 r.2.1 by exact congr (congrArg arrow a) b).trans r.2.2.1.down.symm)))
      else exact conflict p.2.2.2.2 r.2.2.2.2 b
    else exact conflict p.2.2.2.1 r.2.2.2.1 a
  | ex B =>
    rw [At] at p r
    if a : i.val < j.val then exact r.2 w (.refl w) _ _ a p.1.2
    else exact p.2 w (.refl w) r.1.1 j (Nat.lt_of_le_of_ne (Nat.le_of_not_gt a) (fun h => ne (Fin.ext h.symm))) r.1.2
termination_by complexity A
decreasing_by all_goals subst_vars; simp only [complexity]; omega

def Cover (A : Form) (w : World n q) :=
  (∀ u, Ext w u → ∀ i, At A u i → Solve u) → Solve w

def descend (B : Form) (w : World n q)
    (k : ∀ u, Ext w u → ∀ i, At (.ex B) u i → Solve u)
    (t : Term) (i : Grid q) (a : At (inst B t) w i) : Solve w :=
  k w (.refl w) i (by
    rw [At]
    exact ⟨⟨t,a⟩,fun u e s j h b => descend B u
      (fun z f => k z (e.trans f)) s j b⟩)
termination_by i.val
decreasing_by exact h

def cover (A : Form) (w : World n q) : Cover A w := by
  intro k
  cases A with
  | bot => exact k w (.refl w) (topIndex q) (by rw [At]; exact ⟨rfl⟩)
  | atom a b t =>
    exact casesGrid w (.atom a b t) (fun u e i h => k u e i (by rw [At]; exact ⟨h⟩))
      (q+1) (fun v _ => (v _).isLt)
  | imp B C =>
    exact cover B w fun u e i a => cover C u fun z d j b =>
      k z (e.trans d) (arrow i j) (by rw [At]; exact ⟨i,j,⟨rfl⟩,keep d a,b⟩)
  | ex B =>
    exact cover (inst B (.var 0)) w fun u e i a =>
      descend B u (fun z d => k z (e.trans d)) _ i a
termination_by complexity A
decreasing_by all_goals subst_vars; simp only [complexity,Saturation.inst_cost]; omega
end GL.Direct
