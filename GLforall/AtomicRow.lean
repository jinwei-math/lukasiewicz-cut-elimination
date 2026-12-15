import GLforall.CutFree
namespace GL
open scoped Classical
namespace Atomic
def Vertex (w : Form → Int) := w .bot = 1 ∧ ∀ A, 0 ≤ w A ∧ w A ≤ 1
def ValidRow (x : Row) := ∀ w, Vertex w → total w x ≤ 0

private theorem nonneg_aux (w : Form → Int) (x : Row)
    (h : ∀ p ∈ x, 0 ≤ p.2 * w p.1) : 0 ≤ total w x := by
  induction x with
  | nil => exact Int.le_refl _
  | cons p x ih =>
    cases p
    rw [total]
    exact Int.add_nonneg (h _ List.mem_cons_self) (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

private theorem increase (w : Form → Int) (hw : Vertex w) (A : Form) (x : Row)
    (o : ordinary x) (no : (A,-1) ∉ x) :
    total w x ≤ total (fun B => if B = A then 1 else w B) x := by
  induction x with
  | nil => exact Int.le_refl _
  | cons p x ih =>
    obtain ⟨B,c⟩ := p
    have a : c = -1 ∨ c = 1 := o _ List.mem_cons_self
    have b := ih (fun _ m => o _ (List.mem_cons_of_mem _ m))
      (fun m => no (List.mem_cons_of_mem _ m))
    rw [total,total]
    apply Int.add_le_add _ b
    split
    · subst B
      rcases a with rfl | rfl
      · exact False.elim (no List.mem_cons_self)
      · simpa using (hw.2 A).2
    · exact Int.le_refl _

private theorem bottom_needed {x : Row} (o : ordinary x) (A : Form)
    (h : ValidRow ((A,1)::x)) (no : (A,-1) ∉ x) : (Form.bot,-1) ∈ x := by
  apply Classical.byContradiction
  intro b
  let w := fun B : Form => if B = A ∨ B = .bot then (1 : Int) else 0
  have hw : Vertex w := by
    refine ⟨by simp [w],?_⟩
    intro B; unfold w; split <;> omega
  have t := h w hw
  rw [total,show w A = 1 by simp [w]] at t
  have k : 0 ≤ total w x := by
    apply nonneg_aux
    rintro ⟨B,c⟩ m
    have a : c = -1 ∨ c = 1 := o _ m
    rcases a with rfl | rfl
    · have u : B ≠ A := by intro e; subst B; contradiction
      have v : B ≠ .bot := by intro e; subst B; contradiction
      simp [w,u,v]
    · simpa using (hw.2 B).1
  omega

theorem single (x : Row) (o : ordinary x) (h : ValidRow x) : CF [x] := by
  by_cases pos : ∃ A, (A,1) ∈ x
  · obtain ⟨A,m⟩ := pos
    obtain ⟨s,t,rfl⟩ := List.append_of_mem m
    let y := s ++ t
    have e : (s ++ (A,1)::t).Perm ((A,1)::y) := List.perm_middle
    have oy : ordinary y := fun _ a => o _ (e.mem_iff.mpr (List.mem_cons_of_mem _ a))
    have hy : ValidRow ((A,1)::y) := by
      intro w hw; rw [← perm_total w e]; exact h w hw
    let B : Form := if (A,-1) ∈ y then A else .bot
    have mb : (B,-1) ∈ y := by
      unfold B; split
      · assumption
      · exact bottom_needed oy A hy (by assumption)
    obtain ⟨l,r,ey⟩ := List.append_of_mem mb
    let z := l ++ r
    have ez : y.Perm ((B,-1)::z) := by rw [ey]; exact List.perm_middle
    have p := e.trans (ez.cons (A,1)) |>.trans (.swap _ _ _)
    have oz : ordinary z := fun _ a => oy _ (ez.mem_iff.mpr (List.mem_cons_of_mem _ a))
    have hz : ValidRow z := by
      intro w hw
      by_cases a : (A,-1) ∈ y
      · have d := h w hw
        rw [perm_total w p,total,total,show B = A by simp [B,a]] at d
        omega
      · let v := fun C => if C = A then (1 : Int) else w C
        have hv : Vertex v := by
          refine ⟨by simp [v,hw.1],?_⟩
          intro C; unfold v; split
          · omega
          · exact hw.2 _
        have d := h v hv
        rw [perm_total v p,total,total,show B = .bot by simp [B,a],hv.1,
          show v A = 1 by simp [v]] at d
        exact Int.le_trans (increase w hw A z oz
          (fun m => a (ez.mem_iff.mpr (List.mem_cons_of_mem _ m)))) (by change total v z ≤ 0; omega)
    have small : z.length < (s ++ (A,1)::t).length := by
      rw [p.length_eq]; simp; omega
    have pair : CF [[(B,-1),(A,1)]] := by
      unfold B; split
      · exact ⟨.id A,trivial⟩
      · exact ⟨.bot A,trivial⟩
    exact CF.exchange p.symm (CF.mix (x := [(B,-1),(A,1)]) pair (single z oz hz))
  · exact CF.only_left o pos
termination_by x.length
decreasing_by subst x; exact small

structure Certificate (H : Hyper) where
  bag : Hyper
  nonempty : bag ≠ []
  source : bag ⊆ H
  valid : ValidRow bag.flatten

theorem derive {H : Hyper} (o : ordinaryH H) (c : Certificate H) : CF H := by
  have h := single _ (ordinary_flat (H := c.bag) (fun _ m => o _ (c.source m))) c.valid
  have d := CF.unpack (G := []) c.nonempty h
  rw [List.append_nil] at d
  exact CF.subset c.source d
end Atomic
end GL
