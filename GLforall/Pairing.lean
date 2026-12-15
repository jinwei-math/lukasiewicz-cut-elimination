import GLforall.Rules
namespace GL.Direct
open Atomic
local instance : BEq (Form × Int) := instBEqOfDecidableEq
local instance : LawfulBEq (Form × Int) := instLawfulBEq

def selectMem {α : Type} (P : α → Prop) [∀ a, Decidable (P a)] (l : List α) :
    Sum {a // a ∈ l ∧ P a} (PLift (∀ a ∈ l, ¬ P a)) :=
  match l with
  | [] => .inr ⟨by simp⟩
  | a::l =>
    if h : P a then .inl ⟨a,List.mem_cons_self,h⟩ else
    match selectMem P l with
    | .inl b => .inl ⟨b.val,List.mem_cons_of_mem _ b.property.1,b.property.2⟩
    | .inr d => .inr ⟨List.forall_mem_cons.mpr ⟨h,d.down⟩⟩

theorem nonneg_aux (w : Form → Int) (x : Row)
    (h : ∀ p ∈ x, 0 ≤ p.2 * w p.1) : 0 ≤ total w x := by
  induction x with
  | nil => exact Int.le_refl _
  | cons p x ih =>
    cases p
    rw [total]
    exact Int.add_nonneg (h _ List.mem_cons_self) (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

theorem increase (w : Form → Int) (hw : Vertex w) (A : Form) (x : Row)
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

theorem bottom_needed {x : Row} (o : ordinary x) (A : Form)
    (h : ValidRow ((A,1)::x)) (no : (A,-1) ∉ x) : (Form.bot,-1) ∈ x := by
  apply Decidable.byContradiction
  intro b
  let w := fun B : Form => if B = A ∨ B = .bot then (1 : Int) else 0
  have hw : Vertex w := by
    refine ⟨by simp [w],?_⟩
    intro B; unfold w; split <;> constructor <;> omega
  have t := h w hw
  rw [total,show w A = 1 by simp [w]] at t
  have k : 0 ≤ total w x := by
    apply nonneg_aux
    rintro ⟨B,c⟩ m
    have a : c = -1 ∨ c = 1 := o _ m
    rcases a with rfl | rfl
    · have u : B ≠ A := by intro e; subst B; contradiction
      have v : B ≠ .bot := by intro e; subst B; contradiction
      rw [show w B = 0 by simp [w,u,v],Int.mul_zero]; exact Int.le_refl _
    · simpa using (hw.2 B).1
  omega

def single (x : Row) (o : ordinary x) (h : ValidRow x) : Good [x] := by
  match selectMem (fun p : Form × Int => p.2 = 1) x with
  | .inl ⟨⟨A,c⟩,m,hc⟩ =>
    change c = 1 at hc
    subst c
    let y := removeOne (A,(1 : Int)) x
    have e : x.Perm ((A,1)::y) := expose m
    have oy : ordinary y := fun _ a => o _ (e.mem_iff.mpr (List.mem_cons_of_mem _ a))
    have hy : ValidRow ((A,1)::y) := by
      intro w hw; rw [← perm_total w e]; exact h w hw
    let B : Form := if (A,-1) ∈ y then A else .bot
    have mb : (B,-1) ∈ y := by
      unfold B; split
      · assumption
      · exact bottom_needed oy A hy (by assumption)
    let z := removeOne (B,(-1 : Int)) y
    have ez : y.Perm ((B,-1)::z) := expose mb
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
          · constructor <;> omega
          · exact hw.2 _
        have d := h v hv
        rw [perm_total v p,total,total,show B = .bot by simp [B,a],hv.1,
          show v A = 1 by simp [v]] at d
        exact Int.le_trans (increase w hw A z oz
          (fun m => a (ez.mem_iff.mpr (List.mem_cons_of_mem _ m)))) (by change total v z ≤ 0; omega)
    have small : z.length < x.length := by
      rw [p.length_eq]; simp; omega
    have pair : Good [[(B,-1),(A,1)]] := by
      unfold B; split
      · exact ⟨.id A,trivial⟩
      · exact ⟨.bot A,trivial⟩
    exact exchange p.symm (mix (x := [(B,-1),(A,1)]) pair (single z oz hz))
  | .inr no => exact only_left o (fun ⟨A,m⟩ => no.down _ m rfl)
termination_by x.length
decreasing_by exact small

def derive {H : Hyper} (o : ordinaryH H) (c : Certificate H) : Good H := by
  have h := single _ (ordinary_flat (H := c.bag) (fun _ m => o _ (c.source m))) c.valid
  have d := unpack (G := []) c.nonempty h
  rw [List.append_nil] at d
  exact subset c.source d
end GL.Direct
