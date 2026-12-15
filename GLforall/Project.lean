import GLforall.Bounds
namespace GL.Direct
open Atomic

def indicator (A B : Form) : Int := if A = B then 1 else 0
def coeff (A : Form) (x : Row) := total (indicator A) x
def withoutVar (A : Form) (x : Row) : Row := x.filter fun p => decide (A ≠ p.1)
def edge (A : Form) (x : Row) : Row := (.bot,max (coeff A x) 0)::withoutVar A x
def combo (A : Form) (x y : Row) : Row :=
  copies (-coeff A y).toNat (withoutVar A x) ++ copies (coeff A x).toNat (withoutVar A y)

def project (A : Form) (H : Hyper) : Hyper :=
  H.map (edge A) ++ H.flatMap fun x => H.flatMap fun y =>
    if 0 < coeff A x ∧ coeff A y < 0 then [combo A x y] else []

theorem project_mem {A : Form} {H : Hyper} {z : Row} :
    z ∈ project A H ↔ (∃ x ∈ H, edge A x = z) ∨
      ∃ x ∈ H, ∃ y ∈ H, 0 < coeff A x ∧ coeff A y < 0 ∧ combo A x y = z := by
  simp only [project,List.mem_append,List.mem_map,List.mem_flatMap]
  apply or_congr_right
  apply exists_congr; intro x; apply and_congr_right; intro _
  apply exists_congr; intro y; apply and_congr_right; intro _
  split
  · rename_i h; simp only [List.mem_singleton,h.1,h.2,true_and]; exact eq_comm
  · rename_i h
    exact ⟨fun a => False.elim (List.not_mem_nil a),fun e => False.elim (h ⟨e.1,e.2.1⟩)⟩

theorem decompose (A : Form) (w : Form → Int) (x : Row) :
    total w x = total w (withoutVar A x) + coeff A x * w A := by
  induction x with
  | nil => simp [withoutVar,coeff,total]
  | cons p x ih =>
    obtain ⟨B,c⟩ := p
    by_cases h : A = B
    · subst B
      simp [withoutVar,coeff,total,indicator,Int.add_mul] at ih ⊢
      omega
    · simp [withoutVar,coeff,total,indicator,h] at ih ⊢
      omega

theorem combo_total (A : Form) (w : Form → Int) (x y : Row)
    (p : 0 < coeff A x) (m : coeff A y < 0) :
    total w (combo A x y) =
      (-coeff A y) * total w (withoutVar A x) + coeff A x * total w (withoutVar A y) := by
  rw [combo,total_append,total_copies,total_copies,
    Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]

theorem scalar_omit (A : Form) (w : Form → Int) (d t : Int) (x : Row) :
    total (fun B => if A = B then t else d*w B) (withoutVar A x) = d * total w (withoutVar A x) := by
  induction x with
  | nil => simp [withoutVar,total]
  | cons p x ih =>
    obtain ⟨B,c⟩ := p
    by_cases h : A = B
    · subst B; simpa [withoutVar] using ih
    · simp [withoutVar,total,h,Int.mul_add,Int.mul_left_comm d c] at ih ⊢
      exact ih

theorem project_valid {H : Hyper} (h : Valid H) (A : Form) (ne : A ≠ .bot) :
    Valid (project A H) := by
  intro r hr w hw
  match selectMem (fun x => total w x ≤ 0) (project A H) with
  | .inl v => exact ⟨v.val,v.property⟩
  | .inr no => exact (show False from by
    have bad : ¬ wins w (project A H) := fun ⟨x,m,hx⟩ => no.down x m hx
    have pos (z) (m : z ∈ project A H) : 0 < total w z :=
      Int.lt_of_not_ge (fun e => bad ⟨z,m,e⟩)
    have ep (x) (m : x ∈ H) : 0 < total w (withoutVar A x) + max (coeff A x) 0 * r := by
      have := pos _ (project_mem.mpr (Or.inl ⟨x,m,rfl⟩))
      rwa [edge,total,hw.1,Int.add_comm] at this
    have cp (x) (a : x ∈ H) (y) (b : y ∈ H) (p : 0 < coeff A x) (m : coeff A y < 0) :
        0 < -coeff A y * total w (withoutVar A x) + coeff A x * total w (withoutVar A y) := by
      rw [← combo_total A w x y p m]
      exact pos _ (project_mem.mpr (Or.inr ⟨x,a,y,b,p,m,rfl⟩))
    obtain ⟨d,t,hd,lo,hi,k⟩ := interval H (fun x => total w (withoutVar A x)) (coeff A) r hr ep cp
    let v := fun B => if A = B then t else d*w B
    have hv : Box (d*r) v := by
      refine ⟨by simp [v,ne,hw.1],?_⟩
      intro B
      unfold v; split
      · exact ⟨lo,hi⟩
      · exact ⟨Int.mul_nonneg (by omega) (hw.2 B).1,
          Int.mul_le_mul_of_nonneg_left (hw.2 B).2 (by omega)⟩
    obtain ⟨x,m,s⟩ := h _ (Int.mul_pos hd hr) v hv
    rw [decompose A v x,show v A = t by simp [v],scalar_omit] at s
    exact Int.not_lt.mpr s (k x m)).elim
end GL.Direct
