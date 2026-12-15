import GLforall.AtomicRow
namespace GL.Atomic
-- Strict Fourier–Motzkin lifting. The final denominator is shared by all constraints.
private theorem greatest {α : Type} (L : List α) (f : α → Rat) (b : Rat) :
    ∃ m, (m = b ∨ ∃ i ∈ L, m = f i) ∧ b ≤ m ∧ ∀ i ∈ L, f i ≤ m := by
  induction L with
  | nil => exact ⟨b,Or.inl rfl,by grind⟩
  | cons a L ih =>
    obtain ⟨m,e,h,k⟩ := ih
    by_cases w : f a ≤ m
    · exact ⟨m,by grind⟩
    · exact ⟨f a,by grind⟩

private theorem between {α : Type} (L : List α) (f g : α → Rat) (b : Rat)
    (hb : 0 < b) (lo : ∀ i ∈ L, f i < b) (hi : ∀ i ∈ L, 0 < g i)
    (cross : ∀ i ∈ L, ∀ j ∈ L, f i < g j) :
    ∃ t : Rat, 0 < t ∧ t < b ∧ ∀ i ∈ L, f i < t ∧ t < g i := by
  obtain ⟨m,e,h,k⟩ := greatest L f 0
  obtain ⟨u,a,c,d⟩ := greatest L (fun i => -g i) (-b)
  have z : m < -u := by
    rcases e with rfl | ⟨i,p,rfl⟩ <;> rcases a with rfl | ⟨j,s,rfl⟩ <;> grind
  refine ⟨(m-u)/2,by grind,by grind,?_⟩
  intro i p
  have := k i p
  have := d i p
  grind

private theorem cross_rat (a b c d : Int) (hp : 0 < c) (hn : d < 0)
    (h : 0 < (-d)*a + c*b) : -(a : Rat) / c < (b : Rat) / (-d) := by
  have u : (0 : Rat) < c := Rat.intCast_pos.mpr hp
  have v : (0 : Rat) < -(d : Rat) := by
    rw [← Rat.intCast_neg]; exact Rat.intCast_pos.mpr (by omega)
  have k := Rat.intCast_pos.mpr h
  rw [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_neg] at k
  rw [Rat.div_lt_iff u]
  apply Rat.lt_of_mul_lt_mul_left _ (show (0 : Rat) ≤ -(d : Rat) by grind)
  rw [← Rat.mul_assoc, Rat.mul_comm (-(d : Rat)) ((b : Rat) / _), Rat.div_mul_cancel (by grind)]
  grind

theorem interval {α : Type} (L : List α) (a c : α → Int) (r : Int) (hr : 0 < r)
    (endpoints : ∀ i ∈ L, 0 < a i + max (c i) 0 * r)
    (pairs : ∀ i ∈ L, ∀ j ∈ L, 0 < c i → c j < 0 → 0 < (-c j)*a i + c i*a j) :
    ∃ d t : Int, 0 < d ∧ 0 ≤ t ∧ t ≤ d*r ∧ ∀ i ∈ L, 0 < d*a i + c i*t := by
  let f := fun i => if 0 < c i then -(a i : Rat) / c i else 0
  let g := fun i => if c i < 0 then (a i : Rat) / (-(c i : Rat)) else (r : Rat)
  have hr' := Rat.intCast_pos.mpr hr
  have lo (i) (m : i ∈ L) : f i < (r : Rat) := by
    unfold f; split
    · rename_i h
      have e := endpoints i m
      rw [Int.max_eq_left (by omega)] at e
      have k := Rat.intCast_pos.mpr e
      rw [Rat.intCast_add,Rat.intCast_mul] at k
      rw [Rat.div_lt_iff (Rat.intCast_pos.mpr h)]
      grind
    · exact hr'
  have hi (i) (m : i ∈ L) : 0 < g i := by
    unfold g; split
    · rename_i h
      have e := endpoints i m
      rw [Int.max_eq_right (by omega)] at e
      rw [← Rat.intCast_neg,Rat.lt_div_iff (Rat.intCast_pos.mpr (by omega))]
      rw [Rat.zero_mul,Rat.intCast_pos]; omega
    · exact hr'
  have cross (i) (m : i ∈ L) (j) (l : j ∈ L) : f i < g j := by
    by_cases p : 0 < c i
    · by_cases s : c j < 0
      · simp only [f,g,ite_eq_left p,ite_eq_left s]
        exact cross_rat _ _ _ _ p s (pairs i m j l p s)
      · simpa [g,s] using (show f i < (r : Rat) from lo i m)
    · simpa [f,p] using hi j l
  obtain ⟨t,ht,hu,h⟩ := between L f g _ hr' lo hi cross
  have den : (0 : Rat) < (t.den : Int) := Rat.intCast_pos.mpr (by have := t.den_pos; omega)
  have eq := Rat.num_divInt_den t
  rw [Rat.divInt_eq_div] at eq
  rw [← eq,Rat.lt_div_iff den] at ht
  rw [← eq,Rat.div_lt_iff den] at hu
  refine ⟨t.den,t.num,by exact_mod_cast t.den_pos,?_,?_,?_⟩
  · rw [Rat.zero_mul,Rat.intCast_pos] at ht; omega
  · rw [Rat.mul_comm,← Rat.intCast_mul,Rat.intCast_lt_intCast] at hu; omega
  intro i m
  have b := h i m
  apply Rat.intCast_pos.mp
  rw [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_mul]
  have ht' : t * (t.den : Int) = (t.num : Rat) := by
    exact (congrArg (fun x : Rat => x * (t.den : Int)) eq.symm).trans (Rat.div_mul_cancel (by grind))
  by_cases p : 0 < c i
  · have z := b.1
    rw [show f i = _ from ite_eq_left p,Rat.div_lt_iff (Rat.intCast_pos.mpr p)] at z
    have v := Rat.mul_lt_mul_of_pos_right z den
    rw [Rat.neg_mul,Rat.mul_comm t _,Rat.mul_assoc,ht',Rat.mul_comm (a i : Rat)] at v
    grind
  by_cases s : c i < 0
  · have z := b.2
    rw [show g i = _ from ite_eq_left s,← Rat.intCast_neg,
        Rat.lt_div_iff (Rat.intCast_pos.mpr (by omega)),Rat.intCast_neg] at z
    have v := Rat.mul_lt_mul_of_pos_right z den
    rw [Rat.mul_comm t _,Rat.mul_assoc,ht',Rat.neg_mul,Rat.mul_comm (a i : Rat)] at v
    grind
  · have e := endpoints i m
    have z : c i = 0 := by omega
    rw [z] at e ⊢
    have w := Rat.intCast_pos.mpr (show 0 < a i by simpa using e)
    simpa [Rat.add_zero] using Rat.mul_pos den w
end GL.Atomic
