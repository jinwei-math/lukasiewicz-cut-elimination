import GLforall.Pairing
namespace GL.Direct
variable {α : Type}

-- Maximum of zero and the lower bounds -aᵢ/cᵢ, stored as numerator and denominator.
theorem lower (L : List α) (a c : α → Int) :
    ∃ b d : Int, 0 < d ∧ 0 ≤ b ∧
      ((b = 0 ∧ d = 1) ∨ ∃ i ∈ L, 0 < c i ∧ b = -a i ∧ d = c i) ∧
      ∀ i ∈ L, 0 < c i → -a i*d ≤ b*c i := by
  induction L with
  | nil => exact ⟨0,1,by decide,by decide,.inl ⟨rfl,rfl⟩,by simp⟩
  | cons i L ih =>
    obtain ⟨b,d,hd,hb,s,h⟩ := ih
    by_cases p : 0 < c i ∧ b*c i < -a i*d
    · have nn := Int.mul_nonneg hb (Int.le_of_lt p.1)
      have hi := Int.lt_of_mul_lt_mul_right (show 0*d < -a i*d by rw [Int.zero_mul]; omega)
        (Int.le_of_lt hd)
      refine ⟨-a i,c i,p.1,Int.le_of_lt hi,.inr ⟨i,List.mem_cons_self,p.1,rfl,rfl⟩,?_⟩
      intro j m hj
      rcases List.mem_cons.mp m with rfl | m
      · exact Int.le_refl _
      apply Int.le_of_mul_le_mul_right _ hd
      rw [Int.mul_right_comm,Int.mul_right_comm (-a i)]
      apply Int.le_trans (Int.mul_le_mul_of_nonneg_right (h j m hj) (Int.le_of_lt p.1))
      rw [Int.mul_right_comm b]
      exact Int.mul_le_mul_of_nonneg_right (Int.le_of_lt p.2) (Int.le_of_lt hj)
    · refine ⟨b,d,hd,hb,?_,?_⟩
      · rcases s with z | ⟨j,m,e⟩
        · exact .inl z
        · exact .inr ⟨j,List.mem_cons_of_mem _ m,e⟩
      · intro j m hj
        rcases List.mem_cons.mp m with rfl | m
        · exact Int.le_of_not_gt (fun t => p ⟨hj,t⟩)
        · exact h j m hj

theorem interval (L : List α) (a c : α → Int) (r : Int) (hr : 0 < r)
    (endpoints : ∀ i ∈ L, 0 < a i + max (c i) 0 * r)
    (pairs : ∀ i ∈ L, ∀ j ∈ L, 0 < c i → c j < 0 → 0 < (-c j)*a i + c i*a j) :
    ∃ d t : Int, 0 < d ∧ 0 ≤ t ∧ t ≤ d*r ∧ ∀ i ∈ L, 0 < d*a i + c i*t := by
  obtain ⟨b,d,hd,hb,s,h⟩ := lower L a c
  have high : b < d*r := by
    rcases s with ⟨rfl,rfl⟩ | ⟨i,m,p,rfl,rfl⟩
    · rwa [Int.one_mul]
    · have z := endpoints i m
      rw [Int.max_eq_left (Int.le_of_lt p)] at z; omega
  let B : Int := (maxList (L.map fun i => (c i).natAbs) : Int) + 1
  have hp : 0 < B := by unfold B; omega
  refine ⟨B*d,B*b+1,Int.mul_pos hp hd,by have := Int.mul_nonneg (Int.le_of_lt hp) hb; omega,?_,?_⟩
  · rw [Int.mul_assoc]; have := Int.mul_lt_mul_of_pos_left high hp; omega
  intro j m
  rw [Int.mul_assoc,Int.mul_add (c j),Int.mul_one,Int.mul_left_comm (c j),← Int.add_assoc,
      ← Int.mul_add]
  by_cases pos : 0 < c j
  · have u := h j m pos
    rw [Int.neg_mul,Int.mul_comm (a j),Int.mul_comm b] at u
    have := Int.mul_nonneg (Int.le_of_lt hp) (show 0 ≤ d*a j+c j*b by omega)
    omega
  have z : 0 < d*a j+c j*b := by
    have v := endpoints j m
    rw [Int.max_eq_right (by omega),Int.zero_mul] at v
    by_cases neg : c j < 0
    · rcases s with ⟨rfl,rfl⟩ | ⟨i,k,p,rfl,rfl⟩
      · rw [Int.one_mul,Int.mul_zero]; exact v
      · have u := pairs i k j m p neg
        rw [Int.neg_mul] at u; rw [Int.mul_neg]; omega
    · rw [show c j = 0 by omega,Int.zero_mul,Int.add_zero]
      exact Int.mul_pos hd (by omega)
  have l := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d*a j+c j*b by omega) (Int.le_of_lt hp)
  rw [Int.mul_one] at l
  have t : (c j).natAbs ≤ maxList (L.map fun i => (c i).natAbs) := maxMem (List.mem_map_of_mem m)
  unfold B at *; omega
end GL.Direct
