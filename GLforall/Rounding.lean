import GLforall.Witnesses
namespace GL
variable {q r n k : Nat} {D : Type} [Nonempty D] {H : Hyper} {F : Frontier}

def mass : Row → Nat
  | [] => 0
  | (_,c)::xs => c.natAbs + mass xs

def width (F : Frontier) : Nat := ((F.flatten).map mass).foldr max 0

theorem mass_le {x G} (g : G ∈ F) (a : x ∈ G) : mass x ≤ width F := by
  have b : mass x ∈ F.flatten.map mass := List.mem_map_of_mem (List.mem_flatten.mpr ⟨G,g,a⟩)
  unfold width
  generalize F.flatten.map mass = l at *
  induction l with
  | nil => simp at b
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp b with h | h
    · omega
    · have := ih h; omega

def roundGrid (q : Nat) (v : Values D r) : Values D q :=
  fun a p t => ⟨(v a p t).val * q / r, Nat.lt_succ_of_le (Nat.div_le_of_le_mul
    (Nat.mul_le_mul_right q (Nat.le_of_lt_succ (v a p t).isLt)))⟩

theorem atom_error (f : Func D) (v : Values D r) (ρ : Nat → D) (hr : 0 < r)
    (A : Form) (ha : atomic A) :
    let e := (q : Int) * weight f v ρ A - (r : Int) * weight f (roundGrid q v) ρ A
    0 ≤ e ∧ e ≤ r := by
  cases A with
  | bot => simp [weight,value,topIndex,Int.mul_comm]
  | atom a p t =>
    let b := (v a p (fun i => (t i).eval f ρ)).val
    have l := Nat.div_mul_le_self (b*q) r
    have u := Nat.lt_div_mul_add (a := b*q) hr
    simp only [weight,value,roundGrid,← Int.natCast_mul]
    change 0 ≤ ((q*b : Nat) : Int) - ((r*(b*q/r) : Nat) : Int) ∧
      ((q*b : Nat) : Int) - ((r*(b*q/r) : Nat) : Int) ≤ r
    rw [Nat.mul_comm q b,Nat.mul_comm r _]; omega
  | _ => contradiction

theorem row_error (f : Func D) (v : Values D r) (ρ : Nat → D) (hr : 0 < r)
    (x : Row) (ha : atomicRow x) (q : Nat) :
    (q : Int) * total (weight f v ρ) x - (r : Int) * total (weight f (roundGrid q v) ρ) x
      ≤ (mass x : Int) * r := by
  induction x with
  | nil => simp [mass,total]
  | cons a xs ih =>
    obtain ⟨A,c⟩ := a
    have tail := ih (fun _ m => ha _ (List.mem_cons_of_mem _ m))
    have h := atom_error (q := q) f v ρ hr A (ha (A,c) (by simp))
    let e := (q : Int) * weight f v ρ A - (r : Int) * weight f (roundGrid q v) ρ A
    have z : c * e ≤ (c.natAbs : Int) * r := by
      have u := Int.mul_le_mul_of_nonneg_right (show c ≤ (c.natAbs : Int) by omega) h.1
      exact Int.le_trans u (Int.mul_le_mul_of_nonneg_left h.2 (by omega))
    unfold e at z
    rw [Int.mul_sub,Int.mul_left_comm c,Int.mul_left_comm c] at z
    rw [total,total,mass,Int.natCast_add,Int.add_mul,Int.mul_add,Int.mul_add]
    omega

theorem transfer (f : Func D) (v : Values D r) (ρ : Nat → D) (hr : 0 < r)
    (x : Row) (ha : atomicRow x) (hq : 0 < q) (size : n * mass x ≤ q)
    (win : total (weight f (roundGrid q v) ρ) x ≤ 0) :
    total (weight f v ρ) (apx n x) ≤ 0 := by
  rw [apx_total]
  have e := row_error f v ρ hr x ha q
  have z := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg r) win
  have b : (q : Int) * total (weight f v ρ) x ≤ (mass x : Int) * r := by omega
  have l := Int.mul_le_mul_of_nonneg_left b (Int.natCast_nonneg n)
  rw [Int.mul_left_comm,← Int.mul_assoc (n : Int) (mass x),← Int.natCast_mul] at l
  have u := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr size) (Int.natCast_nonneg r)
  have := Int.le_of_mul_le_mul_left (Int.le_trans l u) (by omega)
  omega

theorem subst_mass (σ : Subst) (x : Row) : mass (substRow σ x) = mass x := by
  induction x with
  | nil => rfl
  | cons a x ih => cases a; simp [substRow,mass] at ih ⊢; exact ih

theorem subst_atomic (σ : Subst) (x : Row) (h : atomicRow x) : atomicRow (substRow σ x) := by
  intro p hp
  obtain ⟨⟨A,c⟩,m,rfl⟩ := List.mem_map.mp hp
  have a : atomic A := h (A,c) m
  cases A <;> simp_all [atomic,Form.sub]

-- One fixed list of tuples works for every positive target denominator r.
theorem approximate_witnesses (π : Proof H) (route : Route [H] F k)
    (h : atomicFront F) (n : Nat) (_hn : 0 < n) :
    ∃ us : List (List Term), us ≠ [] ∧ (∀ u ∈ us, u.length = k) ∧
      ∀ (D : Type) [Nonempty D] (r : Nat), 0 < r →
      ∀ (f : Func D) (v : Values D r) (ρ : Nat → D),
      ∃ u ∈ us, ∀ G ∈ F, ∃ x ∈ G,
        total (weight f v ρ) (apx n (substRow (LK.assign u Term.var) x)) ≤ 0 := by
  let q := max 1 (n * width F)
  let w := LK.witnesses π route h q
  refine ⟨w.terms,w.nonempty,w.complete,?_⟩
  intro D _ r hr f v ρ
  obtain ⟨u,hu,good⟩ := LK.simultaneous w f (roundGrid q v) ρ
  refine ⟨u,hu,?_⟩
  intro G g
  obtain ⟨x,a,b⟩ := good G g
  refine ⟨x,a,transfer f v ρ hr _ (subst_atomic _ x (h G g x a)) (by unfold q; omega) ?_ b⟩
  rw [subst_mass]
  exact Nat.le_trans (Nat.mul_le_mul_left n (mass_le g a)) (Nat.le_max_right _ _)
end GL
