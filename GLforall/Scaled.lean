import GLforall.Selections
namespace GL
open scoped Classical
variable {n : Nat} {x y : Row} {G : Hyper}

def block (i : Nat) (a x : Row) : Row := copies i a ++ x

theorem block_next (i : Nat) (a x : Row) : block (i+1) a x = a ++ block i a x := by
  simp [block,copies,List.replicate_succ,List.append_assoc]

theorem count_copies (a : Form × Int) (n : Nat) (x : Row) :
    List.count a (copies n x) = n * List.count a x := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change List.count a (x ++ copies n x) = _
    rw [List.count_append,ih,Nat.succ_mul,Nat.add_comm]

theorem apx_block (n : Nat) (a x : Row) :
    (apx n (a++x)).Perm (block n a (apx n x)) := by
  have e : (copies n (a++x)).Perm (copies n a ++ copies n x) := by
    apply List.perm_iff_count.mpr
    intro z
    simp only [count_copies,List.count_append,Nat.mul_add]
  exact (e.cons _).trans List.perm_middle.symm

theorem copies_perm (n : Nat) (h : x.Perm y) : (copies n x).Perm (copies n y) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact h.append ih

namespace CF

theorem mul (n : Nat) (p : CF (x::G)) : CF (copies n x::G) := by
  induction n with
  | zero => exact subset (G := [[]]) (by simp [copies]) ⟨.empty,trivial⟩
  | succ n ih => exact mix p ih

theorem divide (hn : 0 < n) (p : CF (copies n x::G)) : CF (x::G) := by
  have d := unpack (H := List.replicate n x) (G := G) (by simp; omega) p
  apply subset _ d
  intro z m
  rcases List.mem_append.mp m with a | b
  · exact List.mem_cons.mpr (Or.inl (List.mem_replicate.mp a).2)
  · exact List.mem_cons_of_mem _ b

theorem interpolate (a : Row) (hn : 0 < n) (p : CF (block n a x::G))
    (b : CF (x::G)) (i : Nat) (hi : i ≤ n) : CF (block i a x::G) := by
  apply divide hn
  apply exchange _ (mix (mul i p) (mul (n-i) b))
  apply List.perm_iff_count.mpr
  intro z
  simp only [List.count_append,count_copies,block]
  have e : i * List.count z x + (n-i) * List.count z x = n * List.count z x := by
    rw [← Nat.add_mul,Nat.add_sub_of_le hi]
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm i n]
  omega

theorem right_imp {A B : Form} (p : CF (((A,-1)::(B,1)::x)::G)) (r : CF (x::G)) :
    CF (((.imp A B,1)::x)::G) := by
  obtain ⟨d,h⟩ := p
  obtain ⟨e,k⟩ := r
  exact ⟨.impR d e,by exact ⟨h,k⟩⟩

theorem grid_imp (A B : Form) (n : Nat) (x : Row)
    (p : ∀ i ≤ n, CF (block i [(A,-1),(B,1)] x::G)) :
    CF (block n [(.imp A B,1)] x::G) := by
  induction n generalizing x with
  | zero => exact p 0 (Nat.le_refl _)
  | succ n ih =>
    rw [block_next]
    apply exchange (List.perm_middle (l₁ := copies n [(.imp A B,1)]) (l₂ := x))
    apply ih
    intro i hi
    apply exchange List.perm_middle.symm
    apply right_imp _ (p i (by omega))
    have h := p (i+1) (by omega)
    rw [block_next] at h
    exact h

theorem scaled_impR (A B : Form) (hn : 0 < n)
    (p : CF (apx n ((A,-1)::(B,1)::x)::G)) (r : CF (apx n x::G)) :
    CF (apx n ((.imp A B,1)::x)::G) := by
  apply exchange (apx_block n [(.imp A B,1)] x).symm
  exact grid_imp A B n _ (interpolate _ hn (exchange (apx_block n [(A,-1),(B,1)] x) p) r)

theorem each (a b : Row) (rule : ∀ (y : Row) (K : Hyper), CF ((a++y)::K) → CF ((b++y)::K))
    (p : CF (block n a x::G)) : CF (block n b x::G) := by
  induction n generalizing x with
  | zero => exact p
  | succ n ih =>
    rw [block_next] at p ⊢
    apply exchange (List.perm_append_comm_assoc _ _ _)
    apply ih
    exact exchange (List.perm_append_comm_assoc _ _ _) (rule _ _ p)

theorem scaled_impL (A B : Form)
    (p : CF (apx n ((B,-1)::(A,1)::x)::apx n x::G)) :
    CF (apx n ((.imp A B,-1)::x)::G) := by
  let z : Row := [(.imp A B,-1)]
  have first := exchange (apx_block n [(B,-1),(A,1)] x) p
  have d := each [(B,-1),(A,1)] z (by
    intro y K u
    obtain ⟨f,h⟩ := perm (.swap _ _ _) (weaken y u)
    exact ⟨.impL f,by exact h⟩) first
  have k := perm (.swap _ _ _) d
  have w : block n [] (apx n x) = apx n x := by simp [block,copies]
  have a := each [] z (fun _ _ u => left (.imp A B) u)
    (n := n) (x := apx n x) (G := block n z (apx n x)::G) (by rw [w]; exact k)
  exact exchange (apx_block n z x).symm (contract a)

theorem scaled_exR (A : Form) (t : Term) (p : CF (apx n ((inst A t,1)::x)::G)) :
    CF (apx n ((.ex A,1)::x)::G) := by
  apply exchange (apx_block n [(.ex A,1)] x).symm
  apply each [(inst A t,1)] _ _ (exchange (apx_block n [(inst A t,1)] x) p)
  intro y K h
  obtain ⟨d,e⟩ := h
  exact ⟨.exR t d,by exact e⟩
end CF
end GL
