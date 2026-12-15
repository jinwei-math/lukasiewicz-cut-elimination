import GLforall.Herbrand
namespace GL.LK
variable {q n : Nat} {A : FO q}

def tuples (ts : List Term) : Nat → List (List Term)
  | 0 => [[]]
  | k+1 => ts.flatMap fun t => (tuples ts k).map (t :: ·)

theorem tuple_length {ts u : List Term} (h : u ∈ tuples ts n) : u.length = n := by
  induction n generalizing u with
  | zero => simp [tuples] at h; simp [h]
  | succ k ih =>
    obtain ⟨t,_,m⟩ := List.mem_flatMap.mp h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
    simp [ih hw]

-- Terms are ordered outermost first. Opening uses simultaneous, capture-free substitution.
def openTerms : List Term → FO q → FO q
  | t::ts, .ex B => openTerms ts (B.sub (push t Term.var))
  | _, B => B

def instances (ts : List Term) (n : Nat) (A : FO q) : Ctx q :=
  (tuples ts n).map fun u => openTerms u (close n A)

theorem close_sub (n : Nat) (A : FO q) (σ : Nat → Term) :
    ∃ B, (close n A).sub σ = close n B ∧ (qfree A → qfree B) := by
  induction n generalizing σ with
  | zero => exact ⟨_,rfl,qfree_sub A σ⟩
  | succ k ih =>
    obtain ⟨B,h,b⟩ := ih (liftSub σ)
    exact ⟨B,congrArg FO.ex h,b⟩

theorem close_prefixed (n : Nat) (h : qfree A) : prefixed (close n A) := by
  induction n with
  | zero => exact asPrefix h
  | succ k ih => exact ih

theorem instance_qfree (h : qfree A) (u : List Term) (len : u.length = n) :
    qfree (openTerms u (close n A)) := by
  induction u generalizing n A with
  | nil => subst n; exact h
  | cons t ts ih =>
    subst n
    obtain ⟨B,e,b⟩ := close_sub ts.length A (push t Term.var)
    rw [List.length_cons,close,openTerms,e]
    exact ih (b h) rfl

theorem hit_instance {ts : List Term} {v : Val q} (h : qfree A)
    (a : Hit ts v (close n A)) :
    ∃ u ∈ tuples ts n, propEval v (openTerms u (close n A)) := by
  induction n generalizing A with
  | zero => exact ⟨[],by simp [tuples],a.eval h⟩
  | succ k ih =>
    rw [close] at a
    cases a with
    | base b _ => contradiction
    | @step _ t ht x =>
      obtain ⟨B,e,b⟩ := close_sub k A (push t Term.var)
      rw [e] at x
      obtain ⟨u,hu,w⟩ := ih (b h) x
      exact ⟨t::u,List.mem_flatMap.mpr ⟨t,ht,List.mem_map.mpr ⟨u,hu,rfl⟩⟩,
        by rw [close,openTerms,e]; exact w⟩

theorem covers (d : LK [] [close n A]) (cf : cutFree d) (h : qfree A) (v : Val q) :
    ∃ B ∈ instances (pool d) n A, propEval v B := by
  have a : Hit (pool d) v (close n A) := by
    apply Classical.byContradiction
    intro e
    exact hit_sound d _ v cf (List.Subset.refl _) (by simp)
      (by simp [close_prefixed n h,e])
  obtain ⟨u,hu,p⟩ := hit_instance h a
  exact ⟨_,List.mem_map_of_mem hu,p⟩

noncomputable def extract (d : LK [] [close n A]) (cf : cutFree d) (h : qfree A) :
    LK [] (instances (pool d) n A) := by
  let L := instances (pool d) n A
  let D := FO.any L.length (fun i => L[i])
  have p : Theorem D := by
    apply reflect
    intro v _
    obtain ⟨B,m,t⟩ := covers d cf h v
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem m
    exact ⟨⟨i,hi⟩,t⟩
  apply LK.cut (A := D)
  · exact .struct (by simp) (by simp) p
  · exact .anyL (fun i => .ax List.mem_cons_self (List.getElem_mem i.isLt))

theorem nonempty_tuples (d : LK [] [close n A]) (cf : cutFree d) (h : qfree A) :
    tuples (pool d) n ≠ [] := by
  obtain ⟨_,m,_⟩ := covers d cf h (fun _ => False)
  intro e
  simp [instances,e] at m
end GL.LK
