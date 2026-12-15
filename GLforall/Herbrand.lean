import GLforall.Matrix
namespace GL.LK
variable {q : Nat} {Γ Δ : Ctx q}

-- Collect the finite set of available instantiation terms, retaining repetitions.
def pool {Γ Δ : Ctx q} (p : LK Γ Δ) : List Term :=
  match p with
  | .ax .. | .top | .bot => []
  | .struct _ _ d | .impR d | .allL _ d | .anyR _ d | .exL d => pool d
  | .cut d e | .impL d e => pool d ++ pool e
  | .allR ds | .anyL ds => (List.ofFn fun i => pool (ds i)).flatten
  | .exR t d => t :: pool d

def cutFree {Γ Δ : Ctx q} (p : LK Γ Δ) : Prop :=
  match p with
  | .ax .. | .top | .bot => True
  | .cut .. => False
  | .struct _ _ d | .impR d | .allL _ d | .anyR _ d | .exL d | .exR _ d => cutFree d
  | .impL d e => cutFree d ∧ cutFree e
  | .allR ds | .anyL ds => ∀ i, cutFree (ds i)

def prefixed : FO q → Prop
  | .ex A => prefixed A
  | .lit _ | .mark .. => True
  | .imp a b => qfree a ∧ qfree b
  | .all _ a | .any _ a => ∀ i, qfree (a i)

theorem qfree_sub (A : FO q) (σ : Nat → Term) (h : qfree A) : qfree (A.sub σ) := by
  induction A generalizing σ <;> simp_all [FO.sub,qfree]

theorem prefixed_sub (A : FO q) (σ : Nat → Term) (h : prefixed A) :
    prefixed (A.sub σ) := by
  induction A generalizing σ with
  | ex A ih => exact ih _ h
  | _ => simp_all [prefixed,FO.sub,qfree_sub]

theorem asPrefix {A : FO q} (h : qfree A) : prefixed A := by
  cases A <;> simp_all [prefixed,qfree]

inductive Hit (ts : List Term) (v : Val q) : FO q → Prop where
  | base {A} : qfree A → propEval v A → Hit ts v A
  | step {A t} : t ∈ ts → Hit ts v (A.sub (push t Term.var)) → Hit ts v (.ex A)

theorem Hit.eval {ts : List Term} {v : Val q} {A : FO q}
    (h : Hit ts v A) (a : qfree A) : propEval v A := by
  cases h with
  | base _ e => exact e
  | step => contradiction

theorem hit_sound (d : LK Γ Δ) (ts : List Term) (v : Val q) (cf : cutFree d)
    (sub : pool d ⊆ ts) (l : ∀ A ∈ Γ, qfree A ∧ propEval v A)
    (r : ∀ A ∈ Δ, prefixed A ∧ ¬ Hit ts v A) : False := by
  induction d with
  | ax h k => exact (r _ k).2 (.base (l _ h).1 (l _ h).2)
  | struct h k _ ih =>
    exact ih cf sub (fun _ a => l _ (h a)) (fun _ b => r _ (k b))
  | cut => contradiction
  | top => exact (r _ List.mem_cons_self).2 (.base trivial rfl)
  | bot => have h := (l _ List.mem_cons_self).2; simp [propEval] at h
  | impR _ ih =>
    obtain ⟨⟨a,b⟩,k⟩ := List.forall_mem_cons.mp r
    rw [prefixed] at a
    apply b
    refine .base a ?_
    rw [propEval]
    intro x
    apply Classical.byContradiction
    intro y
    exact ih cf sub (List.forall_mem_cons.mpr ⟨⟨a.1,x⟩,l⟩)
      (List.forall_mem_cons.mpr ⟨⟨asPrefix a.2,fun u => y (u.eval a.2)⟩,k⟩)
  | impL d e ih ik =>
    obtain ⟨⟨a,b⟩,k⟩ := List.forall_mem_cons.mp l
    rw [qfree] at a
    rw [propEval] at b
    rw [cutFree] at cf
    rw [pool] at sub
    apply ih cf.1 (fun _ m => sub (List.mem_append_left _ m)) k
    refine List.forall_mem_cons.mpr ⟨⟨asPrefix a.1,fun u => ?_⟩,r⟩
    exact ik cf.2 (fun _ m => sub (List.mem_append_right _ m))
      (List.forall_mem_cons.mpr ⟨⟨a.2,b (u.eval a.1)⟩,k⟩) r
  | allR ds ih =>
    obtain ⟨⟨a,b⟩,k⟩ := List.forall_mem_cons.mp r
    rw [prefixed] at a
    rw [pool] at sub
    rw [cutFree] at cf
    apply b
    refine .base a ?_
    rw [propEval]
    intro i
    apply Classical.byContradiction
    intro y
    exact ih i (cf i) (fun _ m => sub (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,m⟩))
      l (List.forall_mem_cons.mpr ⟨⟨asPrefix (a i),fun u => y (u.eval (a i))⟩,k⟩)
  | allL i _ ih =>
    obtain ⟨⟨a,b⟩,k⟩ := List.forall_mem_cons.mp l
    rw [qfree] at a
    rw [propEval] at b
    exact ih cf sub (List.forall_mem_cons.mpr ⟨⟨a i,b i⟩,k⟩) r
  | anyR i _ ih =>
    obtain ⟨⟨a,b⟩,k⟩ := List.forall_mem_cons.mp r
    rw [prefixed] at a
    apply ih cf sub l
    refine List.forall_mem_cons.mpr ⟨⟨asPrefix (a i),fun u => b (.base a ?_)⟩,k⟩
    exact ⟨i,u.eval (a i)⟩
  | anyL ds ih =>
    obtain ⟨⟨a,b⟩,k⟩ := List.forall_mem_cons.mp l
    rw [qfree] at a
    rw [propEval] at b
    obtain ⟨i,t⟩ := b
    rw [pool] at sub
    rw [cutFree] at cf
    exact ih i (cf i) (fun _ m => sub (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,m⟩))
      (List.forall_mem_cons.mpr ⟨⟨a i,t⟩,k⟩) r
  | exR t d ih =>
    obtain ⟨⟨a,b⟩,k⟩ := List.forall_mem_cons.mp r
    rw [prefixed] at a
    rw [pool] at sub
    exact ih cf (fun _ h => sub (List.mem_cons_of_mem _ h)) l
      (List.forall_mem_cons.mpr ⟨⟨prefixed_sub _ _ a,fun u => b (.step (sub List.mem_cons_self) u)⟩,k⟩)
  | exL => exact (l _ List.mem_cons_self).1

end GL.LK
