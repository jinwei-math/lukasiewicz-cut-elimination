import GLforall.Reflection
namespace GL.LK
variable {q : Nat} {Γ Δ : Ctx q} {w u : World q} {σ τ : Subst}

abbrev LeftOK (Γ : Ctx q) (w : World q) (σ : Subst) := ∀ A ∈ Γ, Pos A w σ
abbrev RightOK (Δ : Ctx q) (w : World q) (σ : Subst) := ∀ A ∈ Δ, Neg A w σ

theorem left_ext (h : LeftOK Γ w σ) (e : Ext w u τ) : LeftOK Γ u (seqSub σ τ) :=
  fun A a => pos_ext (h A a) e
theorem right_ext (h : RightOK Δ w σ) (e : Ext w u τ) : RightOK Δ u (seqSub σ τ) :=
  fun A a => neg_ext (h A a) e

theorem fundamental (d : LK Γ Δ) (w : World q) (σ : Subst)
    (l : LeftOK Γ w σ) (r : RightOK Δ w σ) : Solved w := by
  induction d generalizing w σ with
  | ax h k => exact use_neg (r _ k) (l _ h)
  | struct h k _ ih =>
    exact ih w σ (fun _ a => l _ (h a)) (fun _ b => r _ (k b))
  | cut _ _ ih ik =>
    apply ih w σ l
    refine List.forall_mem_cons.mpr ⟨?_,r⟩
    intro u τ e x
    exact ik u _ (List.forall_mem_cons.mpr ⟨x,left_ext l e⟩) (right_ext r e)
  | top => exact use_neg (r _ List.mem_cons_self) trivial
  | bot => exact (l _ List.mem_cons_self) w _ (.refl w)
  | impR _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp r
    apply use_neg a
    intro u τ e x y
    exact ih u _ (List.forall_mem_cons.mpr ⟨x,left_ext l e⟩)
      (List.forall_mem_cons.mpr ⟨y,right_ext b e⟩)
  | impL _ _ ih ik =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp l
    apply ih w σ b
    refine List.forall_mem_cons.mpr ⟨?_,r⟩
    intro u τ e x
    apply a u τ e x
    intro z υ k y
    exact ik z _ (List.forall_mem_cons.mpr ⟨y,left_ext (left_ext b e) k⟩)
      (right_ext (right_ext r e) k)
  | allR _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp r
    apply use_neg a
    intro u τ e i y
    exact ih i u _ (left_ext l e) (List.forall_mem_cons.mpr ⟨y,right_ext b e⟩)
  | allL i _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp l
    apply a w _ (.refl w) i
    rw [seq_id]
    intro u τ e x
    exact ih u _ (List.forall_mem_cons.mpr ⟨x,left_ext b e⟩) (right_ext r e)
  | anyR i _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp r
    apply use_neg a
    intro u τ e y
    exact ih u _ (left_ext l e) (List.forall_mem_cons.mpr ⟨y i,right_ext b e⟩)
  | anyL _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp l
    apply a w _ (.refl w)
    rw [seq_id]
    intro i u τ e x
    exact ih i u _ (List.forall_mem_cons.mpr ⟨x,left_ext b e⟩) (right_ext r e)
  | @exR _ _ A t _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp r
    apply ih w σ l
    refine List.forall_mem_cons.mpr ⟨?_,b⟩
    intro u τ e x
    apply use_neg (neg_ext a e)
    intro z υ k y
    apply y z _ (.refl z) (t.sub (seqSub (seqSub σ τ) υ))
    rw [seq_id]
    have m := pos_ext x k
    rw [pos_sub] at m
    have eq (s : Subst) : seqSub (push t Term.var) s = push (t.sub s) s := by
      funext i; cases i <;> rfl
    rwa [eq] at m
  | exL _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp l
    apply a w _ (.refl w)
    rw [seq_id]
    intro u τ e t x
    apply ih u (push t (seqSub σ τ))
    · refine List.forall_mem_cons.mpr ⟨x,?_⟩
      intro B m
      obtain ⟨C,h,rfl⟩ := List.mem_map.mp m
      rw [pos_sub]
      exact pos_ext (σ := σ) (τ := τ) (b _ h) e
    · intro B m
      obtain ⟨C,h,rfl⟩ := List.mem_map.mp m
      rw [neg_sub]
      exact neg_ext (σ := σ) (τ := τ) (r _ h) e

theorem cut_elimination (d : LK Γ Δ) : ∃ p : LK Γ Δ, cutFree p := by
  let w : World q := ⟨Γ,Δ⟩
  apply fundamental d w Term.var
  · intro A h
    exact (realize A w Term.var).1 (by rwa [fo_id])
  · intro A h
    exact (realize A w Term.var).2 (by rwa [fo_id])

noncomputable def normalize (d : LK Γ Δ) : {p : LK Γ Δ // cutFree p} :=
  ⟨(cut_elimination d).choose,(cut_elimination d).choose_spec⟩
end GL.LK
