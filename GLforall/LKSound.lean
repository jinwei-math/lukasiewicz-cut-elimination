import GLforall.Compiler
namespace GL.LK
variable {q : Nat} {D : Type} {Γ Δ : Ctx q}

theorem shift_holds (f : Func D) (m : Marks D q) (ρ : Nat → D) (x : D) (A : FO q) :
    holds f m (push x ρ) (A.sub shift) ↔ holds f m ρ A := by
  rw [holds_sub]; rfl

theorem sound (d : LK Γ Δ) (f : Func D) (m : Marks D q) (ρ : Nat → D)
    (l : ∀ A ∈ Γ, holds f m ρ A) (r : ∀ A ∈ Δ, ¬ holds f m ρ A) : False := by
  induction d generalizing ρ with
  | ax h k => exact r _ k (l _ h)
  | struct h k _ ih => exact ih ρ (fun _ a => l _ (h a)) (fun _ b => r _ (k b))
  | @cut _ _ A _ _ ih ik =>
    by_cases h : holds f m ρ A
    · exact ik ρ (List.forall_mem_cons.mpr ⟨h,l⟩) r
    · exact ih ρ l (List.forall_mem_cons.mpr ⟨h,r⟩)
  | top => exact r _ (by simp : FO.lit true ∈ _::_) rfl
  | bot => have := l _ (by simp : FO.lit false ∈ _::_); simp [holds] at this
  | impR _ ih =>
    simp only [List.forall_mem_cons,holds] at r
    exact r.1 fun a => Classical.byContradiction fun b =>
      ih ρ (List.forall_mem_cons.mpr ⟨a,l⟩) (List.forall_mem_cons.mpr ⟨b,r.2⟩)
  | impL _ _ ih ik =>
    simp only [List.forall_mem_cons,holds] at l
    exact ih ρ l.2 (List.forall_mem_cons.mpr ⟨fun a =>
      ik ρ (List.forall_mem_cons.mpr ⟨l.1 a,l.2⟩) r,r⟩)
  | allR _ ih =>
    simp only [List.forall_mem_cons,holds] at r
    exact r.1 fun i => Classical.byContradiction fun h =>
      ih i ρ l (List.forall_mem_cons.mpr ⟨h,r.2⟩)
  | allL i _ ih =>
    simp only [List.forall_mem_cons,holds] at l
    exact ih ρ (List.forall_mem_cons.mpr ⟨l.1 i,l.2⟩) r
  | anyR i _ ih =>
    simp only [List.forall_mem_cons,holds] at r
    exact ih ρ l (List.forall_mem_cons.mpr ⟨fun h => r.1 ⟨i,h⟩,r.2⟩)
  | anyL _ ih =>
    simp only [List.forall_mem_cons,holds] at l
    obtain ⟨i,h⟩ := l.1
    exact ih i ρ (List.forall_mem_cons.mpr ⟨h,l.2⟩) r
  | exR t _ ih =>
    simp only [List.forall_mem_cons,holds] at r
    apply ih ρ l
    refine List.forall_mem_cons.mpr ⟨fun h => r.1 ⟨t.eval f ρ,?_⟩,r.2⟩
    rw [holds_sub] at h
    have e : (fun i => (push t Term.var i).eval f ρ) = push (t.eval f ρ) ρ := by
      funext i; cases i <;> rfl
    rwa [e] at h
  | exL _ ih =>
    simp only [List.forall_mem_cons,holds] at l
    obtain ⟨x,h⟩ := l.1
    exact ih (push x ρ) (List.forall_mem_cons.mpr ⟨h,by simpa [shift_holds] using l.2⟩)
      (by simpa [shift_holds] using r)

theorem compile_sound {H : Hyper} (π : Proof H) (f : Func D) (m : Marks D q) (ρ : Nat → D) :
    holds f m ρ (hyper q H) := by
  apply Classical.byContradiction
  intro h
  exact sound (compile π q) f m ρ (by simp) (by simpa using h)
end GL.LK
