import GLforall.World
namespace GL.LK
variable {q : Nat}

theorem pos_sub (A : FO q) (w : World q) (σ τ : Subst) :
    Pos (A.sub σ) w τ ↔ Pos A w (seqSub σ τ) := by
  induction A generalizing w σ τ with
  | mark r p a j =>
    change ((FO.mark r p a j).sub σ).sub τ ∈ w.left ↔ _
    rw [fo_comp]; rfl
  | lit b => cases b <;> rfl
  | imp A B ha hb => simp only [FO.sub,Pos,Against,ha,hb,seq_assoc]
  | all n a ih => simp only [FO.sub,Pos,Against,ih,seq_assoc]
  | any n a ih => simp only [FO.sub,Pos,Against,ih,seq_assoc]
  | ex A ih =>
    simp only [FO.sub,Pos,ih,push_comp,seq_assoc]

theorem neg_sub (A : FO q) (w : World q) (σ τ : Subst) :
    Neg (A.sub σ) w τ ↔ Neg A w (seqSub σ τ) := by
  simp only [Neg,Against,pos_sub,seq_assoc]

def Real (A : FO q) :=
  ∀ (w : World q) (σ : Subst), (A.sub σ ∈ w.left → Pos A w σ) ∧
    (A.sub σ ∈ w.right → Neg A w σ)

private theorem transport {w u : World q} {τ σ : Subst} (e : Ext w u τ) (A : FO q) :
    (A.sub σ ∈ w.left → A.sub (seqSub σ τ) ∈ u.left) ∧
    (A.sub σ ∈ w.right → A.sub (seqSub σ τ) ∈ u.right) := by
  rw [← fo_comp]
  exact ⟨e.1 _,e.2 _⟩

private theorem refLeft {A : FO q} (a : Real A) (w : World q) (σ : Subst) :
    Pos A (L w (A.sub σ)) σ := (a _ _).1 List.mem_cons_self
private theorem refRight {A : FO q} (a : Real A) (w : World q) (σ : Subst) :
    Neg A (R w (A.sub σ)) σ := (a _ _).2 List.mem_cons_self

theorem realize (A : FO q) : Real A := by
  induction A with
  | mark r p a j =>
    intro w σ
    refine ⟨fun h => h,fun h u τ e x => ?_⟩
    exact ⟨.ax x ((transport e _).2 h),by trivial⟩
  | lit b =>
    intro w σ
    cases b
    · exact ⟨fun h u τ e => dropL (e.1 _ h) ⟨.bot,by trivial⟩,
        fun _ u τ _ p => p u _ (.refl u)⟩
    · exact ⟨fun _ => trivial,fun h u τ e _ => dropR (e.2 _ h) ⟨.top,by trivial⟩⟩
  | imp A B ha hb =>
    intro w σ
    constructor
    · intro h u τ e p r
      let s := seqSub σ τ
      apply dropL ((transport e _).1 h)
      have x := pos_ext p (extR u (A.sub s))
      have y := neg_ext r (extL u (B.sub s))
      rw [seq_id] at x y
      obtain ⟨d,hd⟩ := use_neg (refRight ha u s) x
      obtain ⟨f,hf⟩ := use_neg y (refLeft hb u s)
      exact ⟨.impL d f,by exact ⟨hd,hf⟩⟩
    · intro h u τ e p
      let s := seqSub σ τ
      apply dropR ((transport e _).2 h)
      let z := R (L u (A.sub s)) (B.sub s)
      have k : Ext u z Term.var := by simp [z,Ext]; grind
      have m := p z _ k
      rw [seq_id] at m
      obtain ⟨d,hd⟩ := m ((ha _ _).1 List.mem_cons_self) ((hb _ _).2 List.mem_cons_self)
      exact ⟨.impR d,by exact hd⟩
  | all n a ih =>
    intro w σ
    constructor
    · intro h u τ e i r
      apply dropL ((transport e _).1 h)
      have y := neg_ext r (extL u ((a i).sub (seqSub σ τ)))
      rw [seq_id] at y
      obtain ⟨d,hd⟩ := use_neg y (refLeft (ih i) u _)
      exact ⟨.allL i d,by exact hd⟩
    · intro h u τ e p
      apply dropR ((transport e _).2 h)
      have z (i : Fin n) : Solved (R u ((a i).sub (seqSub σ τ))) := by
        apply p _ _ (extR u _) i
        rw [seq_id]; exact refRight (ih i) u _
      exact ⟨.allR (fun i => (z i).choose),by exact fun i => (z i).choose_spec⟩
  | any n a ih =>
    intro w σ
    constructor
    · intro h u τ e r
      apply dropL ((transport e _).1 h)
      have z (i : Fin n) : Solved (L u ((a i).sub (seqSub σ τ))) := by
        have y := neg_ext (r i) (extL u ((a i).sub (seqSub σ τ)))
        rw [seq_id] at y
        exact use_neg y (refLeft (ih i) u _)
      exact ⟨.anyL (fun i => (z i).choose),by exact fun i => (z i).choose_spec⟩
    · intro h u τ e p
      apply p u _ (.refl u)
      rw [seq_id]
      intro i z υ k x
      apply dropR ((transport k _).2 ((transport e _).2 h))
      have y := pos_ext x (extR z ((a i).sub (seqSub (seqSub σ τ) υ)))
      rw [seq_id] at y
      obtain ⟨d,hd⟩ := use_neg (refRight (ih i) z _) y
      exact ⟨.anyR i d,by exact hd⟩
  | ex A ih =>
    intro w σ
    constructor
    · intro h u τ e r
      apply dropL ((transport e _).1 h)
      let s := seqSub σ τ
      let z : World q := ⟨A.sub (liftSub s)::u.left.map (FO.sub shift),u.right.map (FO.sub shift)⟩
      have k : Ext u z shift := ⟨fun _ m => List.mem_cons_of_mem _ (List.mem_map_of_mem m),
        fun _ m => List.mem_map_of_mem m⟩
      have y := r z shift k (.var 0)
      have eq : push (.var 0) (seqSub s shift) = liftSub s := by
        funext i; cases i <;> rfl
      rw [show push (.var 0) (seqSub (seqSub σ τ) shift) = liftSub s from eq] at y
      obtain ⟨d,hd⟩ := y ((ih _ _).1 List.mem_cons_self)
      exact ⟨.exL d,by exact hd⟩
    · intro h u τ e p
      apply p u _ (.refl u)
      rw [seq_id]
      intro z υ k t x
      let s := seqSub (seqSub σ τ) υ
      apply dropR ((transport k _).2 ((transport e _).2 h))
      have y := pos_ext x (extR z (A.sub (push t s)))
      rw [seq_id] at y
      obtain ⟨d,hd⟩ := use_neg (refRight ih z _) y
      rw [FO.sub]
      have eq : (A.sub (liftSub s)).sub (push t Term.var) = A.sub (push t s) := by
        rw [fo_comp,push_comp,seq_id]
      change Solved (R z (.ex (A.sub (liftSub s))))
      have m : Solved (R z ((A.sub (liftSub s)).sub (push t Term.var))) := by
        rw [eq]; exact ⟨d,hd⟩
      obtain ⟨f,hf⟩ := m
      exact ⟨.exR t f,by exact hf⟩
end GL.LK
