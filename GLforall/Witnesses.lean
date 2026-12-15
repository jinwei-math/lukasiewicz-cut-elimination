import GLforall.NormalizeLK
namespace GL.LK
variable {q n : Nat} {H : Hyper} {F : Frontier}

def assign : List Term → Subst → Subst
  | [], σ => σ
  | t::ts, σ => assign ts (push t σ)

theorem open_assign (u : List Term) (σ : Subst) (A : FO q) :
    openTerms u ((close u.length A).sub σ) = A.sub (assign u σ) := by
  induction u generalizing σ with
  | nil => rfl
  | cons t ts ih =>
    rw [List.length_cons,close,FO.sub,openTerms,fo_comp,push_comp,seq_id]
    exact ih _

theorem conj_holds {D : Type} (f : Func D) (m : Marks D q) (ρ : Nat → D) (F : Frontier) :
    holds f m ρ (conj q F) ↔ ∀ G ∈ F, holds f m ρ (hyper q G) := by
  induction F with
  | nil => simp [conj,holds]
  | cons G F ih =>
    rw [conj,holds,List.forall_mem_cons,← ih]
    exact ⟨fun p => ⟨p 0,p 1⟩,fun p i => by split <;> simp [p]⟩

structure Witnesses (q n : Nat) (F : Frontier) where
  terms : List (List Term)
  nonempty : terms ≠ []
  complete : ∀ u ∈ terms, u.length = n
  expansion : LK [] (terms.map fun u => openTerms u (close n (conj q F)))

noncomputable def witnesses (π : Proof H) (r : Route [H] F n) (h : atomicFront F)
    (q : Nat) : Witnesses q n F :=
  let m := compileMatrix π r h q
  let d := normalize m.proof
  ⟨tuples (pool d.val) n,nonempty_tuples d.val d.property m.quantifierFree,
   fun _ k => tuple_length k,extract d.val d.property m.quantifierFree⟩

theorem simultaneous (w : Witnesses q n F) {D : Type} [Nonempty D]
    (f : Func D) (v : Values D q) (ρ : Nat → D) :
    ∃ u ∈ w.terms, ∀ G ∈ F, ∃ x ∈ G, total (weight f v ρ) (substRow (assign u Term.var) x) ≤ 0 := by
  apply Classical.byContradiction
  intro bad
  apply sound w.expansion f (encode v) ρ (by simp)
  intro B hb p
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
  apply bad
  refine ⟨u,hu,?_⟩
  have e := open_assign u Term.var (conj q F)
  rw [fo_id,w.complete u hu] at e
  rw [e,holds_sub,conj_holds] at p
  intro G hG
  have g := (hyper_correct ..).mp (p G hG)
  rw [decode_encode] at g
  simpa only [subst_total] using g
end GL.LK
