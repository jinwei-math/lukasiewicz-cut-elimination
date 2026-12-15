import GLforall.Eigen
namespace GL
def Prov (H : Hyper) := Nonempty (Proof H)
namespace Prov
variable {G H : Hyper} {x y : Row} {A B : Form}

theorem perm (e : G.Perm H) (p : Prov G) : Prov H :=
  p.elim fun d => ⟨.perm e d⟩
theorem exchange (e : x.Perm y) (p : Prov (x::G)) : Prov (y::G) :=
  p.elim fun d => ⟨.exchange e d⟩

theorem add (K : Hyper) (p : Prov G) : Prov (K ++ G) := by
  induction K with
  | nil => exact p
  | cons x _ ih => exact ih.elim fun d => ⟨.ew x d⟩

theorem addEnd (K : Hyper) (p : Prov G) : Prov (G ++ K) :=
  perm List.perm_append_comm (add K p)

theorem substitute (p : Prov H) (σ : Subst) : Prov (H.map (substRow σ)) := by
  obtain ⟨d⟩ := p
  induction d generalizing σ with
  | id A => exact ⟨.id (A.sub σ)⟩
  | empty => exact ⟨.empty⟩
  | bot A => exact ⟨.bot (A.sub σ)⟩
  | perm e _ ih => exact perm (e.map _) (ih σ)
  | exchange e _ ih => exact exchange (e.map (fun p => (p.1.sub σ,p.2))) (ih σ)
  | ec _ ih => exact (ih σ).elim fun d => ⟨.ec d⟩
  | ew x _ ih => exact (ih σ).elim fun d => ⟨.ew _ d⟩
  | wl A _ ih => exact (ih σ).elim fun d => ⟨.wl (A.sub σ) d⟩
  | mix _ _ ih ik =>
    rw [List.map_cons,row_append_sub]
    obtain ⟨d⟩ := ih σ
    obtain ⟨e⟩ := ik σ
    exact ⟨.mix d e⟩
  | split _ ih =>
    have u := ih σ
    rw [List.map_cons,row_append_sub] at u
    exact u.elim fun d => ⟨.split d⟩
  | impR _ _ ih ik =>
    obtain ⟨d⟩ := ih σ
    obtain ⟨e⟩ := ik σ
    simp only [List.map_cons,row_cons_sub,Form.sub]
    exact ⟨.impR d e⟩
  | impL _ ih =>
    simp only [List.map_cons,row_cons_sub,Form.sub]
    exact (ih σ).elim fun d => ⟨.impL d⟩
  | @exR G x A t _ ih =>
    have u := ih σ
    rw [List.map_cons,row_cons_sub,inst_sub] at u
    exact u.elim fun d => ⟨.exR (t.sub σ) d⟩
  | @exL G x A _ ih =>
    have u := ih (liftSub σ)
    simp only [List.map_cons,row_cons_sub,List.map_map,Function.comp_def,shift_lift] at u
    have v : Prov (((A.sub (liftSub σ),-1)::substRow shift (substRow σ x))::up (G.map (substRow σ))) :=
      by simpa only [up,List.map_map,Function.comp_def] using u
    exact v.elim fun d => ⟨.exL d⟩
  | cancel A _ ih => exact (ih σ).elim fun d => ⟨.cancel (A.sub σ) d⟩
  | @approx H _ ih =>
    have u (i : Nat) : Prov ((H.map (substRow σ)).map (apx (i+1))) := by
      simpa only [List.map_map,Function.comp_def,sub_apx] using ih i σ
    exact ⟨.approx (fun i => Classical.choice (u i))⟩

theorem cut (p : Prov (((A,-1)::x)::G)) (r : Prov (((A,1)::y)::G)) :
    Prov ((y++x)::G) := by
  obtain ⟨d⟩ := p
  obtain ⟨e⟩ := r
  exact ⟨.cancel A (.exchange List.perm_middle (.mix e d))⟩

theorem two_ids (A B : Form) : Prov [[(A,-1),(B,1),(B,-1),(A,1)]] := by
  have p : Proof [[(B,-1),(B,1),(A,-1),(A,1)]] :=
    .mix (x := [(B,-1),(B,1)]) (y := [(A,-1),(A,1)]) (.id B) (.id A)
  exact ⟨.exchange (List.perm_middle (l₁ := [(B,1),(B,-1)]) (l₂ := [(A,1)]))
    (.exchange (.swap _ _ _) p)⟩

theorem inverseR (p : Prov (((.imp A B,1)::x)::G)) :
    Prov (((A,-1)::(B,1)::x)::G) ∧ Prov (x::G) := by
  have v : Prov [[(.imp A B,-1),(A,-1),(B,1)]] := by
    obtain ⟨d⟩ := two_ids B A
    exact ⟨.impL (.perm (.swap _ _ _) (.ew _ d))⟩
  have w : Prov [[(.imp A B,-1)]] := ⟨.wl _ .empty⟩
  have a := cut (x := [(A,-1),(B,1)]) (addEnd G v) p
  have b := cut (x := []) (addEnd G w) p
  exact ⟨exchange List.perm_append_comm a,by simpa using b⟩

theorem inverseL (p : Prov (((.imp A B,-1)::x)::G)) :
    Prov (((B,-1)::(A,1)::x)::x::G) := by
  let y : Row := [(B,-1),(A,1)]
  let C := Form.imp A B
  obtain ⟨d⟩ := two_ids A B
  have s : Proof [[(A,-1),(B,1)],y] := .split d
  have b : Proof [[(C,1)],y] := .impR s (.perm (.swap _ _ _) (.ew _ .empty))
  have a : Prov [((C,1)::y),[(C,1)]] :=
    ⟨.impR (.perm (.swap _ _ _) (.ew _ d)) (.perm (.swap _ _ _) b)⟩
  have insert (z : Row) : Prov (((C,-1)::x)::z::G) := perm (.swap _ _ _) (add [z] p)
  have f := cut (A := C) (y := y) (insert [(C,1)]) (addEnd G a)
  have g := cut (A := C) (y := []) (insert (y++x)) (perm (.swap _ _ _) f)
  exact perm (.swap _ _ _) g

theorem inverseEx (p : Prov (((.ex A,-1)::x)::G)) :
    Prov (((A,-1)::substRow shift x)::up G) := by
  have e : inst (A.sub (liftSub shift)) (.var 0) = A := by
    rw [sub_inst,show push (.var 0) shift = Term.var by funext i; cases i <;> rfl,form_id]
  have z : Prov [[(.ex (A.sub (liftSub shift)),1),(A,-1)]] := by
    refine ⟨.exR (.var 0) ?_⟩
    rw [e]
    exact .exchange (.swap _ _ _) (.id _)
  exact cut (A := .ex (A.sub (liftSub shift))) (y := [(A,-1)]) (substitute p shift)
    (addEnd (up G) z)
end Prov
end GL
