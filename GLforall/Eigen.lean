import GLforall.Positive
namespace GL
open scoped Classical
variable {H G : Hyper} {x : Row} {n : Nat}

theorem row_comp (σ τ : Subst) (x : Row) :
    substRow τ (substRow σ x) = substRow (seqSub σ τ) x := by
  simp [substRow,List.map_map,Function.comp_def,form_comp]

theorem inst_sub (σ : Subst) (A : Form) (t : Term) :
    (inst A t).sub σ = inst (A.sub (liftSub σ)) (t.sub σ) := by
  rw [sub_inst,inst,form_comp]
  have e : seqSub (push t Term.var) σ = push (t.sub σ) σ := by
    funext i; cases i <;> rfl
  rw [e]

theorem shift_lift (σ : Subst) (x : Row) :
    substRow (liftSub σ) (substRow shift x) = substRow shift (substRow σ x) := by
  rw [row_comp,row_comp]; rfl

theorem row_cons_sub (σ : Subst) (A : Form) (c : Int) (x : Row) :
    substRow σ ((A,c)::x) = (A.sub σ,c)::substRow σ x := rfl
theorem row_append_sub (σ : Subst) (x y : Row) :
    substRow σ (x++y) = substRow σ x ++ substRow σ y := List.map_append

theorem sub_block (σ : Subst) (n : Nat) (a x : Row) :
    substRow σ (block n a x) = block n (substRow σ a) (substRow σ x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [block_next,block_next,row_append_sub,ih]

theorem sub_apx (σ : Subst) (n : Nat) (x : Row) :
    substRow σ (apx n x) = apx n (substRow σ x) := by
  have e := sub_block σ n x []
  simp only [block,List.append_nil,show substRow σ [] = [] by rfl] at e
  rw [apx,row_cons_sub,e]; rfl

namespace CF
theorem exL (A : Form) (p : CF (((A,-1)::substRow shift x)::up G)) :
    CF (((.ex A,-1)::x)::G) := by
  obtain ⟨d,h⟩ := p
  exact ⟨.exL d,by exact h⟩

theorem exR (A : Form) (t : Term) (p : CF (((inst A t,1)::x)::G)) :
    CF (((.ex A,1)::x)::G) := by
  obtain ⟨d,h⟩ := p
  exact ⟨.exR t d,by exact h⟩

theorem left_imp (A B : Form) (p : CF (((B,-1)::(A,1)::x)::x::G)) :
    CF (((.imp A B,-1)::x)::G) := by
  obtain ⟨d,h⟩ := p
  exact ⟨.impL d,by exact h⟩

theorem substitute (p : CF H) (σ : Subst) : CF (H.map (substRow σ)) := by
  obtain ⟨d,h⟩ := p
  induction d generalizing σ with
  | id A => exact ⟨.id (A.sub σ),trivial⟩
  | empty => exact ⟨.empty,trivial⟩
  | bot A => exact ⟨.bot (A.sub σ),trivial⟩
  | perm e _ ih => exact perm (e.map _) (ih σ h)
  | exchange e _ ih => exact exchange (e.map (fun p => (p.1.sub σ,p.2))) (ih σ h)
  | ec _ ih => exact contract (ih σ h)
  | ew x _ ih => exact weaken _ (ih σ h)
  | wl A _ ih => exact left (A.sub σ) (ih σ h)
  | mix _ _ ih ik =>
    rw [finitary] at h
    rw [List.map_cons,row_append_sub]
    exact mix (ih σ h.1) (ik σ h.2)
  | split _ ih =>
    have u := ih σ h
    rw [List.map_cons,row_append_sub] at u
    exact split u
  | impR _ _ ih ik =>
    rw [finitary] at h
    simp only [List.map_cons,row_cons_sub,Form.sub]
    exact right_imp (ih σ h.1) (ik σ h.2)
  | impL _ ih =>
    simp only [List.map_cons,row_cons_sub,Form.sub]
    exact left_imp _ _ (ih σ h)
  | @exR G x A t _ ih =>
    have u := ih σ h
    rw [List.map_cons,row_cons_sub,inst_sub] at u
    exact exR _ _ u
  | @exL G x A _ ih =>
    have u := ih (liftSub σ) h
    simp only [List.map_cons,row_cons_sub,List.map_map,Function.comp_def,shift_lift] at u
    apply exL (A.sub (liftSub σ)) (x := substRow σ x) (G := G.map (substRow σ))
    simpa only [up,List.map_map,Function.comp_def] using u
  | cancel | approx => contradiction

theorem average (a b : Row) (n : Nat) (p : CF (block (n+1) a x::G))
    (r : CF (block (n+1) b x::G)) : CF ((b ++ block n a x)::G) := by
  apply divide (n := n+1) (by omega)
  apply exchange _ (mix (mul n p) r)
  apply List.perm_iff_count.mpr
  intro z
  simp only [block,List.count_append,count_copies]
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  omega

theorem eigen_block (A : Form) (n : Nat)
    (p : CF (block n [(A,-1)] (substRow shift x)::up G)) :
    CF (block n [(.ex A,-1)] x::G) := by
  induction n generalizing x with
  | zero =>
    have h := substitute p (push (.var 0) Term.var)
    have idRow (y : Row) : substRow Term.var y = y := by
      induction y with
      | nil => rfl
      | cons a y ih => cases a; rw [row_cons_sub,form_id,ih]
    simp only [block,show copies 0 [(A,(-1 : Int))] = [] by rfl,List.nil_append,up,
      List.map_cons,List.map_map,Function.comp_def,shift_row,idRow] at h
    rw [show (fun x : Row => x) = id by rfl,List.map_id] at h
    exact h
  | succ n ih =>
    let S := liftSub shift
    have d := substitute p shift
    have e := substitute p S
    have eq : seqSub shift S = seqSub shift shift := by funext i; rfl
    simp only [List.map_cons,sub_block,row_cons_sub,up,List.map_map,Function.comp_def,row_comp,eq,
      show substRow shift [] = [] by rfl,show substRow S [] = [] by rfl] at d e
    have w := average [(A.sub shift,-1)] [(A.sub S,-1)] n d e
    rw [block_next]
    apply exchange (List.perm_middle (l₁ := copies n [(.ex A,(-1 : Int))]) (l₂ := x))
    apply ih (x := (.ex A,-1)::x)
    rw [row_cons_sub]
    apply exchange (List.perm_middle (l₁ := copies n [(A,-1)]) (l₂ := substRow shift x)).symm
    apply exL (A.sub S) (x := block n [(A,-1)] (substRow shift x))
    simpa only [up,List.map_map,Function.comp_def,sub_block,row_cons_sub,row_comp,
      show substRow shift [] = [] by rfl,List.singleton_append] using w
theorem scaled_exL (A : Form)
    (p : CF (apx n ((A,-1)::substRow shift x)::(up G).map (apx n))) :
    CF (apx n ((.ex A,-1)::x)::G.map (apx n)) := by
  apply exchange (apx_block n [(.ex A,-1)] x).symm
  apply eigen_block A
  have d := exchange (apx_block n [(A,-1)] (substRow shift x)) p
  simpa only [up,List.map_map,Function.comp_def,sub_apx] using d
end CF
end GL
