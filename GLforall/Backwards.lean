import GLforall.Scaled
namespace GL
variable {n k : Nat} {s : Option Form} {F K : Frontier}

@[simp] theorem form_id (A : Form) : A.sub Term.var = A := by
  have e : liftSub Term.var = Term.var := by funext i; cases i <;> rfl
  induction A <;> simp_all [Form.sub]

theorem form_comp (A : Form) (σ τ : Subst) : (A.sub σ).sub τ = A.sub (seqSub σ τ) := by
  induction A generalizing σ τ with
  | atom => simp [Form.sub,term_comp]; rfl
  | ex A ih => simp [Form.sub,ih,lift_comp]
  | _ => simp_all [Form.sub]

theorem sub_inst (A : Form) (σ : Subst) (t : Term) :
    inst (A.sub (liftSub σ)) t = A.sub (push t σ) := by
  rw [inst,form_comp,push_comp,seq_id]

theorem shift_row (x : Row) (t : Term) (σ : Subst) :
    substRow (push t σ) (substRow shift x) = substRow σ x := by
  simp only [substRow,List.map_map,Function.comp_def,form_comp]
  rfl

theorem assign_last (u : List Term) (t : Term) (σ : Subst) :
    LK.assign (u ++ [t]) σ = push t (LK.assign u σ) := by
  induction u generalizing σ with
  | nil => rfl
  | cons a u ih => exact ih _

theorem instance_up (n : Nat) (u : List Term) (t : Term) (G : Hyper) :
    instanceH n (u ++ [t]) (up G) = instanceH n u G := by
  simp only [instanceH,up,List.map_map,Function.comp_def,assign_last,shift_row]

def simpleLevel {s F K} (l : Level s F K) : Prop :=
  match l with
  | .nil => True
  | .exL .. => False
  | .keep _ r | .impR _ _ r | .impL _ _ r | .exR r | .perm _ r | .exchange _ r => simpleLevel r

def simpleRoute {F K k} (r : Route F K k) : Prop :=
  match r with
  | .done => True
  | .plain l d | .witness l d => simpleLevel l ∧ simpleRoute d

def previous : Option Form → List Term → List Term
  | none => id
  | some _ => List.dropLast

def Back (n : Nat) (F : Frontier) (u : List Term) (D : Hyper) :=
  ∀ G ∈ F, CF (instanceH n u G ++ D)

theorem back_level (l : Level s F K) (ok : simpleLevel l) (hn : 0 < n)
    (u : List Term) (hu : s ≠ none → u ≠ []) (D : Hyper) (h : Back n K u D) :
    Back n F (previous s u) D := by
  induction l with
  | nil => simp [Back]
  | @keep s F K G l ih =>
    rw [simpleLevel] at ok
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    refine List.forall_mem_cons.mpr ⟨?_,ih ok hu b⟩
    cases s with
    | none => exact a
    | some A =>
      rcases List.eq_nil_or_concat u with e | ⟨v,t,e⟩
      · exact False.elim (hu (by simp) e)
      rw [List.concat_eq_append] at e
      subst u
      simpa only [old,previous,List.dropLast_concat,instance_up] using a
  | exL => contradiction
  | impR A B l ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    obtain ⟨c,d⟩ := List.forall_mem_cons.mp b
    refine List.forall_mem_cons.mpr ⟨?_,ih ok hu d⟩
    simp only [previous,id_eq,instanceH,List.map_cons,List.cons_append,substRow,Form.sub] at a c ⊢
    exact CF.scaled_impR _ _ hn a c
  | impL A B l ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    refine List.forall_mem_cons.mpr ⟨?_,ih ok hu b⟩
    simp only [previous,id_eq,instanceH,List.map_cons,List.cons_append,substRow,Form.sub] at a ⊢
    exact CF.scaled_impL _ _ a
  | @exR F K G x A l ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    refine List.forall_mem_cons.mpr ⟨?_,ih ok hu b⟩
    rcases List.eq_nil_or_concat u with e | ⟨v,t,e⟩
    · exact False.elim (hu (by simp) e)
    rw [List.concat_eq_append] at e
    subst u
    change CF (apx n (substRow _ ((A,1)::substRow shift x))::(instanceH n (v++[t]) (up G) ++ D)) at a
    rw [instance_up,assign_last] at a
    rw [previous,List.dropLast_concat]
    have cons (σ : Subst) (B : Form) (y : Row) :
        substRow σ ((B,1)::y) = (B.sub σ,1)::substRow σ y := rfl
    rw [cons,shift_row,← sub_inst] at a
    exact CF.scaled_exR (A.sub (liftSub (LK.assign v Term.var))) t a
  | perm e l ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    refine List.forall_mem_cons.mpr ⟨?_,ih ok hu b⟩
    exact CF.perm ((e.symm.map _).append_right D) a
  | exchange e l ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    refine List.forall_mem_cons.mpr ⟨?_,ih ok hu b⟩
    exact CF.exchange ((copies_perm n (e.symm.map
      (fun p => (p.1.sub (LK.assign u Term.var),p.2)))).cons (.bot,-1)) a

end GL
