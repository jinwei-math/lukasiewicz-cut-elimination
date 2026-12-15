import GLforall.Expand
namespace GL.Direct
abbrev Good (H : Hyper) := {d : Proof H // finitary d}
variable {G H : Hyper} {x y : Row}

def perm (e : G.Perm H) (p : Good G) : Good H := by
  obtain ⟨d,h⟩ := p
  exact ⟨.perm e d,by exact h⟩

def exchange (e : x.Perm y) (p : Good (x::G)) : Good (y::G) := by
  obtain ⟨d,h⟩ := p
  exact ⟨.exchange e d,by exact h⟩

def weaken (x : Row) (p : Good G) : Good (x::G) := by
  obtain ⟨d,h⟩ := p
  exact ⟨.ew x d,by exact h⟩

def weakenAll (H : Hyper) (p : Good G) : Good (H ++ G) := by
  cases H with
  | nil => exact p
  | cons x xs => exact weaken x (weakenAll xs p)

def contract (p : Good (x::x::G)) : Good (x::G) := by
  obtain ⟨d,h⟩ := p
  exact ⟨.ec d,by exact h⟩

def removeOne {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b::l => if b = a then l else b::removeOne a l

theorem expose {α : Type} [DecidableEq α] {a : α} {l : List α} (h : a ∈ l) :
    l.Perm (a::removeOne a l) := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [removeOne]
    split
    · subst b; exact .refl _
    · rename_i ne
      exact ((ih ((List.mem_cons.mp h).resolve_left (Ne.symm ne))).cons b).trans (.swap _ _ _)

def drop (h : x ∈ G) (p : Good (x::G)) : Good G := by
  have e := expose h
  exact perm e.symm (contract (perm (e.cons x) p))

def absorb (K : Hyper) (m : K ⊆ H) (a : Good (K ++ H)) : Good H := by
  cases K with
  | nil => exact a
  | cons x K =>
    exact absorb K (fun _ b => m (List.mem_cons_of_mem _ b))
      (drop (List.mem_append_right _ (m List.mem_cons_self)) a)

def subset (h : G ⊆ H) (p : Good G) : Good H := by
  exact absorb G h (perm List.perm_append_comm (weakenAll H p))

def mix (p : Good (x::G)) (r : Good (y::G)) : Good ((x++y)::G) := by
  obtain ⟨d,h⟩ := p
  obtain ⟨e,k⟩ := r
  exact ⟨.mix d e,by exact ⟨h,k⟩⟩

def split (p : Good ((x++y)::G)) : Good (x::y::G) := by
  obtain ⟨d,h⟩ := p
  exact ⟨.split d,by exact h⟩

def unpack {H G : Hyper} (ne : H ≠ []) (p : Good (H.flatten::G)) : Good (H ++ G) := by
  cases H with
  | nil => contradiction
  | cons x H =>
    by_cases h : H = []
    · subst H; simpa using p
    have d := unpack h (G := x::G) (perm (.swap _ _ _) (split (x := x) (y := H.flatten) p))
    exact perm List.perm_middle d

def left (A : Form) (p : Good (x::G)) : Good (((A,-1)::x)::G) := by
  obtain ⟨d,h⟩ := p
  exact ⟨.wl A d,by exact h⟩

def only_left {x : Row} (h : ordinary x) (no : ¬ ∃ A, (A,1) ∈ x) : Good [x] := by
  cases x with
  | nil => exact ⟨.empty,trivial⟩
  | cons p x =>
    obtain ⟨A,c⟩ := p
    have a : c = -1 ∨ c = 1 := h _ List.mem_cons_self
    have neg := a.resolve_right (fun k => no ⟨A,by rw [← k]; exact List.mem_cons_self⟩)
    subst c
    exact left A (only_left (x := x) (fun _ m => h _ (List.mem_cons_of_mem _ m))
        (fun ⟨B,m⟩ => no ⟨B,List.mem_cons_of_mem _ m⟩))

variable {n : Nat}
def tally (a : Form × Int) : Row → Nat
  | [] => 0
  | b::l => (if a = b then 1 else 0) + tally a l

theorem tally_append (a : Form × Int) (x y : Row) :
    tally a (x++y) = tally a x + tally a y := by
  induction x with
  | nil => simp [tally]
  | cons b x ih => rw [List.cons_append,tally,tally,ih,Nat.add_assoc]

theorem tallyPerm (a : Form × Int) {x y : Row} (p : x.Perm y) : tally a x = tally a y := by
  induction p with
  | nil => rfl
  | cons b _ ih => rw [tally,tally,ih]
  | swap b c l => simp only [tally]; exact Nat.add_left_comm ..
  | trans _ _ h k => exact h.trans k

theorem tallyMem (a : Form × Int) (x : Row) (h : 0 < tally a x) : a ∈ x := by
  induction x with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons b x ih =>
    by_cases e : a = b
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons_of_mem _ (ih (by simpa [tally,e] using h))

theorem permOfTally {x y : Row} (e : ∀ a, tally a x = tally a y) : x.Perm y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact .nil
    | cons b y => exfalso; have := e b; simp [tally] at this; omega
  | cons b x ih =>
    have h := expose (tallyMem b y (by rw [← e]; simp [tally]; omega))
    apply List.Perm.trans _ h.symm
    apply List.Perm.cons
    apply ih
    intro a
    have d := (e a).trans (tallyPerm a h)
    rw [tally,tally] at d
    exact Nat.add_left_cancel d

theorem count_copies (a : Form × Int) (n : Nat) (x : Row) :
    tally a (copies n x) = n * tally a x := by
  induction n with
  | zero => simp [copies,tally]
  | succ n ih =>
    change tally a (x ++ copies n x) = _
    rw [tally_append,ih,Nat.succ_mul,Nat.add_comm]

theorem apx_block (n : Nat) (a x : Row) :
    (apx n (a++x)).Perm (block n a (apx n x)) := by
  have e : (copies n (a++x)).Perm (copies n a ++ copies n x) := by
    apply permOfTally
    intro z
    simp only [count_copies,tally_append,Nat.mul_add]
  exact (e.cons _).trans List.perm_middle.symm

def mul (n : Nat) (p : Good (x::G)) : Good (copies n x::G) := by
  induction n with
  | zero => exact subset (G := [[]]) (by simp [copies]) ⟨.empty,trivial⟩
  | succ n ih => exact mix p ih

def divide (hn : 0 < n) (p : Good (copies n x::G)) : Good (x::G) := by
  have d := unpack (H := List.replicate n x) (G := G) (by simp; omega) p
  apply subset _ d
  intro z m
  rcases List.mem_append.mp m with a | b
  · exact List.mem_cons.mpr (Or.inl (List.mem_replicate.mp a).2)
  · exact List.mem_cons_of_mem _ b

def interpolate (a : Row) (hn : 0 < n) (p : Good (block n a x::G))
    (b : Good (x::G)) (i : Nat) (hi : i ≤ n) : Good (block i a x::G) := by
  apply divide hn
  apply exchange _ (mix (mul i p) (mul (n-i) b))
  apply permOfTally
  intro z
  simp only [tally_append,count_copies,block]
  have e : i * tally z x + (n-i) * tally z x = n * tally z x := by
    rw [← Nat.add_mul,Nat.add_sub_of_le hi]
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm i n]
  omega

def right_imp {A B : Form} (p : Good (((A,-1)::(B,1)::x)::G)) (r : Good (x::G)) :
    Good (((.imp A B,1)::x)::G) := by
  obtain ⟨d,h⟩ := p
  obtain ⟨e,k⟩ := r
  exact ⟨.impR d e,by exact ⟨h,k⟩⟩

def grid_imp (A B : Form) (n : Nat) (x : Row)
    (p : ∀ i ≤ n, Good (block i [(A,-1),(B,1)] x::G)) :
    Good (block n [(.imp A B,1)] x::G) := by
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

def scaled_impR (A B : Form) (hn : 0 < n)
    (p : Good (apx n ((A,-1)::(B,1)::x)::G)) (r : Good (apx n x::G)) :
    Good (apx n ((.imp A B,1)::x)::G) := by
  apply exchange (apx_block n [(.imp A B,1)] x).symm
  exact grid_imp A B n _ (interpolate _ hn (exchange (apx_block n [(A,-1),(B,1)] x) p) r)

def each (a b : Row) (rule : ∀ (y : Row) (K : Hyper), Good ((a++y)::K) → Good ((b++y)::K))
    (p : Good (block n a x::G)) : Good (block n b x::G) := by
  induction n generalizing x with
  | zero => exact p
  | succ n ih =>
    rw [block_next] at p ⊢
    apply exchange (List.perm_append_comm_assoc _ _ _)
    apply ih
    exact exchange (List.perm_append_comm_assoc _ _ _) (rule _ _ p)

def scaled_impL (A B : Form)
    (p : Good (apx n ((B,-1)::(A,1)::x)::apx n x::G)) :
    Good (apx n ((.imp A B,-1)::x)::G) := by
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

def scaled_exR (A : Form) (t : Term) (p : Good (apx n ((inst A t,1)::x)::G)) :
    Good (apx n ((.ex A,1)::x)::G) := by
  apply exchange (apx_block n [(.ex A,1)] x).symm
  apply each [(inst A t,1)] _ _ (exchange (apx_block n [(inst A t,1)] x) p)
  intro y K h
  obtain ⟨d,e⟩ := h
  exact ⟨.exR t d,by exact e⟩
def exL (A : Form) (p : Good (((A,-1)::substRow shift x)::up G)) :
    Good (((.ex A,-1)::x)::G) := by
  obtain ⟨d,h⟩ := p
  exact ⟨.exL d,by exact h⟩

def exR (A : Form) (t : Term) (p : Good (((inst A t,1)::x)::G)) :
    Good (((.ex A,1)::x)::G) := by
  obtain ⟨d,h⟩ := p
  exact ⟨.exR t d,by exact h⟩

def left_imp (A B : Form) (p : Good (((B,-1)::(A,1)::x)::x::G)) :
    Good (((.imp A B,-1)::x)::G) := by
  obtain ⟨d,h⟩ := p
  exact ⟨.impL d,by exact h⟩

def substTree {H : Hyper} (d : Proof H) (σ : Subst) (h : finitary d) : Good (H.map (substRow σ)) := by
  cases d with
  | id A => exact ⟨.id (A.sub σ),trivial⟩
  | empty => exact ⟨.empty,trivial⟩
  | bot A => exact ⟨.bot (A.sub σ),trivial⟩
  | perm e p => exact perm (e.map _) (substTree p σ h)
  | exchange e p => exact exchange (e.map (fun p => (p.1.sub σ,p.2))) (substTree p σ h)
  | ec p => exact contract (substTree p σ h)
  | ew x p => exact weaken _ (substTree p σ h)
  | wl A p => exact left (A.sub σ) (substTree p σ h)
  | mix p r =>
    rw [finitary] at h
    rw [List.map_cons,row_append_sub]
    exact mix (substTree p σ h.1) (substTree r σ h.2)
  | split p =>
    have u := substTree p σ h
    rw [List.map_cons,row_append_sub] at u
    exact split u
  | impR p r =>
    rw [finitary] at h
    simp only [List.map_cons,row_cons_sub,Form.sub]
    exact right_imp (substTree p σ h.1) (substTree r σ h.2)
  | impL p =>
    simp only [List.map_cons,row_cons_sub,Form.sub]
    exact left_imp _ _ (substTree p σ h)
  | @exR G x A t p =>
    have u := substTree p σ h
    rw [List.map_cons,row_cons_sub,inst_sub] at u
    exact exR _ _ u
  | @exL G x A p =>
    have u := substTree p (liftSub σ) h
    simp only [List.map_cons,row_cons_sub,List.map_map,Function.comp_def,shift_lift] at u
    apply exL (A.sub (liftSub σ)) (x := substRow σ x) (G := G.map (substRow σ))
    simpa only [up,List.map_map,Function.comp_def] using u
  | cancel | approx => exact False.elim h

termination_by structural d

def substitute (p : Good H) (σ : Subst) : Good (H.map (substRow σ)) :=
  substTree p.val σ p.property

def average (a b : Row) (n : Nat) (p : Good (block (n+1) a x::G))
    (r : Good (block (n+1) b x::G)) : Good ((b ++ block n a x)::G) := by
  apply divide (n := n+1) (by omega)
  apply exchange _ (mix (mul n p) r)
  apply permOfTally
  intro z
  simp only [block,tally_append,count_copies]
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  omega

def eigen_block (A : Form) (n : Nat)
    (p : Good (block n [(A,-1)] (substRow shift x)::up G)) :
    Good (block n [(.ex A,-1)] x::G) := by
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
def scaled_exL (A : Form)
    (p : Good (apx n ((A,-1)::substRow shift x)::(up G).map (apx n))) :
    Good (apx n ((.ex A,-1)::x)::G.map (apx n)) := by
  apply exchange (apx_block n [(.ex A,-1)] x).symm
  have d := exchange (apx_block n [(A,-1)] (substRow shift x)) p
  have b : Good (block n [(A,-1)] (substRow shift (apx n x))::up (G.map (apx n))) := by
    simpa only [up,List.map_map,Function.comp_def,sub_apx] using d
  -- With a single copy the eigenrule applies directly. Avoid traversing
  -- the premise twice at every nested eigenvariable.
  if one : n = 1 then
    subst n
    exact exL A (x := apx 1 x) (G := G.map (apx 1)) b
  else exact eigen_block A n b
end GL.Direct
