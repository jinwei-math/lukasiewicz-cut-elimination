import GLforall.Rounding
namespace GL

-- A predicate on the original trees, excluding both cancellation and approximation.
def finitary {H : Hyper} (d : Proof H) : Prop :=
  match d with
  | .id _ | .empty | .bot _ => True
  | .cancel .. | .approx .. => False
  | .perm _ p | .exchange _ p | .ec p | .ew _ p | .wl _ p | .split p
  | .impL p | .exR _ p | .exL p => finitary p
  | .mix p r | .impR p r => finitary p ∧ finitary r

def CF (H : Hyper) := ∃ d : Proof H, finitary d
def ordinary (x : Row) := ∀ p ∈ x, p.2 = -1 ∨ p.2 = 1
def ordinaryH (H : Hyper) := ∀ x ∈ H, ordinary x

namespace CF
variable {G H : Hyper} {x y : Row}

theorem perm (e : G.Perm H) (p : CF G) : CF H := by
  obtain ⟨d,h⟩ := p
  exact ⟨.perm e d,by exact h⟩

theorem exchange (e : x.Perm y) (p : CF (x::G)) : CF (y::G) := by
  obtain ⟨d,h⟩ := p
  exact ⟨.exchange e d,by exact h⟩

theorem weaken (x : Row) (p : CF G) : CF (x::G) := by
  obtain ⟨d,h⟩ := p
  exact ⟨.ew x d,by exact h⟩

theorem weakenAll (H : Hyper) (p : CF G) : CF (H ++ G) := by
  induction H with
  | nil => exact p
  | cons x _ ih => exact weaken x ih

theorem contract (p : CF (x::x::G)) : CF (x::G) := by
  obtain ⟨d,h⟩ := p
  exact ⟨.ec d,by exact h⟩

theorem drop (h : x ∈ G) (p : CF (x::G)) : CF G := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem h
  exact perm List.perm_middle.symm (contract (perm (List.perm_middle.cons x) p))

theorem subset (h : G ⊆ H) (p : CF G) : CF H := by
  have aux (K : Hyper) (m : K ⊆ H) (a : CF (K ++ H)) : CF H := by
    induction K with
    | nil => exact a
    | cons x K ih =>
      apply ih (fun _ b => m (List.mem_cons_of_mem _ b))
      exact drop (List.mem_append_right _ (m List.mem_cons_self)) a
  exact aux G h (perm List.perm_append_comm (weakenAll H p))

theorem mix (p : CF (x::G)) (r : CF (y::G)) : CF ((x++y)::G) := by
  obtain ⟨d,h⟩ := p
  obtain ⟨e,k⟩ := r
  exact ⟨.mix d e,by exact ⟨h,k⟩⟩

theorem split (p : CF ((x++y)::G)) : CF (x::y::G) := by
  obtain ⟨d,h⟩ := p
  exact ⟨.split d,by exact h⟩

theorem unpack (ne : H ≠ []) (p : CF (H.flatten::G)) : CF (H ++ G) := by
  induction H generalizing G with
  | nil => contradiction
  | cons x H ih =>
    by_cases h : H = []
    · subst H; simpa using p
    have d := ih h (G := x::G) (perm (.swap _ _ _) (split (x := x) (y := H.flatten) p))
    exact perm List.perm_middle d

theorem left (A : Form) (p : CF (x::G)) : CF (((A,-1)::x)::G) := by
  obtain ⟨d,h⟩ := p
  exact ⟨.wl A d,by exact h⟩

theorem only_left (h : ordinary x) (no : ¬ ∃ A, (A,1) ∈ x) : CF [x] := by
  induction x with
  | nil => exact ⟨.empty,trivial⟩
  | cons p x ih =>
    obtain ⟨A,c⟩ := p
    have a : c = -1 ∨ c = 1 := h _ List.mem_cons_self
    rcases a with rfl | rfl
    · exact left A (ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
        (fun ⟨B,m⟩ => no ⟨B,List.mem_cons_of_mem _ m⟩))
    · exact False.elim (no ⟨A,List.mem_cons_self⟩)
end CF

theorem ordinary_flat {H : Hyper} (h : ordinaryH H) : ordinary H.flatten := by
  intro p m
  obtain ⟨x,a,b⟩ := List.mem_flatten.mp m
  exact h _ a _ b

theorem ordinary_apx {x : Row} (h : ordinary x) (n : Nat) : ordinary (apx n x) := by
  intro p m
  rcases List.mem_cons.mp m with rfl | k
  · exact Or.inl rfl
  obtain ⟨y,a,b⟩ := List.mem_flatten.mp k
  have e := (List.mem_replicate.mp a).2
  subst y
  exact h _ b
end GL
