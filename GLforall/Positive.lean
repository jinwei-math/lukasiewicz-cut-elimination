import GLforall.Search
namespace GL
namespace Search

theorem cost_append (F K : Frontier) : cost (F ++ K) = cost F + cost K := by
  simp [cost]
theorem cost_cons (H : Hyper) (F : Frontier) : cost (H::F) = 3^hyperCost H + cost F := rfl
theorem hyper_cons (x : Row) (G : Hyper) : hyperCost (x::G) = 3^rowCost x + hyperCost G := rfl
theorem row_cons (A : Form) (c : Int) (x : Row) :
    rowCost ((A,c)::x) = complexity A + rowCost x := rfl

theorem reduce {L R : Frontier} {H : Hyper} {K : Frontier} {s : Option Form}
    (l : Level s [H] K) (ok : simpleLevel l)
    (a : allowedF L) (b : allowedF R) (c : allowedF K)
    (lt : cost K < 3^hyperCost H)
    (ih : ∀ J, cost J < cost (L ++ H::R) → allowedF J → Plan J) : Plan (L ++ H::R) := by
  rw [← List.singleton_append,← List.append_assoc]
  apply surround L R l ok
  apply ih
  · rw [cost_append,cost_append,old_cost,old_cost,cost_append,cost_cons]; omega
  · simp only [allowedF,List.forall_mem_append]
    exact ⟨⟨old_allowed _ a,c⟩,old_allowed _ b⟩

theorem focus (L R : Frontier) (G : Hyper) (x : Row) (A : Form) (c : Int)
    (a : allowedF L) (b : allowedF R) (g : allowed G) (z : allowedRow x)
    (e : c = -1 ∨ c = 1) (p : positive A c) (u : ¬ atomic A)
    (ih : ∀ J, cost J < cost (L ++ (((A,c)::x)::G)::R) → allowedF J → Plan J) :
    Plan (L ++ (((A,c)::x)::G)::R) := by
  cases A with
  | atom | bot => contradiction
  | imp A B =>
    rcases e with rfl | rfl
    · refine reduce (.impL A B .nil) (by trivial) a b ?_ ?_ ih
      · simp [positive] at p
        simp only [allowedF,allowed,allowedRow,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
          and_true,or_true,true_or,true_and]
        exact ⟨⟨p.2,p.1,z⟩,z,g⟩
      · simp only [cost_cons,hyper_cons,row_cons,complexity]
        have h := smaller (a := complexity B + (complexity A + rowCost x))
          (b := rowCost x) (c := complexity A + complexity B + 1 + rowCost x)
          (by omega) (by omega)
        have t := Nat.pow_lt_pow_right (a := 3) (by decide)
          (show 3^(complexity B + (complexity A + rowCost x)) + (3^rowCost x + hyperCost G)
            < (3:Nat)^(complexity A + complexity B + 1 + rowCost x) + hyperCost G by omega)
        simpa [cost] using t
    · refine reduce (.impR A B .nil) (by trivial) a b ?_ ?_ ih
      · simp [positive] at p
        simp only [allowedF,allowed,allowedRow,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
          and_true,or_true,true_or,true_and]
        exact ⟨⟨⟨p.1,p.2,z⟩,g⟩,z,g⟩
      · simp only [cost_cons,hyper_cons,row_cons,complexity,show cost [] = 0 by rfl,Nat.add_zero]
        apply smaller <;> apply Nat.add_lt_add_right <;>
          apply Nat.pow_lt_pow_right (by decide) <;> omega
  | ex A =>
    obtain ⟨rfl,p⟩ := p
    refine reduce (.exR (A := A) .nil) (by trivial) a b ?_ ?_ ih
    · simp only [allowedF,allowed,allowedRow,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
        and_true,or_true,true_and]
      exact ⟨⟨p,sub_allowed z shift⟩,up_allowed g⟩
    · simp only [cost_cons,hyper_cons,row_cons,complexity,up_cost,sub_cost,
        show cost [] = 0 by rfl,Nat.add_zero]
      apply Nat.pow_lt_pow_right (by decide)
      apply Nat.add_lt_add_right
      apply Nat.pow_lt_pow_right (by decide)
      omega

theorem plan (F : Frontier) (a : allowedF F) : Plan F := by
  induction h : cost F using Nat.strongRecOn generalizing F with
  | ind n ih =>
    by_cases b : atomicFront F
    · exact ⟨F,0,.done,trivial,b⟩
    have find : ∃ H ∈ F, ∃ x ∈ H, ∃ p ∈ x, ¬ atomic p.1 := by
      unfold atomicFront atomicHyper atomicRow at b
      grind
    obtain ⟨H,m,x,t,⟨A,c⟩,u,j⟩ := find
    obtain ⟨L,R,rfl⟩ := List.append_of_mem m
    obtain ⟨U,V,rfl⟩ := List.append_of_mem t
    obtain ⟨P,Q,rfl⟩ := List.append_of_mem u
    obtain ⟨aa,bb⟩ := List.forall_mem_append.mp a
    obtain ⟨gg,rr⟩ := List.forall_mem_cons.mp bb
    obtain ⟨gu,gv⟩ := List.forall_mem_append.mp gg
    obtain ⟨xx,vv⟩ := List.forall_mem_cons.mp gv
    obtain ⟨xp,xq⟩ := List.forall_mem_append.mp xx
    obtain ⟨ap,qq⟩ := List.forall_mem_cons.mp xq
    have move {X Y : Hyper} (l : Level none [X] [Y]) (ok : simpleLevel l)
        (k : Plan (L ++ Y::R)) : Plan (L ++ X::R) := by
      rw [← List.singleton_append,← List.append_assoc]
      exact surround L R l ok (by simpa [old] using k)
    apply move (.perm List.perm_middle .nil) (by trivial)
    apply move (.exchange List.perm_middle .nil) (by trivial)
    apply focus L R (U++V) (P++Q) A c aa rr (List.forall_mem_append.mpr ⟨gu,vv⟩)
      (List.forall_mem_append.mpr ⟨xp,qq⟩) ap.1 ap.2 j
    intro J lt al
    apply ih (cost J) _ J al rfl
    rw [← h]
    simp only [cost_append,cost_cons,hyperCost,rowCost,List.map_append,List.map_cons,
      List.sum_append,List.sum_cons] at lt ⊢
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using lt

end Search

theorem positive_elimination {H : Hyper} (π : Proof H) (h : allowed H)
    (n : Nat) (hn : 0 < n) : CF (H.map (apx n)) := by
  obtain ⟨F,k,r,ok,a⟩ := Search.plan [H] (by simpa [allowedF] using h)
  exact reconstruct π (fun _ m _ b => (h _ m _ b).1) r ok a n hn

noncomputable def positive_normalize {H : Hyper} (π : Proof H) (h : allowed H) :
    {d : Proof H // ∃ f : ∀ i : Nat, Proof (H.map (apx (i+1))),
      d = Derivation.approx f ∧ ∀ i, finitary (f i)} := by
  let f := fun i : Nat => (positive_elimination π h (i+1) (by omega)).choose
  exact ⟨.approx f,f,rfl,fun i => (positive_elimination π h (i+1) (by omega)).choose_spec⟩
end GL
