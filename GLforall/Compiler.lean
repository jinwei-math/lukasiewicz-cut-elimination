import GLforall.LKExistential
namespace GL.LK
noncomputable section
variable {q : Nat} {H : Hyper}

def compileSteps (π : FiniteProof q H) : WinCert q H := by
  induction π with
  | id A => exact pureC (by intro v; simp [wins,total]; omega)
  | empty => exact pureC (by simp [wins,total])
  | bot A =>
    apply pureC
    intro v
    have := wt_bounds v A
    simp [wins,total,wt_bot]
    omega
  | perm h _ ih => exact ih.map (fun v a => by simpa only [wins,h.mem_iff] using a)
  | exchange h _ ih =>
    exact ih.map (fun v a => by simpa only [wins_cons,perm_total _ h] using a)
  | ec _ ih =>
    exact ih.map (fun v a => by simpa only [wins_cons,← or_assoc,or_self] using a)
  | ew _ _ ih => exact ih.map (fun v a => (wins_cons ..).mpr (Or.inr a))
  | wl A _ ih =>
    apply ih.map
    intro v a
    have := wt_bounds v A
    simp only [wins_cons,total] at a ⊢
    grind
  | mix _ _ ih ik =>
    apply ih.join ik
    intro v a b
    simp only [wins_cons,total_append] at a b ⊢
    grind
  | split _ ih =>
    apply ih.map
    intro v a
    simp only [wins_cons,total_append] at a ⊢
    grind
  | @impR G x A B _ _ ih ik =>
    apply (ih.both ik).join (impCert q A B)
    rintro v ⟨a,b⟩ h
    simp only [wins_cons,total,h] at a b ⊢
    grind
  | @impL G x A B _ ih =>
    apply ih.join (impCert q A B)
    intro v a h
    simp only [wins_cons,total,h] at a ⊢
    grind
  | @exR G x A t _ ih =>
    apply ih.join (instCert q A t)
    intro v a h
    simp only [wins_cons,total] at a ⊢
    grind
  | @exL G x A _ ih => exact exLeft (A := A) (x := x) (G := G) ih
  | cancel A _ ih =>
    apply ih.map
    intro v a
    simp only [wins_cons,total] at a ⊢
    grind
  | approx _ ih =>
    apply (ih ()).map
    rintro v ⟨y,hy,h⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    refine ⟨x,hx,?_⟩
    rw [apx,total,total_copies,wt_bot] at h
    apply (selector q _).mp
    simp only [Int.natCast_add,Int.natCast_one] at h
    omega

def compile (π : Proof H) (q : Nat) : LK [] [hyper q H] :=
  toLK (compileSteps (specialize π q))

-- Reordering and merging occurrences after a substitution, in both directions.
def recollect (q : Nat) (σ : Nat → Term) (xs : Row) (bs cs : List Form)
    (hb : bs.Nodup) (hc : cs.Nodup) (h : Covers bs xs) (k : Covers cs (substRow σ xs)) :
    let a := (test q (collect bs xs) 0).sub σ
    let b := test q (collect cs (substRow σ xs)) 0
    LK [a] [b] × LK [b] [a] := by
  dsimp only
  rw [test_sub]
  have u := (rowCert q (substRow σ (collect bs xs))).both
    (rowCert q (collect cs (substRow σ xs)))
  have e (v : Val q) (L : Row) :
      total (wt v) (substRow σ L) = total (fun A => wt v (A.sub σ)) L := by
    induction L with
    | nil => rfl
    | cons a L ih => cases a; simp [substRow,total] at ih ⊢; exact ih
  have p := u.map (Q := fun v =>
      propEval v (test q (substRow σ (collect bs xs)) 0) ↔
      propEval v (test q (collect cs (substRow σ xs)) 0)) (by
    rintro v ⟨a,b⟩
    rw [a,b,collect_correct _ cs _ hc k,e,e,collect_correct _ bs _ hb h])
  exact ⟨unimp (p.finish (fun _ z => z.mp)),unimp (p.finish (fun _ z => z.mpr))⟩
end
end GL.LK
