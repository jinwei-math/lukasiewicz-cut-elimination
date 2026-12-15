import GLforall.LKThreshold
namespace GL.LK
open scoped Classical
noncomputable section
variable {q : Nat}

theorem wt_bot (v : Val q) : wt v .bot = q := by
  have h := (idx_spec v .bot).1
  rw [tr] at h
  split at h
  · unfold wt; omega
  · simp [propEval] at h

theorem wt_bounds (v : Val q) (A : Form) : 0 ≤ wt v A ∧ wt v A ≤ q := by
  unfold wt; omega

def impCert (q : Nat) (A B : Form) : Cert (q := q) (fun v =>
    wt v (.imp A B) = max (wt v B - wt v A) 0) := by
  apply ((goodCert q A).both ((goodCert q B).both (goodCert q (.imp A B)))).map
  rintro v ⟨ha,hb,hc⟩
  unfold good at ha hb hc
  have e (n : Nat) : (idx v (.imp A B)).val ≤ n ↔ (idx v B).val ≤ (idx v A).val + n := by
    rw [← hc,tr]
    split
    · simp [propEval]; omega
    simp only [propEval,ha,hb]
    exact ⟨fun h => h (idx v A) (Nat.le_refl _),fun h j hj => by omega⟩
  have u := (e _).mp (Nat.le_refl _)
  have w := (e ((idx v B).val - (idx v A).val)).mpr (by omega)
  unfold wt; omega

def instCert (q : Nat) (A : Form) (t : Term) :
    Cert (q := q) (fun v => wt v (.ex A) ≤ wt v (inst A t)) := by
  apply (every (n := q+1) (fun i => fact (trInst q i.val A t))).map
  intro v h
  exact Int.ofNat_le.mpr ((idx_spec v (.ex A)).2 _ (h _ (idx_spec v (inst A t)).1))

theorem exact_prop (v : Val q) (A : Form) (h : good v A) (j : Grid q) :
    propEval v (exactAt q A j) ↔ wt v A = j.val := by
  unfold good at h
  have a : propEval v (threshold q ((j.val : Int)-1) A) ↔ wt v A ≤ (j.val : Int)-1 := by
    unfold threshold wt
    split <;> simp [propEval,h] <;> omega
  simp only [exactAt,propEval]
  constructor
  · intro p
    have u := p 0
    have w := p 1
    simp [propEval,a,h] at u w
    unfold wt at *
    omega
  · intro p i
    split <;> simp [propEval,h,a] <;> unfold wt at * <;> omega

def rowCert (q : Nat) (xs : Row) : Cert (q := q) (fun v => ∀ d,
    propEval v (test q xs d) ↔ d + total (wt v) xs ≤ 0) := by
  induction xs with
  | nil => exact pureC (by simp [test,propEval,total])
  | cons x xs ih =>
    obtain ⟨A,c⟩ := x
    apply (goodCert q A).join ih
    intro v h k d
    rw [test,total]
    split
    · subst c; simp [k]
    simp only [propEval,exact_prop v A h,k]
    constructor
    · intro p
      have := p (idx v A) rfl
      unfold wt at *; omega
    · intro p j e
      rw [← e]; omega

def hyperCert (q : Nat) (H : Hyper) :
    Cert (q := q) (fun v => propEval v (hyper q H) ↔ wins (wt v) H) := by
  apply (gather H _ (rowCert q)).map
  intro v h
  simp only [hyper,propEval]
  constructor
  · rintro ⟨i,p⟩
    have m := List.getElem_mem (l := H) i.isLt
    exact ⟨_,m,by simpa using (h _ m 0).mp p⟩
  · rintro ⟨x,hx,p⟩
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨i,hi⟩,(h _ hx 0).mpr (by simpa using p)⟩

abbrev WinCert (q : Nat) (H : Hyper) := Cert (q := q) (fun v => wins (wt v) H)

def toLK {H : Hyper} (p : WinCert q H) : Theorem (hyper q H) :=
  (p.both (hyperCert q H)).finish (fun _ h => h.2.mpr h.1)

def fromLK {H : Hyper} (p : Theorem (hyper q H)) : WinCert q H :=
  (fact p).join (hyperCert q H) (fun _ h k => k.mp h)

end
end GL.LK
