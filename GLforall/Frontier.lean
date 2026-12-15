import GLforall.LKSound
namespace GL
abbrev Frontier := List Hyper

def conj (q : Nat) : Frontier → FO q
  | [] => .lit true
  | H::F => .all 2 fun i => if i.val = 0 then hyper q H else conj q F

def up (H : Hyper) := H.map (substRow shift)
def old : Option Form → Hyper → Hyper
  | none => id
  | some _ => up

-- A right-existential level shares one body and one new index across all active nodes.
-- At ordinary levels exL takes the chosen Skolem term as an explicit parameter.
inductive Level : Option Form → Frontier → Frontier → Type where
  | nil {s} : Level s [] []
  | keep {s F K} (H) : Level s F K → Level s (H::F) (old s H::K)
  | impR {F K G x} (A B) : Level none F K →
      Level none ((((.imp A B,1)::x)::G)::F)
        ((((A,-1)::(B,1)::x)::G)::(x::G)::K)
  | impL {F K G x} (A B) : Level none F K →
      Level none ((((.imp A B,-1)::x)::G)::F)
        ((((B,-1)::(A,1)::x)::x::G)::K)
  | exL {F K G x} (A) (t : Term) : Level none F K →
      Level none ((((.ex A,-1)::x)::G)::F) ((((inst A t,-1)::x)::G)::K)
  | exR {F K G x A} : Level (some A) F K →
      Level (some A) ((((.ex A,1)::x)::G)::F)
        ((((A,1)::substRow shift x)::up G)::K)
  | perm {F K H J} : List.Perm H J → Level none F K → Level none (H::F) (J::K)
  | exchange {F K G x y} : List.Perm x y → Level none F K →
      Level none ((x::G)::F) ((y::G)::K)

variable {q : Nat}
theorem conj_shift (q : Nat) (F : Frontier) :
    (conj q F).sub shift = conj q (F.map up) := by
  induction F with
  | nil => rfl
  | cons H F ih =>
    simp only [conj,FO.sub,List.map_cons]
    congr 1
    funext i
    split
    · exact hyper_sub ..
    · exact ih

namespace LK
noncomputable section

def allWin (v : Val q) (F : Frontier) := ∀ H ∈ F, wins (wt v) H
theorem all_cons (v : Val q) (H : Hyper) (F : Frontier) :
    allWin v (H::F) ↔ wins (wt v) H ∧ allWin v F := List.forall_mem_cons

def conjCert (q : Nat) (F : Frontier) :
    Cert (q := q) (fun v => propEval v (conj q F) ↔ allWin v F) := by
  induction F with
  | nil => exact pureC (by simp [conj,propEval,allWin])
  | cons H F ih =>
    apply (hyperCert q H).join ih
    intro v h k
    rw [conj,propEval,all_cons,← h,← k]
    constructor
    · exact fun p => ⟨p 0,p 1⟩
    · intro p i; split <;> simp [p]

def bound (v : Val q) : Option Form → Prop
  | none => True
  | some A => wt v A ≤ wt v ((Form.ex A).sub shift)

def levelCert {s F K} (l : Level s F K) (q : Nat) : Cert (q := q)
    (fun v => bound v s → allWin v (F.map (old s)) → allWin v K) := by
  induction l with
  | nil => exact pureC (by simp [allWin])
  | keep H _ ih =>
    apply ih.map
    intro v h b p
    rw [List.map_cons,all_cons] at p
    exact (all_cons ..).mpr ⟨p.1,h b p.2⟩
  | impR A B _ ih =>
    apply ih.join (impCert q A B)
    intro v h e b p
    rw [List.map_cons,all_cons] at p
    have a := p.1
    have k := h b p.2
    simp only [old,id_eq,all_cons,wins_cons,total,e] at a ⊢
    grind
  | impL A B _ ih =>
    apply ih.join (impCert q A B)
    intro v h e b p
    rw [List.map_cons,all_cons] at p
    have a := p.1
    have k := h b p.2
    simp only [old,id_eq,all_cons,wins_cons,total,e] at a ⊢
    grind
  | exL A t _ ih =>
    apply ih.join (instCert q A t)
    intro v h e b p
    rw [List.map_cons,all_cons] at p
    have a := p.1
    have k := h b p.2
    simp only [old,id_eq,all_cons,wins_cons,total] at a ⊢
    grind
  | exR _ ih =>
    apply ih.map
    intro v h b p
    rw [List.map_cons,all_cons] at p
    have a := p.1
    have k := h b p.2
    simp only [bound,old,up,List.map_cons,substRow,all_cons,wins_cons,total] at a b ⊢
    grind
  | perm e _ ih =>
    apply ih.map
    intro v h b p
    rw [List.map_cons,all_cons] at p
    exact (all_cons ..).mpr ⟨by simpa only [old,id_eq,wins,e.mem_iff] using p.1,h b p.2⟩
  | exchange e _ ih =>
    apply ih.map
    intro v h b p
    rw [List.map_cons,all_cons] at p
    exact (all_cons ..).mpr ⟨by simpa only [old,id_eq,wins_cons,perm_total _ e] using p.1,h b p.2⟩

end
end LK
end GL
