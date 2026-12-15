import GLforall.Table
namespace GL.Direct
open Table
variable {n q : Nat} {w : World n q} {A B : Form} {x y : Row} {G H : Hyper}

def Blocked (n q : Nat) (G : Hyper) :=
  ∀ (w : World n q) (e : Table w) (σ : Subst), e.Deny σ G → Solve w

def readImp (e : Table w) (σ : Subst) (m : (Form.imp A B).sub σ ∈ e.keys)
    (k : ∀ f : Table w, Extends e f → A.sub σ ∈ f.keys → B.sub σ ∈ f.keys →
      e.atSub σ (.imp A B) = max (f.atSub σ B - f.atSub σ A) 0 → Solve w) : Solve w := by
  have p := e.evidence _ m
  rw [Form.sub,At] at p
  exact e.add _ _ p.2.2.2.1 fun f a m₁ h₁ => f.add _ _ p.2.2.2.2 fun g b m₂ h₂ =>
    k g (a.trans b) (b.keys m₁) m₂ (by
      unfold atSub
      rw [Form.sub,p.2.2.1.down,b.same _ m₁,h₁,h₂]
      dsimp [arrow]; omega)

def simR (p : Blocked n q (((A,-1)::(B,1)::x)::G)) (r : Blocked n q (x::G)) :
    Blocked n q (((.imp A B,1)::x)::G) := by
  intro w e σ h
  have d := (deny_cons ..).mp h
  have a := (has_cons ..).mp d.1.1
  if b : 0 < total (e.atSub σ) x then
    exact r w e σ ((deny_cons ..).mpr ⟨⟨a.2,b⟩,d.2⟩)
  else
    apply readImp e σ a.1
    intro f s ha hb eq
    apply p w f σ
    rw [deny_cons]
    refine ⟨⟨by rw [has_cons,has_cons]; exact ⟨ha,hb,a.2.raise s⟩,?_⟩,d.2.raise s⟩
    have z := d.1.2
    rw [total,eq] at z
    rw [total,total,same_total a.2 s]; omega

def simL (p : Blocked n q (((B,-1)::(A,1)::x)::x::G)) :
    Blocked n q (((.imp A B,-1)::x)::G) := by
  intro w e σ h
  have d := (deny_cons ..).mp h
  have a := (has_cons ..).mp d.1.1
  apply readImp e σ a.1
  intro f s ha hb eq
  have z := d.1.2
  rw [total,eq] at z
  apply p w f σ
  rw [deny_cons,deny_cons]
  refine ⟨⟨by rw [has_cons,has_cons]; exact ⟨hb,ha,a.2.raise s⟩,?_⟩,
    ⟨a.2.raise s,by rw [same_total a.2 s]; omega⟩,d.2.raise s⟩
  rw [total,total,same_total a.2 s]; omega

theorem sub_open (A : Form) (t : Term) (σ : Subst) :
    (inst A t).sub σ = inst (A.sub (liftSub σ)) (t.sub σ) := inst_sub ..

def simExR (t : Term) (p : Blocked n q (((inst A t,1)::x)::G)) :
    Blocked n q (((.ex A,1)::x)::G) := by
  intro w e σ h
  have d := (deny_cons ..).mp h
  have a := (has_cons ..).mp d.1.1
  have z := e.evidence _ a.1
  rw [Form.sub,At] at z
  apply e.ask ((inst A t).sub σ)
  intro u f s m
  if j : (f.val ((inst A t).sub σ)).val < (e.val ((Form.ex A).sub σ)).val then
    have v := f.evidence _ m
    rw [sub_open] at v j
    exact z.2 u s.world (t.sub σ) _ j v
  else
    apply p u f σ
    rw [deny_cons]
    refine ⟨⟨(has_cons ..).mpr ⟨m,a.2.raise s⟩,?_⟩,d.2.raise s⟩
    have b := d.1.2
    rw [total] at b
    rw [total,same_total a.2 s]; unfold atSub at *; omega

def simExL (p : Blocked n q (((A,-1)::substRow shift x)::up G)) :
    Blocked n q (((.ex A,-1)::x)::G) := by
  intro w e σ h
  have d := (deny_cons ..).mp h
  have a := (has_cons ..).mp d.1.1
  have z := e.evidence _ a.1
  rw [Form.sub,At] at z
  let t := z.1.1
  have v : At (A.sub (push t σ)) w (e.val ((Form.ex A).sub σ)) := by
    rw [← sub_inst]; exact z.1.2
  apply e.add _ _ v
  intro f s m eq
  apply p w f (push t σ)
  rw [deny_cons]
  refine ⟨⟨(has_cons ..).mpr ⟨m,(shifted ..).mpr (a.2.raise s)⟩,?_⟩,(d.2.raise s).shifted t⟩
  have b := d.1.2
  rw [total] at b
  rw [total,shifted_total,same_total a.2 s]
  unfold atSub; rw [eq]; exact b

def simCancel (A : Form) (p : Blocked n q (((A,-1)::(A,1)::x)::G)) : Blocked n q (x::G) := by
  intro w e σ h
  have d := (deny_cons ..).mp h
  apply e.ask (A.sub σ)
  intro u f s m
  apply p u f σ
  rw [deny_cons]
  refine ⟨⟨by rw [has_cons,has_cons]; exact ⟨m,m,d.1.1.raise s⟩,?_⟩,d.2.raise s⟩
  have b := d.1.2
  rw [total,total,same_total d.1.1 s]; omega

def simApprox (p : Blocked n q (H.map (apx (q+1)))) : Blocked n q H := by
  intro w e σ h
  apply e.ask .bot
  intro u f s m
  apply p u f σ
  intro y a
  obtain ⟨x,b,rfl⟩ := List.mem_map.mp a
  have d := (h _ b).raise s
  constructor
  · rw [apx,has_cons]
    refine ⟨m,?_⟩
    intro z t
    obtain ⟨l,r,k⟩ := List.mem_flatten.mp t
    rw [(List.mem_replicate.mp r).2] at k
    exact d.1 _ k
  · rw [apx,total,total_copies,bot_val f σ m,Int.natCast_add,Int.natCast_one]
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ total (f.atSub σ) x from d.2)
      (show 0 ≤ (q : Int)+1 by omega)
    omega
def simMix (a : Blocked n q (x::G)) (b : Blocked n q (y::G)) : Blocked n q ((x++y)::G) := by
  intro w e σ h
  have d := (deny_cons ..).mp h
  if t : 0 < total (e.atSub σ) x then
    exact a w e σ ((deny_cons ..).mpr ⟨⟨fun _ m => d.1.1 _ (List.mem_append_left _ m),t⟩,d.2⟩)
  else
    have r := d.1.2
    rw [total_append] at r
    exact b w e σ ((deny_cons ..).mpr ⟨⟨fun _ m => d.1.1 _ (List.mem_append_right _ m),by omega⟩,d.2⟩)

theorem splitDeny {e : Table w} {σ} (h : e.Deny σ (x::y::G)) : e.Deny σ ((x++y)::G) := by
  rw [deny_cons,deny_cons] at h
  rw [deny_cons]
  refine ⟨⟨?_,?_⟩,h.2.2⟩
  · intro p m
    exact (List.mem_append.mp m).elim (h.1.1 p) (h.2.1.1 p)
  · rw [total_append]; exact Int.add_pos h.1.2 h.2.1.2

theorem exchDeny {e : Table w} {σ} (r : x.Perm y) (h : e.Deny σ (y::G)) : e.Deny σ (x::G) := by
  rw [deny_cons] at h ⊢
  exact ⟨⟨fun _ m => h.1.1 _ (r.mem_iff.mp m),by rw [perm_total _ r]; exact h.1.2⟩,h.2⟩

theorem weakenDeny {e : Table w} {σ} (h : e.Deny σ (((A,-1)::x)::G)) : e.Deny σ (x::G) := by
  rw [deny_cons] at h ⊢
  have z := h.1.2
  rw [total] at z
  exact ⟨⟨((has_cons ..).mp h.1.1).2,by unfold atSub at *; omega⟩,h.2⟩

def simulate {H : Hyper} (p : FiniteProof q H) (n : Nat) : Blocked n q H :=
  match p with
  | .id A => fun _ _ _ h => False.elim (by
      have b := (h _ List.mem_cons_self).2; simp [total] at b; omega)
  | .empty => fun _ _ _ h => False.elim (by
      have b := (h _ List.mem_cons_self).2; simp [total] at b)
  | .bot A => fun _ e σ h => False.elim (by
      have d := h _ List.mem_cons_self
      have b := d.2
      rw [total,total,total,bot_val e σ (d.1 _ List.mem_cons_self)] at b
      unfold atSub at b; omega)
  | .perm r d => fun w e σ h => simulate d n w e σ (fun _ m => h _ (r.mem_iff.mp m))
  | .exchange r d => fun w e σ h => simulate d n w e σ (exchDeny r h)
  | .ec d => fun w e σ h => simulate d n w e σ
      ((deny_cons ..).mpr ⟨h _ List.mem_cons_self,h⟩)
  | .ew _ d => fun w e σ h => simulate d n w e σ ((deny_cons ..).mp h).2
  | .wl _ d => fun w e σ h => simulate d n w e σ (weakenDeny h)
  | .mix d r => simMix (simulate d n) (simulate r n)
  | .split d => fun w e σ h => simulate d n w e σ (splitDeny h)
  | .impR d r => simR (simulate d n) (simulate r n)
  | .impL d => simL (simulate d n)
  | .exR t d => simExR t (simulate d n)
  | .exL d => simExL (simulate d n)
  | .cancel A d => simCancel A (simulate d n)
  | .approx d => simApprox (simulate (d ()) n)
termination_by structural p
end GL.Direct
