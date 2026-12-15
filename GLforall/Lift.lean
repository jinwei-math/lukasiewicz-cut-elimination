import GLforall.Project
namespace GL.Direct
open Atomic

structure Lifted (H : Hyper) (z : Row) where
  bag : Hyper
  ne : bag ≠ []
  src : bag ⊆ H
  le : ∀ w, Vertex w → total w bag.flatten ≤ total w z

def pickMember {α : Type} (P : α → Prop) [∀ a, Decidable (P a)] (l : List α)
    (h : ∃ a ∈ l, P a) : {a // a ∈ l ∧ P a} :=
  match selectMem P l with
  | .inl a => a
  | .inr no => False.elim (by obtain ⟨a,m,p⟩ := h; exact no.down a m p)

def liftOne {H : Hyper} {z : Row} {A : Form} (m : z ∈ project A H) : Lifted H z := by
  match selectMem (fun x => edge A x = z) H with
  | .inl ⟨x,h,e⟩ =>
    subst z
    refine ⟨[x],by simp,by simpa using h,?_⟩
    intro w hw
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    rw [decompose A w x,edge,total,hw.1,Int.mul_one]
    have := hw.2 A
    have e : w A = 0 ∨ w A = 1 := by omega
    rcases e with e | e <;> rw [e] <;> omega
  | .inr no =>
    let pairs := H.flatMap fun x => H.map fun y => (x,y)
    let P := fun t : Row × Row => 0 < coeff A t.1 ∧ coeff A t.2 < 0 ∧ combo A t.1 t.2 = z
    have hex : ∃ t ∈ pairs, P t := by
      rcases project_mem.mp m with ⟨x,h,e⟩ | ⟨x,h,y,k,p,b,e⟩
      · exact False.elim (no.down x h e)
      · exact ⟨(x,y),List.mem_flatMap.mpr ⟨x,h,List.mem_map.mpr ⟨y,k,rfl⟩⟩,p,b,e⟩
    obtain ⟨⟨x,y⟩,mem,p,b,e⟩ := pickMember P pairs hex
    clear hex
    have src : x ∈ H ∧ y ∈ H := by
      obtain ⟨u,hu,v⟩ := List.mem_flatMap.mp mem
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp v
      cases eq; exact ⟨hu,hv⟩
    have h := src.1
    have k := src.2
    change combo A x y = z at e
    subst z
    change 0 < coeff A x at p
    change coeff A y < 0 at b
    let i := (-coeff A y).toNat
    let j := (coeff A x).toNat
    have hi : (i : Int) = -coeff A y := Int.toNat_of_nonneg (by omega)
    have hj : (j : Int) = coeff A x := Int.toNat_of_nonneg (by omega)
    refine ⟨List.replicate i x ++ List.replicate j y,?_,?_,?_⟩
    · intro e
      have := congrArg List.length e
      simp at this
      omega
    · intro a ha
      rcases List.mem_append.mp ha with e | e
      · rwa [(List.mem_replicate.mp e).2]
      · rwa [(List.mem_replicate.mp e).2]
    · intro w _
      rw [List.flatten_append,total_append]
      change total w (copies i x) + total w (copies j y) ≤ _
      rw [total_copies,total_copies,hi,hj,combo_total A w x y p b,
        decompose A w x,decompose A w y,Int.mul_add,Int.mul_add,
        Int.mul_left_comm (coeff A x) (coeff A y),Int.neg_mul,Int.neg_mul]
      omega

def liftMany {H K : Hyper} {A : Form} (ne : K ≠ []) (h : K ⊆ project A H) :
    Lifted H K.flatten := by
  cases K with
  | nil => contradiction
  | cons x K =>
    obtain ⟨L,hl,sl,dl⟩ := liftOne (h (List.mem_cons_self (a := x)))
    if e : K = [] then
      subst K; simp; exact ⟨L,hl,sl,dl⟩
    else
      obtain ⟨M,hm,sm,dm⟩ := liftMany (K := K) e (fun _ m => h (List.mem_cons_of_mem _ m))
      refine ⟨L ++ M,by simp [hl],?_,?_⟩
      · intro a m; exact (List.mem_append.mp m).elim (@sl a) (@sm a)
      · intro w hw
        rw [List.flatten_append,List.flatten_cons,total_append,total_append]
        exact Int.add_le_add (dl w hw) (dm w hw)
  
theorem support_step {V : List Form} {H : Hyper} {A : Form}
    (h : Supported (A::V) H) : Supported V (project A H) := by
  have aux (x) (hx : x ∈ H) (p) (m : p ∈ withoutVar A x) : p.1 = .bot ∨ p.1 ∈ V := by
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    have u := h x hx p a
    simp at b
    exact u.imp_right (fun k => (List.mem_cons.mp k).resolve_left (Ne.symm b))
  intro z hz p m
  rcases project_mem.mp hz with ⟨x,hx,rfl⟩ | ⟨x,hx,y,hy,_,_,rfl⟩
  · rcases List.mem_cons.mp m with rfl | a
    · exact Or.inl rfl
    · exact aux x hx p a
  · have useCopies (x) (hx : x ∈ H) (n) (a : p ∈ copies n (withoutVar A x)) :
        p.1 = .bot ∨ p.1 ∈ V := by
      obtain ⟨r,k,l⟩ := List.mem_flatten.mp a
      rw [(List.mem_replicate.mp k).2] at l
      exact aux x hx p l
    rcases List.mem_append.mp m with a | a
    · exact useCopies x hx _ a
    · exact useCopies y hy _ a

private theorem constant_row (x : Row) (h : ∀ p ∈ x, p.1 = .bot ∨ p.1 ∈ ([] : List Form))
    (w : Form → Int) (hw : Vertex w) : total w x = total (fun _ => 1) x := by
  induction x with
  | nil => rfl
  | cons p x ih =>
    obtain ⟨A,c⟩ := p
    have e : A = .bot := by simpa using h _ List.mem_cons_self
    rw [total,total,e,hw.1,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]

def certificate (V : List Form) (H : Hyper) (s : Supported V H) (h : Valid H) :
    Certificate H := by
  cases V with
  | nil =>
    obtain ⟨x,m,u⟩ := pickMember (fun x => total (fun _ => 1) x ≤ 0) H
      (h 1 (by decide) (fun _ => 1) ⟨rfl,fun _ => ⟨show (0:Int) ≤ 1 by decide,Int.le_refl _⟩⟩)
    refine ⟨[x],by simp,by simpa using m,?_⟩
    intro w hw
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    rw [constant_row x (s x m) w hw]; exact u
  | cons A V =>
    if e : A = .bot then
      subst A
      exact certificate V H (by
        intro x m p a
        exact (s x m p a).elim Or.inl (fun u => List.mem_cons.mp u)) h
    else
      let c := certificate V _ (support_step s) (project_valid h A e)
      let l := liftMany c.nonempty c.source
      exact ⟨l.bag,l.ne,l.src,fun w hw => Int.le_trans (l.le w hw) (c.valid w hw)⟩
termination_by structural V

def complete (H : Hyper) (o : ordinaryH H) (h : Valid H) : Good H :=
  derive o (certificate (Saturation.keys H) H (fun _ m _ a => Or.inr (Saturation.keyed m a)) h)
end GL.Direct
