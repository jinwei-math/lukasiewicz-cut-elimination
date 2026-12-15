import GLforall.Projection
namespace GL.Atomic
open scoped Classical
noncomputable section

-- A projected inequality is an upper bound on a nonempty multiset of input rows.
def Lift (H : Hyper) (z : Row) :=
  ∃ K : Hyper, K ≠ [] ∧ K ⊆ H ∧ ∀ w, Vertex w → total w K.flatten ≤ total w z

theorem lift_one {H : Hyper} {z : Row} {A : Form} (m : z ∈ project A H) : Lift H z := by
  rcases project_mem.mp m with ⟨x,h,rfl⟩ | ⟨x,h,y,k,p,b,rfl⟩
  · refine ⟨[x],by simp,by simpa using h,?_⟩
    intro w hw
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    rw [decompose A w x,edge,total,hw.1,Int.mul_one]
    have := hw.2 A
    have e : w A = 0 ∨ w A = 1 := by omega
    rcases e with e | e <;> rw [e] <;> omega
  · let i := (-coeff A y).toNat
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

theorem lift_many {H K : Hyper} {A : Form} (ne : K ≠ []) (h : K ⊆ project A H) :
    Lift H K.flatten := by
  induction K with
  | nil => contradiction
  | cons x K ih =>
    obtain ⟨L,hl,sl,dl⟩ := lift_one (h (List.mem_cons_self (a := x)))
    by_cases e : K = []
    · subst K; simp; exact ⟨L,hl,sl,dl⟩
    obtain ⟨M,hm,sm,dm⟩ := ih e (fun _ m => h (List.mem_cons_of_mem _ m))
    refine ⟨L ++ M,by simp [hl],?_,?_⟩
    · intro a m; exact (List.mem_append.mp m).elim (@sl a) (@sm a)
    · intro w hw
      rw [List.flatten_append,List.flatten_cons,total_append,total_append]
      exact Int.add_le_add (dl w hw) (dm w hw)

def Supported (V : List Form) (H : Hyper) :=
  ∀ x ∈ H, ∀ p ∈ x, p.1 = .bot ∨ p.1 ∈ V

theorem support_step {V : List Form} {H : Hyper} {A : Form}
    (h : Supported (A::V) H) : Supported V (project A H) := by
  have aux (x) (hx : x ∈ H) (p) (m : p ∈ withoutVar A x) : p.1 = .bot ∨ p.1 ∈ V := by
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    have u := h x hx p a
    simp at b
    grind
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

theorem eliminate (V : List Form) (H : Hyper) (s : Supported V H) (h : Valid H) :
    Nonempty (Certificate H) := by
  induction V generalizing H with
  | nil =>
    obtain ⟨x,m,u⟩ := h 1 (by decide) (fun _ => 1) (by simp [Box])
    refine ⟨⟨[x],by simp,by simpa using m,?_⟩⟩
    intro w hw
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    rw [constant_row x (s x m) w hw]; exact u
  | cons A V ih =>
    by_cases e : A = .bot
    · subst A
      exact ih H (by intro x m p a; have := s x m p a; grind) h
    obtain ⟨c⟩ := ih _ (support_step s) (project_valid h A e)
    obtain ⟨K,ne,b,d⟩ := lift_many c.nonempty c.source
    exact ⟨⟨K,ne,b,fun w hw => Int.le_trans (d w hw) (c.valid w hw)⟩⟩

theorem certificate_exists (H : Hyper) (h : Valid H) : Nonempty (Certificate H) :=
  eliminate (H.flatten.map Prod.fst) H (fun x m _p a =>
    Or.inr (List.mem_map_of_mem (List.mem_flatten.mpr ⟨x,m,a⟩))) h

theorem completeness {H : Hyper} (o : ordinaryH H) (h : Valid H) : CF H := by
  obtain ⟨c⟩ := certificate_exists H h
  exact derive o c
end
end GL.Atomic
