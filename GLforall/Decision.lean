import GLforall.Signed
namespace GL.Direct
private def tupleDec {r : Nat} (a b : Args Term r)
    (d : ∀ i, Decidable (a i = b i)) : Decidable (a = b) :=
  letI : ∀ i, Decidable (a i = b i) := d
  decidable_of_iff (∀ i, a i = b i) ⟨fun h => funext h,fun h i => congrFun h i⟩

def termDec (s t : Term) : Decidable (s = t) :=
  match s,t with
  | .var i,.var j => decidable_of_iff (i = j) (by simp)
  | .app _ _ _,.var _ | .var _,.app _ _ _ => isFalse (by intro h; cases h)
  | .app r f a,.app k g b =>
    if h : r = k then by
      subst k
      letI := tupleDec a b (fun i => termDec (a i) (b i))
      exact decidable_of_iff (f = g ∧ a = b) (by simp)
    else isFalse (by intro p; cases p; contradiction)
termination_by structural s

instance : DecidableEq Term := termDec

def formDec (s t : Form) : Decidable (s = t) :=
  match s,t with
  | .atom r p a,.atom k d b =>
    if h : r = k then by
      subst k
      letI := tupleDec a b (fun i => termDec (a i) (b i))
      exact decidable_of_iff (p = d ∧ a = b) (by simp)
    else isFalse (by intro e; cases e; contradiction)
  | .bot,.bot => isTrue rfl
  | .imp a b,.imp c d =>
    letI := formDec a c
    letI := formDec b d
    decidable_of_iff (a = c ∧ b = d) (by simp)
  | .ex a,.ex b => letI := formDec a b; decidable_of_iff (a = b) (by simp)
  | .atom ..,.bot | .atom ..,.imp .. | .atom ..,.ex ..
  | .bot,.atom .. | .bot,.imp .. | .bot,.ex ..
  | .imp ..,.atom .. | .imp ..,.bot | .imp ..,.ex ..
  | .ex ..,.atom .. | .ex ..,.imp .. | .ex ..,.bot => isFalse (by intro e; cases e)
termination_by structural s

instance : DecidableEq Form := formDec
end GL.Direct
