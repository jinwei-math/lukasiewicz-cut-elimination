import GLforall.Proof
namespace GL
abbrev Ctx (q : Nat) := List (FO q)
variable {q : Nat}

-- Multi-succedent LK. Structural inclusion packages exchange, weakening and contraction.
inductive LK : Ctx q → Ctx q → Type where
  | ax {Γ Δ A} : A ∈ Γ → A ∈ Δ → LK Γ Δ
  | struct {Γ Δ Γ' Δ'} : Γ ⊆ Γ' → Δ ⊆ Δ' → LK Γ Δ → LK Γ' Δ'
  | cut {Γ Δ A} : LK Γ (A::Δ) → LK (A::Γ) Δ → LK Γ Δ
  | top {Γ Δ} : LK Γ (.lit true::Δ)
  | bot {Γ Δ} : LK (.lit false::Γ) Δ
  | impR {Γ Δ A B} : LK (A::Γ) (B::Δ) → LK Γ (.imp A B::Δ)
  | impL {Γ Δ A B} : LK Γ (A::Δ) → LK (B::Γ) Δ → LK (.imp A B::Γ) Δ
  | allR {Γ Δ n} {a : Fin n → FO q} : (∀ i, LK Γ (a i::Δ)) → LK Γ (.all n a::Δ)
  | allL {Γ Δ n} {a : Fin n → FO q} (i) : LK (a i::Γ) Δ → LK (.all n a::Γ) Δ
  | anyR {Γ Δ n} {a : Fin n → FO q} (i) : LK Γ (a i::Δ) → LK Γ (.any n a::Δ)
  | anyL {Γ Δ n} {a : Fin n → FO q} : (∀ i, LK (a i::Γ) Δ) → LK (.any n a::Γ) Δ
  | exR {Γ Δ A} (t : Term) : LK Γ (A.sub (push t Term.var)::Δ) → LK Γ (.ex A::Δ)
  | exL {Γ Δ A} : LK (A::Γ.map (FO.sub shift)) (Δ.map (FO.sub shift)) → LK (.ex A::Γ) Δ

abbrev Theorem (A : FO q) := LK [] [A]
namespace LK
open scoped Classical
noncomputable section
variable {Γ Δ : Ctx q} {A B : FO q}

abbrev Val (q : Nat) := FO q → Prop
def propEval (v : Val q) : FO q → Prop
  | .lit b => b = true
  | .imp a b => propEval v a → propEval v b
  | .all _ a => ∀ i, propEval v (a i)
  | .any _ a => ∃ i, propEval v (a i)
  | a => v a

def atoms : FO q → Ctx q
  | .lit _ => []
  | .imp a b => atoms a ++ atoms b
  | .all n a | .any n a => (List.ofFn fun i : Fin n => atoms (a i)).flatten
  | a => [a]

def env (Γ : Ctx q) : Val q := fun a => a ∈ Γ
def Covered (Γ Δ : Ctx q) (L : Ctx q) := ∀ a ∈ L, a ∈ Γ ∨ a ∈ Δ
def Signs (Γ Δ : Ctx q) (A : FO q) :=
  (propEval (env Γ) A → LK Γ (A::Δ)) × (¬ propEval (env Γ) A → LK (A::Γ) Δ)

private def leaf (h : Covered Γ Δ [A]) (e : propEval (env Γ) A = (A ∈ Γ)) :
    Signs Γ Δ A :=
  ⟨fun p => .ax (e.mp p) (by simp),
   fun p => .ax (by simp : A ∈ A::Γ) ((h A (by simp)).resolve_left (fun h => p (e.mpr h)))⟩

private theorem child {n} {a : Fin n → FO q}
    (h : Covered Γ Δ (List.ofFn fun i => atoms (a i)).flatten) (i : Fin n) :
    Covered Γ Δ (atoms (a i)) :=
  fun x hx => h x (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hx⟩)

def signs (Γ Δ : Ctx q) (A : FO q) (h : Covered Γ Δ (atoms A)) : Signs Γ Δ A := by
  induction A with
  | mark => exact leaf h rfl
  | ex => exact leaf h rfl
  | lit b =>
    cases b
    · exact ⟨fun p => False.elim (by simp [propEval] at p),fun _ => .bot⟩
    · exact ⟨fun _ => .top,fun p => False.elim (p rfl)⟩
  | imp a b ha hb =>
    have u := ha (fun x hx => h x (List.mem_append_left _ hx))
    have w := hb (fun x hx => h x (List.mem_append_right _ hx))
    refine ⟨fun p => .impR ?_,fun p => .impL (u.1 ?_) (w.2 ?_)⟩
    · by_cases s : propEval (env Γ) a
      · exact .struct (List.subset_cons_of_subset _ (List.Subset.refl _)) (List.Subset.refl _) (w.1 (p s))
      · exact .struct (List.Subset.refl _) (List.subset_cons_of_subset _ (List.Subset.refl _)) (u.2 s)
    · exact Classical.byContradiction fun e => p (fun x => False.elim (e x))
    · exact fun x => p (fun _ => x)
  | all n a ih =>
    refine ⟨fun p => .allR (fun i => (ih i (child h i)).1 (p i)),fun p => ?_⟩
    have e : ∃ i, ¬ propEval (env Γ) (a i) := Classical.not_forall.mp p
    exact .allL e.choose ((ih _ (child h _)).2 e.choose_spec)
  | any n a ih =>
    refine ⟨fun p => ?_,fun p => .anyL (fun i => (ih i (child h i)).2 (fun x => p ⟨i,x⟩))⟩
    exact .anyR p.choose ((ih _ (child h _)).1 p.choose_spec)

def branch (L Γ Δ : Ctx q)
    (k : ∀ G D : Ctx q, Γ ⊆ G → Δ ⊆ D → Covered G D L → LK G D) : LK Γ Δ := by
  induction L generalizing Γ Δ with
  | nil => exact k Γ Δ (List.Subset.refl _) (List.Subset.refl _) (by simp [Covered])
  | cons a L ih =>
    apply LK.cut (A := a)
    · apply ih
      intro G D g d c
      apply k G D g (List.Subset.trans (List.subset_cons_of_subset _ (List.Subset.refl _)) d)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | m
      · exact Or.inr (d (by simp))
      · exact c x m
    · apply ih
      intro G D g d c
      apply k G D (List.Subset.trans (List.subset_cons_of_subset _ (List.Subset.refl _)) g) d
      intro x hx
      rcases List.mem_cons.mp hx with rfl | m
      · exact Or.inl (g (by simp))
      · exact c x m

def reflect (Γ : Ctx q) (A : FO q)
    (h : ∀ v, (∀ B ∈ Γ, propEval v B) → propEval v A) : LK Γ [A] := by
  apply branch (atoms A ++ Γ.flatMap atoms)
  intro G D g d c
  by_cases p : ∀ B ∈ Γ, propEval (env G) B
  · have u := signs G D A (fun x hx => c x (List.mem_append_left _ hx))
    exact .struct (List.Subset.refl _) (by simpa using (show A ∈ D from d (by simp))) (u.1 (h _ p))
  · have e : ∃ B ∈ Γ, ¬ propEval (env G) B := by grind
    have t := e.choose_spec
    have u := signs G D e.choose (fun x hx =>
      c x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,t.1,hx⟩)))
    exact .struct (by simpa using (show e.choose ∈ G from g t.1)) (List.Subset.refl _) (u.2 t.2)
end
end LK
end GL
