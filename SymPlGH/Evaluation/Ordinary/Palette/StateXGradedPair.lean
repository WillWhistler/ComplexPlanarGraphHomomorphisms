module

public import SymPlGH.Evaluation.Symmetric.OpenedRouting

/-!
# Total grades on the pair of a graded strand

Theorem 17.23 (the host product respects total grade, its crossing exchanging the two structural grades, and `T*
vec(U) = R* Ω_A` has total grade zero). Let `gr` be a complete family of
orthogonal idempotents on an object `A` of a monoidal linear category, `μ` a product on `A` graded by a law `add`
(`(gr g ⊗ gr h) μ gr k = [k = g + h] (gr g ⊗ gr h) μ`) and `c` a crossing of `A` past `A` exchanging the grades. The
host product of the pair through `c`, `(μ ⊗ μ)(1 ⊗ c ⊗ 1)`, adds the grades on each strand (`pairHostMul_grade`); for a
commutative and associative law with identity `e`, the left and the right multiplications on the pair by a state of
total grade `e` preserve the total grade (`TotalPres`), so they commute with the projections onto the total grades
(`totalProj_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory

universe u v

section Graded

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {A : Q} {D : ℕ}
  (gr : Fin D → (A ⟶ A)) (add : Fin D → Fin D → Fin D)

/-- **The projection of the pair onto a total grade**, `Π_k = Σ_(g + h = k) gr g ⊗ gr h`. -/
def totalProj (k : Fin D) : A ⊗ A ⟶ A ⊗ A :=
  ∑ gh ∈ Finset.univ.filter (fun gh : Fin D × Fin D => add gh.1 gh.2 = k), gr gh.1 ⊗ₘ gr gh.2

/-- **A map of the pair preserving the total grade.** -/
def TotalPres (f : A ⊗ A ⟶ A ⊗ A) : Prop :=
  ∀ g h g' h', add g h ≠ add g' h' → (gr g ⊗ₘ gr h) ≫ f ≫ (gr g' ⊗ₘ gr h') = 0

/-- `(if c then x else 0) ≫ y = if c then x ≫ y else 0`. -/
theorem ite_zero_comp' {X Y Z : Q} (c : Prop) [Decidable c] (x : X ⟶ Y) (y : Y ⟶ Z) :
    (if c then x else 0) ≫ y = if c then x ≫ y else 0 := by
  split_ifs <;> simp

/-- `x ≫ (if c then y else 0) = if c then x ≫ y else 0`. -/
theorem comp_ite_zero' {X Y Z : Q} (c : Prop) [Decidable c] (x : X ⟶ Y) (y : Y ⟶ Z) :
    x ≫ (if c then y else 0) = if c then x ≫ y else 0 := by
  split_ifs <;> simp

variable {gr}

/-- If the grade projectors sum to the identity, so do their tensor products on the pair. -/
theorem id_pair_eq_sum (htot : ∑ t, gr t = 𝟙 A) :
    𝟙 (A ⊗ A) = ∑ gh : Fin D × Fin D, gr gh.1 ⊗ₘ gr gh.2 := by
  rw [← id_tensorHom_id, ← htot, sum_tensor, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [tensor_sum]

variable (gr)

/-- **A map preserving the total grade commutes with the projections onto the total grades.** -/
theorem totalProj_comm (htot : ∑ t, gr t = 𝟙 A) {f : A ⊗ A ⟶ A ⊗ A} (hf : TotalPres gr add f) (k : Fin D) :
    totalProj gr add k ≫ f = f ≫ totalProj gr add k := by
  have key : ∀ gh gh' : Fin D × Fin D,
      (if add gh.1 gh.2 = k then (gr gh.1 ⊗ₘ gr gh.2) ≫ f ≫ (gr gh'.1 ⊗ₘ gr gh'.2) else 0) =
        if add gh'.1 gh'.2 = k then (gr gh.1 ⊗ₘ gr gh.2) ≫ f ≫ (gr gh'.1 ⊗ₘ gr gh'.2) else 0 := by
    intro gh gh'
    split_ifs with h1 h2 h2
    · rfl
    · exact hf _ _ _ _ (fun e => h2 (e ▸ h1))
    · exact (hf _ _ _ _ (fun e => h1 (e.trans h2))).symm
    · rfl
  have lhs : totalProj gr add k ≫ f = ∑ gh : Fin D × Fin D, ∑ gh' : Fin D × Fin D,
      if add gh.1 gh.2 = k then (gr gh.1 ⊗ₘ gr gh.2) ≫ f ≫ (gr gh'.1 ⊗ₘ gr gh'.2) else 0 := by
    rw [← Category.comp_id (totalProj gr add k ≫ f), id_pair_eq_sum htot, totalProj, Finset.sum_filter,
      Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun gh _ => ?_
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun gh' _ => ?_
    rw [ite_zero_comp', ite_zero_comp', Category.assoc]
  have rhs : f ≫ totalProj gr add k = ∑ gh : Fin D × Fin D, ∑ gh' : Fin D × Fin D,
      if add gh'.1 gh'.2 = k then (gr gh.1 ⊗ₘ gr gh.2) ≫ f ≫ (gr gh'.1 ⊗ₘ gr gh'.2) else 0 := by
    rw [← Category.id_comp (f ≫ totalProj gr add k), id_pair_eq_sum htot, totalProj, Finset.sum_filter,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun gh _ => ?_
    rw [Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun gh' _ => ?_
    rw [comp_ite_zero', comp_ite_zero']
  rw [lhs, rhs]
  exact Finset.sum_congr rfl fun gh _ => Finset.sum_congr rfl fun gh' _ => key gh gh'

/-! ## The host product of the pair -/

/-- The middle of the host product of the pair: the crossing `c` of the two middle strands. -/
def pairHostMid (c : A ⊗ A ⟶ A ⊗ A) : (A ⊗ A) ⊗ (A ⊗ A) ⟶ (A ⊗ A) ⊗ (A ⊗ A) :=
  (α_ A A (A ⊗ A)).hom ≫ (A ◁ (α_ A A A).inv) ≫ (A ◁ (c ▷ A)) ≫ (A ◁ (α_ A A A).hom) ≫ (α_ A A (A ⊗ A)).inv

/-- **The host product of the pair through a crossing** `c`: `(μ ⊗ μ)(1 ⊗ c ⊗ 1)`. -/
def pairHostMul (μ : A ⊗ A ⟶ A) (c : A ⊗ A ⟶ A ⊗ A) : (A ⊗ A) ⊗ (A ⊗ A) ⟶ A ⊗ A :=
  pairHostMid c ≫ (μ ⊗ₘ μ)

/-- **Left multiplication on the pair by a state** in the host product through `c`. -/
def pairLeftMul (μ : A ⊗ A ⟶ A) (c : A ⊗ A ⟶ A ⊗ A) (w : 𝟙_ Q ⟶ A ⊗ A) : A ⊗ A ⟶ A ⊗ A :=
  (λ_ (A ⊗ A)).inv ≫ (w ▷ (A ⊗ A)) ≫ pairHostMul μ c

/-- **Right multiplication on the pair by a state** in the host product through `c`. -/
def pairRightMul (μ : A ⊗ A ⟶ A) (c : A ⊗ A ⟶ A ⊗ A) (w : 𝟙_ Q ⟶ A ⊗ A) : A ⊗ A ⟶ A ⊗ A :=
  (ρ_ (A ⊗ A)).inv ≫ ((A ⊗ A) ◁ w) ≫ pairHostMul μ c

/-- **A crossing exchanging two maps carries the four strands of the pair product**: the middle strands exchange
their maps. -/
theorem pairHostMid_comm (c : A ⊗ A ⟶ A ⊗ A) (p q r t : A ⟶ A) (hc : (q ⊗ₘ r) ≫ c = c ≫ (r ⊗ₘ q)) :
    ((p ⊗ₘ q) ⊗ₘ (r ⊗ₘ t)) ≫ pairHostMid c = pairHostMid c ≫ ((p ⊗ₘ r) ⊗ₘ (q ⊗ₘ t)) := by
  unfold pairHostMid
  have key : (p ⊗ₘ ((q ⊗ₘ r) ⊗ₘ t)) ≫ (A ◁ (c ▷ A)) = (A ◁ (c ▷ A)) ≫ (p ⊗ₘ ((r ⊗ₘ q) ⊗ₘ t)) := by
    calc (p ⊗ₘ ((q ⊗ₘ r) ⊗ₘ t)) ≫ (A ◁ (c ▷ A)) = p ⊗ₘ (((q ⊗ₘ r) ≫ c) ⊗ₘ t) := by
          rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
            Category.comp_id, Category.comp_id]
      _ = p ⊗ₘ ((c ≫ (r ⊗ₘ q)) ⊗ₘ t) := by rw [hc]
      _ = (A ◁ (c ▷ A)) ≫ (p ⊗ₘ ((r ⊗ₘ q) ⊗ₘ t)) := by
          rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
            Category.id_comp, Category.id_comp]
  calc ((p ⊗ₘ q) ⊗ₘ (r ⊗ₘ t)) ≫ (α_ A A (A ⊗ A)).hom ≫ (A ◁ (α_ A A A).inv) ≫ (A ◁ (c ▷ A)) ≫
        (A ◁ (α_ A A A).hom) ≫ (α_ A A (A ⊗ A)).inv
      = (α_ A A (A ⊗ A)).hom ≫ (A ◁ (α_ A A A).inv) ≫ (p ⊗ₘ ((q ⊗ₘ r) ⊗ₘ t)) ≫ (A ◁ (c ▷ A)) ≫
          (A ◁ (α_ A A A).hom) ≫ (α_ A A (A ⊗ A)).inv := by monoidal
    _ = (α_ A A (A ⊗ A)).hom ≫ (A ◁ (α_ A A A).inv) ≫ (A ◁ (c ▷ A)) ≫ (p ⊗ₘ ((r ⊗ₘ q) ⊗ₘ t)) ≫
          (A ◁ (α_ A A A).hom) ≫ (α_ A A (A ⊗ A)).inv := by rw [reassoc_of% key]
    _ = _ := by monoidal

variable {gr} {add}

/-- **The graded product sandwiched by a grade.** -/
theorem graded_sandwich (μ : A ⊗ A ⟶ A) (horth : ∀ t s, t ≠ s → gr t ≫ gr s = 0)
    (hμ : ∀ g h, (gr g ⊗ₘ gr h) ≫ μ ≫ gr (add g h) = (gr g ⊗ₘ gr h) ≫ μ) (g h k : Fin D) :
    (gr g ⊗ₘ gr h) ≫ μ ≫ gr k = if k = add g h then (gr g ⊗ₘ gr h) ≫ μ else 0 := by
  split_ifs with hk
  · subst hk
    exact hμ g h
  · calc (gr g ⊗ₘ gr h) ≫ μ ≫ gr k = ((gr g ⊗ₘ gr h) ≫ μ ≫ gr (add g h)) ≫ gr k := by
          rw [hμ g h, Category.assoc]
      _ = 0 := by
          rw [Category.assoc, Category.assoc, horth _ _ (Ne.symm hk), Limits.comp_zero, Limits.comp_zero]

/-- **The host product of the pair adds the grades on each strand**, when the crossing exchanges the grades. -/
theorem pairHostMul_grade (μ : A ⊗ A ⟶ A) (c : A ⊗ A ⟶ A ⊗ A) (horth : ∀ t s, t ≠ s → gr t ≫ gr s = 0)
    (hμ : ∀ g h, (gr g ⊗ₘ gr h) ≫ μ ≫ gr (add g h) = (gr g ⊗ₘ gr h) ≫ μ)
    (hc : ∀ g h, (gr g ⊗ₘ gr h) ≫ c = c ≫ (gr h ⊗ₘ gr g)) (a b g h g' h' : Fin D) :
    ((gr a ⊗ₘ gr b) ⊗ₘ (gr g ⊗ₘ gr h)) ≫ pairHostMul μ c ≫ (gr g' ⊗ₘ gr h') =
      if g' = add a g ∧ h' = add b h then ((gr a ⊗ₘ gr b) ⊗ₘ (gr g ⊗ₘ gr h)) ≫ pairHostMul μ c else 0 := by
  have e1 : ((gr a ⊗ₘ gr b) ⊗ₘ (gr g ⊗ₘ gr h)) ≫ pairHostMul μ c =
      pairHostMid c ≫ (((gr a ⊗ₘ gr g) ≫ μ) ⊗ₘ ((gr b ⊗ₘ gr h) ≫ μ)) := by
    unfold pairHostMul
    rw [← Category.assoc, pairHostMid_comm c _ _ _ _ (hc b g), Category.assoc, tensorHom_comp_tensorHom]
  have e2 : ((gr a ⊗ₘ gr b) ⊗ₘ (gr g ⊗ₘ gr h)) ≫ pairHostMul μ c ≫ (gr g' ⊗ₘ gr h') =
      pairHostMid c ≫ (((gr a ⊗ₘ gr g) ≫ μ ≫ gr g') ⊗ₘ ((gr b ⊗ₘ gr h) ≫ μ ≫ gr h')) := by
    rw [← Category.assoc, e1, Category.assoc, tensorHom_comp_tensorHom]
    simp only [Category.assoc]
  rw [e2, graded_sandwich μ horth hμ, graded_sandwich μ horth hμ]
  by_cases h1 : g' = add a g <;> by_cases h2 : h' = add b h
  · simp only [h1, h2, and_self, ↓reduceIte]
    exact e1.symm
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- For a commutative associative operation, `(a + b) + (c + d) = (a + c) + (b + d)`. -/
theorem add_add_add_comm_law (hcomm : ∀ g h, add g h = add h g)
    (hassoc : ∀ g h k, add (add g h) k = add g (add h k)) (a b g h : Fin D) :
    add (add a g) (add b h) = add (add a b) (add g h) := by
  rw [hassoc, ← hassoc g b h, hcomm g b, hassoc b g h, ← hassoc]

/-- **Left multiplication on the pair by a state of total grade `e` preserves the total grade.** -/
theorem pairLeftMul_totalPres (μ : A ⊗ A ⟶ A) (c : A ⊗ A ⟶ A ⊗ A) (htot : ∑ t, gr t = 𝟙 A)
    (horth : ∀ t s, t ≠ s → gr t ≫ gr s = 0)
    (hμ : ∀ g h, (gr g ⊗ₘ gr h) ≫ μ ≫ gr (add g h) = (gr g ⊗ₘ gr h) ≫ μ)
    (hc : ∀ g h, (gr g ⊗ₘ gr h) ≫ c = c ≫ (gr h ⊗ₘ gr g)) (hcomm : ∀ g h, add g h = add h g)
    (hassoc : ∀ g h k, add (add g h) k = add g (add h k)) {e : Fin D} (he : ∀ k, add e k = k)
    (w : 𝟙_ Q ⟶ A ⊗ A) (hw : ∀ a b, add a b ≠ e → w ≫ (gr a ⊗ₘ gr b) = 0) :
    TotalPres gr add (pairLeftMul μ c w) := by
  intro g h g' h' hne
  have step : (gr g ⊗ₘ gr h) ≫ pairLeftMul μ c w = ∑ ab : Fin D × Fin D,
      (λ_ (A ⊗ A)).inv ≫ (w ▷ (A ⊗ A)) ≫ ((gr ab.1 ⊗ₘ gr ab.2) ⊗ₘ (gr g ⊗ₘ gr h)) ≫ pairHostMul μ c := by
    unfold pairLeftMul
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← id_tensorHom, id_pair_eq_sum htot, sum_tensor,
      Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
  first | rw [← Category.assoc, step, Preadditive.sum_comp] | (rw [← Category.assoc, step]; dsimp only; rw [Preadditive.sum_comp])
  refine Finset.sum_eq_zero fun ab _ => ?_
  simp only [Category.assoc]
  rw [pairHostMul_grade μ c horth hμ hc]
  split_ifs with hcond
  · have hab : add ab.1 ab.2 ≠ e := fun hab => hne (by
      rw [hcond.1, hcond.2, add_add_add_comm_law hcomm hassoc, hab, he])
    have hz : (w ▷ (A ⊗ A)) ≫ ((gr ab.1 ⊗ₘ gr ab.2) ⊗ₘ (gr g ⊗ₘ gr h)) = 0 := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, hw _ _ hab]
      simp
    rw [reassoc_of% hz]
    simp
  · simp

/-- **Right multiplication on the pair by a state of total grade `e` preserves the total grade.** -/
theorem pairRightMul_totalPres (μ : A ⊗ A ⟶ A) (c : A ⊗ A ⟶ A ⊗ A) (htot : ∑ t, gr t = 𝟙 A)
    (horth : ∀ t s, t ≠ s → gr t ≫ gr s = 0)
    (hμ : ∀ g h, (gr g ⊗ₘ gr h) ≫ μ ≫ gr (add g h) = (gr g ⊗ₘ gr h) ≫ μ)
    (hc : ∀ g h, (gr g ⊗ₘ gr h) ≫ c = c ≫ (gr h ⊗ₘ gr g)) (hcomm : ∀ g h, add g h = add h g)
    (hassoc : ∀ g h k, add (add g h) k = add g (add h k)) {e : Fin D} (he : ∀ k, add e k = k)
    (w : 𝟙_ Q ⟶ A ⊗ A) (hw : ∀ a b, add a b ≠ e → w ≫ (gr a ⊗ₘ gr b) = 0) :
    TotalPres gr add (pairRightMul μ c w) := by
  intro g h g' h' hne
  have step : (gr g ⊗ₘ gr h) ≫ pairRightMul μ c w = ∑ ab : Fin D × Fin D,
      (ρ_ (A ⊗ A)).inv ≫ ((A ⊗ A) ◁ w) ≫ ((gr g ⊗ₘ gr h) ⊗ₘ (gr ab.1 ⊗ₘ gr ab.2)) ≫ pairHostMul μ c := by
    unfold pairRightMul
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← tensorHom_id, id_pair_eq_sum htot,
      tensor_sum, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
  first | rw [← Category.assoc, step, Preadditive.sum_comp] | (rw [← Category.assoc, step]; dsimp only; rw [Preadditive.sum_comp])
  refine Finset.sum_eq_zero fun ab _ => ?_
  simp only [Category.assoc]
  rw [pairHostMul_grade μ c horth hμ hc]
  split_ifs with hcond
  · have hab : add ab.1 ab.2 ≠ e := fun hab => hne (by
      rw [hcond.1, hcond.2, add_add_add_comm_law hcomm hassoc, hab, hcomm (add g h) e, he])
    have hz : ((A ⊗ A) ◁ w) ≫ ((gr g ⊗ₘ gr h) ⊗ₘ (gr ab.1 ⊗ₘ gr ab.2)) = 0 := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, hw _ _ hab]
      simp
    rw [reassoc_of% hz]
    simp
  · simp

/-- **The unit of a graded product lies in the grade of the identity of the law**, when the law cancels. -/
theorem unit_grade (μ : A ⊗ A ⟶ A) (η : 𝟙_ Q ⟶ A) (hl : (η ▷ A) ≫ μ = (λ_ A).hom)
    (hr : (A ◁ η) ≫ μ = (ρ_ A).hom) (htot : ∑ t, gr t = 𝟙 A) (horth : ∀ t s, t ≠ s → gr t ≫ gr s = 0)
    (hμ : ∀ g h, (gr g ⊗ₘ gr h) ≫ μ ≫ gr (add g h) = (gr g ⊗ₘ gr h) ≫ μ) {e : Fin D} (he : ∀ k, add e k = k)
    (hcancel : ∀ g h k, add g k = add h k → g = h) (k : Fin D) :
    η ≫ gr k = if k = e then η else 0 := by
  have hM : ∀ b k, b ≠ e → (λ_ A).inv ≫ ((η ≫ gr b) ⊗ₘ gr k) ≫ μ = 0 := by
    intro b k hb
    have h1 : gr k = ∑ a, (λ_ A).inv ≫ ((η ≫ gr a) ⊗ₘ gr k) ≫ μ := by
      calc gr k = gr k ≫ (λ_ A).inv ≫ (η ▷ A) ≫ μ := by rw [hl, Iso.inv_hom_id, Category.comp_id]
        _ = (λ_ A).inv ≫ (η ⊗ₘ gr k) ≫ μ := by
            rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, tensorHom_def]
            simp only [Category.assoc]
        _ = ∑ a, (λ_ A).inv ≫ ((η ≫ gr a) ⊗ₘ gr k) ≫ μ := by
            conv_lhs => rw [show η = ∑ a, η ≫ gr a by rw [← Preadditive.comp_sum, htot, Category.comp_id]]
            rw [sum_tensor, Preadditive.sum_comp, Preadditive.comp_sum]
    have split : ∀ a, (η ≫ gr a) ⊗ₘ gr k = (η ⊗ₘ 𝟙 A) ≫ (gr a ⊗ₘ gr k) := fun a => by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    have h2 : gr k ≫ gr (add b k) = (λ_ A).inv ≫ ((η ≫ gr b) ⊗ₘ gr k) ≫ μ := by
      conv_lhs => rw [h1]
      rw [Preadditive.sum_comp, Finset.sum_eq_single b]
      · rw [split]
        simp only [Category.assoc]
        rw [hμ]
      · intro a _ hab
        rw [split]
        simp only [Category.assoc]
        have hne' : ¬ (add b k = add a k) := fun h' => hab (hcancel b a k h').symm
        rw [graded_sandwich μ horth hμ]
        simp [hne']
      · intro hb'
        exact absurd (Finset.mem_univ b) hb'
    have h3 : gr k ≫ gr (add b k) = 0 :=
      horth _ _ (fun hkk => hb (hcancel b e k (by rw [← hkk, he])))
    rw [← h2, h3]
  have hL : ∀ b, b ≠ e → (λ_ A).inv ≫ ((η ≫ gr b) ▷ A) ≫ μ = 0 := by
    intro b hb
    rw [← tensorHom_id, ← htot, tensor_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun k _ => hM b k hb
  have hη : ∀ b, b ≠ e → η ≫ gr b = 0 := by
    intro b hb
    calc η ≫ gr b = (η ≫ gr b) ≫ (ρ_ A).inv ≫ (A ◁ η) ≫ μ := by rw [hr, Iso.inv_hom_id, Category.comp_id]
      _ = (ρ_ _).inv ≫ ((η ≫ gr b) ▷ _) ≫ (A ◁ η) ≫ μ := by rw [rightUnitor_inv_naturality_assoc]
      _ = (ρ_ _).inv ≫ (_ ◁ η) ≫ ((η ≫ gr b) ▷ A) ≫ μ := by rw [← whisker_exchange_assoc]
      _ = (λ_ _).inv ≫ (_ ◁ η) ≫ ((η ≫ gr b) ▷ A) ≫ μ := by rw [unitors_inv_equal]
      _ = η ≫ (λ_ A).inv ≫ ((η ≫ gr b) ▷ A) ≫ μ := by rw [leftUnitor_inv_naturality_assoc]
      _ = 0 := by rw [hL b hb, Limits.comp_zero]
  split_ifs with hk
  · subst hk
    calc η ≫ gr k = η ≫ ∑ t, gr t := by
          rw [Preadditive.comp_sum, Finset.sum_eq_single k (fun b _ hb => hη b hb)
            (fun h' => absurd (Finset.mem_univ k) h')]
      _ = η := by rw [htot, Category.comp_id]
  · exact hη k hk

/-! ## Pinning a reader carried by a crossing -/

/-- **A reader carried across a strand by a crossing, pinned at a costate passing the code**: if the crossing `c`
carries the reader `r` of the first strand to the second, `(r ⊗ 1)(1 ⊗ c)(π ⊗ 1) = c (1 ⊗ r)`, through a passage `π`
of the code past the strand that is literal at the costate `q`, then `c` carries the pin of `r` at `q` from the first
strand to the second. -/
theorem pin_exchange_left {K : Q} (r : A ⟶ K ⊗ A) (c : A ⊗ A ⟶ A ⊗ A) (π : K ⊗ A ⟶ A ⊗ K) (q : K ⟶ 𝟙_ Q)
    (hL : (r ▷ A) ≫ (α_ K A A).hom ≫ (K ◁ c) ≫ (α_ K A A).inv ≫ (π ▷ A) ≫ (α_ A K A).hom = c ≫ (A ◁ r))
    (hq : π ≫ (A ◁ q) = (q ▷ A) ≫ (λ_ A).hom ≫ (ρ_ A).inv) :
    ((r ≫ (q ▷ A) ≫ (λ_ A).hom) ▷ A) ≫ c = c ≫ (A ◁ (r ≫ (q ▷ A) ≫ (λ_ A).hom)) := by
  have h := congrArg (· ≫ (A ◁ (q ▷ A)) ≫ (A ◁ (λ_ A).hom)) hL
  simp only [Category.assoc] at h
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, ← h,
    ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, hq]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc, ← associator_naturality_left_assoc]
  congr 2
  monoidal

/-- **The mirror**: a reader of the second strand carried to the first, through the passage `π'` of the strand past
the code, literal at the costate on its output. -/
theorem pin_exchange_right {K : Q} (r : A ⟶ K ⊗ A) (c : A ⊗ A ⟶ A ⊗ A) (π' : A ⊗ K ⟶ K ⊗ A) (q : K ⟶ 𝟙_ Q)
    (hR : (A ◁ r) ≫ (α_ A K A).inv ≫ (π' ▷ A) ≫ (α_ K A A).hom ≫ (K ◁ c) ≫ (α_ K A A).inv = c ≫ (r ▷ A))
    (hq : π' ≫ (q ▷ A) = (A ◁ q) ≫ (ρ_ A).hom ≫ (λ_ A).inv) :
    (A ◁ (r ≫ (q ▷ A) ≫ (λ_ A).hom)) ≫ c = c ≫ ((r ≫ (q ▷ A) ≫ (λ_ A).hom) ▷ A) := by
  have h := congrArg (· ≫ ((q ▷ A) ▷ A) ≫ ((λ_ A).hom ▷ A)) hR
  simp only [Category.assoc] at h
  rw [comp_whiskerRight, comp_whiskerRight, ← h, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, hq]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  congr 2
  monoidal

/-! ## The cup and the host state have total grade `e` -/

variable (d : MonoidalDagger Q)

/-- The dagger of a tensor product is the tensor product of the daggers. -/
theorem dagger_tensorHom {W X Y Z : Q} (f : W ⟶ X) (g : Y ⟶ Z) :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, tensorHom_def']

/-- **The adjoint of a crossing exchanging self-adjoint grades exchanges them.** -/
theorem exch_adjoint (c : A ⊗ A ⟶ A ⊗ A) (hadj : ∀ t, d.adjoint (gr t) = gr t)
    (hc : ∀ g h, (gr g ⊗ₘ gr h) ≫ c = c ≫ (gr h ⊗ₘ gr g)) (g h : Fin D) :
    (gr g ⊗ₘ gr h) ≫ d.adjoint c = d.adjoint c ≫ (gr h ⊗ₘ gr g) := by
  have e := congrArg d.adjoint (hc h g)
  rw [d.adjoint_comp, d.adjoint_comp, dagger_tensorHom, dagger_tensorHom] at e
  simp only [hadj] at e
  exact e.symm

/-- **The cup `Ω = η ≫ μ*` has total grade `e`.** -/
theorem cup_grade (μ : A ⊗ A ⟶ A) (η : 𝟙_ Q ⟶ A) (hl : (η ▷ A) ≫ μ = (λ_ A).hom)
    (hr : (A ◁ η) ≫ μ = (ρ_ A).hom) (htot : ∑ t, gr t = 𝟙 A) (horth : ∀ t s, t ≠ s → gr t ≫ gr s = 0)
    (hadj : ∀ t, d.adjoint (gr t) = gr t)
    (hμ : ∀ g h, (gr g ⊗ₘ gr h) ≫ μ ≫ gr (add g h) = (gr g ⊗ₘ gr h) ≫ μ) {e : Fin D} (he : ∀ k, add e k = k)
    (hcancel : ∀ g h k, add g k = add h k → g = h) (a b : Fin D) (hab : add a b ≠ e) :
    (η ≫ d.adjoint μ) ≫ (gr a ⊗ₘ gr b) = 0 := by
  have hη : η ≫ gr e = η := by
    rw [unit_grade μ η hl hr htot horth hμ he hcancel e]
    simp
  have hz : gr e ≫ d.adjoint μ ≫ (gr a ⊗ₘ gr b) = 0 := by
    have h0 : (gr a ⊗ₘ gr b) ≫ μ ≫ gr e = 0 := by
      rw [graded_sandwich μ horth hμ a b e]
      simp [Ne.symm hab]
    have h1 := congrArg d.adjoint h0
    rw [d.adjoint_comp, d.adjoint_comp, dagger_tensorHom, map_zero] at h1
    simp only [hadj] at h1
    simpa only [Category.assoc] using h1
  rw [← hη, Category.assoc, Category.assoc, hz, Limits.comp_zero]

/-- **The host state `Ω ≫ c*` has total grade `e`**, when the crossing exchanges the grades. -/
theorem hostState_grade (μ : A ⊗ A ⟶ A) (c : A ⊗ A ⟶ A ⊗ A) (η : 𝟙_ Q ⟶ A) (hl : (η ▷ A) ≫ μ = (λ_ A).hom)
    (hr : (A ◁ η) ≫ μ = (ρ_ A).hom) (htot : ∑ t, gr t = 𝟙 A) (horth : ∀ t s, t ≠ s → gr t ≫ gr s = 0)
    (hadj : ∀ t, d.adjoint (gr t) = gr t)
    (hμ : ∀ g h, (gr g ⊗ₘ gr h) ≫ μ ≫ gr (add g h) = (gr g ⊗ₘ gr h) ≫ μ)
    (hc : ∀ g h, (gr g ⊗ₘ gr h) ≫ c = c ≫ (gr h ⊗ₘ gr g)) (hcomm : ∀ g h, add g h = add h g) {e : Fin D}
    (he : ∀ k, add e k = k) (hcancel : ∀ g h k, add g k = add h k → g = h) (a b : Fin D) (hab : add a b ≠ e) :
    ((η ≫ d.adjoint μ) ≫ d.adjoint c) ≫ (gr a ⊗ₘ gr b) = 0 := by
  rw [Category.assoc, ← exch_adjoint d c hadj hc b a, ← Category.assoc,
    cup_grade d μ η hl hr htot horth hadj hμ he hcancel b a (by rw [hcomm]; exact hab), Limits.zero_comp]

/-- **The adjoint of a map preserving the total grade preserves it**, for self-adjoint grades. -/
theorem totalPres_adjoint (hadj : ∀ t, d.adjoint (gr t) = gr t) {f : A ⊗ A ⟶ A ⊗ A} (hf : TotalPres gr add f) :
    TotalPres gr add (d.adjoint f) := by
  intro g h g' h' hne
  have e := congrArg d.adjoint (hf g' h' g h (Ne.symm hne))
  rw [d.adjoint_comp, d.adjoint_comp, dagger_tensorHom, dagger_tensorHom, map_zero] at e
  simp only [hadj, Category.assoc] at e
  exact e

end Graded

end SymPlGH.Evaluation.Ordinary.Palette
