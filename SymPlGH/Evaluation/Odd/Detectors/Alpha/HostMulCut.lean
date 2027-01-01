module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastRead
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedTensor

/-!
# The realized product of the host is the twist followed by the cut cap products of the blocks (Section 15)

Lemma 15.16 (the probe is embedded isometrically into `M_b M_bᵛ` by the left action in the
S-host chart and realized in the word `Wᵛ W Wᵛ W`), Section 15 (the vacuum with its product),
Lemma 15.17 (the whole transported vacuum block and its product, in its local chart).

* `compress_mul_of_realized`: for an isometry `I` of an algebra object whose product is realized by a map `K` of the
  target, `(I ⊗ I) K = μ (m I)`, the compression of the product to the range of an isometry `ι` into the algebra,
  read through `ι I`, is `μ⁻¹` times `K` between the range projections of `ι I`;
* `realize_liftSideMul₀`: **the realized unscaled product of a vacuum** is `μ⁻¹` times the realized product `K` of its
  probe between the realized vacuum projections, when the realization of the lift letter is the inclusion of the
  vacuum followed by a realization of the probe whose product is `K`;
* `realize_liftHostMul₀`: **the realized unscaled product of the host** is the realized native twist followed by the
  realized products of the two vacua.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

section Generic

variable {P R T : C}

/-- **The compressed product through a realized product**: for an isometry `I : P → T` whose tensor square followed
by `K` is `μ` times the product followed by `I`, and an isometry `ι : R → P` (or any map), the product compressed to
`ι` and read through `J = ι I` is `μ⁻¹` times `K` between the range projections `J† J`. -/
theorem compress_mul_of_realized (ι : R ⟶ P) (I : P ⟶ T) (hI : I ≫ d.adjoint I = 𝟙 P) (mul : P ⊗ P ⟶ P)
    (K : T ⊗ T ⟶ T) (μ : ℂ) (hμ : μ ≠ 0) (hmul : (I ⊗ₘ I) ≫ K = μ • (mul ≫ I)) (J : R ⟶ T) (hJ : J = ι ≫ I) :
    (d.adjoint J ⊗ₘ d.adjoint J) ≫ ((ι ⊗ₘ ι) ≫ mul ≫ d.adjoint ι) ≫ J =
      μ⁻¹ • ((d.adjoint J ≫ J ⊗ₘ d.adjoint J ≫ J) ≫ K ≫ d.adjoint J ≫ J) := by
  subst hJ
  have hm : mul ≫ I = μ⁻¹ • ((I ⊗ₘ I) ≫ K) := by
    rw [hmul, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hE : mul ≫ d.adjoint ι ≫ ι ≫ I = mul ≫ I ≫ d.adjoint I ≫ d.adjoint ι ≫ ι ≫ I := by
    rw [reassoc_of% hI]
  simp only [adjoint_comp', Category.assoc]
  rw [hE, ← Category.assoc mul I, hm, Linear.smul_comp]
  simp only [Linear.comp_smul, Category.assoc, tensorHom_comp_tensorHom_assoc]

end Generic

section Padding

variable (D : ChainData d act)

/-- **The padding of a word by the empty word**: the right unitor followed by the comparison of `T []` with `T`. -/
def wordPadIso (T : List Bool) : D.wordObj T ≅ D.wordObj (T ++ []) :=
  (ρ_ (D.wordObj T) : D.wordObj T ⊗ D.wordObj [] ≅ D.wordObj T).symm ≪≫ (D.appendIso T []).symm

/-- The word padding isomorphisms are unitary. -/
theorem wordPadIso_adjoint (T : List Bool) : d.adjoint (wordPadIso D T).hom = (wordPadIso D T).inv := by
  have h := d.adjoint_comp (ρ_ (D.wordObj T) : D.wordObj T ⊗ D.wordObj [] ≅ D.wordObj T).inv (D.appendIso T []).inv
  exact h.trans (congrArg₂ (· ≫ ·) (D.appendIso_adjoint_inv T []) (adjoint_rightUnitor_inv d _))

/-- **A map of the words `T` padded by the empty word.** -/
abbrev wordPadMul {T : List Bool} (K : D.wordObj T ⊗ D.wordObj T ⟶ D.wordObj T) :
    D.wordObj (T ++ []) ⊗ D.wordObj (T ++ []) ⟶ D.wordObj (T ++ []) :=
  ((wordPadIso D T).inv ⊗ₘ (wordPadIso D T).inv) ≫ K ≫ (wordPadIso D T).hom

variable {D}

/-- A product realized by `K` through `I` is realized by the padded `K` through `I` followed by the padding. -/
theorem wordPadMul_realized {P : C} {T : List Bool} (I : P ⟶ D.wordObj T) (mul : P ⊗ P ⟶ P)
    (K : D.wordObj T ⊗ D.wordObj T ⟶ D.wordObj T) (μ : ℂ) (hmul : (I ⊗ₘ I) ≫ K = μ • (mul ≫ I)) :
    ((I ≫ (wordPadIso D T).hom) ⊗ₘ (I ≫ (wordPadIso D T).hom)) ≫ wordPadMul D K =
      μ • (mul ≫ I ≫ (wordPadIso D T).hom) := by
  simp only [wordPadMul, tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% hmul, Linear.smul_comp, Category.assoc]

/-- The padding of an isometry is an isometry. -/
theorem wordPad_iso {P : C} {T : List Bool} (I : P ⟶ D.wordObj T) (hI : I ≫ d.adjoint I = 𝟙 P) :
    (I ≫ (wordPadIso D T).hom) ≫ d.adjoint (I ≫ (wordPadIso D T).hom) = 𝟙 P := by
  rw [adjoint_comp', wordPadIso_adjoint D, Category.assoc, Iso.hom_inv_id_assoc, hI]

/-- **A map into a word, beside the empty word**, is the right unitor, the map and the padding. -/
theorem tensorHom_id_appendInv {A : C} {T : List Bool} (j : A ⟶ D.wordObj T) :
    (ρ_ A).hom ≫ j ≫ (wordPadIso D T).hom = (j ⊗ₘ 𝟙 (𝟙_ C)) ≫ (D.appendIso T []).inv := by
  change (ρ_ A).hom ≫ j ≫ (ρ_ (D.wordObj T)).inv ≫ (D.appendIso T []).inv = _
  have h1 : (ρ_ A).hom ≫ j ≫ (ρ_ (D.wordObj T)).inv = j ⊗ₘ 𝟙 (𝟙_ C) := by
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.rightUnitor_inv_naturality, Iso.hom_inv_id_assoc]
  refine Eq.trans ?_ (congrArg (· ≫ (D.appendIso T []).inv) h1)
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

end Padding

section HostMul

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x) (symm : LiftSymm real X)

/-- **The realized vacuum projection of a lift**: the range projection of the realization of the lift letter. -/
abbrev liftRealProj (x : Bool) :
    D.wordObj (lword real X (.inr (.inr x))) ⟶ D.wordObj (lword real X (.inr (.inr x))) :=
  d.adjoint (lincl real X (.inr (.inr x))) ≫ lincl real X (.inr (.inr x))

/-- **The unscaled product of a vacuum** as a map of words: the product of the probe compressed to the lift letter. -/
abbrev liftSideMul₀ (x : Bool) :
    (show AWords (lobj X) from FreeMonoidalCategory.of (Sum.inr (Sum.inr x))) ⊗
        (show AWords (lobj X) from FreeMonoidalCategory.of (Sum.inr (Sum.inr x))) ⟶
      (show AWords (lobj X) from FreeMonoidalCategory.of (Sum.inr (Sum.inr x))) :=
  ((V x).ιW ⊗ₘ (V x).ιW) ≫ (wordChain X (side x)).mul ≫ (AWords.dagger d (lobj X)).adjoint (V x).ιW

/-- **The realized unscaled product of a vacuum** (Lemma 15.16 and Section 15): when the realization
of the lift letter is
the inclusion of the vacuum followed by an isometry `I` of the probe whose product is realized by `K` at the scale `μ`,
the realized product is `μ⁻¹` times `K` between the realized vacuum projections, after the comparison of the
juxtaposed words. -/
theorem realize_liftSideMul₀ (x : Bool) (I : (S (side x)).probe.obj ⟶ D.wordObj (lword real X (.inr (.inr x))))
    (hI : I ≫ d.adjoint I = 𝟙 _)
    (K : D.wordObj (lword real X (.inr (.inr x))) ⊗ D.wordObj (lword real X (.inr (.inr x))) ⟶
      D.wordObj (lword real X (.inr (.inr x))))
    (μ : ℂ) (hμ : μ ≠ 0) (hmul : (I ⊗ₘ I) ≫ K = μ • ((S (side x)).probe.mul ≫ I))
    (hJ : lincl real X (.inr (.inr x)) = (V x).ι ≫ I) :
    (liftAlphabet real ru X hru fix).realize
        (U := FreeMonoidalCategory.tensor (.of (Sum.inr (Sum.inr x))) (.of (Sum.inr (Sum.inr x))))
        (V := .of (Sum.inr (Sum.inr x))) (liftSideMul₀ X V x).hom =
      (D.appendIso _ _).hom ≫
        (μ⁻¹ • ((liftRealProj real X x ⊗ₘ liftRealProj real X x) ≫ K ≫ liftRealProj real X x)) := by
  have h := compress_mul_of_realized (d := d) (V x).ι I hI (S (side x)).probe.mul K μ hμ hmul _ hJ
  change d.adjoint ((lincl real X (.inr (.inr x)) ⊗ₘ lincl real X (.inr (.inr x))) ≫ (D.appendIso _ _).inv) ≫
      (((V x).ι ⊗ₘ (V x).ι) ≫ (S (side x)).probe.mul ≫ d.adjoint (V x).ι) ≫ lincl real X (.inr (.inr x)) = _
  rw [adjoint_comp', D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom', Category.assoc]
  exact congrArg (_ ≫ ·) h

end HostMul

end SymPlGH.Evaluation.Odd.Detectors.Alpha
