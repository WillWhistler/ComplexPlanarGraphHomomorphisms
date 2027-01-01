module

public import SymPlGH.Evaluation.Symmetric.SuperPointsCentreEven
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreDiagram
public import SymPlGH.Algebra.SuperStar.SwapSeparabilityEven

/-!
# The centre projection of the strand on even and odd points of its neutral part

See Lemmas 17.19 and 17.16. Let a reading of the palette with field lines
on states carry orthonormal even points `U_i` and odd points `W_j` of the strand such that the vacuum pin reads as
`c Π` for the projection `Π = Σ U^† U + Σ W^† W` onto their span. With the read product `m = e^{-1} G(μ)`, the read
crossing `c_V = e^{-1} G(cross) e` and the read unit `η`, the centre diagram reads as `c^20` times
`Π m^† (Π ⊗ Π) (θ ⊗ 1) c_X (Π ⊗ Π) m Π`, where `c_X = (Π ⊗ Π) c_V (Π ⊗ Π)` (`strandSuperCross`) and `θ` is the
curl of `c_X` with the cup `η Π m^† (Π ⊗ Π)` (`strandSuperCup`) (`pzDiag_super`): the vacuum pins contribute `c` each,
three times in the product, its adjoint and each cup, four times in the crossing.

When the product has coordinates `M` on the points, the crossing flips the tensor points with the sign of the parities
and the cup coordinates are unitary, the curl is `+1` on the even and `-1` on the odd points
(`superCurl_strand_points`), so the centre projection carries an even point to the combination with the coordinates
`X(i, n)` of `evenPoint_centreProj` (`statePZ_superEven`) and kills the odd points when their coordinates cancel
(`statePZ_superOdd`); it is supported on the points (`statePZ_superSupport`). For the super coordinate algebra `A` of
`s M`, `|s|² X(i, ·)` is the separability operator of `A` at the coordinate vector of `U_i` (`evenCentreCoeff_eq_sep`),
which gives the centre projection on the even points in the form `κ (sep e_i)` (`statePZ_superPoint`). The coordinates
of the read product and unit on the even points are those of `A` (`superMulCoords_scale`, `superUnitCoords_scale`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar
open scoped Matrix

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "Gx" => recordGenMapX P words 0

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Wo : Fin m' → (f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}

/-- **The read product of the strand**: `e^{-1} G(μ) : V ⊗ V → V`. -/
abbrev strandMulRead : R.w αA ⊗ R.w αA ⟶ R.w αA := (R.e αA αA).inv ≫ R.G (stateMulA P words)

/-- **The read crossing of the strand with itself**: `e^{-1} G(cross) e : V ⊗ V → V ⊗ V`. -/
abbrev strandCrossRead : R.w αA ⊗ R.w αA ⟶ R.w αA ⊗ R.w αA :=
  (R.e αA αA).inv ≫ R.G (stateLetterCross P words (some CompiledLetter.even) (some CompiledLetter.even)) ≫
    (R.e αA αA).hom

/-- **The read crossing cut down by the projection onto the points**: `(Π ⊗ Π) c_V (Π ⊗ Π)`. -/
abbrev strandSuperCross (U : Fin m → (𝟙_ Q ⟶ R.w αA)) (Wo : Fin m' → (f ⟶ R.w αA)) :
    R.w αA ⊗ R.w αA ⟶ R.w αA ⊗ R.w αA :=
  (superProj d U Wo ⊗ₘ superProj d U Wo) ≫ strandCrossRead R ≫ (superProj d U Wo ⊗ₘ superProj d U Wo)

/-- **The cup of the neutral part on the points**: `η Π m^† (Π ⊗ Π)`. -/
abbrev strandSuperCup (U : Fin m → (𝟙_ Q ⟶ R.w αA)) (Wo : Fin m' → (f ⟶ R.w αA)) : 𝟙_ Q ⟶ R.w αA ⊗ R.w αA :=
  R.e₀.inv ≫ R.G (stateUnitA P words) ≫ superProj d U Wo ≫ d.adjoint (strandMulRead R) ≫
    (superProj d U Wo ⊗ₘ superProj d U Wo)

/-! ## The centre diagram through the projection onto the points -/

section Wiring

variable {c : ℂ} (hpin : R.diag (recordGenMapX P words 0) vacPinDiag = c • superProj d U Wo) (hc : star c = c)
include hpin

/-- **The product of the neutral part** is `c³` times the product cut down by the projection onto the points. -/
theorem mulN_super :
    R.diag Gx mulNDiag = (c * c * c) • ((R.e αA αA).hom ≫ (superProj d U Wo ⊗ₘ superProj d U Wo) ≫ strandMulRead R ≫
      superProj d U Wo) := by
  change ((R.e αA αA).hom ≫ (R.diag Gx vacPinDiag ⊗ₘ R.diag Gx vacPinDiag) ≫ (R.e αA αA).inv) ≫
    (R.G (stateMulA P words) ≫ R.diag Gx vacPinDiag) = _
  rw [hpin, tensorHom_smul_smul']
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
  rw [mul_assoc]

/-- **The crossing of the neutral part** is `c⁴` times the read crossing cut down by the projection onto the points
on all four legs. -/
theorem crossN_super :
    R.diag Gx crossNDiag = (c * c * (c * c)) • ((R.e αA αA).hom ≫ (strandSuperCross R U Wo) ≫ (R.e αA αA).inv) := by
  change ((R.e αA αA).hom ≫ (R.diag Gx vacPinDiag ⊗ₘ R.diag Gx vacPinDiag) ≫ (R.e αA αA).inv) ≫
    (R.G (stateLetterCross P words (some CompiledLetter.even) (some CompiledLetter.even)) ≫
      ((R.e αA αA).hom ≫ (R.diag Gx vacPinDiag ⊗ₘ R.diag Gx vacPinDiag) ≫ (R.e αA αA).inv)) = _
  rw [hpin, tensorHom_smul_smul']
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc, Iso.hom_inv_id_assoc]

include hc

/-- **The adjoint product of the neutral part** is `c³` times the adjoint product cut down by the projection onto
the points. -/
theorem mulN_adjoint_super :
    d.adjoint (R.diag Gx mulNDiag) = (c * c * c) • (superProj d U Wo ≫ d.adjoint (strandMulRead R) ≫
      (superProj d U Wo ⊗ₘ superProj d U Wo) ≫ (R.e αA αA).inv) := by
  have hc3 : (starRingEnd ℂ) (c * c * c) = c * c * c := by
    rw [starRingEnd_apply, star_mul', star_mul', hc]
  rw [mulN_super R hpin, map_smulₛₗ, hc3]
  simp only [d.adjoint_comp, SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, superProj_adjoint, R.e_unitary,
    adjoint_inv_of_unitary d _ (R.e_unitary _ _), Category.assoc]

/-- **The cup of the neutral part** is `c³` times the cup `η Π m^† (Π ⊗ Π)`. -/
theorem cupN_super : R.e₀.inv ≫ R.diag Gx cupNDiag ≫ (R.e αA αA).hom =
    (c * c * c) • (strandSuperCup R U Wo) := by
  change R.e₀.inv ≫ (R.G (stateUnitA P words) ≫ d.adjoint (R.diag Gx mulNDiag)) ≫ (R.e αA αA).hom = _
  rw [mulN_adjoint_super R hpin hc]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The adjoint cup of the neutral part** is `c³` times the adjoint of the cup. -/
theorem cupN_adjoint_super : (R.e αA αA).inv ≫ d.adjoint (R.diag Gx cupNDiag) ≫ R.e₀.hom =
    (c * c * c) • d.adjoint (strandSuperCup R U Wo) := by
  have hc3 : (starRingEnd ℂ) (c * c * c) = c * c * c := by
    rw [starRingEnd_apply, star_mul', star_mul', hc]
  have h := congrArg d.adjoint (cupN_super R hpin hc)
  rw [map_smulₛₗ, hc3, d.adjoint_comp, d.adjoint_comp, R.e_unitary,
    adjoint_inv_of_unitary d R.e₀ R.e₀_unitary] at h
  rw [← h, Category.assoc]

/-- **The curl of the neutral part** is `c^10` times the curl of the compressed crossing with the cup. -/
theorem curlN_super : R.diag Gx curlNDiag = (c ^ 10) • superCurl d (strandSuperCross R U Wo)
    (strandSuperCup R U Wo) := by
  set cup0 := strandSuperCup R U Wo with hcup0
  have hcup : R.diag Gx cupNDiag = R.e₀.hom ≫ ((c * c * c) • cup0) ≫ (R.e αA αA).inv := by
    rw [← cupN_super R hpin hc]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have hcupA : d.adjoint (R.diag Gx cupNDiag) = (R.e αA αA).hom ≫ ((c * c * c) • d.adjoint cup0) ≫ R.e₀.inv := by
    rw [← cupN_adjoint_super R hpin hc]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have hUL : d.adjoint (R.diag Gx (.unitL αA)) =
      (λ_ (R.w αA)).inv ≫ (R.e₀.inv ▷ R.w αA) ≫ (R.e .empty αA).inv := by
    change d.adjoint ((R.e .empty αA).hom ≫ (R.e₀.hom ▷ R.w αA) ≫ (λ_ (R.w αA)).hom) = _
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_leftUnitor, d.adjoint_whiskerRight, R.e_unitary, R.e₀_unitary]
    simp only [Category.assoc]
  have hAs : d.adjoint (R.diag Gx (.assoc αA αA αA)) =
      (R.e αA (.tensor αA αA)).hom ≫ (R.w αA ◁ (R.e αA αA).hom) ≫ (α_ (R.w αA) (R.w αA) (R.w αA)).inv ≫
        ((R.e αA αA).inv ▷ R.w αA) ≫ (R.e (.tensor αA αA) αA).inv := by
    change d.adjoint ((R.e (.tensor αA αA) αA).hom ≫ ((R.e αA αA).hom ▷ R.w αA) ≫
      (α_ (R.w αA) (R.w αA) (R.w αA)).hom ≫ (R.w αA ◁ (R.e αA αA).inv) ≫ (R.e αA (.tensor αA αA)).inv) = _
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight,
      d.adjoint_whiskerLeft, d.adjoint_associator, R.e_unitary, R.e_unitary,
      adjoint_inv_of_unitary d _ (R.e_unitary _ _), adjoint_inv_of_unitary d _ (R.e_unitary _ _)]
    simp only [Category.assoc]
  have hAs' : R.diag Gx (.assoc αA αA αA) = (R.e (.tensor αA αA) αA).hom ≫ ((R.e αA αA).hom ▷ R.w αA) ≫
      (α_ (R.w αA) (R.w αA) (R.w αA)).hom ≫ (R.w αA ◁ (R.e αA αA).inv) ≫ (R.e αA (.tensor αA αA)).inv := rfl
  have hUL' : R.diag Gx (.unitL αA) = (R.e .empty αA).hom ≫ (R.e₀.hom ▷ R.w αA) ≫ (λ_ (R.w αA)).hom := rfl
  change d.adjoint (R.diag Gx (.unitL αA)) ≫ (((R.e .empty αA).hom ≫ (R.diag Gx cupNDiag ⊗ₘ 𝟙 _) ≫
      (R.e (.tensor αA αA) αA).inv) ≫ (R.diag Gx (.assoc αA αA αA) ≫
      (((R.e αA (.tensor αA αA)).hom ≫ (𝟙 _ ⊗ₘ R.diag Gx crossNDiag) ≫ (R.e αA (.tensor αA αA)).inv) ≫
      (d.adjoint (R.diag Gx (.assoc αA αA αA)) ≫ (((R.e (.tensor αA αA) αA).hom ≫
        (d.adjoint (R.diag Gx cupNDiag) ⊗ₘ 𝟙 _) ≫ (R.e .empty αA).inv) ≫ R.diag Gx (.unitL αA)))))) = _
  rw [hUL, hAs, hcupA, hcup, crossN_super R hpin, hAs', hUL', superCurl]
  simp only [tensorHom_id, id_tensorHom, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, hom_inv_whiskerRight_assoc,
    whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv_assoc, Iso.inv_hom_id, Iso.hom_inv_id, Category.comp_id]
  congr 1
  ring

/-- **The centre diagram through the projection onto the points** (Lemma 17.19): `c^20` times
`Π m^† (Π ⊗ Π) (θ ⊗ 1) c_X (Π ⊗ Π) m Π` with `c_X = (Π ⊗ Π) c_V (Π ⊗ Π)` and `θ` the curl of `c_X` with the cup. -/
theorem pzDiag_super : R.diag Gx pzDiag = (c ^ 20) • (superProj d U Wo ≫ d.adjoint (strandMulRead R) ≫
    (superProj d U Wo ⊗ₘ superProj d U Wo) ≫ (superCurl d (strandSuperCross R U Wo) (strandSuperCup R U Wo) ▷ R.w αA) ≫
    strandSuperCross R U Wo ≫ (superProj d U Wo ⊗ₘ superProj d U Wo) ≫ strandMulRead R ≫ superProj d U Wo) := by
  change d.adjoint (R.diag Gx mulNDiag) ≫ (((R.e αA αA).hom ≫ (R.diag Gx curlNDiag ⊗ₘ 𝟙 _) ≫ (R.e αA αA).inv) ≫
    (R.diag Gx crossNDiag ≫ R.diag Gx mulNDiag)) = _
  rw [mulN_adjoint_super R hpin hc, curlN_super R hpin hc, crossN_super R hpin, mulN_super R hpin]
  simp only [tensorHom_id, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul,
    Category.assoc, Iso.inv_hom_id_assoc]
  refine congrArg₂ (· • ·) ?_ rfl
  ring

end Wiring

/-! ## The centre projection on the even and odd points -/

section Algebra

variable {n₀ n₁ : ℕ} {M : Fin n₀ ⊕ Fin n₁ → Fin n₀ ⊕ Fin n₁ → Fin n₀ ⊕ Fin n₁ → ℂ}

/-- **The coordinates of the centre projection on the even points are the separability operator** (Lemma 17.19):
for the super coordinate algebra of `s M`, `sep e_i` at the even coordinate `n` is `|s|² X(i, n)`. -/
theorem evenCentreCoeff_eq_sep {A : FinSuperStarAlgebra} (eqv : Fin n₀ ⊕ Fin n₁ ≃ Fin A.N) {s : ℂ}
    (hAm : A.m = Matrix.of fun k ij => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k))
    (h0 : ∀ a b n, M (.inl a) (.inr b) (.inl n) = 0) (h0' : ∀ a b n, M (.inr a) (.inl b) (.inl n) = 0) (i : Fin n₀)
    (hγ : A.γ *ᵥ Pi.single (eqv (.inl i)) 1 = Pi.single (eqv (.inl i)) 1) (n : Fin n₀) :
    (A.sep *ᵥ Pi.single (eqv (.inl i)) 1) (eqv (.inl n)) = (s * star s) * evenCentreCoeff M i n := by
  rw [← FinSuperStarAlgebra.m_swap_mH_mulVec_of_even hγ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hH : ∀ x y : Fin A.N, (A.mᴴ *ᵥ Pi.single (eqv (.inl i)) 1) (x, y) = star (A.m (eqv (.inl i)) (x, y)) :=
    fun x y => by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.conjTranspose_apply]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [FinSuperStarAlgebra.prodComm_mulVec_apply, hH]
  rw [← Equiv.sum_comp eqv]
  simp_rw [← Equiv.sum_comp eqv (fun y => A.m _ (_, y) * _)]
  simp only [hAm, Matrix.of_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type, h0, h0', star_mul', mul_zero,
    zero_mul, star_zero, Finset.sum_const_zero, add_zero, zero_add]
  rw [evenCentreCoeff, mul_add, Finset.mul_sum, Finset.mul_sum]
  first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | (refine congrArg (fun t => t * _) ?_; rfl) | congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

end Algebra

section Points

variable {ε : f ⊗ f ≅ 𝟙_ Q} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {c : ℂ}
  (hpin : R.diag (recordGenMapX P words 0) vacPinDiag = c • superProj d U Wo) (hc : star c = c)
  (ho : SuperPointsOrth d U Wo) (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0) (hε : d.adjoint ε.hom = ε.inv)
  (hM : SuperMulCoords d U Wo ε (strandMulRead R) M)
  (hX : SuperCrossFlips U Wo (strandCrossRead R))
  (e : Fin m ⊕ Fin m' → ℂ) (hη : R.e₀.inv ≫ R.G (stateUnitA P words) = ∑ k, e (.inl k) • U k)
  (hE : e = Sum.elim (fun i => e (.inl i)) 0)
  (hCe : ∀ b n' : Fin m, ∑ a, (∑ i, e i * star (M (.inl a) (.inl b) i)) *
    star (∑ i, e i * star (M (.inl a) (.inl n') i)) = if n' = b then 1 else 0)
  (hCo : ∀ b n' : Fin m', ∑ a, (∑ i, e i * star (M (.inr a) (.inr b) i)) *
    star (∑ i, e i * star (M (.inr a) (.inr n') i)) = if n' = b then 1 else 0)

omit [MonoidalLinear ℂ Q] in
include hE in
/-- Unit coordinates vanishing on the odd points: the sum over all points is the sum over the even points. -/
theorem sum_unitCoord_even (a b : Fin m ⊕ Fin m') :
    ∑ i, e i * star (M a b i) = ∑ i, e (.inl i) * star (M a b (.inl i)) := by
  rw [Fintype.sum_sum_type]
  have h : ∀ j, e (.inr j) = 0 := fun j => by rw [hE]; rfl
  simp only [h, zero_mul, Finset.sum_const_zero, add_zero]

include hpin hc ho hf0 in
/-- **The support of the centre projection** is the span of the points. -/
theorem statePZ_superSupport :
    superProj d U Wo ≫ R.G (statePZ P words) = R.G (statePZ P words) := by
  rw [statePZ_read, pzDiag_super R hpin hc, Linear.comp_smul, Linear.comp_smul, ← Category.assoc,
    superProj_idem ho hf0]

include ho hf0 hε hM hX hη hE hCe hCo

/-- **The curl of the neutral part on the points**: `+1` on the even and `-1` on the odd points, for unitary cup
coordinates. -/
theorem superCurl_strand_points :
    (∀ a, U a ≫ superCurl d (strandSuperCross R U Wo) (strandSuperCup R U Wo) = U a) ∧
      ∀ j, Wo j ≫ superCurl d (strandSuperCross R U Wo) (strandSuperCup R U Wo) = -Wo j := by
  have hηP : (R.e₀.inv ≫ R.G (stateUnitA P words)) ≫ superProj d U Wo = R.e₀.inv ≫ R.G (stateUnitA P words) := by
    rw [hη, Preadditive.sum_comp]
    simp only [Linear.smul_comp, point_superProj ho hf0]
  have hcup := unit_adjoint_mul_superProj hf0 hε hM (fun i => e (.inl i)) hη
  rw [← hηP] at hcup
  simp only [Category.assoc] at hcup
  have hX' := superCrossFlips_compress ho hf0 hX
  have hCe' : ∀ n b, ∑ a, (∑ i, e (.inl i) * star (M (.inl a) (.inl b) (.inl i))) *
      star (∑ i, e (.inl i) * star (M (.inl a) (.inl n) (.inl i))) = if n = b then 1 else 0 := fun n b => by
    simpa only [sum_unitCoord_even e hE] using hCe b n
  have hCo' : ∀ n b, ∑ a, (∑ i, e (.inl i) * star (M (.inr a) (.inr b) (.inl i))) *
      star (∑ i, e (.inl i) * star (M (.inr a) (.inr n) (.inl i))) = if n = b then 1 else 0 := fun n b => by
    simpa only [sum_unitCoord_even e hE] using hCo b n
  exact ⟨point_superCurl d hcup ho hf0 hX' hCe', oddPoint_superCurl d hcup ho hf0 hε hX' hCo'⟩

include hpin hc

/-- **The centre projection on an even point** (Lemma 17.19): `pzScale c^20` times the combination with the
coordinates `X(i, n)`. -/
theorem statePZ_superEven (i : Fin m) :
    U i ≫ R.G (statePZ P words) = (pzScale P * c ^ 20) • ∑ n, evenCentreCoeff M i n • U n := by
  obtain ⟨hθe, hθo⟩ := superCurl_strand_points R ho hf0 hε hM hX e hη hE hCe hCo
  have h := evenPoint_centreProj ho hf0 hM hε hθe hθo (superCrossFlips_compress ho hf0 hX) i
  rw [statePZ_read, pzDiag_super R hpin hc, smul_smul, Linear.comp_smul]
  simp only [Category.assoc] at h ⊢
  rw [h]

/-- **The centre projection on the odd points vanishes** when their coordinates cancel. -/
theorem statePZ_superOdd (hcan : OddCentreCancels M) (j : Fin m') : Wo j ≫ R.G (statePZ P words) = 0 := by
  obtain ⟨hθe, hθo⟩ := superCurl_strand_points R ho hf0 hε hM hX e hη hE hCe hCo
  have h := oddPoint_centreProj_eq_zero ho hf0 hM hθe hθo (superCrossFlips_compress ho hf0 hX) hcan j
  rw [statePZ_read, pzDiag_super R hpin hc, Linear.comp_smul, Linear.comp_smul]
  simp only [Category.assoc] at h ⊢
  rw [h, smul_zero, smul_zero]

/-- **The centre projection on an even point in the coordinates of the separability operator**
(Lemmas 17.19 and 17.16): for the super coordinate algebra `A` of `s M`, it is the point with the
coordinates `κ (sep e_i)`,
`κ = pzScale c^20 |s|⁻²`. -/
theorem statePZ_superPoint {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) {s : ℂ} (hs : s ≠ 0)
    (hAm : A.m = Matrix.of fun k ij => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k))
    (h0 : ∀ a b n, M (.inl a) (.inr b) (.inl n) = 0) (h0' : ∀ a b n, M (.inr a) (.inl b) (.inl n) = 0) (i : Fin m)
    (hγ : A.γ *ᵥ Pi.single (eqv (.inl i)) 1 = Pi.single (eqv (.inl i)) 1) :
    U i ≫ R.G (statePZ P words) = coordPt U (fun n =>
      (pzScale P * c ^ 20 * (s * star s)⁻¹) * (A.sep *ᵥ Pi.single (eqv (.inl i)) 1) (eqv (.inl n))) := by
  rw [statePZ_superEven R hpin hc ho hf0 hε hM hX e hη hE hCe hCo i, coordPt_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hs' : star s ≠ 0 := star_ne_zero.mpr hs
  rw [smul_smul, evenCentreCoeff_eq_sep eqv hAm h0 h0' i hγ n]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  field_simp

end Points

/-! ## The coordinates of the read product and unit on the even points -/

section Coords

variable {ε : f ⊗ f ≅ 𝟙_ Q} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) {s : ℂ}

end Coords

end SymPlGH.Evaluation.Ordinary.Palette
