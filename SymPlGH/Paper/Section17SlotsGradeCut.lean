module

public import SymPlGH.Paper.Section17SlotsRhoCut
public import SymPlGH.Paper.Section17SlotsHalvesSub

/-!
# Lemma 17.21 (i) at the fermionic cut, for the part of a grade of the colour wire

On the fibre over the pairs at the cut, for the part `P` of grade `γ` of the colour wire between the face labels `l`
and `r` (the range of the grade reader `G_γ = cutStrandLR (π_γ)`), with the left and right units of the algebra of
grade zero restricted to it (`gradeUnitsLF`, `gradeUnitsRF`):

* `cutGrade_unitsL_adjoint`, `cutGrade_unitsR_adjoint`: the two actions respect adjoints (they commute:
  `gradeUnitsF_comm`);
* `gradingOp_cutStrandLR`: the parity of the colour wire commutes with every grade reader, so it acts on `P`
  (`cutGradeParity`), and it exchanges the two indices of a Clifford summand on both sides (`cutGradeParity_unitL`,
  `cutGradeParity_unitR`);
* `cutF_colourWire_grade`: **Lemma 17.21 (i) for the part of grade `γ`**: the two actions commute and respect
  adjoints; there is a bijection `ρ` of the blocks with `dim Q_{jj'} = [ρ j = j']`; `ρ` carries the two halves of a
  Clifford summand to the two halves of one summand (`ρ ∘ θ = θ ∘ ρ`); and on the summand `j`, the matrices from
  `S_{r,ρ(j)}` to `S_{l,j}`, the inner product is `c_j tr(x* y)` for a number `c_j > 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open Module Matrix
open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural Word
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Symmetric SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette GradeFactorsA GradedMulR)
open SymPlGH.Algebra.Super (gradingOp sgn gradingOp_mul_self)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool))
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))

set_option hygiene false in
local notation "Φ" => cutStrandLR pd R Pl Mv

set_option hygiene false in
local notation "mF" => (cutFibreF pd R Mv).mulFam (mulF pd)

/-- **The parity of the colour wire commutes with every morphism of the strand read on the fibre over the pairs.** -/
theorem gradingOp_cutStrandLR (f : R.w αA ⟶ R.w αA) (l r : J₀) :
    gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL .even)) l r) * Φ f l r =
      Φ f l r * gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL .even)) l r) := by
  ext ⟨s, i⟩ ⟨s', j⟩
  simp only [gradingOp, diagonal_mul, mul_diagonal, cutStrandLR, RegularFermionFibre.liftPair]
  by_cases h : s = s'
  · subst h
    simp only [RegularFermionFibre.pairPar]
    ring
  · erw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    rw [mul_zero, zero_mul]

variable {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)} {t₀ : Fin D}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ}
  (hx : RegularFibre.VecUnits mF ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
    ((cutFibreF pd R Mv).unitVec (unitF pd)) x)
  (hch : ∀ b, Function.Injective ((cutFibreF pd R Mv).unitChart x b) ∧
    ∀ v, Φ (gr t₀) b b *ᵥ v = v ↔ ∃ X, (cutFibreF pd R Mv).unitChart x b X = v)
  {mulIdx : Fin D → Fin D → Fin D} (HG : GradeFactorsA _ _ R gr) (hgm : GradedMulR _ _ R gr mulIdx)
  (hl : ∀ h, mulIdx t₀ h = h) (hr : ∀ h, mulIdx h t₀ = h)

set_option hygiene false in
local notation "SL" => gradeUnitsLF (cutF_matrixUnitActsA pd R Mv hx)
  (fun t i p q l r => cutGr_unitL_comm pd R Pl Mv HG hgm hl (cutF_units_mem pd R Pl Mv hch) t i p q l r)

set_option hygiene false in
local notation "SR" => gradeUnitsRF (cutF_matrixUnitActsA pd R Mv hx)
  (fun t i p q l r => cutGr_unitR_comm pd R Pl Mv HG hgm hr (cutF_units_mem pd R Pl Mv hch) t i p q l r)

/-- **The left units on the part of a grade respect adjoints.** -/
theorem cutGrade_unitsL_adjoint (γ : Fin D) (l r : J₀) : (SL γ l r).RespectsAdjointsSub :=
  fun s t v w => unitL_adjoint (cutF_matrixUnitActsA pd R Mv hx).adjL l r s t v w

/-- **The right units on the part of a grade respect adjoints.** -/
theorem cutGrade_unitsR_adjoint (γ : Fin D) (l r : J₀) : (SR γ l r).RespectsAdjointsSub :=
  fun s t v w => unitR_adjoint (cutF_matrixUnitActsA pd R Mv hx).adjR l r s t v w

theorem cutF_parity_mem (γ : Fin D) (l r : J₀) (v : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) l r → ℂ)
    (hv : v ∈ gradePartF (fun t l r => Φ (gr t) l r) γ l r) :
    cutF_parity pd R Mv l r v ∈ gradePartF (fun t l r => Φ (gr t) l r) γ l r := by
  change Φ (gr γ) l r *ᵥ (gradingOp _ *ᵥ v) = gradingOp _ *ᵥ v
  rw [Matrix.mulVec_mulVec, ← gradingOp_cutStrandLR, ← Matrix.mulVec_mulVec]
  rw [show Φ (gr γ) l r *ᵥ v = v from hv]

/-- **The parity of the colour wire on the part of a grade.** -/
def cutGradeParity (γ : Fin D) (l r : J₀) :
    gradePartF (fun t l r => Φ (gr t) l r) γ l r →ₗ[ℂ] gradePartF (fun t l r => Φ (gr t) l r) γ l r :=
  (cutF_parity pd R Mv l r).restrict fun v hv => cutF_parity_mem pd R Pl Mv γ l r v hv

theorem cutGradeParity_parity (γ : Fin D) (l r : J₀) (v : gradePartF (fun t l r => Φ (gr t) l r) γ l r) :
    cutGradeParity pd R Pl Mv γ l r (cutGradeParity pd R Pl Mv γ l r v) = v :=
  Subtype.ext (cutF_parity_parity pd R Mv l r v)

variable {θ : Blk → Blk}
  (hxθ : ∀ i p q a, gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ x i p q a = x (θ i) p q a)
  (hθ : ∀ i, θ (θ i) = i)

include hxθ hθ in
/-- **The parity exchanges the two indices of a Clifford summand on the left, on the part of a grade.** -/
theorem cutGradeParity_unitL (γ : Fin D) (l r : J₀) (s t : Blk × Fin B)
    (v : gradePartF (fun t l r => Φ (gr t) l r) γ l r) :
    cutGradeParity pd R Pl Mv γ l r ((SL γ l r).E s t v) =
      (SL γ l r).E (θ s.1, s.2) (θ t.1, t.2) (cutGradeParity pd R Pl Mv γ l r v) :=
  Subtype.ext (cutF_parity_unitL pd R Mv hx hxθ hθ l r s t v)

include hxθ hθ in
/-- **The parity exchanges the two indices of a Clifford summand on the right, on the part of a grade.** -/
theorem cutGradeParity_unitR (γ : Fin D) (l r : J₀) (s t : Blk × Fin B)
    (v : gradePartF (fun t l r => Φ (gr t) l r) γ l r) :
    cutGradeParity pd R Pl Mv γ l r ((SR γ l r).E s t v) =
      (SR γ l r).E (θ s.1, s.2) (θ t.1, t.2) (cutGradeParity pd R Pl Mv γ l r v) :=
  Subtype.ext (cutF_parity_unitR pd R Mv hx hxθ hθ l r s t v)

include hxθ hθ in
/-- **Lemma 17.21 (i) at the fermionic cut, for the part of grade `γ` of the colour wire between `l` and `r`**: the
products with the algebra of grade zero on the left and on the right act on it by matrix units; the two actions commute
and respect adjoints; when the products of the parts of grades `γ` and `γ'` (with `γγ' = γ'γ = t₀`) reach the units
`x_{j00}` at `l` and at `r`, there is a bijection `ρ` of the blocks such that the multiplicity space `Q_{jj'}` has
dimension `1` for `j' = ρ j` and is zero otherwise; `ρ` commutes with the exchange `θ` of the halves of the Clifford
summands, so it carries the two halves of a summand to the two halves of one summand and a matrix summand to a matrix
summand; and on the summand `j`, the matrices `X` from `S_{r,ρ(j)}` to `S_{l,j}` (carried injectively onto the summand
`(j, ρ j)` by `Φ`), the inner product is `⟨Φ X, Φ Y⟩ = c_j tr(X* Y)` for a number `c_j > 0`. -/
theorem cutF_colourWire_grade (γ γ' : Fin D) (hγ : mulIdx γ γ' = t₀) (hγ' : mulIdx γ' γ = t₀) (l r : J₀)
    (hsl : ∀ j, x j 0 0 l ∈ Submodule.span ℂ {w | ∃ (ξ : gradePartF (fun t l r => Φ (gr t) l r) γ l r)
      (ζ : gradePartF (fun t l r => Φ (gr t) l r) γ' r l), w = (cutFibreF pd R Mv).vecProd mF ξ.1 ζ.1})
    (hsr : ∀ j, x j 0 0 r ∈ Submodule.span ℂ {w | ∃ (ζ : gradePartF (fun t l r => Φ (gr t) l r) γ' r l)
      (ξ : gradePartF (fun t l r => Φ (gr t) l r) γ l r), w = (cutFibreF pd R Mv).vecProd mF ζ.1 ξ.1}) :
    (∀ s t s' t' v, (SL γ l r).E s t ((SR γ l r).E s' t' v) = (SR γ l r).E s' t' ((SL γ l r).E s t v)) ∧
    (SL γ l r).RespectsAdjointsSub ∧ (SR γ l r).RespectsAdjointsSub ∧
    ∃ ρ : Blk ≃ Blk, (∀ j j', finrank ℂ (corner (SL γ l r) (SR γ l r) blkBase blkBase j j') =
        if ρ j = j' then 1 else 0) ∧
      (∀ j, ρ (θ j) = θ (ρ j)) ∧
      (∀ j, ∃ (qv : gradePartF (fun t l r => Φ (gr t) l r) γ l r) (c : ℝ),
        qv ∈ corner (SL γ l r) (SR γ l r) blkBase blkBase j (ρ j) ∧ 0 < c ∧
        Function.Injective (slotSummandMapSub (SL γ l r) (SR γ l r) j (ρ j) qv) ∧
        (∀ v, (∑ p, (SL γ l r).E (j, p) (j, p) (∑ p', (SR γ l r).E (ρ j, p') (ρ j, p') v) = v) ↔
          ∃ X, slotSummandMapSub (SL γ l r) (SR γ l r) j (ρ j) qv X = v) ∧
        (∀ X Y, star (slotSummandMapSub (SL γ l r) (SR γ l r) j (ρ j) qv X).1 ⬝ᵥ
          (slotSummandMapSub (SL γ l r) (SR γ l r) j (ρ j) qv Y).1 =
            (c : ℂ) * trace (Xᴴ * Y))) := by
  obtain ⟨ρ, hρ⟩ := cutF_gradePart_exists_perm pd R Pl Mv hch HG hgm hl hr hx γ γ' hγ hγ' l r hsl hsr
  refine ⟨gradeUnitsF_comm _ _ _ γ l r, cutGrade_unitsL_adjoint pd R Pl Mv hx hch HG hgm hl γ l r,
    cutGrade_unitsR_adjoint pd R Pl Mv hx hch HG hgm hr γ l r, ρ, hρ, fun j => ?_, fun j => ?_⟩
  · exact permSub_halves (cutGradeParity_parity pd R Pl Mv γ l r) hθ hθ
      (cutGradeParity_unitL pd R Pl Mv hx hch HG hgm hl hxθ hθ γ l r)
      (cutGradeParity_unitR pd R Pl Mv hx hch HG hgm hr hxθ hθ γ l r) hρ j
  · exact summandSub_inner (cutGrade_unitsL_adjoint pd R Pl Mv hx hch HG hgm hl γ l r)
      (cutGrade_unitsR_adjoint pd R Pl Mv hx hch HG hgm hr γ l r) (gradeUnitsF_comm _ _ _ γ l r)
      (by rw [hρ, ite_eq_left rfl])

end SymPlGH.Paper.Section17
