module

public import SymPlGH.Paper.Section17SlotsGradeCut
public import SymPlGH.Paper.Section17SlotsOntoCut

/-!
# Lemma 17.21 (i) at the fermionic cut: the bijection for every grade and every face label

On the fibre over the pairs at the cut, with grade factors `π_t` of the strand that grade its product with the neutral
index `t₀` and are a scaled coisometry for it (Lemma 17.15(a)), the grades acting on the face labels through `gtr`
(the pair grade support of the factors), and matrix-unit vectors `x_{ipq}(c)` of the algebra of grade zero:

* `cutF_colourWire_bij`: **Lemma 17.21 (i) for the part of grade `γ` of the colour wire between `a` and `γ a`**, for
  every grade `γ` and every face label `a`: the two actions commute and respect adjoints; there is a bijection `ρ` of
  the blocks with `dim Q_{jj'} = [ρ j = j']`; and on the summand `j`, the matrices from `S_{γa,ρ(j)}` to `S_{a,j}`,
  the inner product is `c_j tr(x* y)` for a number `c_j > 0`;
* `cutF_colourWire_bij_halves`: the same, and, when the parity of the strand exchanges the two halves `θ` of the
  Clifford summands, `ρ` carries the two halves of a summand to the two halves of one summand (`ρ ∘ θ = θ ∘ ρ`).

The products of the parts of grades `γ` and `γ⁻¹` reach the units (`cut_units_mem_span_gradeProducts`), so the
hypotheses of `cutF_gradePart_exists_perm` hold at the inverse grade.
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
open SymPlGH.Algebra.Super (gradingOp)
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

variable {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)} {t₀ : Fin D}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ}
  (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd))
    ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd)) ((cutFibreF pd R Mv).unitVec (unitF pd)) x)
  (hch : ∀ b, Function.Injective ((cutFibreF pd R Mv).unitChart x b) ∧
    ∀ v, Φ (gr t₀) b b *ᵥ v = v ↔ ∃ X, (cutFibreF pd R Mv).unitChart x b X = v)
  {mulIdx : Fin D → Fin D → Fin D} (HG : GradeFactorsA _ _ R gr) (hgm : GradedMulR _ _ R gr mulIdx)
  (hl : ∀ h, mulIdx t₀ h = h) (hr : ∀ h, mulIdx h t₀ = h)
  {k : ℂ} (hco : CoisometryFamily _ _ R gr k mulIdx)
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
  {Gl : Type} [CommGroup Gl] [MulAction Gl J₀] {gtr : Fin D → Gl}
  (hgrS : Pl.PairGradeSupport gr gtr) (hgtr : Function.Bijective gtr)
  (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t) (ht₀ : gtr t₀ = 1) (hcomm : ∀ g h, mulIdx g h = mulIdx h g)

set_option hygiene false in
local notation "SL" => gradeUnitsLF (cutF_matrixUnitActsA pd R Mv hx)
  (fun t i p q l r => cutGr_unitL_comm pd R Pl Mv HG hgm hl (cutF_units_mem pd R Pl Mv hch) t i p q l r)

set_option hygiene false in
local notation "SR" => gradeUnitsRF (cutF_matrixUnitActsA pd R Mv hx)
  (fun t i p q l r => cutGr_unitR_comm pd R Pl Mv HG hgm hr (cutF_units_mem pd R Pl Mv hch) t i p q l r)

include hx hch HG hgm hl hr in
/-- **The clauses of Lemma 17.21 (i) for the part of grade `γ` of the colour wire between `l` and `r`**: the two
actions of the algebra of grade zero commute and respect adjoints; a bijection `ρ` of the blocks with
`dim Q_{jj'} = [ρ j = j']`; and on the summand `j`, the matrices from `S_{r,ρ(j)}` to `S_{l,j}`, the inner product
`c_j tr(x* y)` with `c_j > 0`. -/
def ColourWireBij (γ : Fin D) (l r : J₀) : Prop :=
  (∀ s t s' t' v, (SL γ l r).E s t ((SR γ l r).E s' t' v) =
      (SR γ l r).E s' t' ((SL γ l r).E s t v)) ∧
    (SL γ l r).RespectsAdjointsSub ∧ (SR γ l r).RespectsAdjointsSub ∧
    ∃ ρ : Blk ≃ Blk, (∀ j j', finrank ℂ (corner (SL γ l r) (SR γ l r) blkBase blkBase j j') =
        if ρ j = j' then 1 else 0) ∧
      (∀ j, ∃ (qv : gradePartF (fun t l r => Φ (gr t) l r) γ l r) (c : ℝ),
        qv ∈ corner (SL γ l r) (SR γ l r) blkBase blkBase j (ρ j) ∧ 0 < c ∧
        Function.Injective (slotSummandMapSub (SL γ l r) (SR γ l r) j (ρ j) qv) ∧
        (∀ v, (∑ p, (SL γ l r).E (j, p) (j, p) (∑ p', (SR γ l r).E (ρ j, p') (ρ j, p') v) = v) ↔
          ∃ X, slotSummandMapSub (SL γ l r) (SR γ l r) j (ρ j) qv X = v) ∧
        (∀ X Y, star (slotSummandMapSub (SL γ l r) (SR γ l r) j (ρ j) qv X).1 ⬝ᵥ
          (slotSummandMapSub (SL γ l r) (SR γ l r) j (ρ j) qv Y).1 =
            (c : ℂ) * trace (Xᴴ * Y)))

include hx hch HG hgm hl hr in
/-- **The clauses of Lemma 17.21 (i) with the halves of the Clifford summands**: as `ColourWireBij`, and `ρ`
commutes with the exchange `θ` of the two halves of a summand. -/
def ColourWireBijHalves (θ : Blk → Blk) (γ : Fin D) (l r : J₀) : Prop :=
  (∀ s t s' t' v, (SL γ l r).E s t ((SR γ l r).E s' t' v) =
      (SR γ l r).E s' t' ((SL γ l r).E s t v)) ∧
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
            (c : ℂ) * trace (Xᴴ * Y)))

include hgtr htm ht₀ hcomm in
/-- Every grade has an inverse for the multiplication of the indices. -/
theorem exists_inverse_grade (γ : Fin D) : ∃ γ', mulIdx γ γ' = t₀ ∧ mulIdx γ' γ = t₀ := by
  obtain ⟨γ', hγ'⟩ := hgtr.2 (gtr γ)⁻¹
  have h : mulIdx γ γ' = t₀ := hgtr.1 (by rw [htm, hγ', mul_inv_cancel, ht₀])
  exact ⟨γ', h, (hcomm γ' γ).trans h⟩

include hx hch HG hgm hl hr hco T Rf hgrS hgtr htm ht₀ hcomm in
/-- The products of the parts of grades `γ` and `γ'` reach the units, and a bijection `ρ` of the blocks exists for
the part of grade `γ` between `l` and `γ l`. -/
theorem cutF_bij_inputs (γ : Fin D) (l : J₀) :
    ∃ γ', mulIdx γ γ' = t₀ ∧ mulIdx γ' γ = t₀ ∧
      (∀ j, x j 0 0 l ∈ Submodule.span ℂ {w | ∃ (ξ : gradePartF (fun t l r => Φ (gr t) l r) γ l (gtr γ • l))
        (ζ : gradePartF (fun t l r => Φ (gr t) l r) γ' (gtr γ • l) l),
          w = (cutFibreF pd R Mv).vecProd ((cutFibreF pd R Mv).mulFam (mulF pd)) ξ.1 ζ.1}) ∧
      (∀ j, x j 0 0 (gtr γ • l) ∈ Submodule.span ℂ {w | ∃ (ζ : gradePartF (fun t l r => Φ (gr t) l r) γ' (gtr γ • l) l)
        (ξ : gradePartF (fun t l r => Φ (gr t) l r) γ l (gtr γ • l)),
          w = (cutFibreF pd R Mv).vecProd ((cutFibreF pd R Mv).mulFam (mulF pd)) ζ.1 ξ.1}) := by
  obtain ⟨γ', hγ, hγ'⟩ := exists_inverse_grade hgtr htm ht₀ hcomm γ
  obtain ⟨hsl, hsr⟩ := cut_units_mem_span_gradeProducts pd R Pl Mv HG hco T Rf
    (cutF_units_mem pd R Pl Mv hch) hgrS htm ht₀ hcomm γ γ' hγ l
  exact ⟨γ', hγ, hγ', hsl, hsr⟩

include hx hch HG hgm hl hr hco T Rf hgrS hgtr htm ht₀ hcomm in
/-- **Lemma 17.21 (i) at the fermionic cut, for every grade `γ` and every face label `a`**: on the part of grade `γ`
of the colour wire between `a` and `γ a`, the products with the algebra of grade zero on the left and on the right
act by matrix units; the two actions commute and respect adjoints; there is a bijection `ρ` of the blocks such that
the multiplicity space `Q_{jj'}` has dimension `1` for `j' = ρ j` and is zero otherwise; and on the summand `j`, the
matrices `X` from `S_{γa,ρ(j)}` to `S_{a,j}` (carried injectively onto the summand `(j, ρ j)`), the inner product is
`c_j tr(X* Y)` for a number `c_j > 0`. -/
theorem cutF_colourWire_bij (γ : Fin D) (l : J₀) :
    ColourWireBij pd R Pl Mv hx hch HG hgm hl hr γ l (gtr γ • l) := by
  obtain ⟨γ', hγ, hγ', hsl, hsr⟩ := cutF_bij_inputs pd R Pl Mv hx hch HG hgm hl hr hco T Rf hgrS hgtr htm ht₀ hcomm
    γ l
  obtain ⟨ρ, hρ⟩ := cutF_gradePart_exists_perm pd R Pl Mv hch HG hgm hl hr hx γ γ' hγ hγ' l (gtr γ • l) hsl hsr
  refine ⟨gradeUnitsF_comm _ _ _ γ l _, cutGrade_unitsL_adjoint pd R Pl Mv hx hch HG hgm hl γ l _,
    cutGrade_unitsR_adjoint pd R Pl Mv hx hch HG hgm hr γ l _, ρ, hρ, fun j => ?_⟩
  exact summandSub_inner (cutGrade_unitsL_adjoint pd R Pl Mv hx hch HG hgm hl γ l _)
    (cutGrade_unitsR_adjoint pd R Pl Mv hx hch HG hgm hr γ l _) (gradeUnitsF_comm _ _ _ γ l _)
    (by rw [hρ, ite_eq_left rfl])

variable {θ : Blk → Blk}
  (hxθ : ∀ i p q a, gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ x i p q a = x (θ i) p q a)
  (hθ : ∀ i, θ (θ i) = i)

include hx hch HG hgm hl hr hco T Rf hgrS hgtr htm ht₀ hcomm hxθ hθ in
/-- **Lemma 17.21 (i) at the fermionic cut, for every grade `γ` and every face label `a`, with the halves**: as
`cutF_colourWire_bij`, and when the parity of the strand exchanges the two halves `θ` of the Clifford summands of the
units, the bijection `ρ` commutes with `θ`, so it carries the two halves of a summand to the two halves of one
summand. -/
theorem cutF_colourWire_bij_halves (γ : Fin D) (l : J₀) :
    ColourWireBijHalves pd R Pl Mv hx hch HG hgm hl hr θ γ l (gtr γ • l) := by
  obtain ⟨γ', hγ, hγ', hsl, hsr⟩ := cutF_bij_inputs pd R Pl Mv hx hch HG hgm hl hr hco T Rf hgrS hgtr htm ht₀ hcomm
    γ l
  exact cutF_colourWire_grade pd R Pl Mv hx hch HG hgm hl hr hxθ hθ γ γ' hγ hγ' l (gtr γ • l) hsl hsr

end SymPlGH.Paper.Section17
