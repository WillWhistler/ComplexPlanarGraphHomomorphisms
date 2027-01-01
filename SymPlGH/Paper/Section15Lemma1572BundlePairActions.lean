module

public import SymPlGH.Paper.Section15Lemma1572AdjoinedProjection
public import SymPlGH.Paper.Section15StepsBundlesEqualLabelsLemma
public import SymPlGH.Paper.Section15BundlesJointFamily
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairRelations
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightRelations
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairFrame
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairNew
public import SymPlGH.Evaluation.Odd.Fine.OldOpeningReindex
public import SymPlGH.Paper.Section15BundlesHostStrings

/-!
# Lemma 15.72(iii): the pair of a bundle acts on the bundle through its relative unit

At the bundles with products and units of Lemma 15.67, opened as their pair of points beside their string of legs
through the normalized realisation embedding `ν^{-1/2} ρ` (Lemma 15.57), the relative unit of a bundle is the map
`a = f̲ u_∅ : 𝒪 → X̲` of Lemma 15.58, read on the points of the pair (`bundleRel`). The two multiplications by
`a(α)` are the two actions of `α` on the bundle (Lemma 15.58(vi)), and the realisation carries these to the
multiplications by `α` on the pair, from the right through the passage of the pair through the string of legs
(Lemma 15.46); the codes of the coarse label wires pass `a` as they pass the pair (Lemma 15.58(v)).

* `bundleRel`: **the relative unit of a bundle**;
* `wordCar_legWord`: the carrier of the cell word of a string of legs is the carrier of the
  string, read on the coordinates of the word;
* `bundleRel_relLeftOn`: **the left multiplication rule** (`RelLeftOn`) at every bundle;
* `bundleRel_relRightOn`: **the right multiplication rule** (`RelRightOn`) at every bundle;
* `bundleRel_relMix`: **the coarse label wires pass the image of the pair as they pass the pair** (`RelMix`);
* `bundleRel_proj`: the image of the relative unit lies in the code.

Paper: Lemma 15.72(iii) (the realisable central projections); Lemmas 15.46, 15.57, 15.58, 15.67; Lemma 15.13.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Codes.FrameChain SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Record
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_adj ofEquiv_mul mul_ofEquiv)
open SymPlGH.Evaluation.Odd.Opened (cableBlocks)
open SymPlGH.CopyPartition (reindexCarrierPassage)
open SymPlGH.Paper.Section15 (tupCarrier tupCarrier_pass)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The carrier of the cell word of a string of legs -/

section Reindex

variable {F : CodeFamily Bool} {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

end Reindex

section Bundles

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

/-- **The carrier of the cell word of a string of legs** is the carrier of the string, read on the coordinates of the
word. -/
theorem wordCar_legWord : ∀ T : List Bool,
    Fine.wordCar (bundleLetterCarrier M) (legWord T) = ((shoreKindCharts M).strCarrier T).ofEquiv (legWordEquiv q T)
  | [] => (Carrier.unitC_ofEquiv_refl (F := shoreFamily M)).symm
  | b :: T => by
    change ((shoreKindCharts M).legCarrier b).tensor (Fine.wordCar (bundleLetterCarrier M) (legWord T)) =
      (((shoreKindCharts M).legCarrier b).tensor ((shoreKindCharts M).strCarrier T)).ofEquiv
        ((Equiv.refl (Fin q)).prodCongr (legWordEquiv q T))
    rw [wordCar_legWord T, ← Carrier.ofEquiv_tensor]
    congr 1

/-- **The relative unit of a bundle**: the map `a = f̲ u_∅ : 𝒪 → X̲` of Lemma 15.58, read on the points of the
pair. -/
def bundleRel (t : ι) :
    Matrix ((bundleFamily lxfer W).code t).H ((shoreFamily M).X false × (shoreFamily M).X true) ℂ :=
  ((W t).fl * unitBundleLift M xfer roots conj keep positive d hpc).submatrix id (pairTupEquiv' (shoreFamily M)).symm

/-- The point of the pair at `p`, on the tuples. -/
abbrev pairInd (p : (shoreFamily M).X false × (shoreFamily M).X true) : (shoreFamily M).Tup bundleSort → ℂ :=
  fun x => if pairTupEquiv' (shoreFamily M) x = p then 1 else 0

theorem bundleRel_col (t : ι) (p : (shoreFamily M).X false × (shoreFamily M).X true) :
    (fun h => bundleRel M xfer roots conj keep positive d lxfer W t h p) =
      ((W t).fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ pairInd M p := by
  have e : pairInd M p = Pi.single ((pairTupEquiv' (shoreFamily M)).symm p) 1 := by
    funext x
    simp only [pairInd, Pi.single_apply, Equiv.eq_symm_apply]
  rw [e, Matrix.mulVec_single_one]
  rfl

/-- **The image of the relative unit lies in the code** (the projection of a bundle code is `1`). -/
theorem bundleRel_proj (t : ι) :
    ((bundleFamily lxfer W).code t).P * bundleRel M xfer roots conj keep positive d lxfer W t =
      bundleRel M xfer roots conj keep positive d lxfer W t :=
  Matrix.one_mul _

/-- **The two multiplications by `a(α)` are the two actions of `α`** (Lemma 15.58(vi)), from the unit laws of the
bundled code. -/
theorem bundle_unitMap_actions (t : ι) (α : (shoreFamily M).Tup bundleSort → ℂ) (x : (W t).B.L → ℂ) :
    ((W t).ml * (W t).Uᴴ) *ᵥ
        (fun p => (((W t).fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 * x p.2) =
      (W t).B.base.Λ.bim.l α *ᵥ x ∧
    ((W t).ml * (W t).Uᴴ) *ᵥ
        (fun p => x p.1 * (((W t).fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.2) =
      (W t).B.base.Λ.bim.r α *ᵥ x := by
  have hu0 : IsLiftedVector (unitBundle M xfer roots conj keep positive d hpc).base
      ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => 1)
      (unitBundleLift M xfer roots conj keep positive d hpc) :=
    (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  rw [unitRange_incl_ones M xfer roots conj keep positive d hpc] at hu0
  have hul := liftedVector_of_lift (W t).hfl hu0
  have hL0 := (W t).supp.leftUnit
  have hR0 := (W t).supp.rightUnit
  have hLx : ∀ y : (W t).B.L → ℂ, ((W t).ml * (W t).Uᴴ) *ᵥ
      (fun p => (((W t).fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
        (shoreFamily M).frameUnit bundleSort) p.1 * y p.2) = y := by
    intro y
    rw [← insertLeftUnit_mulVec_vec, Matrix.mulVec_mulVec]
    exact (congrArg (fun A => A *ᵥ y) hL0).trans (Matrix.one_mulVec y)
  have hRx : ∀ y : (W t).B.L → ℂ, ((W t).ml * (W t).Uᴴ) *ᵥ
      (fun p => y p.1 * (((W t).fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
        (shoreFamily M).frameUnit bundleSort) p.2) = y := by
    intro y
    rw [← insertRightUnit_mulVec_vec, Matrix.mulVec_mulVec]
    exact (congrArg (fun A => A *ᵥ y) hR0).trans (Matrix.one_mulVec y)
  exact unitMap_actions (W t).ml (W t).U (productLift_adj_left (W t).hU) (productLift_adj_right (W t).hU)
    (fun η => (W t).hml.1 η) _ hul.1 hLx hRx α x

/-- **The left multiplication by the image of a point of the pair is the left action of the point.** -/
theorem bundleRel_leftAction (t : ι) (p : (shoreFamily M).X false × (shoreFamily M).X true) :
    frobeniusLeftAction ((bundleFamily lxfer W).code t).m
        (Matrix.of fun h (_ : Unit) => bundleRel M xfer roots conj keep positive d lxfer W t h p) =
      (show Matrix ((bundleFamily lxfer W).code t).H ((bundleFamily lxfer W).code t).H ℂ from
        (W t).B.base.Λ.bim.l (pairInd M p)) := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have e := (bundle_unitMap_actions M xfer roots conj keep positive d W t (pairInd M p) (Pi.single j 1)).1
  rw [← bundleRel_col M xfer roots conj keep positive d lxfer W t p] at e
  rw [frobeniusLeftAction, ← Matrix.mulVec_mulVec, insertLeftUnit_mulVec_vec]
  exact e

/-- **The right multiplication by the image of a point of the pair is the right action of the point.** -/
theorem bundleRel_rightAction (t : ι) (p : (shoreFamily M).X false × (shoreFamily M).X true) :
    frobeniusRightAction ((bundleFamily lxfer W).code t).m
        (Matrix.of fun h (_ : Unit) => bundleRel M xfer roots conj keep positive d lxfer W t h p) =
      (show Matrix ((bundleFamily lxfer W).code t).H ((bundleFamily lxfer W).code t).H ℂ from
        (W t).B.base.Λ.bim.r (pairInd M p)) := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have e := (bundle_unitMap_actions M xfer roots conj keep positive d W t (pairInd M p) (Pi.single j 1)).2
  rw [← bundleRel_col M xfer roots conj keep positive d lxfer W t p] at e
  rw [frobeniusRightAction, ← Matrix.mulVec_mulVec, insertRightUnit_mulVec_vec]
  exact e

/-- The realisation of a bundle carries its two actions to those on its string (Lemma 15.46). -/
theorem bundleEmb_actions (t : ι) (η : (shoreFamily M).Tup bundleSort → ℂ) :
    bundleEmb M xfer roots conj keep positive d lxfer W t *
        (show Matrix ((bundleFamily lxfer W).code t).H ((bundleFamily lxfer W).code t).H ℂ from
          (W t).B.base.Λ.bim.l η) =
        adjLeft (shoreFamily M) bundleSort η * bundleEmb M xfer roots conj keep positive d lxfer W t ∧
      bundleEmb M xfer roots conj keep positive d lxfer W t *
        (show Matrix ((bundleFamily lxfer W).code t).H ((bundleFamily lxfer W).code t).H ℂ from
          (W t).B.base.Λ.bim.r η) =
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier (bundleLegs M xfer roots conj keep positive d W t)) η *
          bundleEmb M xfer roots conj keep positive d lxfer W t := by
  obtain ⟨⟨-, -, hact, -⟩, -⟩ := longer_baseRealisation M xfer roots conj keep positive d (s := bundleSort) hpc
    (W t).B.X (W t).B.i (W t).B.hi (W t).B.hii
  obtain ⟨h1, h2⟩ := hact η
  unfold bundleEmb
  exact ⟨by rw [Matrix.smul_mul, Matrix.mul_smul, h1], by rw [Matrix.smul_mul, Matrix.mul_smul, h2]⟩

/-- **The left multiplication rule at every bundle** (`RelLeftOn`). -/
theorem bundleRel_relLeftOn (B : ι → Prop) :
    RelLeftOn (shoreFamily M) (bundleFamily lxfer W) (bundleEmb M xfer roots conj keep positive d lxfer W)
      (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W)
      (bundleRel M xfer roots conj keep positive d lxfer W) B := by
  intro t _ p
  rw [bundleRel_leftAction, (bundleEmb_actions M xfer roots conj keep positive d lxfer W t (pairInd M p)).1]
  rw [show ((bundleFamily lxfer W).code t).P = 1 from rfl, Matrix.mul_one, ofEquiv_adj, ofEquiv_mul, mul_ofEquiv, Equiv.symm_symm]
  congr 1
  ext ⟨x, s⟩ ⟨x', s'⟩
  simp only [submatrix_apply, id, bundleCellEquiv, Equiv.prodCongr_apply, Prod.map_apply, kroneckerMap_apply,
    adjLeft, listLeft, pairLeftMul, Equiv.symm_apply_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

/-- **The right multiplication rule at every bundle** (`RelRightOn`). -/
theorem bundleRel_relRightOn (B : ι → Prop) :
    RelRightOn (shoreFamily M) (bundleFamily lxfer W) (bundleLetterCarrier M)
      (bundleEmb M xfer roots conj keep positive d lxfer W)
      (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W)
      (bundleRel M xfer roots conj keep positive d lxfer W) B := by
  intro t _ p
  rw [bundleRel_rightAction, (bundleEmb_actions M xfer roots conj keep positive d lxfer W t (pairInd M p)).2]
  rw [show ((bundleFamily lxfer W).code t).P = 1 from rfl, Matrix.mul_one, ofEquiv_adj, ofEquiv_mul, mul_ofEquiv, Equiv.symm_symm]
  congr 1
  set T := bundleLegs M xfer roots conj keep positive d W t
  set e := pairTupEquiv' (shoreFamily M)
  set l := legWordEquiv q T
  have hw : Fine.wordCar (bundleLetterCarrier M) (bundleCellWord M xfer roots conj keep positive d W t) =
      ((shoreKindCharts M).strCarrier T).ofEquiv l := wordCar_legWord M T
  have hs : slotPairPass (Fine.wordCar (bundleLetterCarrier M) (bundleCellWord M xfer roots conj keep positive d W t)) =
      ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort).submatrix
        (l.prodCongr e.symm) (e.symm.prodCongr l) := by
    rw [hw, slotPairPass_eq_framePassage, framePassage_ofEquiv, submatrix_submatrix]
    rfl
  have h1 : (1 : Matrix (Fine.wordTy (fun _ : Bool => Fin q) (bundleCellWord M xfer roots conj keep positive d W t))
      (Fine.wordTy (fun _ : Bool => Fin q) (bundleCellWord M xfer roots conj keep positive d W t)) ℂ) ⊗ₖ
        pairRightMul (shoreFamily M) p =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ listRight (shoreFamily M) bundleSort (pairInd M p)).submatrix
        (l.prodCongr e.symm) (l.prodCongr e.symm) := by
    ext ⟨w, x⟩ ⟨w', x'⟩
    simp only [submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, kroneckerMap_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq, pairRightMul, listRight]
    rfl
  have hg : (⇑(e.symm.prodCongr l) ∘ ⇑(bundleCellEquiv M xfer roots conj keep positive d W t)) = id := by
    funext ⟨x, s⟩
    simp only [Function.comp_apply, bundleCellEquiv, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply,
      l, e, id]
    exact Prod.ext rfl ((legWordEquiv q _).apply_symm_apply s)
  rw [hs, h1, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, adjRight_eq_conj]
  simp only [submatrix_submatrix, Function.comp_id]
  rw [hg, submatrix_id_id]

/-- **The codes of the coarse label wires pass the image of the pair as they pass the pair** (`RelMix`). -/
theorem bundleRel_relMix :
    RelMix (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W)
      (bundleRel M xfer roots conj keep positive d lxfer W) := by
  intro s t
  set e := pairTupEquiv' (shoreFamily M)
  set a := (W t).fl * unitBundleLift M xfer roots conj keep positive d hpc
  have hh := (matrixCarrierNaturality_iff_block _ _ _).mpr
    (bundleUnitMap_hom M xfer roots conj keep positive d lxfer (W t) s)
  have hp := ((bundleCodeCarrier M xfer roots conj keep positive d (W t).B).unitary s)
  have hS := ((tupCarrier (shoreFamily M) bundleSort).unitary s)
  have k := natural_adj_of_carried _ _ a hh hp.1 hS.2
  have hc : codePassPair (shoreFamily M) s =
      ((tupCarrier (shoreFamily M) bundleSort).pass s).submatrix
        (e.symm.prodCongr (Equiv.refl ((shoreFamily M).toFrob.code s).H))
        ((Equiv.refl ((shoreFamily M).toFrob.code s).H).prodCongr e.symm) := by
    rw [tupCarrier_pass, codePassPair,
      show successiveCablePassage ((shoreFamily M).cross false s) ((shoreFamily M).cross true s) =
        slotPairPass ((shoreFamily M).lineCarrier s) from rfl,
      slotPairPass_eq_framePassage, conjTranspose_submatrix]
    rfl
  have e1 : bundleRel M xfer roots conj keep positive d lxfer W t ⊗ₖ
      (1 : Matrix ((shoreFamily M).toFrob.code s).H ((shoreFamily M).toFrob.code s).H ℂ) =
      (a ⊗ₖ (1 : Matrix ((shoreFamily M).toFrob.code s).H ((shoreFamily M).toFrob.code s).H ℂ)).submatrix id
        (e.symm.prodCongr (Equiv.refl _)) := by
    ext ⟨h, x⟩ ⟨p, x'⟩
    rfl
  have e2 : (1 : Matrix ((shoreFamily M).toFrob.code s).H ((shoreFamily M).toFrob.code s).H ℂ) ⊗ₖ
      bundleRel M xfer roots conj keep positive d lxfer W t =
      ((1 : Matrix ((shoreFamily M).toFrob.code s).H ((shoreFamily M).toFrob.code s).H ℂ) ⊗ₖ a).submatrix id
        ((Equiv.refl _).prodCongr e.symm) := by
    ext ⟨x, h⟩ ⟨x', p⟩
    rfl
  rw [e1, e2, hc, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, mul_submatrix_cols]
  exact congrArg (fun Z => Z.submatrix id (e.symm.prodCongr (Equiv.refl _))) k

end Bundles

end SymPlGH.Paper.Section15Steps
