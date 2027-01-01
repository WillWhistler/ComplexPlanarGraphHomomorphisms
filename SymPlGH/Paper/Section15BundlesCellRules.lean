module

public import SymPlGH.Paper.Section15BundlesHostNatural
public import SymPlGH.Paper.Section15Lemma1572BundlePairCrossings
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyBundle

/-!
# The rule inputs of the bent cells at the bundles (Lemmas 15.16, 15.17 and 15.67)

At the cell of a support pair, the bundles of Lemma 15.67 are read on words over the alphabet of the cell: the cell
word of a bundle is the word of the letters `W`, `Wᵛ` of its string of legs (`bundleSw`; the leg `V` is the letter
`W`, the leg `Vᵛ` the letter `Wᵛ`), and its opened coordinates are its pair of points beside the base word of the
cell word (`bundleCoords`), through the normalized realisation embedding `ν^{-1/2} ρ` (Lemma 15.57).

* `bundleSwEquiv`, `wordCar_bundleSw`: the coordinates and the carrier of the base word of the cell word of a bundle
  are those of the word of its string of legs;
* `bundleCell_carrier_cell`: the codes pass the opened coordinates of a bundle as they pass its pair beside its
  string;
* `bundleCells_relLeftOn`, `bundleCells_relMix`, `bundleCells_relCross`, `bundleCells_relMixOpened`: the relations
  of the relative units of the bundles (Lemma 15.72(iii)) in the coordinates of the cell.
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

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Codes.FrameChain
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)
open SymPlGH.Paper.Section15 (tupCarrier tupCarrier_pass)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Lists of equal strings -/

/-- **The coordinates of a string of legs along an equality of strings.** -/
def strCastEquiv (q : ℕ) {T T' : List Bool} (h : T = T') : strType q T ≃ strType q T' :=
  Equiv.cast (congrArg (strType q) h)

theorem map_not_not : ∀ l : List Bool, (l.map not).map not = l
  | [] => rfl
  | b :: l => by cases b <;> exact congrArg _ (map_not_not l)

/-- A map conjugated by a permutation matrix is the map read on the permuted coordinates. -/
theorem ofEquiv_conj {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z] (e : I ≃ Z)
    (M : Matrix Z Z ℂ) : (ofEquiv e)ᴴ * M * ofEquiv e = M.submatrix e e := by
  rw [SymPlGH.OrderedCoordinateMatrix.ofEquiv_adj, SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul,
    SymPlGH.OrderedCoordinateMatrix.mul_ofEquiv, submatrix_submatrix, Equiv.symm_symm]
  rfl

/-- A map beside the identity, conjugated by a permutation of the second factor, is unchanged. -/
theorem ofEquiv_conj_kron_one {I A B B' : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] (e : I ≃ A × B) (φ : B ≃ B') (X : Matrix A A ℂ) :
    (ofEquiv (e.trans ((Equiv.refl A).prodCongr φ)))ᴴ * (X ⊗ₖ (1 : Matrix B' B' ℂ)) *
        ofEquiv (e.trans ((Equiv.refl A).prodCongr φ)) =
      (ofEquiv e)ᴴ * (X ⊗ₖ (1 : Matrix B B ℂ)) * ofEquiv e := by
  rw [ofEquiv_conj, ofEquiv_conj]
  ext i j
  simp only [submatrix_apply, Equiv.trans_apply]
  generalize e i = x
  generalize e j = y
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  simp [kroneckerMap_apply, Matrix.one_apply, φ.injective.eq_iff]

section Bundles

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.M.X.palette.rightOrder}
  (xfer : FineToLocal D period Y.M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData Y.M.X S.charts.right S.charts.left)
  {pc : (shoreFamily Y.M).Tup bundleSort → ℂ} {hpc : IsPlace Y.M bundleSort pc}
  (lxfer : LocalToFine D period Y.M.X hl hr)
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := Y.M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

open scoped RNatCell.Notation.YB RNatCell.Notation.LObjY RNatCell.Notation.AlphY RNatCell.Notation.PcY
  RNatCell.Notation.CBaseY

/-- **The cell word of a bundle**: the word of the letters `W`, `Wᵛ` of its string of legs (`W` for `V`, `Wᵛ` for
`Vᵛ`). -/
abbrev bundleSw (t : ι) : Detectors.Alpha.AWords (LObjY) :=
  RNatCell.wireListWord Y ((bundleLegs Y.M xfer roots conj keep positive d W t).map not)

/-- The string of legs of the cell word of a bundle is the string of the bundle. -/
theorem bundleSw_legs (t : ι) :
    cellLegs ((AlphY).rword (bundleSw Y xfer roots conj keep positive d W t)) =
      bundleLegs Y.M xfer roots conj keep positive d W t := by
  rw [RNatCell.rword_wireListWord]
  exact map_not_not _

/-- **The coordinates of the word of the string of legs of a bundle are those of the base word of its cell word.** -/
def bundleSwEquiv (t : ι) :
    Fine.wordTy (fun _ : Bool => Fin q) (bundleCellWord Y.M xfer roots conj keep positive d W t) ≃
      Fine.wordTy (YB) ((CBaseY) (bundleSw Y xfer roots conj keep positive d W t)) :=
  (legWordEquiv q _).trans ((strCastEquiv q (bundleSw_legs Y xfer roots conj keep positive d W t).symm).trans
    (cellBaseStrEquiv Y (bundleSw Y xfer roots conj keep positive d W t)))

/-- **The opened coordinates of a bundle in the cell**: its pair of points beside the base word of its cell word. -/
def bundleCoords (t : ι) :
    BundleAmb Y.M xfer roots conj keep positive d W t ≃
      (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (bundleSw Y xfer roots conj keep positive d W t)) :=
  (bundleCellEquiv Y.M xfer roots conj keep positive d W t).trans
    ((Equiv.refl _).prodCongr (bundleSwEquiv Y xfer roots conj keep positive d W t))

theorem strCarrier_ofEquiv_cast {T T' : List Bool} (h : T = T') :
    ((shoreKindCharts Y.M).strCarrier T').ofEquiv (strCastEquiv q h) = (shoreKindCharts Y.M).strCarrier T := by
  subst h
  exact SymPlGH.Evaluation.Odd.Record.Carrier.ofEquiv_refl _

/-- **The carrier of the base word of the cell word of a bundle is the carrier of the word of its string of legs.** -/
theorem wordCar_bundleSw (t : ι) :
    (Fine.wordCar (PcY) ((CBaseY) (bundleSw Y xfer roots conj keep positive d W t))).ofEquiv
        (bundleSwEquiv Y xfer roots conj keep positive d W t) =
      Fine.wordCar (bundleLetterCarrier Y.M) (bundleCellWord Y.M xfer roots conj keep positive d W t) := by
  rw [bundleSwEquiv, SymPlGH.Evaluation.Odd.Record.Carrier.ofEquiv_trans, SymPlGH.Evaluation.Odd.Record.Carrier.ofEquiv_trans]
  erw [wordCar_ofEquiv_cellBase Y (bundleSw Y xfer roots conj keep positive d W t)]
  rw [strCarrier_ofEquiv_cast, wordCar_legWord]

/-- **The codes pass the opened coordinates of a bundle in the cell as they pass its pair beside its string.** -/
theorem bundleCell_carrier_cell (t : ι) :
    (pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (bundleSw Y xfer roots conj keep positive d W t))) =
      (bundleAmbCarrier Y.M xfer roots conj keep positive d W t).ofEquiv
        (bundleCoords Y xfer roots conj keep positive d W t).symm := by
  have h := bundleCell_carrier Y.M xfer roots conj keep positive d W t
  rw [← wordCar_bundleSw Y xfer roots conj keep positive d W t] at h
  have e : (pairCarrier S.outer).tensor
      ((Fine.wordCar (PcY) ((CBaseY) (bundleSw Y xfer roots conj keep positive d W t))).ofEquiv
        (bundleSwEquiv Y xfer roots conj keep positive d W t)) =
      ((pairCarrier S.outer).tensor
        (Fine.wordCar (PcY) ((CBaseY) (bundleSw Y xfer roots conj keep positive d W t)))).ofEquiv
        ((Equiv.refl _).prodCongr (bundleSwEquiv Y xfer roots conj keep positive d W t)) := by
    rw [← Fine.Carrier.ofEquiv_tensor, SymPlGH.Evaluation.Odd.Record.Carrier.ofEquiv_refl]
  erw [e] at h
  rw [bundleCoords, Equiv.symm_trans, SymPlGH.Evaluation.Odd.Record.Carrier.ofEquiv_trans, ← h,
    ← SymPlGH.Evaluation.Odd.Record.Carrier.ofEquiv_trans, Equiv.symm_trans_self,
    SymPlGH.Evaluation.Odd.Record.Carrier.ofEquiv_refl]

/-- **The passage of an old code through the opened coordinates of a bundle in the cell** is its passage through
the pair beside the string. -/
theorem codePassOpened_cell (t : ι) (s : Bool) :
    (codePassOpened S.outer (PcY) s ((CBaseY) (bundleSw Y xfer roots conj keep positive d W t))).submatrix
        (Prod.map (bundleCoords Y xfer roots conj keep positive d W t) id)
        (Prod.map id (bundleCoords Y xfer roots conj keep positive d W t)) =
      (bundleAmbCarrier Y.M xfer roots conj keep positive d W t).pass s := by
  have h := congrArg (fun X => X.pass s) (bundleCell_carrier_cell Y xfer roots conj keep positive d W t)
  rw [codePassOpened, ← pairCarrier_pass, ← CodeFamily.Carrier.tensor_pass]
  erw [h]
  rw [CodeFamily.Carrier.ofEquiv_pass, reindexCarrierPassage, submatrix_submatrix]
  ext ⟨⟨x, w⟩, c⟩ ⟨c', ⟨x', w'⟩⟩
  simp only [submatrix_apply, Function.comp_apply, Prod.map_apply, Equiv.prodCongr_apply, Equiv.refl_apply, id,
    Equiv.symm_apply_apply]

/-- **The opened passage of a pair through the opened word of a bundle in the cell** is the passage of the tuples
through its pair and its string. -/
theorem openedPassPair_cell (t : ι) :
    ((openedPassPair S.outer (PcY) ((CBaseY) (bundleSw Y xfer roots conj keep positive d W t))).submatrix
        (Prod.map id (bundleCoords Y xfer roots conj keep positive d W t))
        (Prod.map (bundleCoords Y xfer roots conj keep positive d W t) id))ᴴ =
      ((shoreFamily Y.M).framePassage (bundleAmbCarrier Y.M xfer roots conj keep positive d W t) bundleSort).submatrix
        ((Equiv.refl _).prodCongr (pairTupEquiv' (shoreFamily Y.M)).symm)
        ((pairTupEquiv' (shoreFamily Y.M)).symm.prodCongr (Equiv.refl _)) := by
  have hO : (openedPassPair S.outer (PcY) ((CBaseY) (bundleSw Y xfer roots conj keep positive d W t)))ᴴ =
      slotPairPass ((pairCarrier S.outer).tensor
        (Fine.wordCar (PcY) ((CBaseY) (bundleSw Y xfer roots conj keep positive d W t)))) := by
    rw [openedPassPair, slotPairPass_tensor, slotPairPass_pairCarrier, successiveCarrierPassage]
    erw [pairPassPair_shore_adj (M := Y.M)]
  rw [conjTranspose_submatrix, hO]
  erw [bundleCell_carrier_cell Y xfer roots conj keep positive d W t]
  rw [slotPairPass_eq_framePassage, framePassage_ofEquiv, submatrix_submatrix, submatrix_submatrix]
  ext ⟨i, p⟩ ⟨p', i'⟩
  simp only [submatrix_apply, Function.comp_apply, Prod.map_apply, Equiv.prodCongr_apply, Equiv.refl_apply, id,
    Equiv.symm_apply_apply, Equiv.prodCongr_symm, Equiv.symm_symm]

/-- **An old code passing a bundle passes, in the coordinates of the cell, the pair and then the cell word**
(`RelMixOpened`). -/
theorem bundleCells_relMixOpened :
    RelMixOpened S.outer (bundleFamily lxfer W) (bundleMixed lxfer W) (PcY)
      (bundleEmb Y.M xfer roots conj keep positive d lxfer W)
      (fun t => (CBaseY) (bundleSw Y xfer roots conj keep positive d W t))
      (bundleCoords Y xfer roots conj keep positive d W) := by
  intro s t
  have h := bundleRel_relMixOpened Y.M xfer roots conj keep positive d lxfer W s t
  rw [codePassOpened_bundle] at h
  erw [codePassOpened_cell Y xfer roots conj keep positive d W t s]
  exact h

/-- **The image of the pair passing a bundle is, in the coordinates of the cell, the pair passing its opened word**
(`RelCross`). -/
theorem bundleCells_relCross :
    RelCross S.outer (bundleFamily lxfer W) (PcY) (bundleEmb Y.M xfer roots conj keep positive d lxfer W)
      (fun t => (CBaseY) (bundleSw Y xfer roots conj keep positive d W t))
      (bundleCoords Y xfer roots conj keep positive d W) (bundleRel Y.M xfer roots conj keep positive d lxfer W) := by
  intro t' t
  have h := bundleRel_relCross Y.M xfer roots conj keep positive d lxfer W t' t
  rw [openedPassPair_bundle] at h
  erw [openedPassPair_cell Y xfer roots conj keep positive d W t']
  exact h

/-- **The left multiplication rule at every bundle, in the coordinates of the cell** (`RelLeftOn`). -/
theorem bundleCells_relLeftOn (B : ι → Prop) :
    RelLeftOn S.outer (bundleFamily lxfer W) (bundleEmb Y.M xfer roots conj keep positive d lxfer W)
      (fun t => (CBaseY) (bundleSw Y xfer roots conj keep positive d W t))
      (bundleCoords Y xfer roots conj keep positive d W) (bundleRel Y.M xfer roots conj keep positive d lxfer W) B := by
  intro t hB p
  have h := bundleRel_relLeftOn Y.M xfer roots conj keep positive d lxfer W B t hB p
  rw [h]
  congr 2
  exact (ofEquiv_conj_kron_one _ _ _).symm

/-- **The codes of the coarse label wires pass the image of the pair as they pass the pair** (`RelMix`). -/
theorem bundleCells_relMix :
    RelMix S.outer (bundleFamily lxfer W) (bundleMixed lxfer W) (bundleRel Y.M xfer roots conj keep positive d lxfer W) :=
  bundleRel_relMix Y.M xfer roots conj keep positive d lxfer W

/-- **The normalized realisation embedding of a bundle is an isometry.** -/
theorem bundleCells_emb_iso (t : ι) :
    (bundleEmb Y.M xfer roots conj keep positive d lxfer W t)ᴴ * bundleEmb Y.M xfer roots conj keep positive d lxfer W t
      = 1 :=
  bundleEmb_iso Y.M xfer roots conj keep positive d lxfer W t

include lxfer in
/-- **The relative unit of a bundle carries the passage of the coarse numbers through a string of legs to the passage
of the bundle through it** (Lemma 15.58): `R̲_{X,T} (a ⊗ 1) = (1 ⊗ a) c_T`. -/
theorem bundlePassB_unitMap (t : ι) (T : List Bool) :
    bundlePassB Y.M xfer roots conj keep positive d (W t).B T *
        (bundleUnitL Y.M xfer roots conj keep positive d W t ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ bundleUnitL Y.M xfer roots conj keep positive d W t) *
        (shoreFamily Y.M).framePassage ((shoreKindCharts Y.M).strCarrier T) bundleSort := by
  refine matrix_ext_prodVec fun α y => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prod, Matrix.one_mulVec]
  exact (bundleUnit_passes_smul Y.M xfer roots conj keep positive d hpc lxfer (W t).B (W t).B (W t).hu (W t).fl
    (W t).hfl).1 T α y

/-- The carrier of a leg is the carrier of its one-letter string. -/
theorem legCarrier_eq_single (b : Bool) :
    (shoreKindCharts Y.M).legCarrier b = ((shoreKindCharts Y.M).strCarrier [b]).ofEquiv (legEquiv b) :=
  CodeFamily.Carrier.ext_pass (funext fun s => (strCarrier_single_pass Y.M b s).symm)

/-- **The relative unit of a bundle passes a leg as the pair passes it** (Lemma 15.58, at one leg): the passage of the
bundle through the leg after `a` is `a` after the passage of the pair through the leg. -/
theorem bundleLegOne_relNatural (b : Bool) (t : ι) :
    MatrixPassNatural (slotPairPass ((shoreKindCharts Y.M).legCarrier b)) ((bundleLegOne Y.M lxfer W b).pass t)
      (bundleRel Y.M xfer roots conj keep positive d lxfer W t) := by
  have hP := bundlePassB_unitMap Y xfer roots conj keep positive d lxfer W t [b]
  set a := bundleUnitL Y.M xfer roots conj keep positive d W t
  set e := pairTupEquiv' (shoreFamily Y.M)
  set ℓ := legEquiv (q := q) b
  have hs : slotPairPass ((shoreKindCharts Y.M).legCarrier b) =
      ((shoreFamily Y.M).framePassage ((shoreKindCharts Y.M).strCarrier [b]) bundleSort).submatrix
        (ℓ.prodCongr e.symm) (e.symm.prodCongr ℓ) := by
    rw [legCarrier_eq_single, slotPairPass_eq_framePassage, framePassage_ofEquiv, submatrix_submatrix]
    rfl
  have h1 : bundleRel Y.M xfer roots conj keep positive d lxfer W t ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ) =
      (a ⊗ₖ (1 : Matrix (strType q [b]) (strType q [b]) ℂ)).submatrix ((Equiv.refl _).prodCongr ℓ)
        (e.symm.prodCongr ℓ) := by
    ext ⟨h, y⟩ ⟨p, y'⟩
    simp only [submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, kroneckerMap_apply,
      Matrix.one_apply, ℓ.injective.eq_iff]
    rfl
  have h2 : (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ bundleRel Y.M xfer roots conj keep positive d lxfer W t =
      ((1 : Matrix (strType q [b]) (strType q [b]) ℂ) ⊗ₖ a).submatrix (ℓ.prodCongr (Equiv.refl _))
        (ℓ.prodCongr e.symm) := by
    ext ⟨y, h⟩ ⟨y', p⟩
    simp only [submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, kroneckerMap_apply,
      Matrix.one_apply, ℓ.injective.eq_iff]
    rfl
  have hL : (bundleLegOne Y.M lxfer W b).pass t =
      (bundlePassB Y.M xfer roots conj keep positive d (W t).B [b]).submatrix (ℓ.prodCongr (Equiv.refl _))
        ((Equiv.refl _).prodCongr ℓ) := rfl
  unfold MatrixPassNatural
  rw [hs, h1, h2, hL, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hP]

end Bundles

/-! ### Passages compressed to the opened coordinates -/

/-- **A passage compressed along an isometry**: `(1 ⊗ ι) G (ι^* ⊗ 1)`. -/
abbrev compressedPass {Yt U V : Type} [Fintype Yt] [DecidableEq Yt] [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] (G : Matrix (Yt × U) (U × Yt) ℂ) (ι : Matrix V U ℂ) : Matrix (Yt × V) (V × Yt) ℂ :=
  ((1 : Matrix Yt Yt ℂ) ⊗ₖ ι) * G * (ιᴴ ⊗ₖ (1 : Matrix Yt Yt ℂ))

/-- **A passage compressed along an isometry is natural for it**: `Q = (1 ⊗ ι) G (ι^* ⊗ 1)` with `ι^* ι = 1` gives
`Q (ι ⊗ 1) = (1 ⊗ ι) G`. -/
theorem passNatural_compress {Yt U V : Type} [Fintype Yt] [DecidableEq Yt] [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] (G : Matrix (Yt × U) (U × Yt) ℂ) (ι : Matrix V U ℂ) (h : ιᴴ * ι = 1) :
    MatrixPassNatural G (compressedPass G ι) ι := by
  unfold MatrixPassNatural
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, h, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.mul_one]

section Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.M.X.palette.rightOrder}
  (xfer : FineToLocal D period Y.M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData Y.M.X S.charts.right S.charts.left)
  {pc : (shoreFamily Y.M).Tup bundleSort → ℂ} (hpc : IsPlace Y.M bundleSort pc)
  (lxfer : LocalToFine D period Y.M.X hl hr) (hper : 2 < period)

open scoped RNatCell.Notation.YB RNatCell.Notation.LObjY RNatCell.Notation.AlphY RNatCell.Notation.PcY
  RNatCell.Notation.CBaseY RNatCell.Notation.EActY

set_option hygiene false in
local notation "NB" => bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper

set_option hygiene false in
local notation "WB" => partCFamily Y.M xfer roots conj keep positive d hpc

include hper in
/-- **The relative unit of a bundle passes the left carrier of the kept grade of a letter of the cell as the pair
passes the carrier of the letter** (Lemma 15.58 at one leg; `W` the leg `V`, `Wᵛ` the leg `Vᵛ`). -/
theorem bundleCells_passW_rel (b : Bool) (t : PartCIndex) :
    MatrixPassNatural (SymPlGH.Evaluation.Odd.Record.pairPassage (chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter b))))
      (((NB).passW (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period))).pass t)
      (bundleRel Y.M xfer roots conj keep positive d lxfer (WB) t) := by
  rw [chargedDCarrier_wire Y b]
  have hk : keptLeg (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period)) = !b := by
    cases b
    · exact keptLeg_wireGrade hper false
    · exact keptLeg_wireGrade hper true
  have h := bundleLegOne_relNatural Y xfer roots conj keep positive d lxfer (WB) (!b) t
  show MatrixPassNatural _ ((bundleLegOne Y.M lxfer (WB)
    (keptLeg (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period)))).pass t) _
  rw [hk]
  exact h

variable {Cd : (NB).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((NB).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NB).charged) (NB).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **The relative units of the bundles pass the record word of a vacuum lift as the pairs pass its base word**
(Lemmas 15.17 and 15.58). -/
theorem bundleCells_relPassY (x : Bool) (t : PartCIndex) :
    MatrixPassNatural (slotPairPass (Fine.wordCar (PcY) ((CBaseY) (RNatCell.cellLiftLetter Y x))))
      ((RNatCell.cellLiftRecordCar Y (NB) R' X E x).pass (Sum.inr t))
      (bundleRel Y.M xfer roots conj keep positive d lxfer (WB) t) := by
  kernel_exact RNatCell.relPassY_cell_of_passW Y (NB) R' X E (bundleRel Y.M xfer roots conj keep positive d lxfer (WB))
    (fun b t => bundleCells_passW_rel Y xfer roots conj keep positive d hpc lxfer hper b t)
    ((AlphY).rword (RNatCell.cellLiftLetter Y x)) t

/-- **The passage of a bundle through the record word of a vacuum lift, on the opened coordinates of the bundle**:
the passage compressed along the normalized realisation embedding. -/
def bundleLiftPass (x : Bool) (t : PartCIndex) :
    Matrix (Fine.wordTy (YB) ((CBaseY) (RNatCell.cellLiftLetter Y x)) × BundleAmb Y.M xfer roots conj keep positive d (WB) t)
      (BundleAmb Y.M xfer roots conj keep positive d (WB) t × Fine.wordTy (YB) ((CBaseY) (RNatCell.cellLiftLetter Y x))) ℂ :=
  compressedPass ((RNatCell.cellLiftRecordCar Y (NB) R' X E x).pass (Sum.inr t))
    (bundleEmb Y.M xfer roots conj keep positive d lxfer (WB) t)

/-- **The normalized realisation embedding is natural for the passage of a bundle through the record word of a vacuum
lift.** -/
theorem bundleCells_liftPass_natural (x : Bool) (t : PartCIndex) :
    MatrixPassNatural ((RNatCell.cellLiftRecordCar Y (NB) R' X E x).pass (Sum.inr t))
      (bundleLiftPass Y xfer roots conj keep positive d hpc lxfer hper R' X E x t)
      (bundleEmb Y.M xfer roots conj keep positive d lxfer (WB) t) :=
  passNatural_compress _ _ (bundleEmb_iso Y.M xfer roots conj keep positive d lxfer (WB) t)

/-- **The realized identity of a word is natural for the passages of the bundles** (Lemmas 15.16, 15.17 and 15.57):
the map of strings of the identity is a realisable idempotent commuting with the two actions. -/
theorem bundleCells_natural_id (A : Detectors.Alpha.AWords (LObjY)) :
    RNatCell.CellNatural Y (NB) R' X E (𝟙 A) :=
  bundleCodes_cellNatural_of_anchored Y xfer roots conj keep positive d hpc lxfer hper R' X E ((EActY).id_mem _)
    (AnchoredStringMap.idem _ (cellHost_stringMap_realisable Y ((EActY).id_mem _))
      ((cellHost_stringMap_comp Y (g := 𝟙 A) (h := 𝟙 A) ((EActY).id_mem _) ((EActY).id_mem _)).symm.trans
        (congrArg (cellHost_stringMap Y) (Category.id_comp _)))
      (cellHost_stringMap_acts Y ((EActY).id_mem _)))
    (fun _ _ h => absurd h (by simp))

end Record

/-! ### The cut of the lists of codes from the step at one code and one pair -/

section Cuts

open SymPlGH.Evaluation.Odd.Record.RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped RNatCell.Notation.YB RNatCell.Notation.LObjY RNatCell.Notation.AlphY RNatCell.Notation.PcY
  RNatCell.Notation.CBaseY

variable (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

set_option hygiene false in
local notation "XCx" => Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))

set_option hygiene false in
local notation "WTt" => Fine.wordTy (YB) ((CBaseY) (Sw t))

set_option hygiene false in
local notation "PPo" => S.outer.X false × S.outer.X true

set_option hygiene false in
/-- The transported passage of the lift through the cell word of a code at a position pair, split and adjoined. -/
local notation "LTDd[" d "]" => splitAdj (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y)
  (copyAppendEquiv Y) (copyStrandPassF Y x (cellWordAtPair Y.M Y.O d (Sw t)))) (copyBaseEquiv Y d (Sw t))
  (liftBaseEquiv Y x)

set_option backward.isDefEq.respectTransparency.types false in
/-- **The step of the cut at one code and one position pair** (Section 15): the opened passage of the lift through
the code `t` relative to its pair, on the image of the code, is the transported passage of the lift through the cell
word of `t` copied at the pair `d`, after the step `α_d`. -/
def StrandStepAt (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ) : Prop :=
  ∀ (t : N.τ) (d : PositionPair S.outer Y.O),
    ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (XCx × WTt) (XCx × WTt) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (codeRelPass Y N Sw eI x Q t *
          ((ofEquiv (eI t) * emb t) ⊗ₖ (1 : Matrix XCx XCx ℂ)))).submatrix
          (fun r : (Fin Y.O.k × PPo) × (XCx × WTt) => (r.1.1, ((r.1.2, r.2.1), r.2.2))) id =
      LTDd[d] * (((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WTt × XCx) (WTt × XCx) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eI t) * emb t) ⊗ₖ (1 : Matrix XCx XCx ℂ))).submatrix
          (fun c : (Fin Y.O.k × PPo) × (WTt × XCx) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id)

/-- **The passages of the record word of a vacuum lift are half-braided with the old codes.** -/
theorem liftRecord_halfBraid (x : Bool) (t : N.τ) (s : Bool) :
    ProbeHalfBraid ((N.newCodeCarrier t).pass s) ((Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))).pass s)
      ((cellLiftRecordCar Y N R' X E x).pass (Sum.inr t)) := by
  have b := (cellLiftRecordCar Y N R' X E x).braid (Sum.inl s) (Sum.inr t)
  have hp := relPassYOld_cell Y N R' X E ((AlphY).rword (cellLiftLetter Y x)) s
  exact (congrArg (fun P => ProbeHalfBraid (N.mixed.mix s t) P
    ((cellLiftRecordCar Y N R' X E x).pass (Sum.inr t))) hp).mp b

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1600000 in
/-- **The cut of every list of codes from the step at one code and one pair** (Section 15): with the host cable the
transported passage of the lift itself and no code projection, the comparison at independent positions holds
trivially, and `cutCell_all_of_cross` gives the cut of every list of codes at every list of pairs. -/
theorem cutCell_all_of_strandStep (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hm : RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI) (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (hT : ∀ t, MatrixPassNatural ((cellLiftRecordCar Y N R' X E x).pass (Sum.inr t)) (Q t) (emb t))
    (hS : StrandStepAt Y N Sw eI emb x Q)
    (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O) :
    ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
        (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ) ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
        (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ))ᴴ) *
        listPresentedPass Y N Sw eI x Q ts *
        (listPresentProj Y N Sw x ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
            (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ))) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) *
        (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y Sw (codesAtPairs Y N ts cs)))).submatrix
          (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N ts cs)) (liftBaseEquiv Y x)
            (pairsEquiv Y N Sw ts cs))
          (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N ts cs)) (liftBaseEquiv Y x)
            (pairsEquiv Y N Sw ts cs)) *
        (listOldConj Y N Sw x ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
            (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ))) := by
  have hC : CrossCompare Y N Sw x (fun t d => LTDd[d]) (fun _ _ => 1) := ⟨fun t d => by rfl⟩
  have hX := crossInputs_of_compare Y N Sw x Q _ _ hC
  have hA : ∀ (t : N.τ) (d : PositionPair S.outer Y.O),
      (1 : Matrix (Fin Y.O.k × (WTt × XCx)) (Fin Y.O.k × (WTt × XCx)) ℂ) *
        (((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WTt × XCx) (WTt × XCx) ℂ)) *
          ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eI t) * emb t) ⊗ₖ
            (1 : Matrix XCx XCx ℂ))).submatrix
            (fun c : (Fin Y.O.k × PPo) × (WTt × XCx) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
      ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WTt × XCx) (WTt × XCx) ℂ)) *
          ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eI t) * emb t) ⊗ₖ
            (1 : Matrix XCx XCx ℂ))).submatrix
            (fun c : (Fin Y.O.k × PPo) × (WTt × XCx) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id :=
    fun _ _ => Matrix.one_mul _
  have hΛ : ∀ t, CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t) :=
    fun t => relMixOpened_hom hm t (N.newCodeCarrier t) (fun _ => rfl)
  have hG := fun t s => liftRecord_halfBraid Y N R' X E x t s
  unfold StrandStepAt at hS
  have key := cutCell_all_of_cross Y N Sw eI emb hemb hΛ x Q
    (fun t => (cellLiftRecordCar Y N R' X E x).pass (Sum.inr t)) hT hG
    (fun t d => LTDd[d]) (fun _ _ => 1) (fun t d => by kernel_exact hS t d) hA hX ts cs
  kernel_exact key

end Cuts

/-! ### (C2) at the single-lift cables of the bundles -/

section C2

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.M.X.palette.rightOrder}
  (xfer : FineToLocal D period Y.M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData Y.M.X S.charts.right S.charts.left)
  {pc : (shoreFamily Y.M).Tup bundleSort → ℂ} (hpc : IsPlace Y.M bundleSort pc)
  (lxfer : LocalToFine D period Y.M.X hl hr) (hper : 2 < period)

open scoped RNatCell.Notation.YB RNatCell.Notation.LObjY RNatCell.Notation.AlphY RNatCell.Notation.PcY
  RNatCell.Notation.CBaseY RNatCell.Notation.EActY

set_option hygiene false in
local notation "NB" => bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper

set_option hygiene false in
local notation "WB" => partCFamily Y.M xfer roots conj keep positive d hpc

variable {Cd : (NB).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((NB).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NB).charged) (NB).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

set_option hygiene false in
local notation "SwB" => bundleSw Y xfer roots conj keep positive d (WB)

set_option hygiene false in
local notation "eIB" => bundleCoords Y xfer roots conj keep positive d (WB)

set_option hygiene false in
local notation "embB" => bundleEmb Y.M xfer roots conj keep positive d lxfer (WB)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1600000 in
/-- **(C2) at the single-lift cable of the bundles from the step of the cut at one code and one pair** (Lemmas 15.16,
15.17 and 15.67): the relations of the relative units of the bundles in the coordinates of the cell
(`bundleCells_relLeftOn`, `bundleCells_relMix`, `bundleCells_relCross`, `bundleCells_relMixOpened`), their passage of
the record word of the lift (`bundleCells_relPassY`), the compressed passages of the bundles through it
(`bundleLiftPass`), the cut of every list of codes (`cutCell_all_of_strandStep`) and the naturality of the realized
identity of the lift (`bundleCells_natural_id`) give `cellC2SL_of_bundle_rel`. -/
theorem bundleCells_c2sl_of_step (x : Bool)
    (hS : StrandStepAt Y (NB) (SwB) (eIB) (embB) x (bundleLiftPass Y xfer roots conj keep positive d hpc lxfer hper R' X E x)) :
    RNatCell.CellC2SL Y (NB) R' X E (SwB) (eIB) (embB) x := by
  have hm := bundleCells_relMixOpened Y xfer roots conj keep positive d lxfer (WB)
  have hL := fun ts cs => cutCell_all_of_strandStep Y (NB) R' X E (SwB) (eIB) (embB)
    (bundleEmb_iso Y.M xfer roots conj keep positive d lxfer (WB)) hm x
    (bundleLiftPass Y xfer roots conj keep positive d hpc lxfer hper R' X E x)
    (fun t => bundleCells_liftPass_natural Y xfer roots conj keep positive d hpc lxfer hper R' X E x t) hS ts cs
  kernel_exact RNatCell.cellC2SL_of_bundle_rel Y (NB) R' X E (SwB) (eIB) (embB) x
    (bundleRel Y.M xfer roots conj keep positive d lxfer (WB))
    (bundleEmb_iso Y.M xfer roots conj keep positive d lxfer (WB))
    (bundleCells_relLeftOn Y xfer roots conj keep positive d lxfer (WB) _)
    (bundleCells_relMix Y xfer roots conj keep positive d lxfer (WB))
    (bundleCells_relCross Y xfer roots conj keep positive d lxfer (WB)) hm
    (fun t => bundleCells_relPassY Y xfer roots conj keep positive d hpc lxfer hper R' X E x t)
    (bundleLiftPass Y xfer roots conj keep positive d hpc lxfer hper R' X E x)
    (fun t => bundleCells_liftPass_natural Y xfer roots conj keep positive d hpc lxfer hper R' X E x t)
    hL (bundleCells_natural_id Y xfer roots conj keep positive d hpc lxfer hper R' X E _)

end C2

end SymPlGH.Paper.Section15Steps
