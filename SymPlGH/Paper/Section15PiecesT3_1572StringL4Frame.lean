module

public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Defs
public import SymPlGH.Paper.Section15AdjoinedRestriction
public import SymPlGH.Paper.Section15Lemma1572WholeListPresentedBundle

/-!
# Lemma 15.76 (T3): the projection rule for a string of legs with the numbering adjoined, the presentation

The paragraph *The projection rule with the larger numbering* of Lemma 15.67 (Lemma 15.72(iii)), beside a string of
legs `T`: the regular frame of the joint family of the bundles is presented over the adjoined frame `A` (the old slots
of an outer opening and one pair for each new point) beside the string of legs `T_A` of the new points, and an
operator on `𝒩 ⊗ T` is read on `A ⊗ T_A T`.

* `frameStrEquiv T`: the coordinates of `A ⊗ T_A T` split as those of `(A ⊗ T_A) ⊗ T`;
* `stringPresentLift T G`: **the lift `(i ⊗ 1) G (i ⊗ 1)ᴴ` of a map `G` of the full lists beside `T`**, read on the
  string of legs `T_A T`;
* `stringPresentJ T`: the presentation `J ⊗ 1_T` of `𝒩 ⊗ T`;
* `stringRegProj T`: the restriction projection `P″ ⊗ 1_T`, the lift of `ι ιᴴ ⊗ 1_T`;
* `oldPlaceThetaPassT B T l r`: the passage at an old place `c = (𝔩, 𝔯)`, read on the bundle `B`, through
  `T_A T`;
* `numStringPass B T`: the passage `(1 ⊗ R̲_{B,T})(p_Bᴴ ⊗ 1_T)` of the bundle through `𝒩 ⊗ T`, `p_B` the passage of
  `𝒩` through the bundle;
* the targets `StringPresentRealisable`, `StringPresentActs`, `StringRegProjRules`, `StringThetaCompress`: the lift of
  a realisable map is realisable, the lift of a map commuting with the two actions commutes with those of the
  adjoined frame, the restriction projection commutes with the two actions and its padding with the passages at the
  places, and the presentation carries the passages at the old places, summed, to the passage through `𝒩 ⊗ T`.

Paper: Lemma 15.76 (T3); Lemma 15.67 (the projection rule with the larger numbering); Lemmas 15.60, 15.72(iii);
Section 15.11, (L1), (L4).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15Steps.FrameChainRange (thetaPassOf adjoinedThetaPass)
open SymPlGH.Evaluation.Odd.Codes.FrameChain (newCellWord)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)
  {k : ℕ} {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "sA" => adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "TA" => adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs


set_option quotPrecheck false in
set_option hygiene false in
local notation "CW" => newCellWord (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs
  (bundleCellWord M xfer roots conj keep positive d Wc)

/-- **The coordinates of `A ⊗ T_A T` split as those of `(A ⊗ T_A) ⊗ T`**, `T_A` read as the cell word of the new
points. -/
abbrev frameStrEquiv (T : List Bool) :
    (shoreFamily M).Tup (sA) × strType q (TA ++ T) ≃
      ((shoreFamily M).Tup (sA) × Fine.wordTy (fun _ : Bool => Fin q) (CW)) × strType q T :=
  ((Equiv.refl _).prodCongr ((strAppendEquiv (q := q) (TA) T).trans
    ((adjoinedLegsEquiv M xfer roots conj keep positive d lxfer Wc Cs).symm.prodCongr (Equiv.refl _)))).trans
    (Equiv.prodAssoc _ _ _).symm

/-- **The lift `(i ⊗ 1) G (i ⊗ 1)ᴴ` of a map of the full lists beside a string of legs `T`** to the adjoined frame,
read on the string of legs `T_A T`. -/
def stringPresentLift (T : List Bool) (Gm : Matrix (Cs.frameCode.H × strType q T) (Cs.frameCode.H × strType q T) ℂ) :
    Matrix ((shoreFamily M).Tup (sA) × strType q (TA ++ T)) ((shoreFamily M).Tup (sA) × strType q (TA ++ T)) ℂ :=
  (SymPlGH.Evaluation.Odd.Codes.FrameChain.adjoinedLift (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs O (bundleLetterCarrier M)
      (bundleEmb M xfer roots conj keep positive d lxfer Wc) (bundleCellWord M xfer roots conj keep positive d Wc)
      (bundleCellEquiv M xfer roots conj keep positive d Wc) Gm).submatrix
    (frameStrEquiv M xfer roots conj keep positive d lxfer hpc O T) (frameStrEquiv M xfer roots conj keep positive d lxfer hpc O T)

/-- **The presentation `J ⊗ 1_T` of `𝒩 ⊗ T`** over the adjoined frame beside the string of legs `T_A T`. -/
def stringPresentJ (T : List Bool) :
    Matrix ((shoreFamily M).Tup (sA) × strType q (TA ++ T)) (Fin k × strType q T) ℂ :=
  (adjoinedJ M xfer roots conj keep positive d lxfer Wc R O ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)).submatrix
    (((Equiv.refl _).prodCongr (strAppendEquiv (q := q) (TA) T)).trans (Equiv.prodAssoc _ _ _).symm) id

/-- **The restriction projection `P″ ⊗ 1_T`** beside `T`: the lift of `ι ιᴴ ⊗ 1_T`. -/
abbrev stringRegProj (T : List Bool) :
    Matrix ((shoreFamily M).Tup (sA) × strType q (TA ++ T)) ((shoreFamily M).Tup (sA) × strType q (TA ++ T)) ℂ :=
  stringPresentLift M xfer roots conj keep positive d lxfer hpc O T ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))

/-- **The passage at an old place, read on the bundle, through `T_A T`**: `K_c = (1_A ⊗ R̲_{X,T_A T})(Θ_c τᴴ ⊗ 1)` at
the old slots `𝔩, 𝔯`, and `0` at a pair of slots that is not a place. -/
noncomputable def oldPlaceThetaPassT
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (T : List Bool) (l r : Fin (O.n + 2)) :
    Matrix (((shoreFamily M).Tup (sA) × strType q (TA ++ T)) × B.L) (B.L × ((shoreFamily M).Tup (sA) × strType q (TA ++ T))) ℂ :=
  if h : O.sort l = false ∧ O.sort r = true then
    adjoinedThetaPass
      (bundleTheta (adjoinedSort (shoreFamily M) O (Fintype.card (Σ t, Cs.X (Sum.inr t))))
        (oldSlot O (Σ t, Cs.X (Sum.inr t)) l) (oldSlot O (Σ t, Cs.X (Sum.inr t)) r)
        ((adjoinedSort_oldSlot O (Σ t, Cs.X (Sum.inr t)) l).trans h.1)
        ((adjoinedSort_oldSlot O (Σ t, Cs.X (Sum.inr t)) r).trans h.2)
        (partBim M xfer roots conj keep positive d B))
      ((shoreFamily M).framePassage (partCarrier M xfer roots conj keep positive d B) (sA))
      (bundlePassB M xfer roots conj keep positive d B (TA ++ T))
  else 0

/-- **The passage of a bundle through `𝒩 ⊗ T`**: `(1 ⊗ R̲_{B,T})(p_Bᴴ ⊗ 1_T)`, `p_B` the passage of `𝒩` through the
bundle. -/
def numStringPass
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (T : List Bool) :
    Matrix ((Fin k × strType q T) × B.L) ((B.L × Fin k) × strType q T) ℂ :=
  liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d B T) *
    ((bundleNumPass M xfer roots conj keep positive d lxfer hpc R B)ᴴ ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))

/-! ### The targets -/

/-- **The lift of a realisable map beside `T` is realisable at the adjoined frame** (Lemma 15.72(iii), Lemma 13.28),
up to a nonzero scale. -/
def StringPresentRealisable (T : List Bool) : Prop :=
  ∀ Gm : Matrix (Cs.frameCode.H × strType q T) (Cs.frameCode.H × strType q T) ℂ,
    (∃ c : ℂ, c ≠ 0 ∧ ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor
        (KindCharts.legString (shoreKindCharts M) T)).Realisable
      ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (KindCharts.legString (shoreKindCharts M) T))
      (c • Gm)) →
    ∃ c : ℂ, c ≠ 0 ∧ (shoreKindCharts M).Realisable (sA) (TA ++ T) (TA ++ T)
      (c • stringPresentLift M xfer roots conj keep positive d lxfer hpc O T Gm)

/-- **The lift of a map beside `T` that commutes with the two actions of the full lists and with the regular
projection commutes with the two actions of the adjoined frame** (Lemma 15.72(iii)): for `G` with `G` and `Gᴴ`
commuting with the left multiplications `L_x ⊗ 1`, with the right actions through the string `T` as a carrier of the
joint family, and with `ι ιᴴ ⊗ 1`. -/
def StringPresentActs (T : List Bool) : Prop :=
  ∀ Gm : Matrix (Cs.frameCode.H × strType q T) (Cs.frameCode.H × strType q T) ℂ,
    (∀ x, (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * Gm =
      Gm * (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) →
    (∀ z, listRightThrough M xfer roots conj keep positive d lxfer hpc (jointLegCarrier lxfer Wc T) z * Gm =
      Gm * listRightThrough M xfer roots conj keep positive d lxfer hpc (jointLegCarrier lxfer Wc T) z) →
    Gm * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
      ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * Gm →
    (∀ x, (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * Gmᴴ =
      Gmᴴ * (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) →
    (∀ z, listRightThrough M xfer roots conj keep positive d lxfer hpc (jointLegCarrier lxfer Wc T) z * Gmᴴ =
      Gmᴴ * listRightThrough M xfer roots conj keep positive d lxfer hpc (jointLegCarrier lxfer Wc T) z) →
    ActsCommute M (sA) (TA ++ T) (TA ++ T) (stringPresentLift M xfer roots conj keep positive d lxfer hpc O T Gm)

/-- **The restriction projection beside `T` commutes with the two actions of the adjoined frame, and its padding
with the passages of the objects of every bundle renumbered at a place** (Lemma 15.72(iii); Lemma 15.60). -/
def StringRegProjRules (T : List Bool) : Prop :=
  ActsCommute M (sA) (TA ++ T) (TA ++ T) (stringRegProj M xfer roots conj keep positive d lxfer hpc R O T) ∧
    ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
        (d := d) hpc,
      PlacePassesCommute M xfer roots conj keep positive d B (sA) (TA ++ T)
        (stringRegProj M xfer roots conj keep positive d lxfer hpc R O T)

/-- **The passages at the old places of a bundle, summed, through the presentation beside `T`** (Lemma 15.67, the
projection rule with the larger numbering): `(J_Tᴴ ⊗ 1)(Σ_c K_c)(1 ⊗ J_T)` is the passage of the bundle through
`𝒩 ⊗ T`. -/
def StringThetaCompress (T : List Bool) : Prop :=
  ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc,
    ((stringPresentJ M xfer roots conj keep positive d lxfer hpc R O T)ᴴ ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        (∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
          oldPlaceThetaPassT M xfer roots conj keep positive d lxfer hpc O B T l r) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ stringPresentJ M xfer roots conj keep positive d lxfer hpc R O T) =
      (numStringPass M xfer roots conj keep positive d lxfer hpc R B T).submatrix id (Equiv.prodAssoc _ _ _).symm

end SymPlGH.Paper.Section15Steps
