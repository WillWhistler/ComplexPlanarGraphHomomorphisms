module

public import SymPlGH.Paper.Section15PiecesLabelsCommute

/-!
# Lemma 15.17(a) at the seven-wire family: any bundle acting through a lifted map into `J`

For a bundle `i` of the family of Lemma 15.67 and a map `f` from its object into the object of `J` that is a nonzero
multiple of a map of `𝔉₀` and carries the product, the unit and the Frobenius form of `i` to those of `J`, with its
lift `f^♮`, the bundle
`i` acts through `ρ_J` read through the lift of `f`. With the numbering adjoined its labels act by orthogonal
projections that add up to `1` and commute with the two actions of `𝒩` (`partC_through_project`), and the projections of
two bundles acting in this way commute (`partC_through_commute`). The grades (evaluation at the neutral label) and the
centre (the insertion (CA5)) act in this way.

Paper: Lemma 15.17(a); Lemma 15.68; (CA5).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (PassReaderNatural)
open SymPlGH.Paper.Section15 (LabelProjections labelProjections_of)
open scoped Matrix Kronecker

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wp" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "jJ" => (Sum.inr (Sum.inr true) : PartCIndex)

/-- **The labels of a bundle acting through a homomorphism into `J` act by projections** (Lemma 15.17(a)). -/
theorem partC_through_project (lxfer : LocalToFine D period M.X hl hr) (i : PartCIndex)
    (f : Matrix ((Wp) jJ).B.X.Xo ((Wp) i).B.X.Xo ℂ) (fl : Matrix ((Wp) jJ).code.H ((Wp) i).code.H ℂ)
    (F0 : ∃ c : ℂ, c ≠ 0 ∧ F0Map ((Wp) i).B.X ((Wp) jJ).B.X (c • f))
    (lift : IsLiftOf ((Wp) i).B.base ((Wp) jJ).B.base f fl)
    (mul : f * ((Wp) i).m = ((Wp) jJ).m * (f ⊗ₖ f)) (unit : f * ((Wp) i).u = ((Wp) jJ).u)
    (frob : ((Wp) jJ).uᴴ * ((Wp) jJ).m * (f ⊗ₖ (1 : Matrix ((Wp) jJ).B.X.Xo ((Wp) jJ).B.X.Xo ℂ)) =
      ((Wp) i).uᴴ * ((Wp) i).m * ((1 : Matrix ((Wp) i).B.X.Xo ((Wp) i).B.X.Xo ℂ) ⊗ₖ fᴴ)) {Y : Type} [Fintype Y] [DecidableEq Y] (V : (Fp).Carrier Y)
    {ρJ : Matrix Y (((Wp) jJ).code.H × Y) ℂ} (hJ : ((Wp) jJ).code.PlaceAction ρJ)
    (natJ : ∀ t, PassReaderNatural (V.pass t) ((Fp).T t (Sum.inr jJ)) (placeSlice ρJ))
    (Cs : (Fp).Coords) {k : ℕ} (R : Cs.FrameResolution k) :
    ((Wp) i).code.PlaceAction (actionThrough (K := ((Wp) i).code) (K' := ((Wp) jJ).code) fl ρJ) ∧
    LabelProjections R (Sum.inr i) (actionThrough (K := ((Wp) i).code) (K' := ((Wp) jJ).code) fl ρJ) V :=
  ⟨bundleCode_placeAction_through hJ lift mul unit frob,
    labelProjections_of (s := Sum.inr i) R (bundleCode_placeAction_through hJ lift mul unit frob) V
      (joint_actionThrough_natural M xfer roots conj keep positive d lxfer Wp i jJ F0 fl lift V natJ)⟩

/-- **The projections of two bundles acting through homomorphisms into `J` commute** (Lemma 15.17(a)). -/
theorem partC_through_commute (lxfer : LocalToFine D period M.X hl hr) (i i' : PartCIndex)
    (f : Matrix ((Wp) jJ).B.X.Xo ((Wp) i).B.X.Xo ℂ) (fl : Matrix ((Wp) jJ).code.H ((Wp) i).code.H ℂ)
    (F0 : ∃ c : ℂ, c ≠ 0 ∧ F0Map ((Wp) i).B.X ((Wp) jJ).B.X (c • f))
    (lift : IsLiftOf ((Wp) i).B.base ((Wp) jJ).B.base f fl)
    (mul : f * ((Wp) i).m = ((Wp) jJ).m * (f ⊗ₖ f)) (unit : f * ((Wp) i).u = ((Wp) jJ).u)
    (frob : ((Wp) jJ).uᴴ * ((Wp) jJ).m * (f ⊗ₖ (1 : Matrix ((Wp) jJ).B.X.Xo ((Wp) jJ).B.X.Xo ℂ)) =
      ((Wp) i).uᴴ * ((Wp) i).m * ((1 : Matrix ((Wp) i).B.X.Xo ((Wp) i).B.X.Xo ℂ) ⊗ₖ fᴴ))
    (gf : Matrix ((Wp) jJ).B.X.Xo ((Wp) i').B.X.Xo ℂ) (gfl : Matrix ((Wp) jJ).code.H ((Wp) i').code.H ℂ)
    (gF0 : ∃ c : ℂ, c ≠ 0 ∧ F0Map ((Wp) i').B.X ((Wp) jJ).B.X (c • gf))
    (glift : IsLiftOf ((Wp) i').B.base ((Wp) jJ).B.base gf gfl)
    (gmul : gf * ((Wp) i').m = ((Wp) jJ).m * (gf ⊗ₖ gf)) (gunit : gf * ((Wp) i').u = ((Wp) jJ).u)
    (gfrob : ((Wp) jJ).uᴴ * ((Wp) jJ).m * (gf ⊗ₖ (1 : Matrix ((Wp) jJ).B.X.Xo ((Wp) jJ).B.X.Xo ℂ)) =
      ((Wp) i').uᴴ * ((Wp) i').m * ((1 : Matrix ((Wp) i').B.X.Xo ((Wp) i').B.X.Xo ℂ) ⊗ₖ gfᴴ))
    {Y : Type} [Fintype Y] [DecidableEq Y]
    {ρJ : Matrix Y (((Wp) jJ).code.H × Y) ℂ} (hJ : ((Wp) jJ).code.PlaceAction ρJ)
    (Cs : (Fp).Coords) {k : ℕ} (R : Cs.FrameResolution k) (x : Cs.X (Sum.inr i)) (y : Cs.X (Sum.inr i')) :
    R.openedProj (Sum.inr i') (actionThrough (K := ((Wp) i').code) (K' := ((Wp) jJ).code) gfl ρJ) y *
        R.openedProj (Sum.inr i) (actionThrough (K := ((Wp) i).code) (K' := ((Wp) jJ).code) fl ρJ) x =
      R.openedProj (Sum.inr i) (actionThrough (K := ((Wp) i).code) (K' := ((Wp) jJ).code) fl ρJ) x *
        R.openedProj (Sum.inr i') (actionThrough (K := ((Wp) i').code) (K' := ((Wp) jJ).code) gfl ρJ) y := by
  have hJ' : ((Fp).code (Sum.inr jJ)).PlaceAction ρJ := hJ
  exact openedProj_comm_of_cross R (Sum.inr i) (Sum.inr i')
    (bundleCode_placeAction_through hJ lift mul unit frob)
    (bundleCode_placeAction_through hJ glift gmul gunit gfrob)
    (actionThrough_cross hJ' _ (joint_lift_mul_cross M xfer roots conj keep positive d lxfer Wp i i' jJ
      F0 fl lift gF0 gfl glift)) x y

end SymPlGH.Paper.Section15Steps
