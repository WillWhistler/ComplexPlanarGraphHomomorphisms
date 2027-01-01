module

public import SymPlGH.Paper.Section15BundlesCopiedPoint
public import SymPlGH.Paper.Section15BundlesFamilyAlgebraic
public import SymPlGH.Evaluation.Odd.Record.FrobNewCodes

/-!
# Section 15.11, Lemma 15.67: the bundles as the new codes of the verification component

The label wires of the grades, the centre, `J` and `J′` with their products (`partCFamily`) are the new codes of the
verification component as codes of Lemma 13.19 (`bundleNewCodes`): the bundles with their passages through one
another (`bundleFamily`), the passages of the coarse label wires through them (`bundleMixed`), their passages through
the left carriers of the kept grades, the legs `V` and `Vᵛ` (`bundlePassW`), and through the right carriers, carried
along the normalized source (`bundlePassV`), with the half-braids, the naturality of the readers, the mates at dual
grades (for `2 < N`) and algebraic entries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Codes (FrobCode FrobCodeFamily FrobMixedCrossing)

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
  (lxfer : LocalToFine D period M.X hl hr)

/-- **The bundles of Lemma 15.67(a) as the new codes of the verification component** (Lemmas 15.67, 15.13 and 13.19):
the label wires of the grades, the centre, `J` and `J′` with their products, their passages through one another and
through the coarse label wires, and their passages through the carriers of the kept grades. -/
def bundleNewCodes (hper : 2 < period) : FrobNewCodes S where
  τ := PartCIndex
  G := bundleFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
  mixed := bundleMixed lxfer (partCFamily M xfer roots conj keep positive d hpc)
  passV := bundlePassV M lxfer (partCFamily M xfer roots conj keep positive d hpc)
  passW := bundlePassW M lxfer (partCFamily M xfer roots conj keep positive d hpc)
  braidV_on := bundle_braidV_on M lxfer (partCFamily M xfer roots conj keep positive d hpc)
  braidV_no := bundle_braidV_no M lxfer (partCFamily M xfer roots conj keep positive d hpc)
  braidW_on := bundle_braidW_on M lxfer (partCFamily M xfer roots conj keep positive d hpc)
  braidW_no := bundle_braidW_no M lxfer (partCFamily M xfer roots conj keep positive d hpc)
  readerNew := bundle_readerNew M lxfer (partCFamily M xfer roots conj keep positive d hpc)
  mateV := bundlePassV_mateOf M lxfer (partCFamily M xfer roots conj keep positive d hpc) hper
  mateW := bundlePassW_mateOf M lxfer (partCFamily M xfer roots conj keep positive d hpc) hper
  algebraic := partCFamily_algebraic M xfer roots conj keep positive d (hpc := hpc) lxfer
  mix_algebraic := partCMixed_algebraic M xfer roots conj keep positive d (hpc := hpc) lxfer
  passV_algebraic := partCPassV_algebraic M xfer roots conj keep positive d (hpc := hpc) lxfer
  passW_algebraic := partCPassW_algebraic M xfer roots conj keep positive d (hpc := hpc) lxfer

end SymPlGH.Paper.Section15Steps
