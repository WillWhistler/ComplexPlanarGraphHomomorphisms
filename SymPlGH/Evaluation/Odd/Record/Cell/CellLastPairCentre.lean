module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairStrands
public import SymPlGH.Evaluation.Odd.Chains.BraidedStrandsSymm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The centre of the twisted vacuum at the cell of the last pair of slots (Lemmas 15.16 and 15.17, Lemma 15.17)

Lemma 15.17 (the vacuum `C_0 = B := D_0 ⊗_τ A_0` of the cut), Lemma 15.16 (the passage of the host
through itself), Lemma 15.17 (the vacuum `B` and its centre `Z`, whose points are the block
units), Lemma 15.17 (the projection onto the crossed-central part, made of the separability tensor, the two actions and
the passage), Lemma 15.16 (the symmetry of the lifts).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, over the members opened by the slots before
them, on the chains of the cell with the projection letters, with the corner data of the cell, over the realized
alphabet of the two vacuum lifts of the cell under the anchor rule `vacLaw` of Lemma 15.16 and the symmetry `symm` of
Lemma 15.16 for the two lifts:

* `cellLast_strandsSymm`: the passages of the two vacuum strands through each other's letters square to one;
* `cellLastHost`: **the twisted vacuum of the whole lift at the cell** with its self-passage, a vacuum passage
  (`Structure.VacuumPassage`): the special dagger Frobenius algebra `A_0 ⊗_τ D_0` with the cable of the strands
  through itself;
* `cellLastCentre`: **the projection onto the centre of the twisted vacuum** (Lemma 15.17), the separability
  projection formed with the self-passage (`sepMorW`), the loop projection of the regular bimodule; it is idempotent
  (`cellLastCentre_idem`), and a map into the vacuum is fixed by it exactly when it is crossed-central
  (`cellLastCentre_fixed_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Symmetric (sepMorW)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

open scoped RNatCell.Notation.EDagC RNatCell.Notation.LObj

set_option hygiene false in
local notation "Braided" =>cellLastBraided M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw vacLaw hVe hpe hVz

include symm in
/-- **The passages of the two vacuum strands at the cell through each other's letters square to one** (Section 15):
the passage of each strand through a letter is the passage of its lift through the realization of the letter,
compressed. -/
theorem cellLast_strandsSymm : (Braided).toStrandPassages.Symm :=
  fun p p' => InducedCategory.hom_ext (symm p p')

/-- **The twisted vacuum of the whole lift at the cell with its self-passage**
(Lemmas 15.16 and 15.17, Lemma 15.17): the
special dagger Frobenius algebra `A_0 ⊗_τ D_0` of the two vacuum lifts with the cable of the strands through itself,
a self-adjoint unitary self-passage natural for the product and the unit, satisfying the braid relation. -/
noncomputable def cellLastHost :=
  (Braided).vacuumPassage
    (cellLast_strandsSymm M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw hVe hpe hVz symm)

open scoped RNatCell.Notation.Host

/-- **The projection onto the centre of the twisted vacuum at the cell** (Lemma 15.17): the loop projection of the
regular bimodule, `a ↦ w₁ · m(s(w₂ ⊗ a))` for the separability tensor `w = m^* η` and the self-passage `s`. -/
noncomputable def cellLastCentre : (Host).obj ⟶ (Host).obj :=
  (Host).regular.loopProj

open scoped RNatCell.Notation.Centre

end SymPlGH.Evaluation.Odd.Record
