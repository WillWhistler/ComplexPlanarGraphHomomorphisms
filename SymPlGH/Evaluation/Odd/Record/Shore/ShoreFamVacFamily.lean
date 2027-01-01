module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftAlphabet
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The detector family of the vacuum lifts of all the shores (Section 44 and Lemma 15.16)

Section 44 (for each P just the detector `X = Z_P` given by the lift of the total-zero summand is
used, and each detector `X` has its passage `r^X_T : X T → T X` through every product `T` of `W` and `Wᵛ`),
Lemma 15.16 (the lift `X` of `P_B B` for `B` one letter and `P_B` the vacuum projection;
the anchor rule), Section 15 (the anchored realizations: the probes realized by their units, the lifts by
their inclusions), Lemma 15.16 (the vacua of the probes).

On the chain datum of a cell `c₀` with the projection letters (`famExt`), at a full corner (`V Vᴴ = 1`), with the last
two slots of the opening carrying one slot of each sort:

* `famVacAlphabet`: the realized alphabet of the wires, the probes of all the shores realized by their units in
  `Wᵛ W Wᵛ W`, and the one-letter vacuum lifts of all the shores, whose projections fix the tensors of units
  (`famVacLift_fix`, Lemma 15.16: the vacuum fixes the unit of the probe);
* `famVacFamily`: **the detector family of the vacuum lifts of all the shores**, indexed by the shores, under the anchor
  rule of Lemma 15.16 for the vacuum lifts (`famVacLift_anchorLaw`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

open scoped Notation.Ext Notation.Sides Notation.VacLift Notation.UReal

/-- **The realized alphabet of the vacuum lifts of all the shores** (Section 44 and Lemma 15.16): the wires `W`, `Wᵛ`,
the probes of all the shores realized by their units in `Wᵛ W Wᵛ W`, and the one-letter vacuum lift of every shore
realized by its inclusion into the first power of its probe. -/
noncomputable abbrev famVacAlphabet :=
  Detectors.Alpha.liftAlphabet (D := Ext) (S := Sides) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (VacLift) (fun k => ((UReal) k).unit_retract)
    (famVacLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀)

/-- **The detector family of the vacuum lifts of all the shores** (Section 44 and Lemma 15.16): the one-letter vacuum
lift of every shore with its passages through the letters, under the anchor rule of Lemma 15.16 for the vacuum lifts
(`famVacLift_anchorLaw`). -/
noncomputable abbrev famVacFamily (lxfer : LocalToFine D period M.X hl hr) :=
  Detectors.Alpha.liftFamily (D := Ext) (S := Sides) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (VacLift) (fun k => ((UReal) k).unit_retract)
    (famVacLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀)
    (famHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
    (famVacLift_anchorLaw M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv c₀ lxfer)

end SymPlGH.Evaluation.Odd.Record
