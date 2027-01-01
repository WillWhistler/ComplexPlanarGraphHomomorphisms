module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLetterPasses
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passage of the host through the host, cabled from the chains of the two probes through the wire (Section 15)

Section 15 (each letter realized in a word in `W`, `Wᵛ` by an isometric inclusion; the
passage through a word is the cable of the passages through its letters), Lemma 13.19, Lemma 15.17 (the passage of the
vacuum through the host).

At the cell of the last pair of slots, for the host `C = P_t ⊗ P_f` and the word `w = P_t P_f` of the two probes in
the realized alphabet of the cell, with realization `ι_w : C → W(w)` in the wire:

* `cellHostWireCable`: **the passage of the host through the host**
  `(C ◁ ι_w) ≫ cable(QP, w) ≫ (ι_wᴴ ▷ C)`, with `QP b` the passage of the host through the letter `b` of the wire, the
  chains of the two probes in turn.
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
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section Corner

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

open scoped Notation.Shc Notation.actc Notation.ExtC Notation.EDagC Notation.Co Notation.AlphC Notation.QP

/-- The word `P_t P_f` of the two probes in the realized alphabet of the cell. -/
abbrev cellProbeWordC : FreeMonoidalCategory (Bool ⊕ Bool ⊕ Bool) :=
  FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl false))

/-- **The passage of the host through the host** (Section 15): the host passes the realization of the word of the two
probes in the wire, letter by letter, by the chains of the two probes in turn, between the realization and its
adjoint. -/
def cellHostWireCable : (Co) ⊗ (Co) ⟶ (Co) ⊗ (Co) :=
  ((Co) ◁ (AlphC).rincl cellProbeWordC) ≫
    ((ExtC).cablePassage (fun b => QP b) ((AlphC).rword cellProbeWordC)).map ≫
    ((EDagC).adjoint ((AlphC).rincl cellProbeWordC) ▷ (Co))

end Corner

end SymPlGH.Evaluation.Odd.Record
