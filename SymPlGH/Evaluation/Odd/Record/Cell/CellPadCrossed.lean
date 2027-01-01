module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLambdaCrossed
public import SymPlGH.Evaluation.Odd.Structure.ChartPadActions
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The crossed law of the cell carried to the pad by a chart of the host (Lemma 15.17)

Lemma 15.17 (the range of the loop projection of the whole host is crossed-central),
Lemmas 15.16 and 15.17 (the chart of the fine host).

At the cell of the last pair of slots: for an algebra map `χ` from the reading of the host letters `C = Q P` (with the
twisted product `μ_C`) to an algebra `E` acting on `P`, **the vacuum of the host read through `χ`, acting after the
legs read through `χ` and cut by `Λ`, is the passage `(C ◁ Λ) Vp` followed by the legs acting after the vacuum**
(`cellPad_crossedOpen`): `cellLambda_crossed` read on the readings and carried by `χ` (`crossedOpen_through_chart`).
At the cell `χ` is the chart of the host on the pad `S Sᵛ` and `E` the cut endomorphism algebra of `S`.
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
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))


open scoped Notation.Shc Notation.actc Notation.ExtC Notation.Co Notation.CrossE Notation.muC Notation.Ev
  RNatCell.Notation.Vp RNatCell.Notation.Lam Notation.RCo

/-- **The crossed law of the cell carried by an algebra map of the host** (Lemma 15.17): for an
algebra map `χ` of the reading of the host letters with the twisted product `μ_C` to an algebra `E`, and a left action
of `E` on `P`, the vacuum read through `χ` acting after the legs read through `χ` and cut by `Λ` is the passage
`(C ◁ Λ) Vp` followed by the legs acting after the vacuum; read from the carriers of any fine cut. -/
theorem cellPad_crossedOpen (c : Fine.FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) {E Pd : BimCat (cornerRefFrobenius hV)} {mE : E ⊗ E ⟶ E} {act : E ⊗ Pd ⟶ Pd} (χ : (RCo) ⟶ E)
    (h₁ : (χ ⊗ₘ χ) ≫ mE = (muC).hom ≫ χ) (hact : (mE ▷ Pd) ≫ act = (α_ E E Pd).hom ≫ (E ◁ act) ≫ act) :
    ((RCo) ◁ (((Lam).hom ▷ Pd) ≫ (χ ▷ Pd) ≫ act)) ≫ (((Ev).hom ≫ χ) ▷ Pd) ≫ act =
      (α_ (RCo) (RCo) Pd).inv ≫ ((((RCo) ◁ (Lam).hom) ≫ (Vp).hom) ▷ Pd) ≫ (α_ (RCo) (RCo) Pd).hom ≫
        ((RCo) ◁ ((((Ev).hom ≫ χ) ▷ Pd) ≫ act)) ≫ (χ ▷ Pd) ≫ act := by
  have h := congrArg InducedCategory.Hom.hom
    (cellLambda_crossed M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hVe hpe hVz c hv)
  exact crossedOpen_through_chart χ h₁ hact (Ev).hom (Lam).hom (Vp).hom h

end SymPlGH.Evaluation.Odd.Record
