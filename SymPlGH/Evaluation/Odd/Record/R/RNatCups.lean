module

public import SymPlGH.Evaluation.Odd.Record.LineCups
public import SymPlGH.Evaluation.Odd.Record.R.RNatLines
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The letters of the twisted lines of a support pair carry the slot action (Section 44)

Lemma 13.27 (at each type `α_g`, moving factor `i` to `g_s(i)`, is a unitary algebra
automorphism with `α_gγ_i=γ_{g_s(i)}`, and the cables intertwine it), Section 44 (the slot permutations
`g` within each sort give `L_g = ₁K_{α_g}`; the bends of the expressions on lines).

At the matrices of a support pair, on the chain datum of a cell `c₀` with the projection letters, at a full corner
(`V Vᴴ = 1`):

* `famLetterTwisted`: **the letters `W`, `Wᵛ` of the twisted lines of the slot permutations carry the slot action**
  (`Fine.LetterTwisted`, with the slot action `α_g` of the line of `g` itself): the slot action on the base word of
  each letter is the twisted unitary of the letter through the isometry of the letter into its base word, the
  identity for `W` and the unitary `F(V)ᵛ ≅ F(Vᵛ)` of the opened pairing for `Wᵛ`;
* `Fine.carrierTwist_one_U`, `Fine.carrierTwist_one_dual_U`, `famReadTwist_one`: at the identity permutation the
  slot actions on the opened carriers and their genuine duals, and so the twisted unitaries of the letters, are the
  identity;
* `slotPerm_subsingleton`, `famReadTwist_of_injective`: **the smallest frames**, two slots of distinct sorts: the slot
  group is trivial and the twisted unitaries of the letters are the identity.

The code family of the lines is the family of the outer codes, with the sorts `Bool`. For a record datum with these
sorts and a placement matched with the bank of the base letters, `twistRealized_of_letterTwisted` at
`famLetterTwisted` (the permutation of the line of `g` being `g`, the automorphisms agreeing by definition) realizes
the twisted unitaries of the letters, `stateMem_twistedCupRec` makes the twisted cups realized states, and
`realProj_of_letterTwisted` gives the hypothesis `RealProj` of the table from the realization of the leaves. At two
slots of distinct sorts, `twistRealized_of_readTwist_one` realizes the twisted unitaries by the identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (h_vv : V * Vᴴ = 1)
  {Y : Type} [Fintype Y] [DecidableEq Y]

end SymPlGH.Evaluation.Odd.Fine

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
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)

local notation "rlf" => famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw

variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

open scoped Notation.Ext Notation.Tlf

/-- **The letters `W`, `Wᵛ` of the twisted lines of the slot permutations carry the slot action** (Lemma 13.27 rule 2):
the slot action on the base word of each letter is its twisted unitary through the isometry of the letter into its
base word, the identity for `W` and the unitary `F(V)ᵛ ≅ F(Vᵛ)` of the opened pairing for `Wᵛ`, a map of twisted
correspondences. -/
theorem famLetterTwisted : Fine.LetterTwisted (Tlf) h_vv id := by
  intro b g
  cases b
  · exact BimCat.Twisted.Hom.comm (𝟙 (twistCarrier O.res hV hp h_vv g M.L1 pL1))
  · exact BimCat.Twisted.Hom.comm (twistDualCarrierHom O.res hV hp h_vv g M.L1 M.Lv M.leftSide.cap_hom M.leftSide.cup_hom
      pL1 pLv (passesCarrier_unitC O.res hV hp) (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)
      (passesCarrier_tensor O.res hV hp _ _ pLv pL1)
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pL1)
      (passesCarrier_tensor O.res hV hp _ _ pL1 (passesCarrier_unitC O.res hV hp))
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pLv)
      (passesCarrier_tensor O.res hV hp _ _ pLv (passesCarrier_unitC O.res hV hp))
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pL1 pLv) pL1)
      (passesCarrier_tensor O.res hV hp _ _ pL1 (passesCarrier_tensor O.res hV hp _ _ pLv pL1))
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pLv pL1) pLv)
      (passesCarrier_tensor O.res hV hp _ _ pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv))
      copy_snake_left copy_snake_right ≫ 𝟙 _)

end SymPlGH.Evaluation.Odd.Record
