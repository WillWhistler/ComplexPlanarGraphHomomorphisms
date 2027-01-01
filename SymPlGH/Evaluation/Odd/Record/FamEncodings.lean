module

public import SymPlGH.Evaluation.Odd.Record.FamWords
public import SymPlGH.Evaluation.Odd.Record.Wire.WireEncodings
public import SymPlGH.Evaluation.Odd.Fine.CarrierEncodings
public import SymPlGH.Evaluation.Odd.Fine.CornerSlotUnit
public import SymPlGH.Decision.Compile.Bal.OddCol.CupCopy
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The encodings and the leaves of the odd columns of a support pair (Section 44)

Section 44 (`j(p) = η ⊗ p`, and the unit passage gives `j(p) ⋆ j(q) = j(p ⊗ q)`; at a leaf `U_g = σ̂ π_g^*`, whose
columns sum to `j(σ)`; the dual of `V_{s,u}` is `V_{s,-u}`, with coordinate cup obtained by
splitting the unit), Lemma 13.27.

At the matrices of a support pair, on the words of the chain datum of the pair:

* `famRealCup_false`, `famRealCup_true`: **the realized cups of the letters are the coevaluation of the opened wire
  `W = F(L1)` and the adjoint of the evaluation of its genuine dual**, read through the words with the projection
  letters (`realIso`) and the wire data of the pair (`wireDataOf`);
* `famEnc`: **the encodings `j(e_y)` of the literal coordinates** on the letter `W` and their conjugates on `Wᵛ`, at a
  numbering of the literal coordinates; `famEnc_rorth`: they are orthonormal over the reference from the right;
  `famEnc_twist_fix`: they are fixed by the twisted unitaries of the slot permutations; `famEnc_cup_diag`: the
  realized cups are `∑ j(e_y) ⋆ j(e_y)ᵛ` and `∑ j(e_y)ᵛ ⋆ j(e_y)` (`carrierEnc_coev`, `carrierEnc_adjEv`);
  `famEnc_cup_val`: **the realized cups are the encoded literal cups** (`cupVal_of_diag`).

With the total-zero lifts of all the shores, on the words of their wires, in the form of the fields of
`OddColumnInputs`:

* `famWords_enc`: **the encodings over the words of the wires** (`wireEnc` of `famEnc`); their fields are the
  transports `wireEnc_rorth`, `wireEnc_twist_fix` and `wireEnc_cup_val` of `famEnc_rorth`, `famEnc_twist_fix` and
  `famEnc_cup_val`;
* `famLeafM`, `famLeafGrp`, `famLeafLine`, `famLeaves`: **the leaves of the table**, one at the line of every slot
  permutation for every leaf row of the column form, the slot part for `π_g^* η` of the column of the row read through
  `wireRead`; the columns of the leaves of a row sum to its encoded literal state by `wireLeafCol_sum` with
  `sum_slotUnit`.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Branch (CycCode)
open SymPlGH.Decision.Compile.Bal.OddCol (litQ cupLit OddLeafRow leafWordD leafLit encVec cupLit_apply)
open SymPlGH.Evaluation.Odd.Chains.BimCat (mat adj unitVec unitObj balancedVec dualObj dualCoev dualEv)
open scoped Kronecker


without_info_trees
open scoped Notation.Fm

without_info_trees
open scoped Notation.Act

without_info_trees
open scoped Notation.ExtN

without_info_trees
open scoped Notation.GW_2

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "FOL" => FO O.res hV hp M.L1 pL1

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "U₁" => 𝟙_ (BimCat (cornerRefFrobenius hV))

without_info_trees
open scoped Notation.Tlf

without_info_trees
open scoped Notation.Lifts

without_info_trees
open scoped Notation.Dw

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "Gw" => aWordsRealization (GW) (lobj (Lifts))

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
  {D : FramedProductData P R₀} {period : ℕ}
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
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

section Cups

/-- **The realized cup of the opened wire `W` of a support pair is the coevaluation of its genuine dual** (Section 44,
the coordinate cup of `V Vᵛ`): through the words with the projection letters (`realIso`, the identity on letters) and
the wire data of the pair, whose cap is the adjoint of the coevaluation (`wireDataOf`). -/
theorem famRealCup_false :
    mat (Pair.TwistLines.realCup (ExtN) (GW) false) = mat (dualCoev (FOL)) :=
  (rfl : mat (Pair.TwistLines.realCup (ExtN) (GW) false) =
      (mat (𝟙 ((FOL) ⊗ dualObj (FOL))) * ((mat (𝟙 (U₁)) * (mat (dualCoev (FOL)))ᴴ) *
        mat (𝟙 (FOL) ⊗ₘ 𝟙 (dualObj (FOL))))ᴴ) * mat (𝟙 (U₁))).trans (BimCat.cupShape_false _)

/-- **The realized cup of the genuine dual `Wᵛ` of the opened wire of a support pair is the adjoint of its
evaluation** (Section 44, the coordinate cup of `Vᵛ V`): through the words with the projection letters and the wire data
of the pair, whose cup is the adjoint of the evaluation (`wireDataOf`). -/
theorem famRealCup_true :
    mat (Pair.TwistLines.realCup (ExtN) (GW) true) = mat (adj (dualEv (FOL))) :=
  (rfl : mat (Pair.TwistLines.realCup (ExtN) (GW) true) =
      (mat (𝟙 (dualObj (FOL) ⊗ (FOL))) * ((mat (𝟙 (dualObj (FOL)) ⊗ₘ 𝟙 (FOL)) * (mat (dualEv (FOL)))ᴴ) *
        mat (𝟙 (U₁)))) * mat (𝟙 (U₁))).trans (BimCat.cupShape_true _)

end Cups

section Encodings

without_info_trees
variable {n : ℕ} (ey : Fin n ≃ Fin q)

/-- **The encodings of the literal coordinates on the letters of a support pair** (Section 44, `j(p) = η ⊗ p`):
`j(e_{ey i}) = (Vᴴη) ⊗ e_{ey i}` on the opened wire `W` and its conjugate on the genuine dual `Wᵛ`, at a numbering `ey`
of the literal coordinates. -/
def famEnc : ∀ b : Bool, Fin n → ((GW).obj ((ExtN).letter b)).bim.ι → ℂ
  | false => fun i => carrierEnc O.res hV hp M.L1 pL1 (ey i)
  | true => fun i => star (carrierEnc O.res hV hp M.L1 pL1 (ey i))

/-- **The encodings are orthonormal over the reference from the right** (Section 44: `⟨j(e_k), j(e_i) · x⟩ =
δ_ik τ(x)`; `carrierEnc_rorth`, `carrierEnc_dual_rorth`). -/
theorem famEnc_rorth (b : Bool) (i j : Fin n) (x : cornerAlg hV) :
    star (famEnc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ ey b j) ⬝ᵥ
      (((GW).obj ((ExtN).letter b)).bim.right (MulOpposite.op x) *ᵥ
        famEnc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ ey b i) =
      if i = j then (cornerRefFrobenius hV).τ x else 0 := by
  have hij : (if ey i = ey j then (cornerRefFrobenius hV).τ x else 0) =
      if i = j then (cornerRefFrobenius hV).τ x else 0 := by
    simp only [ey.injective.eq_iff]
  cases b
  · exact (carrierEnc_rorth O.res hV hp M.L1 pL1 (ey i) (ey j) x).trans hij
  · exact (carrierEnc_dual_rorth O.res hV hp M.L1 pL1 (ey i) (ey j) x).trans hij

/-- **The twisted unitaries of the slot permutations fix the encodings** (Lemma 13.27: at a passage with `h = g` it is
the identity `W_g` in the identifications; `carrierEnc_twist`, `carrierEnc_dual_twist`). -/
theorem famEnc_twist_fix (g : (Tlf).Gl) (b : Bool) (i : Fin n) :
    ((Tlf).twist g b).U *ᵥ famEnc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ ey b i =
      famEnc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ ey b i := by
  cases b
  · exact carrierEnc_twist O.res hV hp M.L1 pL1 h_vv g (ey i)
  · exact carrierEnc_dual_twist O.res hV hp M.L1 pL1 h_vv g (ey i)

without_info_trees
variable (cc : CycCode) [NeZero cc.2.2.1] (eyc : Fin (litQ cc) ≃ Fin q)

/-- **The realized cups split by the encodings** (Section 44: the coordinate cups of `V Vᵛ` and `Vᵛ V` are the
coevaluation and the adjoint evaluation, `carrierEnc_coev`, `carrierEnc_adjEv`). -/
theorem famEnc_cup_diag (b : Bool) :
    mat (Pair.TwistLines.realCup (ExtN) (GW) b) *ᵥ unitVec (cornerRefFrobenius hV) =
      ∑ i : Fin (litQ cc),
        balancedVec (famEnc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ eyc b i)
          (famEnc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ eyc (!b) i) := by
  cases b
  · calc mat (Pair.TwistLines.realCup (ExtN) (GW) false) *ᵥ unitVec (cornerRefFrobenius hV)
        = mat (dualCoev (FOL)) *ᵥ unitVec (cornerRefFrobenius hV) :=
          congrArg (· *ᵥ unitVec (cornerRefFrobenius hV))
            (famRealCup_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
      _ = ∑ y, balancedVec (M := FOL) (N := dualObj (FOL)) (carrierEnc O.res hV hp M.L1 pL1 y)
            (star (carrierEnc O.res hV hp M.L1 pL1 y)) := carrierEnc_coev O.res hV hp M.L1 pL1
      _ = _ := (Fintype.sum_equiv eyc _ _ fun _ => rfl).symm
  · calc mat (Pair.TwistLines.realCup (ExtN) (GW) true) *ᵥ unitVec (cornerRefFrobenius hV)
        = mat (adj (dualEv (FOL))) *ᵥ unitVec (cornerRefFrobenius hV) :=
          congrArg (· *ᵥ unitVec (cornerRefFrobenius hV))
            (famRealCup_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
      _ = ∑ y, balancedVec (M := dualObj (FOL)) (N := FOL) (star (carrierEnc O.res hV hp M.L1 pL1 y))
            (carrierEnc O.res hV hp M.L1 pL1 y) := carrierEnc_adjEv O.res hV hp M.L1 pL1
      _ = _ := (Fintype.sum_equiv eyc _ _ fun _ => rfl).symm

/-- **The realized cups are the encoded literal cups** (Section 44: the literal cups of the certificate are the copy
matrices, `cupVal_of_diag`). -/
theorem famEnc_cup_val (b : Bool) :
    mat (Pair.TwistLines.realCup (ExtN) (GW) b) *ᵥ unitVec (cornerRefFrobenius hV) =
      ∑ i : Fin (litQ cc), ∑ j : Fin (litQ cc), cupLit cc b (i * litQ cc + j) 0 •
        balancedVec (famEnc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ eyc b i)
          (famEnc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ eyc (!b) j) :=
  cupVal_of_diag (GW) cc _ b
    (famEnc_cup_diag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ cc eyc b)

end Encodings

without_info_trees
variable (d : FineCodeData M.X S.charts.right S.charts.left)
  (kP kQ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR ⊕
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL)

section WireEnc

without_info_trees
variable {n : ℕ} (ey : Fin n ≃ Fin q)

end WireEnc

section Leaves

without_info_trees
variable (cc : CycCode) [NeZero cc.2.2.1]

/-- The line values of the family tables form a finite type. -/
instance famGl_fintype : Fintype (Tlf).Gl := inferInstanceAs (Fintype (SlotPerm (S.outer.slotCount O.sort)))

/-- The number of leaves of the table: one for every leaf row of the column form and every slot permutation. -/
abbrev famLeafM : ℕ := Fintype.card (Option (OddLeafRow cc) × (Tlf).Gl)

/-- The leaf row of a leaf. -/
abbrev famLeafGrp (i : Fin (famLeafM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv
    c₀ cc)) : Option (OddLeafRow cc) :=
  Pair.TwistLines.slotLeafRow (Tlf) (Option (OddLeafRow cc)) i

/-- The line of a leaf. -/
abbrev famLeafLine (i : Fin (famLeafM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv
    c₀ cc)) : (Tlf).Gl :=
  Pair.TwistLines.slotLeafLine (Tlf) (Option (OddLeafRow cc)) i

without_info_trees
variable (enc : ∀ b, Fin (litQ cc) → ((Gw).obj ((Dw).letter b)).bim.ι → ℂ)
  (iota : SymPlGH.Decision.Compile.Bal.OddPal.OddSort (2 ^ (cc.1 + 1)) → SymPlGH.Decision.Compile.FM)

end Leaves

end SymPlGH.Evaluation.Odd.Record
