module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacSymm
public import SymPlGH.Evaluation.Odd.Detectors.CarrierNatural
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The projection rule at the cell for the word passages of the two probes (Lemma 15.16)

Lemma 15.16 and the same-sort comparison (Lemma 15.16: Lemma 15.16
applied to the range projection on the wire word, as in `Shores.isoRule`, which reduces `c_(P,T)`).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, on the chains of the cell with the projection
letters: the range projection `Liᴴ ≫ Li` of an actual isometry `Li` into a word of the letters `W`, `Wᵛ`, fixing the
image of a nonzero state that the word passage of a probe passes literally, passes that word passage
(`cellProbeRule_false`, `cellProbeRule_true`). This is `Shores.isoRule` at the two shores of the cell
for any isometry; `cellRuleL`, `cellRuleR` are its instances at the realizations of the lifts. The projection then
passes the word passage of the squares of the two probes `(P_R P_R)(P_L P_L)`, factor after factor
(`cellGradeRule`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record


open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker


without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.rlc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped RNatCell.Notation.Pc

without_info_trees
open scoped RNatCell.Notation.passc

without_info_trees
open scoped RNatCell.Notation.Bc_2

without_info_trees
open scoped RNatCell.Notation.hostc

without_info_trees
open scoped RNatCell.Notation.hsdc

without_info_trees
open scoped RNatCell.Notation.hac

without_info_trees
open scoped RNatCell.Notation.hunitc

without_info_trees
open scoped RNatCell.Notation.hkc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.EActC_2

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Real_cellJ

without_info_trees
open scoped Notation.Retr

without_info_trees
open scoped Notation.URet

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.Vac

without_info_trees
open scoped RNatCell.Notation.Alph

without_info_trees
open scoped Notation.Law

without_info_trees
open scoped Notation.Fam

without_info_trees
open scoped Notation.RT

without_info_trees
open scoped RNatCell.Notation.hostR

without_info_trees
open scoped RNatCell.Notation.hsdR

without_info_trees
open scoped RNatCell.Notation.hacR

without_info_trees
open scoped RNatCell.Notation.hunitR

without_info_trees
open scoped RNatCell.Notation.hkR

without_info_trees
open scoped Notation.LinclC

without_info_trees
open scoped Notation.LwordC

without_info_trees
open scoped Notation.LstC

without_info_trees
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

/-- **(Lemma 15.16) at the range of an isometry into a word of the cell**, for the word passage of the probe of the
left shore: the range projection of an actual isometry into a word of the letters `W`, `Wᵛ`,
fixing the image of a nonzero state that the word passage of the probe passes literally, passes that word passage. -/
theorem cellProbeRule_false {Z : ReadWords.Words (ReadWords.extRead (actc) (Shc).read)} {T : List Bool}
    (Li : Z ⟶ (ExtC).wordObj T) (hLa : Li ∈ (EActC).actual) (hLi : Li ≫ (EDagC).adjoint Li = 𝟙 Z)
    (st : 𝟙_ (ReadWords.Words (ReadWords.extRead (actc) (Shc).read)) ⟶ Z)
    (ht : ((ExtC).probeWordPassage ((ExtC).side false) T).Transparent (st ≫ Li)) (hy : st ≫ Li ≠ 0) :
    (((ExtC).side false).probe.obj ◁ ((EDagC).adjoint Li ≫ Li)) ≫ ((ExtC).probeWordPassage ((ExtC).side false) T).map =
      ((ExtC).probeWordPassage ((ExtC).side false) T).map ≫
        (((EDagC).adjoint Li ≫ Li) ▷ ((ExtC).side false).probe.obj) :=
  (Shc).isoRule O.res hV hp (actc) (ExtC) false ((ExtC).side false)
    (cell_ext_probe M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false)
    (ChainData.FamilyLaws.laws (D := ExtC) (S := (ExtC).side) false)
    (ChainData.FamilyLaws.mul_actual (D := ExtC) (S := (ExtC).side) false)
    (ChainData.FamilyLaws.unit_actual (D := ExtC) (S := (ExtC).side) false)
    (Fine.wordCar (Pc) (rlc (.D false)).base) ((passc) (rlc (.D false)).base) (hostc).k (hostc).kiso (hostc).krange
    (hostc).hpA (hsdc)
    ⟨_, M.leftSide.ones_passesLiterally O hV hp pDL, M.leftSide.onesCol_S_ne_zero,
      M.leftSide.cut_unit_seed O hV hp _ pDL pAR pL1 pLv (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)⟩
    ⟨1, 1, by rw [Matrix.conjTranspose_one, Matrix.mul_one, one_smul], one_ne_zero,
      fun Z hZ => M.leftSide.cut_cup_reads O hV hp _ pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt (sort := O.sort) true r₀) Z hZ⟩
    Li hLa hLi st ht hy

/-- **(Lemma 15.16) at the range of an isometry into a word of the cell**, for the word passage of the probe of the
mirror shore: the range projection of an actual isometry into a word of the letters `W`, `Wᵛ`,
fixing the image of a nonzero state that the word passage of the probe passes literally, passes that word passage. -/
theorem cellProbeRule_true {Z : ReadWords.Words (ReadWords.extRead (actc) (Shc).read)} {T : List Bool}
    (Li : Z ⟶ (ExtC).wordObj T) (hLa : Li ∈ (EActC).actual) (hLi : Li ≫ (EDagC).adjoint Li = 𝟙 Z)
    (st : 𝟙_ (ReadWords.Words (ReadWords.extRead (actc) (Shc).read)) ⟶ Z)
    (ht : ((ExtC).probeWordPassage ((ExtC).side true) T).Transparent (st ≫ Li)) (hy : st ≫ Li ≠ 0) :
    (((ExtC).side true).probe.obj ◁ ((EDagC).adjoint Li ≫ Li)) ≫ ((ExtC).probeWordPassage ((ExtC).side true) T).map =
      ((ExtC).probeWordPassage ((ExtC).side true) T).map ≫ (((EDagC).adjoint Li ≫ Li) ▷ ((ExtC).side true).probe.obj) :=
  (Shc).isoRule O.res hV hp (actc) (ExtC) true ((ExtC).side true)
    (cell_ext_probe M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)
    (ChainData.FamilyLaws.laws (D := ExtC) (S := (ExtC).side) true)
    (ChainData.FamilyLaws.mul_actual (D := ExtC) (S := (ExtC).side) true)
    (ChainData.FamilyLaws.unit_actual (D := ExtC) (S := (ExtC).side) true)
    (Fine.wordCar (Pc) (rlc (.D true)).base) ((passc) (rlc (.D true)).base) (hostR).k (hostR).kiso (hostR).krange
    (hostR).hpA (hsdR)
    ⟨_, M.rightSide.ones_passesLiterally O hV hp pDR, M.rightSide.onesCol_S_ne_zero,
      M.rightSide.cut_unit_seed O hV hp _ pDR pAL pR1 pRv (M.outerFamily.sort_slotAt (sort := O.sort) false l₀)⟩
    ⟨1, 1, by rw [Matrix.conjTranspose_one, Matrix.mul_one, one_smul], one_ne_zero,
      fun Z hZ => M.rightSide.cut_cup_reads O hV hp _ pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt (sort := O.sort) false l₀) Z hZ⟩
    Li hLa hLi st ht hy

end SymPlGH.Evaluation.Odd.Record
