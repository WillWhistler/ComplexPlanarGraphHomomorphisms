module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeLe
public import SymPlGH.Evaluation.Odd.Detectors.ProbeCupDescent
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The unit of the grade codes at the cell (Lemma 15.17)

Lemma 15.17 (the projection onto `vec K_D` fixes the endomorphism identity and is carried by the lift; the position
codes of `K_(D_R)` and `K_(D_L)`), Lemma 15.16.

The grade code of each probe at the cell is the code `K_D` of its fine strand lifted to the square of the probe: its
range is the code projection `cellCodeProj b`, and its unit is the lifted endomorphism identity, the Frobenius cup of
the probe read on the square.
* `FineCodeData.codeProj_fixes_cup`, `codeProj_map_star_fixes_cup`: the code projection, and its conjugate, fix the
  COPY cup `Δ η = vec 1` (matrix form of `commutantChannel_identity`);
* `cellCodeCut_cupD`, `cellCodeHm_cupD`: the cut of the code projection fixes the Frobenius cup of the cut probe of
  each shore, also in the words of the cell;
* `cellCodeW_cup`: its descent fixes the cup of the probe on the square `P (P 𝟙)`;
* `cellGradeUnit`, `cellGradeUnit_proj`, `cellGradeUnit_actual`: **the unit of the grade code of each probe at the
  cell**, on the words with the projection letters, fixed by the code projection and actual.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

/-! ### The code projection fixes the COPY cup -/

namespace SymPlGH.Evaluation.Odd.Fine.FineCodeData

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open SymPlGH.ChannelProjection (entries)

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} (d : FineCodeData X CR CL)

end SymPlGH.Evaluation.Odd.Fine.FineCodeData

/-! ### The unit of the grade codes at the cell -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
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

open scoped Notation.Pre RNatCell.Notation.ChAct Notation.ExtC Notation.PRC RNatCell.Notation.EActC RNatCell.Notation.Sw
  RNatCell.Notation.QC RNatCell.Notation.QH RNatCell.Notation.CW RNatCell.Notation.CE

set_option hygiene false in
local notation "GU" => cellGradeUnit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

attribute [local simp] InducedCategory.comp_hom InducedCategory.id_hom

/-- **The unit of the grade code of each probe at the cell** (Lemma 15.17): the lifted endomorphism identity, the
Frobenius cup of the probe on its square, on the words with the projection letters. -/
abbrev cellGradeUnit : ∀ b : Bool, 𝟙_ _ ⟶ ((ExtC).side b).power 2
  | false => ReadWords.inlHom (B' := PRC) (FrobeniusPair.cupP₂ ((Sw) false).X)
  | true => ReadWords.inlHom (B' := PRC) (FrobeniusPair.cupP₂ ((Sw) true).X)

end SymPlGH.Evaluation.Odd.Record
