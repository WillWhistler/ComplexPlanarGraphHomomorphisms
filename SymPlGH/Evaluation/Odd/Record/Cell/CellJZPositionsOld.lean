module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZPositionMap
public import SymPlGH.Evaluation.Odd.Record.LeftOpenedRebase
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPositionNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKeptOld
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The push-forward of the comparison code to the code of the centre is natural for the outer codes (Lemma 15.17)

Lemma 15.17 (the maps defining the representative of a chain are natural for the passages of another copy `B`;
the crossings with the old codes are the old passage and its inverse).

* `codeCarrier_hom_of_old`: a map of opened words natural for the outer codes, compressed by the isometries of two new
  codes, is natural for the outer codes passing the codes;
* `oldMix_adj_natural_of_hom`: such a map of codes is natural for the inverse passages of the outer codes, the input
  `hO` of `openedNewCodes_T_natural`;
* `ofEquiv_conj₂`: the reading of a map at the opened coordinates, read back through the two permutations;
* `emb_rhat_jzPos`: the reading of the position map at the opened words, read back through the coordinates of the two
  codes, is its reading (the step from `rhat_oldNatural` to the push-forward `cellJZPush`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-- **A matrix read at permuted coordinates and read back through the two permutations is the matrix.** -/
theorem ofEquiv_conj₂ {A A' B B' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
    [DecidableEq B] [Fintype B'] [DecidableEq B'] (e : A ≃ B) (e' : A' ≃ B') (N : Matrix B' B ℂ) :
    (SymPlGH.OrderedCoordinateMatrix.ofEquiv e'.symm)ᴴ * N.submatrix e' e *
      SymPlGH.OrderedCoordinateMatrix.ofEquiv e.symm = N := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, SymPlGH.OrderedCoordinateMatrix.ofEquiv_apply,
    Equiv.eq_symm_apply]
  rw [e.sum_comp (fun y => if y = j then ∑ x_1, if e' x_1 = i then N (e' x_1) y else 0 else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [e'.sum_comp (fun y => if y = i then N y j else 0)]
  simp

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **A map of opened words natural for the outer codes, compressed by the isometries of two new codes, is natural for
the outer codes passing the codes** (Lemma 15.17, old naturality; Lemma 13.19). -/
theorem codeCarrier_hom_of_old (Os Ot : OpenedCode S) {R : Matrix (openedIdx S Ot.word) (openedIdx S Os.word) ℂ}
    (hR : CodeFamily.Carrier.Hom (oldCarrier S Os.word) (oldCarrier S Ot.word) R) :
    CodeFamily.Carrier.Hom Os.codeCarrier Ot.codeCarrier (Ot.embᴴ * (R * Os.emb)) :=
  (Os.hom_emb.comp hR).comp Ot.hom_emb.adjoint

/-- **A map of codes natural for the outer codes passing them is natural for the inverse passages of the outer
codes** (the crossings of the new codes with the outer lines). -/
theorem oldMix_adj_natural_of_hom (Os Ot : OpenedCode S) {M : Matrix Ot.code.H Os.code.H ℂ}
    (h : CodeFamily.Carrier.Hom Os.codeCarrier Ot.codeCarrier M) (o : Bool) :
    MatrixPassNatural (oldMix S Os.code Os.word Os.emb o)ᴴ (oldMix S Ot.code Ot.word Ot.emb o)ᴴ M := by
  have hb := (matrixCarrierNaturality_iff_block (Os.codeCarrier.pass o) (Ot.codeCarrier.pass o) M).mpr (h o)
  rw [Os.codeCarrier_pass, Ot.codeCarrier_pass] at hb
  exact passNatural_adjoint_of_carrier hb (Os.oldMix_unitary o).2 (Ot.oldMix_unitary o).1

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.RngY Notation.QPY
  Notation.JRgY Notation.InclY Notation.HostY Notation.CHPY

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
