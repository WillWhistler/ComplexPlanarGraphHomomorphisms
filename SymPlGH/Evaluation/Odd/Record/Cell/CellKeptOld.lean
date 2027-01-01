module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellKeptCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadOld
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The old naturality of the readings at the opened words of the cell (Lemma 15.17)

Lemma 15.17 (the maps defining the representative of a chain are natural
for the passages of another copy `B`), Section 13 (maps of carriers natural for the codes).

A map of carriers natural for the codes is natural on new coordinates of its carriers (`Carrier.Hom.ofEquiv`). At the
cell of a support pair, the reading of an actual map at every point pair is natural for the outer codes passing the
pins and the base words (`pairReadAll_oldNatural`); read on the coordinates of the opened words, whose old carriers
are those of the pins and the base words (`oldCarrier_kept`), the reading of an actual map between words of the cell
is natural for the outer codes passing the opened words (`rhat_oldNatural`). So the range of a code on its range at
its opened word is natural for the outer codes (`CellWordCode.oldE_R`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Reindex

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {X X' Z Z' : Type} [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']

/-- **A map of carriers natural for the codes is natural on new coordinates of its carriers.** -/
theorem _root_.SymPlGH.Evaluation.Frames.CodeFamily.Carrier.Hom.ofEquiv {P : F.Carrier X} {Q : F.Carrier Z}
    {M : Matrix Z X ℂ} (h : CodeFamily.Carrier.Hom P Q M) (e : X' ≃ X) (e' : Z' ≃ Z) :
    CodeFamily.Carrier.Hom (P.ofEquiv e) (Q.ofEquiv e') (M.submatrix e' e) := by
  intro s a b
  rw [CodeFamily.Carrier.ofEquiv_pass, CodeFamily.Carrier.ofEquiv_pass, passageBlock_reindexCarrier,
    passageBlock_reindexCarrier, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h s a b]

end Reindex

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY Notation.CBaseY Notation.PBY

/-- **The reading of an actual map between words of the cell is natural for the outer codes passing the opened
words** (Lemma 15.17, old naturality). -/
theorem rhat_oldNatural {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    CodeFamily.Carrier.Hom (oldCarrier S (keptWord Y V)) (oldCarrier S (keptWord Y W)) (rhat Y g) := by
  rw [show oldCarrier S (keptWord Y V) = _ from oldCarrier_kept Y V,
    show oldCarrier S (keptWord Y W) = _ from oldCarrier_kept Y W]
  exact (pairReadAll_oldNatural Y hg).ofEquiv ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y V))
    ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y W))

namespace CellWordCode

variable {Y} {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- **The range of a code on its range at its opened word is natural for the outer codes** (`OpenedCode.oldE`). -/
theorem oldE_R : CodeFamily.Carrier.Hom (oldCarrier S (keptWord Y U)) (oldCarrier S (keptWord Y U))
    (K.embR * K.embRᴴ) := by
  rw [K.embR_range]
  exact rhat_oldNatural Y K.he

end CellWordCode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
