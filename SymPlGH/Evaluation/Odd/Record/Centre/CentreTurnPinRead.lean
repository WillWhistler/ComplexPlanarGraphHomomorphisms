module

public import SymPlGH.Evaluation.Odd.Codes.PinReadAction
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedAction
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinAct
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned action of a range vector of the centre read pin by pin (Lemma 15.17)

Lemma 15.17 (reading the diagonal: the copy of the centre acts on the letter at each pin by a
multiple of the block of the pin, `κ(j_i ⊗ x) = x p_i`).

At the cell, for a code `K` on the host word with projection `e`, the action of a range vector `a` of `K` on the head
letter through the turned action, `Σ_w embR_(w a) A_w` with `A = centreTurnAct κ e`, is
`Σ_p (κ μ_(a p)) Q_p` whenever the reading of the turned action of the centre applied to the range vector is, at every
pin `p`, the multiple `μ_(a p)` of the junction block `Q_p` (`sum_embR_centreTurnAct_of_pin`). This is the premise
`hpt` of `centrePinScalar_of_range`, with the coefficient `κ μ_(a p)` named.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.HostY

variable {U : Detectors.Alpha.AWords (LObjY)} {e₀ : U ⟶ U} {mu₀ : U ⊗ U ⟶ U}
  {u₀ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}

/-- Entrywise formula for a permutation matrix followed by `M`. -/
theorem ofEquiv_mul_apply_cell {X X' A : Type} [Fintype X] [Fintype X'] [DecidableEq X'] (f : X ≃ X')
    (M : Matrix X A ℂ) (y : X') (a : A) : (ofEquiv f * M) y a = M (f.symm y) a := by
  simp only [Matrix.mul_apply, SymPlGH.OrderedCoordinateMatrix.ofEquiv_apply, ite_mul, one_mul, zero_mul]
  rw [← Equiv.sum_comp f.symm]
  simp

/-- The range vectors of a code at its opened word are its range vectors at the tuples and coordinates. -/
theorem embR_apply (K : CellWordCode Y U e₀ mu₀ u₀) (w : openedIdx S (keptWord Y U)) (a : K.codeR.H) :
    K.embR w a = K.rangeIso (keptIdxEquiv Y U w) a :=
  ofEquiv_mul_apply_cell (keptIdxEquiv Y U).symm K.rangeIso w a

variable {e : (HostY).obj ⟶ (HostY).obj} {mu : (HostY).obj ⊗ (HostY).obj ⟶ (HostY).obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (HostY).obj}

end RNatCell

end SymPlGH.Evaluation.Odd.Record
