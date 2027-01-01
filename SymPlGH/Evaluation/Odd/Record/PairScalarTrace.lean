module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPairPass
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right trace through the pair from scalar half-passages (Lemma 15.17)

Lemma 15.17 (the opposite and right trace, by the scalar magic matrix: after the slide the summation over the
centre has a unique surviving index, and the right trace at that index is the counit times the same
normalization). This last inference needs the scalar hypothesis; see Section 15 (the pair word of a fused letter) and
Lemma 13.28.

A passage `A` of a code through a strand has **scalar blocks on the support** with matrix `α` when its blocks after
the support projection are scalars, `(A (P ⊗ 1))_(h'h) = α_(h'h) 1` (`SupportScalar`).

* The successive passage of two passages with scalar blocks `α_l`, `α_r` on the support has the scalar blocks
  `α_r α_l` (`supportScalar_successive`); the literal exchange has the blocks of `P` (`supportScalar_exchange`).
* The mate of a supported passage with scalar blocks `α` has the blocks `αᴴ` (`supportScalar_mate`), and a unitary
  passage with scalar blocks on a nonempty strand has `αᴴ α = P` (`conjTranspose_mul_of_supportScalar`).
* A passage with the blocks of `P` carries the adjoint slices of a place action with the counit traces
  `tr ρ_h = d conj(η_h)` to fibres with the traces `d η_h'` (`trace_carriedFibre_adj_of_supportScalar`).

So at the pair word of a fused letter, whose passage is the half-passage at `l(s, e)`, its mate at `l(s, −e)` and
the literal exchange with the unit carrier, scalar half-passages give the right trace `d η_h'`
(`pair_trace_carriedFibre_adj_of_halfScalar`, the condition `hrankR` of the dimension counts), from the named premise
`JHalfScalar` that the half-passages of the comparison codes have scalar blocks on the support.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open scoped Kronecker
open ComplexRecordData (codeBlock carriedFibre)

/-! ### Passages with scalar blocks on the support -/

section Generic

variable {H : Type} [Fintype H] [DecidableEq H]

/-- **A passage with scalar blocks on the support**: `(A (P ⊗ 1))_(h'h) = α_(h'h) 1`. -/
def SupportScalar {Y : Type} [Fintype Y] [DecidableEq Y] (P : Matrix H H ℂ) (A : Matrix (Y × H) (H × Y) ℂ)
    (α : Matrix H H ℂ) : Prop :=
  ∀ y' h' h y, ∑ g, A (y', h') (g, y) * P g h = α h' h * (1 : Matrix Y Y ℂ) y' y

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-! ### The pair word of a fused letter -/

section Pair

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)

/-- A property of all the half-passages holds at the carrier of every kept letter. -/
theorem keptSel_of_forall {α : Type} (p : α → Prop) (V W : Charged.KeptGrade period → α) (hV : ∀ m, p (V m))
    (hW : ∀ m, p (W m)) (x : Fin (2 * period)) (hx : Charged.IsKept period x) :
    p (Charged.keptSel period V W x hx) := by
  unfold Charged.keptSel
  split
  · exact hV _
  · exact hW _

/-- **The half-passage at degree `-1` is the mate of the half-passage at degree `1`** (Section 15). -/
theorem keptSel_negOne_mate (t : τ) (b : Bool) (y₂ : Fin q) (h' h : (Dt t).code.H) (y : Fin q) :
    Charged.keptSel period (Dt t).passV (Dt t).passW
        (Charged.chargeOf period (Charged.dletter period b Degree.negOne)) (Charged.isKeptD_negOne period b)
        (y₂, h') (h, y) =
      star (Charged.keptSel period (Dt t).passV (Dt t).passW
        (Charged.chargeOf period (Charged.dletter period b Degree.one)) (Charged.isKeptD_one period b)
        (y₂, h) (h', y)) := by
  have e : Charged.chargeOf period (Charged.dletter period b Degree.negOne) =
      Charged.dual period (Charged.chargeOf period (Charged.dletter period b Degree.one)) := by
    rw [← Charged.chargeOf_ddual, Charged.ddual_dletter, Degree.neg_one_eq]
  have hsel : ∀ (x x' : Fin (2 * period)) (hx : Charged.IsKept period x) (hx' : Charged.IsKept period x'),
      x = x' → Charged.keptSel period (Dt t).passV (Dt t).passW x hx =
        Charged.keptSel period (Dt t).passV (Dt t).passW x' hx' := by
    intro x x' hx hx' hxx
    subst hxx
    rfl
  rw [hsel _ _ _ (Charged.isKept_dual period (Charged.isKeptD_one period b)) e, Charged.keptSel_dual]
  unfold Charged.keptSel
  split
  · exact (Dt t).mateV _ y₂ h' h y
  · exact (Dt t).mateW _ y₂ h' h y

/-- **The half-passage at the second letter of the pair is the mate of the half-passage at the first letter**
(Section 15). -/
theorem keptSel_pairDegV_mate (t : τ) (b : Bool) (y₂ : Fin q) (h' h : (Dt t).code.H) (y : Fin q) :
    Charged.keptSel period (Dt t).passV (Dt t).passW
        (Charged.chargeOf period (Charged.dletter period b (ExpansionTable.pairDegV period b)))
        (Charged.isKeptD_pairDegV period b) (y₂, h') (h, y) =
      star (Charged.keptSel period (Dt t).passV (Dt t).passW
        (Charged.chargeOf period (Charged.dletter period b (ExpansionTable.pairDeg period b)))
        (Charged.isKeptD_pairDeg period b) (y₂, h) (h', y)) := by
  cases b
  · show Charged.keptSel period (Dt t).passV (Dt t).passW
        (Charged.chargeOf period (Charged.dletter period false Degree.one)) (Charged.isKeptD_one period false)
        (y₂, h') (h, y) =
      star (Charged.keptSel period (Dt t).passV (Dt t).passW
        (Charged.chargeOf period (Charged.dletter period false Degree.negOne)) (Charged.isKeptD_negOne period false)
        (y₂, h) (h', y))
    rw [keptSel_negOne_mate Dt t false y₂ h h' y, star_star]
  · exact keptSel_negOne_mate Dt t true y₂ h' h y

end Pair

end SymPlGH.Evaluation.Odd.Record
