module

public import SymPlGH.Evaluation.Odd.Typed.PaletteBank
public import SymPlGH.Evaluation.Odd.BankTypedRealization
public import SymPlGH.Evaluation.Odd.Record.ChargedCouponMembers

/-!
# The coupons of the charged datum as bank members at the pin charts

See Theorem 15.22 and Lemmas 15.7 and 13.25.

A typed word is read on colour tuples through the pin charts of its letters (`wordPinChart`): the right letters
through the control pins, the left letters through the left colour pins, a word through the ordered product. The
typed reading of these charts is the identity (`typedChart_wordPinChart`), and they vanish off the typed tuples
(`wordPinChart_typed`). So every coupon of the charged datum is zero or a nonzero multiple of a member of the
code-map bank of the local palette at the pin charts of its two words (`chargedCoupon_mem_bank`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Typed

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The pin embedding of the colours of a shore. -/
def shorePinEmbedding : Bool → (Fin q ↪ (Fin 1 → Fin q ⊕ Fin q))
  | false => leftColourEmbedding q q
  | true => controlEmbedding q q

/-- **The pin chart of a typed word**: each letter through the pins of its shore, a word through the ordered
product. -/
def wordPinChart : (W : Word (Letter R)) → Matrix (Fin (len W) → Fin q ⊕ Fin q) (Index (fun _ : Letter R => q) W) ℂ
  | .empty => fun _ _ => 1
  | .letter a => physicalPinChart (shorePinEmbedding a.1)
  | .tensor X Y => orderedProductChart (wordPinChart X) (wordPinChart Y)

/-- Entrywise formula for the pin chart of an embedding. -/
theorem physicalPinChart_apply' {I B : Type} [DecidableEq B] (f : I ↪ B) (z : B) (x : I) :
    physicalPinChart f z x = if z = f x then 1 else 0 := rfl

/-- The shore pin embedding sends `x` to the constant word of its shore colour. -/
theorem shorePinEmbedding_apply (s : Bool) (x : Fin q) :
    shorePinEmbedding s x = fun _ => shoreColour s x := by
  cases s <;> rfl

/-- The pin chart of a shore at a typed letter is the identity matrix. -/
theorem pinChart_typedLetter (s : Bool) (i x : Fin q) :
    physicalPinChart (shorePinEmbedding s) (fun _ => shoreColour s i) x = (1 : Matrix (Fin q) (Fin q) ℂ) i x := by
  rw [physicalPinChart_apply', shorePinEmbedding_apply, Matrix.one_apply]
  by_cases h : i = x
  · subst h; simp
  · have h' : ¬ (fun _ : Fin 1 => shoreColour s i) = fun _ => shoreColour s x := fun e =>
      h (shoreColour_injective s (congrFun e 0))
    rw [ite_eq_right h', ite_eq_right h]

/-- The pin chart vanishes at a word not of one shore. -/
theorem pinChart_untyped (s : Bool) (z : Fin 1 → Fin q ⊕ Fin q) (hz : ¬ ∀ j, shoreSide (z j) = s) (x : Fin q) :
    physicalPinChart (shorePinEmbedding s) z x = 0 := by
  rw [physicalPinChart_apply', shorePinEmbedding_apply]
  refine ite_eq_right_iff.mpr fun e => absurd (fun j => ?_) hz
  rw [e]
  exact shoreSide_shoreColour s x

/-- The typed chart of the pin chart of a word is the identity. -/
theorem typedChart_wordPinChart : ∀ W : Word (Letter R), typedChart W (wordPinChart W) = 1
  | .empty => by
    ext i x
    simp [typedChart, wordPinChart]
  | .letter a => by
    ext i x
    exact pinChart_typedLetter a.1 i x
  | .tensor X Y => by
    show typedChart (.tensor X Y) (orderedProductChart (wordPinChart X) (wordPinChart Y)) = 1
    rw [typedChart_tensor, typedChart_wordPinChart X, typedChart_wordPinChart Y, one_kronecker_one]

/-- The pin chart of a word vanishes off the typed words. -/
theorem wordPinChart_typed : ∀ (W : Word (Letter R)) (z : Fin (len W) → Fin q ⊕ Fin q),
    ¬ (∀ j, shoreSide (z j) = shores W j) → ∀ x, wordPinChart W z x = 0
  | .empty, _, hz, _ => absurd (fun j => j.elim0) hz
  | .letter a, z, hz, x => pinChart_untyped a.1 z hz x
  | .tensor X Y, z, hz, x => by
    show orderedProductChart (wordPinChart X) (wordPinChart Y) z x = 0
    exact orderedProductChart_typed X Y _ _ (wordPinChart_typed X) (wordPinChart_typed Y) z hz x

end SymPlGH.Evaluation.Odd.Typed

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame
open PlanarCounting.Statement (ExactFieldPresentation)

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} (D : FramedProductData P Rp) (period : ℕ)
  [NeZero period]

local notation "Rl" => FramedCyclicPresentation.localPalette D period
local notation "hLo" => localPalette_leftOrder_dvd D period
local notation "hRo" => localPalette_rightOrder_dvd D period

end SymPlGH.Evaluation.Odd.Record
