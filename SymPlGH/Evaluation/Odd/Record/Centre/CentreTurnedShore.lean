module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedUnit
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostActionAlg
public import SymPlGH.Evaluation.Odd.Codes.ConjAct
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSource
public import SymPlGH.Evaluation.Odd.Record.OuterAlgebraic
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartLeftAct
public import SymPlGH.Evaluation.Odd.Record.ComplexEmbeddingAlgebraic
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The turned action of the centre on both shores: its scale, its laws and its algebraic entries (Lemma 15.17)

With the scale `κ = a / s` (`a` the scale of the product of the code of the centre, `s` the scale of `W.dualEnd`), the
turned action of the coordinates of the opened host word is multiplicative and unital (`centreTurnAct_mul_kappa`,
`centreTurnAct_unit_kappa`); conjugated by the unitary `U` of a kept grade it keeps these laws (the action on the
fused letter of the right shore, `conjAct`). Its entries are algebraic, `κ` being algebraic and the reading of an
actual map having algebraic entries (`centreTurnAct_algebraic`, `conjAct_algebraic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

/-- **The conjugate action has algebraic entries** when the action and the unitary have. -/
theorem conjAct_algebraic {X Y : Type} [Fintype Y] {U : Matrix Y Y ℂ} {A : X → Matrix Y Y ℂ}
    (hU : ∀ i j, IsAlgebraic ℚ (U i j)) (hA : ∀ w i j, IsAlgebraic ℚ (A w i j)) (w : X) :
    ∀ i j, IsAlgebraic ℚ (conjAct U A w i j) :=
  SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.conjTranspose hU) (hA w)) hU

/-- `(a / s) (a / s) s = (a / s) a` for `s ≠ 0`. -/
theorem div_mul_div_mul_self {a s : ℂ} (hs : s ≠ 0) : a / s * (a / s) * s = a / s * a := by
  rw [mul_assoc, div_mul_cancel₀ _ hs]

/-- `(a / s) b s = 1` for `s ≠ 0` and `a b = 1`. -/
theorem div_mul_mul_self_of {a b s : ℂ} (hs : s ≠ 0) (hab : a * b = 1) : a / s * b * s = 1 := by
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hs, hab]

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.PosEY Notation.VIY Notation.WY Notation.padIncl_2 Notation.BraidedY
  Notation.HostY Notation.YB Notation.CBaseY Notation.ExtCY_2 Notation.CrossEY Notation.MuCY Notation.padιY Notation.sY
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.EDagY
  Notation.ιP Notation.MP Notation.CentreNY Notation.CentreY Notation.AWY Notation.Unit₀Y_2

/-! ### The scale of the turned action -/

/-- The scale of `W.dualEnd` is algebraic. -/
theorem sY_algebraic : IsAlgebraic ℚ (sY) :=
  (hadamardClassScale_algebraic _).mul (((hadamardClassScale_algebraic _).mul (hadamardClassScale_algebraic _)).mul
    (isAlgebraic_natCast (R := ℚ) (A := ℂ) _))

/-- **The scale of the turned action of the centre**: `κ = a / s`. -/
abbrev centreKappa : ℂ := (zWordCode Y).a / (sY)

/-- The scale of the turned action in the spelling of the scale of the field (`centreTurnScale_field`). -/
theorem centreKappa_eq_turnScale : centreKappa Y = (zWordCode Y).a /
    (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
      chartUnitScale (Fin q) pair.leftSupport) :=
  rfl

set_option maxHeartbeats 1600000 in
/-- The scale `κ` of the centre is algebraic. -/
theorem centreKappa_algebraic : IsAlgebraic ℚ (centreKappa Y) := by
  obtain ⟨t, _, ht⟩ := (zWordCode Y).a_field
  have ha : IsAlgebraic ℚ (zWordCode Y).a := ht ▸ isAlgebraic_complexEmbedding_record _ t
  exact mem_algebraicClosure_iff.mp (div_mem (mem_algebraicClosure_iff.mpr ha)
    (mem_algebraicClosure_iff.mpr sY_algebraic))

/-- The scale `κ` satisfies `κ κ s = κ a` with `a` the multiplication scale of the word code. -/
theorem centreKappa_mul : centreKappa Y * centreKappa Y * (sY) = centreKappa Y * (zWordCode Y).a :=
  Codes.div_mul_div_mul_self (chartScale_ne Y)

/-- The scale `κ` satisfies `κ b s = 1` with `b` the unit scale of the word code. -/
theorem centreKappa_unit : centreKappa Y * (zWordCode Y).b * (sY) = 1 :=
  Codes.div_mul_mul_self_of (chartScale_ne Y) (zWordCode Y).hab

/-! ### The laws on the two shores -/

/-- **The turned action of the coordinates at the scale `κ` is multiplicative.** -/
theorem centreTurnAct_mul_kappa (w w' : openedIdx S (keptWord Y (HostY).obj)) :
    centreTurnAct Y (centreKappa Y) (CentreY).e w * centreTurnAct Y (centreKappa Y) (CentreY).e w' =
      ∑ v, (zWordCode Y).mulW v (w, w') • centreTurnAct Y (centreKappa Y) (CentreY).e v :=
  centreTurnAct_mul Y (centreKappa Y) (centreKappa_mul Y) w w'

/-- **The turned action of the coordinates at the scale `κ` is unital.** -/
theorem centreTurnAct_unit_kappa :
    ∑ w, (zWordCode Y).unitW w () • centreTurnAct Y (centreKappa Y) (CentreY).e w = 1 :=
  centreTurnAct_unit Y (centreKappa Y) (centreKappa_unit Y)

/-- **The turned action conjugated by the unitary of a kept grade is multiplicative** (the right shore). -/
theorem conjAct_centreTurnAct_mul (m : Charged.KeptGrade period) (w w' : openedIdx S (keptWord Y (HostY).obj)) :
    Codes.conjAct (srcMat D m) (centreTurnAct Y (centreKappa Y) (CentreY).e) w *
        Codes.conjAct (srcMat D m) (centreTurnAct Y (centreKappa Y) (CentreY).e) w' =
      ∑ v, (zWordCode Y).mulW v (w, w') • Codes.conjAct (srcMat D m) (centreTurnAct Y (centreKappa Y) (CentreY).e) v :=
  Codes.conjAct_mul (srcMat_unitary Y.M m) (centreTurnAct_mul_kappa Y) w w'

/-- **The turned action conjugated by the unitary of a kept grade is unital.** -/
theorem conjAct_centreTurnAct_unit (m : Charged.KeptGrade period) :
    ∑ w, (zWordCode Y).unitW w () • Codes.conjAct (srcMat D m) (centreTurnAct Y (centreKappa Y) (CentreY).e) w = 1 :=
  Codes.conjAct_unit (srcMat_iso Y.M m) (centreTurnAct_unit_kappa Y)

/-- **The turned action conjugated by the unitary of a kept grade keeps the range law.** -/
theorem conjAct_centreTurnAct_range (m : Charged.KeptGrade period) (v : openedIdx S (keptWord Y (HostY).obj)) :
    ∑ w, ((zWordCode Y).embR * ((zWordCode Y).embR)ᴴ) w v •
        Codes.conjAct (srcMat D m) (centreTurnAct Y (centreKappa Y) (CentreY).e) w =
      Codes.conjAct (srcMat D m) (centreTurnAct Y (centreKappa Y) (CentreY).e) v :=
  Codes.conjAct_range (srcMat D m) (centreTurnAct_range (zWordCode Y) (centreKappa Y)) v

/-! ### Algebraic entries -/

/-- **The turned action of the coordinates has algebraic entries.** -/
theorem centreTurnAct_algebraic (w : openedIdx S (keptWord Y (HostY).obj)) :
    ∀ i j, IsAlgebraic ℚ (centreTurnAct Y (centreKappa Y) (CentreY).e w i j) := fun _ _ =>
  (centreKappa_algebraic Y).mul (pairReadAll_algebraic Y (centreTurn_actual Y (zWordCode Y).he) _ _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
