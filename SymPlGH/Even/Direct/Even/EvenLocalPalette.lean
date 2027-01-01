module

public import SymPlGH.Even.Direct.Even.EvenCodeCoproducts
public import SymPlGH.Even.Direct.Even.EvenRouteFrameUnit
public import SymPlGH.Evaluation.Odd.Fine.PlacedFrameBank
public import SymPlGH.Problem.Native.NativeControlFieldExtension
public import SymPlGH.Problem.Masked.MaskedClassPaidBraid

/-!
# Adjoints and the empty wire on the local palette with extended coefficients

Theorem 14.1 (every generator realised at a boundary fixing shores and charges), Lemma 14.24, with
Lemma 13.28.

A mirror placement of a residue palette is a mirror placement of the palette with its orders reduced modulo a period
(`mirrorLoosened`), and with the mirror reads of the palette and a conjugation of the extended field, the bank of the
local palette with extended coefficients is closed under adjoints (`localExt_adjointClosed`). The identity of the
empty word is a member of it (`localExt_emptyWire`): the counit of a placed code after its unit is the number of its
atoms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Even.Record
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces Word
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **A mirror placement of the palette with its orders reduced modulo a period**: the same period and labels; the
reduced orders divide the orders, and the grade law descends to the reduced orders. -/
def mirrorLoosened (M : MarkedMirrorPlacement R) (period : ℕ) : MarkedMirrorPlacement (R.phaseLoosened period) where
  period := M.period
  positive := M.positive
  leftDivides := (Nat.gcd_dvd_left _ _).trans M.leftDivides
  rightDivides := (Nat.gcd_dvd_left _ _).trans M.rightDivides
  leftLabel := M.leftLabel
  rightLabel := M.rightLabel
  left_grade m := by
    change (((R.left_grade (M.leftLabel m) % (R.leftOrder.gcd period) : ℕ)) : ZMod (R.leftOrder.gcd period)) =
      -((R.left_grade m % (R.leftOrder.gcd period) : ℕ) : ZMod (R.leftOrder.gcd period))
    rw [ZMod.natCast_mod, ZMod.natCast_mod]
    have h := congrArg (ZMod.castHom (Nat.gcd_dvd_left R.leftOrder period) (ZMod (R.leftOrder.gcd period)))
      (M.left_grade m)
    rw [map_natCast, map_neg, map_natCast] at h
    exact h
  right_grade m := by
    change (((R.right_grade (M.rightLabel m) % (R.rightOrder.gcd period) : ℕ)) : ZMod (R.rightOrder.gcd period)) =
      -((R.right_grade m % (R.rightOrder.gcd period) : ℕ) : ZMod (R.rightOrder.gcd period))
    rw [ZMod.natCast_mod, ZMod.natCast_mod]
    have h := congrArg (ZMod.castHom (Nat.gcd_dvd_left R.rightOrder period) (ZMod (R.rightOrder.gcd period)))
      (M.right_grade m)
    rw [map_natCast, map_neg, map_natCast] at h
    exact h

variable {E : ExactFieldPresentation} (period : ℕ) (lift : P.field.K →+* E.K)
  (keep : ∀ z, E.complexEmbedding (lift z) = P.field.complexEmbedding z)

include keep in
/-- **The bank of the local palette with extended coefficients is closed under adjoints**, through the mirror of the
palette and a conjugation of the extended field. -/
theorem localExt_adjointClosed (M : MarkedMirrorPlacement R)
    (edge : ∀ i j, P.field.complexEmbedding (P.block i j ^ (M.period - 1)) =
      star (P.field.complexEmbedding (P.block i j)))
    (left : ∀ m i, P.field.complexEmbedding (P.leftFields.get (M.leftLabel m) i) =
      star (P.field.complexEmbedding (P.leftFields.get m i)))
    (right : ∀ m j, P.field.complexEmbedding (P.rightFields.get (M.rightLabel m) j) =
      star (P.field.complexEmbedding (P.rightFields.get m j)))
    (conjE : E.K →+* E.K) (compatibleE : ∀ z, E.complexEmbedding (conjE z) = star (E.complexEmbedding z)) :
    (localExt R period lift).AdjointClosed := by
  intro a b I J _ _ u v p p' A B T h
  obtain ⟨e₁, l₁, r₁⟩ := MarkedMirrorPlacement.coefficientExtend_complexRead lift keep (mirrorLoosened M period)
    edge left right
  exact (localExt R period lift).currentCodeMapBank_adjoint ((mirrorLoosened M period).coefficientExtend lift)
    e₁ l₁ r₁ conjE compatibleE h

namespace ExchangeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : ExchangeFamily R σ)

include keep in
/-- **The identity of the empty word is a member** of the local palette with extended coefficients: the counit of a
placed code after its unit is the number of its atoms. -/
theorem localExt_emptyWire (M : MarkedMirrorPlacement R)
    (edge : ∀ i j, P.field.complexEmbedding (P.block i j ^ (M.period - 1)) =
      star (P.field.complexEmbedding (P.block i j)))
    (left : ∀ m i, P.field.complexEmbedding (P.leftFields.get (M.leftLabel m) i) =
      star (P.field.complexEmbedding (P.leftFields.get m i)))
    (right : ∀ m j, P.field.complexEmbedding (P.rightFields.get (M.rightLabel m) j) =
      star (P.field.complexEmbedding (P.rightFields.get m j)))
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, P.field.complexEmbedding (conj z) =
      star (P.field.complexEmbedding z)) (s : σ)
    (unit : unitColumn (F.X s) ∈ R.currentCodeMapBank (fun i : Fin 0 => i.elim0) (F.word s) 0 0
      (emptyChart q) (F.chart s)) :
    (1 : Matrix Unit Unit ℂ) ∈ (localExt R period lift).currentCodeMapBank
      (shores (.empty : Decision.Spaces.Word (Typed.Letter (localExt R period lift))))
      (shores (.empty : Decision.Spaces.Word (Typed.Letter (localExt R period lift))))
      (currents (.empty : Decision.Spaces.Word (Typed.Letter (localExt R period lift))))
      (currents (.empty : Decision.Spaces.Word (Typed.Letter (localExt R period lift))))
      (emptyChart q) (emptyChart q) := by
  have u := localUnit_mem F period lift keep s unit
  have c := localCounit_mem F period lift keep M edge left right conj compatible s unit
  have sc := (localExt R period lift).currentCodeMapBank_series
    (by convert (localPlacement F period lift keep s).wordChart_iso) u c
  have e : (unitColumn (F.X s))ᴴ * unitColumn (F.X s) = ((Fintype.card (F.X s) : ℕ) : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    ext i j
    simp [unitColumn, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [e] at sc
  exact SymPlGH.Evaluation.Odd.Fine.bank_of_natCast_smul Fintype.card_ne_zero sc

end ExchangeFamily

end SymPlGH.Record.Direct
