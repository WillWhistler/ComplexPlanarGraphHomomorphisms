module

public import SymPlGH.Problem.Masked.MaskedHadamardBank
public import SymPlGH.Problem.Placed.PlacedMaskedReturn
public import SymPlGH.Problem.Native.NativeNeutralIdentity
public import SymPlGH.Problem.Marked.MarkedConjugate
public import SymPlGH.Problem.NeutralSupportedPairBank

/-!
# The placed fine row projection

The product of the masked return and its reflected conjugate
eliminates the row phases. Its anchor entry supplies the field
scale of the uniform projection on the fine classes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "read" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))
abbrev PlacedPlacedFineClassProjection.leftSite : Fin 1 → Bool := fun _ => false
open PlacedPlacedFineClassProjection
abbrev PlacedPlacedFineClassProjection.pins (a b : Fin q) :=
  operatorContour (fun _ : Fin 1 => (Sum.inl a : Fin q ⊕ Fin q)) (fun _ : Fin 1 => Sum.inl b)
abbrev PlacedPlacedFineClassProjection.Width := Fin (Fintype.card (Fin q) / S.card)

/-- The neutral two-port class projector on the original row colours. -/
structure PlacedFineClassProjection (R : ResiduePalette P)
    (C : MaskedHadamardClassNumbering (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b)) S) where
  gadget : ResidueBoundaryGadget R (operatorContour leftSite leftSite)
  neutral : gadget.HasNeutralPorts
  scalar : P.field.K
  scalarLive : scalar ≠ 0
  readback : ∀ a b, read (scalar * gadget.tensor (pins a b)) =
    if (C.row a).2 = (C.row b).2 then (Fintype.card (Width (q := q) (S := S)) : ℂ)⁻¹ else 0

/-- The class projection is the Schur norm of the masked return,
normalized from one actual diagonal entry in the coefficient field. -/
theorem PlacedMaskedReturn.nonempty_fineClassProjection (G : PlacedMaskedReturn R S)
    (C : MaskedHadamardClassNumbering
      (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b)) S)
    (F : MaskedDoubleHadamardForm C) (hadamard : Matrix.IsHadamard H)
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, read (P.block x y ^ (M.period-1)) = star (read (P.block x y)))
    (left : ∀ m x, read (P.leftFields.get (M.leftLabel m) x) = star (read (P.leftFields.get m x)))
    (right : ∀ m y, read (P.rightFields.get (M.rightLabel m) y) = star (read (P.rightFields.get m y))) :
    Nonempty (PlacedFineClassProjection R C) := by
  let U := G.gadget.joinParallel (G.gadget.conjugateMarked M)
  let d := Fintype.card (Width (q := q) (S := S))
  let anchor := U.tensor (pins C.anchor.val C.anchor.val)
  let s := read G.scale
  let amplitude : ℂ := (S.card : ℂ) * s
  have port (i : Fin 2) : operatorContour leftSite leftSite i = false := by
    fin_cases i <;> rfl
  have neutral : U.HasNeutralPorts := by
    intro i
    change R.CurrentNeutral (operatorContour leftSite leftSite i) (U.portCurrent i)
    rw [port,ResiduePalette.CurrentNeutral]
    change ((G.gadget.joinParallel (G.gadget.conjugateMarked M)).portCurrent i).1 = 0
    rw [joinParallel_leftCurrent _ _ i (port i),conjugateMarked_current,Prod.fst_neg,add_neg_cancel]
  have sLive : s ≠ 0 := (map_ne_zero read).mpr G.scaleLive
  have ampLive : amplitude ≠ 0 := mul_ne_zero
    (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨C.anchor.val,C.anchor.property⟩).ne') sLive
  have raw (a b : Fin q) :
      read (U.tensor (pins a b)) =
        if (C.row a).2 = (C.row b).2 then amplitude * star amplitude else 0 := by
    have mate := G.gadget.conjugateMarked_tensor M read ((starRingEnd ℂ).comp read)
      edge left right (pins a b)
    have gram : read (G.scale⁻¹ * G.gadget.tensor (pins a b)) = ∑ j ∈ S, H a j * star (H b j) :=
      G.readback a b
    rw [F.referenceMask_gram a b,map_mul,map_inv₀] at gram
    have unscaled : read (G.gadget.tensor (pins a b)) =
        if (C.row a).2 = (C.row b).2 then amplitude * (H a C.anchor.val * star (H b C.anchor.val))
        else 0 := by
      calc
        _ = s * (s⁻¹ * read (G.gadget.tensor (pins a b))) := by rw [mul_inv_cancel_left₀ sLive]
        _ = _ := by
          rw [gram]
          split <;> simp [amplitude,s,mul_comm,mul_left_comm]
    have readU : read (U.tensor (pins a b)) =
        read (G.gadget.tensor (pins a b)) * star (read (G.gadget.tensor (pins a b))) := by
      change read ((G.gadget.joinParallel (G.gadget.conjugateMarked M)).tensor (pins a b)) = _
      rw [joinParallel_tensor,map_mul,mate]
      rfl
    rw [readU,unscaled]
    split
    · have unit : (H a C.anchor.val * star (H b C.anchor.val)) *
        star (H a C.anchor.val * star (H b C.anchor.val)) = 1 := by
        simp only [star_mul,star_star]
        calc
          _ = (H a C.anchor.val * star (H a C.anchor.val)) *
            (H b C.anchor.val * star (H b C.anchor.val)) := by ring
          _ = _ := by rw [Unitary.mul_star_self_of_mem (hadamard.apply_mem a C.anchor.val),
            Unitary.mul_star_self_of_mem (hadamard.apply_mem b C.anchor.val),mul_one]
      rw [star_mul]
      calc
        _ = amplitude * star amplitude *
            ((H a C.anchor.val * star (H b C.anchor.val)) *
              star (H a C.anchor.val * star (H b C.anchor.val))) := by ring
        _ = _ := by rw [unit,mul_one]
    · simp
  have anchorRead : read anchor = amplitude * star amplitude := by
    simpa only [anchor,ite_true] using raw C.anchor.val C.anchor.val
  have anchorLive : read anchor ≠ 0 := by
    rw [anchorRead]
    exact mul_ne_zero ampLive (star_ne_zero.mpr ampLive)
  have dLive : (d : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨C.referenceClass⟩).ne'
  let t : P.field.K := ((d : P.field.K) * anchor)⁻¹
  have tLive : t ≠ 0 := (map_ne_zero read).mp (by
    rw [show t = ((d : P.field.K) * anchor)⁻¹ from rfl,map_inv₀,map_mul,map_natCast]
    exact inv_ne_zero (mul_ne_zero dLive anchorLive))
  refine ⟨⟨U,neutral,t,tLive,?_⟩⟩
  intro a b
  rw [map_mul,show t = ((d : P.field.K) * anchor)⁻¹ from rfl,map_inv₀,map_mul,map_natCast,raw a b]
  split
  · rw [← anchorRead,_root_.mul_inv_rev,mul_comm (read anchor)⁻¹,mul_assoc,
      inv_mul_cancel₀ anchorLive,mul_one]
  · rw [mul_zero]

end SymPlGH.TwoSorted
