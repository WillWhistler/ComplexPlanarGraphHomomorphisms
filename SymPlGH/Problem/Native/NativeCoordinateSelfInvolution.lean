module

public import SymPlGH.Problem.Native.NativeReferenceResidual
public import SymPlGH.Problem.CurrentCodeMapBank

/-!
# A paid self passage with fixed copied columns

The original marked adjoint has the same copied columns. Cofacial
comparison with the paid COPY on the self-dual code chart identifies the
passage with its adjoint.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.NativeProbeExchange

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C : Type} [Fintype C] [DecidableEq C] [Nonempty C] {word : Fin n → Bool}
  {J : Matrix (Fin n → Fin l ⊕ Fin r) C ℂ}

local notation "read" => P.field.complexEmbedding
local notation "Δ" => (coordinateCopy (C := C))
local notation "pair" => Fin.append word word

/-- The original paid self exchange is involutive if it fixes each
copied class vector on the self-dual chart. -/
theorem self_of_paidCopiedDiagonal (X : NativeProbeExchange R read word word J J)
    (iso : Jᴴ * J = 1) (reverseWord : word ∘ Fin.rev = word) (dual : reverseDualProbeChart J = J)
    (fixed : X.exchange * Δ = Δ)
    (copy : Δ ∈ R.currentCodeMapBank word pair 0 0 J (orderedProductChart J J))
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, read (conj z) = star (read z))
    (edge : ∀ i j, read (P.block i j ^ (M.period-1)) = star (read (P.block i j)))
    (left : ∀ i j, read (P.leftFields.get (M.leftLabel i) j) = star (read (P.leftFields.get i j)))
    (right : ∀ i j, read (P.rightFields.get (M.rightLabel i) j) = star (read (P.rightFields.get i j)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour pair pair)).Finite) :
    X.exchangeᴴ = X.exchange ∧ X.exchange * X.exchange = 1 := by
  obtain ⟨G,s,sLive,sRead⟩ := copy
  have units := X.units.adjoint (probeExchange_reflection X.exchange X.iso X.coiso X.copyLeft X.copyRight)
  let Y : UnitaryPlacement R read word word J J := {
    exchange := X.exchangeᴴ
    iso := by simpa only [Matrix.conjTranspose_conjTranspose] using X.coiso
    coiso := by simpa only [Matrix.conjTranspose_conjTranspose] using X.iso
    units := units
    placement := X.placement.adjoint M
    scale := conj X.scale
    scaleLive := (map_ne_zero conj).mpr X.scaleLive
    «read» := by
      rw [X.placement.table_map_adjoint M read edge left right, X.read, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        compatible, Matrix.mul_assoc] }
  have reversed : X.exchangeᴴ * Δ = Δ := by
    have compare := congrArg (X.exchangeᴴ * ·) fixed
    rw [← Matrix.mul_assoc,X.iso,Matrix.one_mul] at compare
    exact compare.symm
  have column (c : C) : Matrix.col Δ c = Pi.single (c,c) (1 : ℂ) := by
    funext p
    simp [coordinateCopy,Matrix.col_apply,Pi.single_apply]
  have agree (c : C) : X.exchange *ᵥ Pi.single (c,c) 1 = Y.exchange *ᵥ Pi.single (c,c) 1 := by
    rw [show Y.exchange = X.exchangeᴴ from rfl, ← column, ← Matrix.col_mul_eq_mulVec_col,
      ← Matrix.col_mul_eq_mulVec_col, fixed, reversed]
  have same := (X.unitaryPlacement.eq_of_cofacialPlacedAnchors Y iso iso reverseWord dual G s sLive sRead
    M conj compatible edge left right finite id agree).1
  have self : X.exchangeᴴ = X.exchange := same.symm
  exact ⟨self, by simpa only [self] using X.coiso⟩

end SymPlGH.TwoSorted.NativeProbeExchange
