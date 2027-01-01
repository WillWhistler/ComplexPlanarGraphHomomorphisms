module

public import SymPlGH.Problem.CurrentTransportBankChart

/-!
# Closure of the actual based currents under product

The channel is the literal series of the two current channels.
Its original support projector and its permutation on the
physical components place the product in the same bank.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "A₀" => C.split.codeAtom
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "η" => (1 : I → ℂ)

/-- The common atom that reads the original unit is fixed by
the code permutation of every based representative. -/
theorem basedCurrent_atomPermutation_fixedRoot
    {root : Atom} {classes : Setoid I}
    (line : ∀ a, A₀ a *ᵥ η = if a = root then η else 0)
    (M : NativeBasedCurrentPlacement C root classes) (p : Equiv.Perm Atom)
    (atoms : ∀ a, M.representative * A₀ a * M.representativeᴴ = A₀ (p a)) :
    p root = root := by
  let V := M.representative
  have fixe : Vᴴ *ᵥ η = η := by
    have slide := congrArg (Vᴴ *ᵥ ·) M.unit
    change Vᴴ *ᵥ (V *ᵥ η) = Vᴴ *ᵥ η at slide
    rw [Matrix.mulVec_mulVec, M.iso, Matrix.one_mulVec] at slide
    exact slide.symm
  have read : A₀ (p root) *ᵥ η = η := by
    rw [← atoms, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, fixe,
      line, ite_eq_left rfl, M.unit]
  by_contra different
  rw [line, ite_eq_right different] at read
  inhabit I
  have zero := congrFun read (default : I)
  exact zero_ne_one zero

/-- Compose the native channels in order and construct the
projected product on the same original physical shore. -/
theorem exists_nativeBasedCurrentProduct
    (control : CheckerboardEncoderControl R side colour embed)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    {root : Atom} {classes : Setoid I}
    (M N : NativeBasedCurrentPlacement C root classes)
    (p : Equiv.Perm Atom)
    (permutes : ∀ a, N.representative * A₀ a * N.representativeᴴ = A₀ (p a)) :
    ∃ product : NativeBasedCurrentPlacement C root classes,
      product.representative = M.representative * N.representative := by
  let V := M.representative
  let W := N.representative
  let T := V * W
  have iso : Tᴴ * T = 1 := by
    dsimp only [T]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc Vᴴ V, M.iso, Matrix.one_mul, N.iso]
  have coiso : T * Tᴴ = 1 := by
    dsimp only [T]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc V, ← Matrix.mul_assoc W Wᴴ, N.coiso, Matrix.one_mul, M.coiso]
  have unital : T *ᵥ η = η := by
    dsimp only [T]
    rw [← Matrix.mulVec_mulVec, N.unit, M.unit]
  let componentPermutation := M.componentPermutation * N.componentPermutation
  have components (i j : I) (off : Quotient.mk classes i ≠ componentPermutation (Quotient.mk classes j)) :
      T i j = 0 := by
    change (V * W) i j = _
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro h _
    change M.representative i h * N.representative h j = 0
    by_cases same : Quotient.mk classes h = N.componentPermutation (Quotient.mk classes j)
    · have different : Quotient.mk classes i ≠ M.componentPermutation (Quotient.mk classes h) := by
        rw [same]
        exact off
      rw [M.components i h different, zero_mul]
    · rw [N.components h j same, mul_zero]
  have channel := C.native_carriedCurrentChannel_product V W p N.iso permutes
    control.complete M.channel N.channel
  let U := leftKrausFactor T (C.codeAtomMatrix.submatrix Prod.swap id)
  have native : NativeAnchoredChannel R host pins embed (normalizedGramChannel U 1) := channel
  obtain ⟨G,u,uLive,read⟩ := C.exists_nativeCarriedAtomProjector control.complete ‹Nonempty I› finite
    U Nat.one_pos native T iso coiso root (C.mem_carriedAtomKrausSpan T) control.mirror
    control.conjugate control.compatible control.edge control.left control.right
  exact ⟨⟨T,iso,coiso,unital,componentPermutation,components,channel,G,Units.mk0 u uLive,read⟩,rfl⟩

end SymPlGH.TwoSorted.NativeUniformCodeModel
