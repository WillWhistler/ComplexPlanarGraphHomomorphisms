module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineCommonModulusScalar
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineOccurrenceGroupRow

/-!
# Fixed finite-product coordinates for affine coupon equations

A presentation gives one fixed cyclic factor for each coordinate of a
finite abelian label group. Every source order divides a common fixed
modulus. An equation certificate gives the corresponding coefficients
for one fixed cyclic-target row. The coefficient law is part of the
supplied finite presentation; it can be checked on the finite group
without referring to an input graph.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- A fixed direct-product presentation of the physical label group.
The common modulus and all factor scales are fixed with the palette. -/
structure FixedAffineProductPresentation
    (G : Type*) [AddCommGroup G] where
  factorCount : ℕ
  order : Fin factorCount → ℕ
  orderPositive : ∀ factor, 0 < order factor
  coordinates : G ≃+ (∀ factor : Fin factorCount, ZMod (order factor))
  commonModulus : ℕ
  commonPositive : 0 < commonModulus
  sourceScale : Fin factorCount → ℕ
  sourceFactor : ∀ factor,
    commonModulus = order factor * sourceScale factor

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- The solver's flattened variable number for one official wire and
one fixed cyclic factor. -/
def variableIndex (edge factor : ℕ) : ℕ :=
  edge * C.factorCount + factor

/-- Every typed wire-factor coordinate lies in the declared product
dimension. -/
theorem variableIndex_lt
    (edgeCount : ℕ) (edge : Fin edgeCount)
    (factor : Fin C.factorCount) :
    C.variableIndex edge.val factor.val <
      edgeCount * C.factorCount := by
  unfold variableIndex
  calc
    edge.val * C.factorCount + factor.val <
        edge.val * C.factorCount + C.factorCount :=
      Nat.add_lt_add_left factor.isLt _
    _ = (edge.val + 1) * C.factorCount := by ring
    _ ≤ edgeCount * C.factorCount :=
      Nat.mul_le_mul_right _ (Nat.succ_le_iff.mpr edge.isLt)

/-- The source scale is positive because the common modulus is. -/
theorem sourceScale_pos (factor : Fin C.factorCount) :
    0 < C.sourceScale factor := by
  by_contra h
  have hzero : C.sourceScale factor = 0 := by omega
  have hp := C.commonPositive
  rw [C.sourceFactor factor, hzero] at hp
  simp at hp

/-- A physical group state has a canonical scaled residue in each
factor coordinate of the common cyclic ring. -/
def encodedCoordinate (state : G)
    (factor : Fin C.factorCount) : ℕ :=
  C.sourceScale factor * (C.coordinates state factor).val

/-- Every encoded coordinate of a group element is below the common modulus. -/
theorem encodedCoordinate_lt (state : G)
    (factor : Fin C.factorCount) :
    C.encodedCoordinate state factor < C.commonModulus := by
  letI : NeZero (C.order factor) :=
    ⟨Nat.ne_of_gt (C.orderPositive factor)⟩
  simp only [encodedCoordinate]
  rw [C.sourceFactor factor,
    Nat.mul_comm (C.order factor)]
  exact Nat.mul_lt_mul_left (C.sourceScale_pos factor) |>.mpr
    (ZMod.val_lt _)

/-- Each encoded state coordinate satisfies the annihilator row
which restricts common-modulus solver variables to the group. -/
theorem encodedCoordinate_kernel (state : G)
    (factor : Fin C.factorCount) :
    (C.order factor * C.encodedCoordinate state factor) %
      C.commonModulus = 0 := by
  simp only [encodedCoordinate]
  rw [C.sourceFactor factor]
  have hmultiple :
      C.order factor *
          (C.sourceScale factor * (C.coordinates state factor).val) =
        (C.order factor * C.sourceScale factor) *
          (C.coordinates state factor).val := by ring
  rw [hmultiple]
  exact Nat.mul_mod_right _ _

end FixedAffineProductPresentation

/-- Coefficients for one fixed affine coupon equation after embedding
all source factors and its cyclic target in the common modulus. The
compatibility law is a finite group-table obligation of the supplied
presentation. -/
structure FixedAffineProductRowCertificate
    {G : Type*} [AddCommGroup G] {arity : ℕ}
    (C : FixedAffineProductPresentation G)
    (row : FixedAffineCyclicEquation G arity) where
  targetScale : ℕ
  targetFactor : C.commonModulus = row.modulus * targetScale
  coefficient : Fin row.homs.length → Fin C.factorCount → ℕ
  coefficientBound : ∀ homIndex factor,
    coefficient homIndex factor < C.commonModulus
  compatible : ∀ (homIndex : Fin row.homs.length) (state : G),
    (targetScale * (row.homs.get homIndex state).val) %
        C.commonModulus =
      (∑ factor : Fin C.factorCount,
        coefficient homIndex factor *
          C.encodedCoordinate state factor) % C.commonModulus

/-- A fixed palette certificate pairs its already supplied affine
support equations with one common-modulus product presentation and
coefficient certificate for every row. Each coefficient table remains
fixed with the palette and is selected by a certified row occurrence. -/
structure FixedAffineProductPaletteCertificate
    {d : ℕ} (P : SymPlGH.Statement.Presentation d)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (nonAffine : FiniteNetworkPalettePairTemplate.Coupon P → Prop) where
  affine : FixedAffinePaletteEquationCertificate P G nonAffine
  product : FixedAffineProductPresentation G
  rowCertificate :
    (coupon : FiniteNetworkPalettePairTemplate.Coupon P) →
    (row : FixedAffineCyclicEquation G coupon.arity) →
    row ∈ affine.rows coupon →
      FixedAffineProductRowCertificate product row

end SymPlGH.Bridge
