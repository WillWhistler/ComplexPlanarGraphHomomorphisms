module

public import SymPlGH.Bridge.Gadget.GadgetSubstitutionUnitScalar
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionSize

/-!
# Correction for a fixed-scalar actual substitution family

When every adjoined row is realized by one fixed projective scalar, the
physical elimination correction is its inverse raised to the literal
number of original foreign vertices. This makes the answer correction
source-paid once that count and scalar have fixed encodings.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- All members of a fixed substitution family use the same scalar. -/
def FixedPaletteSubstitution.ConstantScalar
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (scalar : P.K) : Prop :=
  ∀ (arity : ℕ) (label : Bool × ℕ)
      (hvalid : PaletteLabelValid
        (P.palette.extend newLeft newRight) arity label)
      (hforeign : IsForeignLabel P.palette label),
    (family.realization arity label hvalid hforeign).scalar = scalar

/-- Recursive physical elimination uses exactly one inverse scalar
per original foreign vertex. The zero-occurrence case gives one. -/
theorem eliminateForeignLabels_correction_pow
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (scalar : P.K)
    (hconstant : family.ConstantScalar P newLeft newRight scalar)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    (eliminateForeignLabels P newLeft newRight family host).correction =
      scalar⁻¹ ^ foreignVertexCount P.palette host.code := by
  classical
  by_cases hzero : foreignVertexCount P.palette host.code = 0
  · rw [eliminateForeignLabels.eq_1]
    simp [hzero]
  · have hpositive : 0 < foreignVertexCount P.palette host.code :=
      Nat.pos_of_ne_zero hzero
    let removed := firstForeignVertex P.palette host.code hpositive
    have hforeign : IsForeignLabel P.palette
        (host.code.signatureCode removed) :=
      firstForeignVertex_foreign P.palette host.code hpositive
    let next := host.replaceForeign P newLeft newRight
      family removed hforeign
    have hlt : foreignVertexCount P.palette next.code <
        foreignVertexCount P.palette host.code :=
      host.replaceForeign_count_lt P newLeft newRight
        family removed hforeign
    have hreplacement :
        (host.replacement P newLeft newRight family
          removed hforeign).scalar = scalar :=
      hconstant _ _ (host.plane.colorConsistent.1 removed) hforeign
    have hnext := eliminateForeignLabels_correction_pow
      P newLeft newRight family scalar hconstant next
    have hcount : foreignVertexCount P.palette next.code + 1 =
        foreignVertexCount P.palette host.code :=
      host.replaceForeign_foreignCount_add_one P newLeft newRight
        family removed hforeign
    rw [eliminateForeignLabels.eq_1]
    simp only [dite_eq_right hzero]
    change (host.replacement P newLeft newRight family
      removed hforeign).scalar⁻¹ *
      (eliminateForeignLabels P newLeft newRight family next).correction =
        scalar⁻¹ ^ foreignVertexCount P.palette host.code
    rw [hreplacement, hnext, ← hcount, pow_succ]
    exact mul_comm _ _
termination_by foreignVertexCount P.palette host.code
decreasing_by exact hlt

end SymPlGH.Bridge
