module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassRepresentativeUnaryFrame
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalRayLabelOracle
public import SymPlGH.Problem.Nonplanar.NonplanarFiniteTypeClassPrefix

/-!
# Unary original-marginal ray-class frames

At a valid two-variable marginal split, the row-prefix relation is
unary. The class representative program gives one complete row per
observed colour. A supplied exact scalar client and complete physical
ray table make its class labels costed; finite type supplies Type
Partition for those projective labels.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Problem
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

abbrev CaiChenOriginalMarginalUnaryRayFrame.OriginalContext
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  CheckedRawCSP L × ℕ
open CaiChenOriginalMarginalUnaryRayFrame

/-- Ray-class table contexts of the original marginal. -/
abbrev OriginalRaySource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  {source : RayClassTableContext P (OriginalContext P L) //
    IsCompleteRayClassTable P
      (originalMarginalPrefixArity P L)
      (OriginalMarginalRowSupported P L)
      (originalMarginalRowValue P L) source}

/-- The bit encoding of `OriginalRaySource P L`. -/
noncomputable def originalRaySourceEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    BitEncoding (OriginalRaySource P L) :=
  BitEncoding.restrict
    (rayClassTableContextEncoding P
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding))
    (IsCompleteRayClassTable P
      (originalMarginalPrefixArity P L)
      (OriginalMarginalRowSupported P L)
      (originalMarginalRowValue P L))

end SymPlGH.Problem.CaiChen
