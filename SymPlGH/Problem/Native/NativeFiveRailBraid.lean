module

public import SymPlGH.Core.FiveRailFiniteBraid
public import SymPlGH.Problem.Marked.MarkedSupportedSerialPowers
public import SymPlGH.Problem.NeutralCodeMapBank

/-!
# The five-rail braid in the actual marked bank

The two controlled projections have different ordered five-strand
contours. The original exchange at the exterior and its genuine
adjoint transport one to the other. The positive return is an
actual serial composition on the input contour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Classical

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
  [DecidableEq A] [DecidableEq B] [DecidableEq X]
  {source : Fin n → Bool} {target : Fin m → Bool}
  {J : Matrix (Fin n → Fin l ⊕ Fin r) (FiveRail A B X) ℂ}
  {K : Matrix (Fin m → Fin l ⊕ Fin r) (FiveRail B A X) ℂ}

local notation "read" => D.presentation.field.complexEmbedding

/-- The native return needs both literal controlled projections
and the outer exchange on their own contours. Its powers stay
on the original five-strand boundary and keep one exact field. -/
theorem fiveRailReturn_finite_powers
    (ji : Jᴴ*J=1) (ki : Kᴴ*K=1)
    (C : Matrix (B×A) (A×B) ℂ)
    (U : Matrix (X×A) (A×X) ℂ) (V : Matrix (X×B) (B×X) ℂ)
    (supplyA : fiveRailControl (P := A) V ∈ D.neutralCodeMapBank source source J J)
    (supplyB : fiveRailControl (P := B) U ∈ D.neutralCodeMapBank target target K K)
    (supplyT : fiveRailSwitch (X := X) C ∈ D.neutralCodeMapBank source target J K)
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, read (D.presentation.block x y ^ (mirror.period-1)) = star (read (D.presentation.block x y)))
    (left : ∀ a x, read (D.presentation.leftFields.get (mirror.leftLabel a) x) =
      star (read (D.presentation.leftFields.get a x)))
    (right : ∀ a y, read (D.presentation.rightFields.get (mirror.rightLabel a) y) =
      star (read (D.presentation.rightFields.get a y)))
    (finite : (ResidueBoundaryGadget.rays D.residuePalette (operatorContour source source)).Finite) :
    (Set.range fun k : ℕ => projectiveRay ℂ ((fiveRailReturn C U V)^(k+1))).Finite := by
  have adjoint := D.neutralCodeMapBank_adjoint mirror edges left right supplyT
  have crossed := D.neutralCodeMapBank_series (by convert ki) supplyT supplyB
  have returned := D.neutralCodeMapBank_series (by convert ki) crossed adjoint
  have returnExact : fiveRailReturn C U V ∈ D.neutralCodeMapBank source source J J := by
    unfold fiveRailReturn
    have inner := D.neutralCodeMapBank_series (by convert ji) returned supplyA
    have outer := D.neutralCodeMapBank_series (by convert ji) supplyA inner
    simpa only [Matrix.mul_assoc] using outer
  obtain ⟨G,s,live,table⟩ := returnExact
  exact G.finite_serialPowerRays_of_supportedRead read J ji _ s live table finite

/-- The ambient half-braid follows from the native controlled
placements at the exact fixed contour, their COPY laws, and a
nonzero common transparent host state. -/
theorem probeHalfBraid_of_nativeFiveRail [Nonempty A] [Nonempty B]
    (ji : Jᴴ*J=1) (ki : Kᴴ*K=1)
    (C : Matrix (B×A) (A×B) ℂ)
    (U : Matrix (X×A) (A×X) ℂ) (V : Matrix (X×B) (B×X) ℂ)
    (ci : Cᴴ*C=1) (cc : C*Cᴴ=1) (uc : U*Uᴴ=1) (vc : V*Vᴴ=1)
    (copyCA : MatrixPassNatural (successiveCablePassage C C) C (coordinateCopy (C := A))ᴴ)
    (copyCB : MatrixPassNatural (successiveCablePassage (secondProbeExchange C) (secondProbeExchange C))
      (secondProbeExchange C) (coordinateCopy (C := B))ᴴ)
    (copyU : MatrixPassNatural (successiveCablePassage U U) U (coordinateCopy (C := A))ᴴ)
    (copyV : MatrixPassNatural (successiveCablePassage V V) V (coordinateCopy (C := B))ᴴ)
    (units : ProbeExchangeUnits C)
    (ξ : X → ℂ) (live : ξ ≠ 0)
    (pointU : ∀ a, passageBlock U a a *ᵥ ξ = ξ)
    (pointV : ∀ b, passageBlock V b b *ᵥ ξ = ξ)
    (supplyA : fiveRailControl (P := A) V ∈ D.neutralCodeMapBank source source J J)
    (supplyB : fiveRailControl (P := B) U ∈ D.neutralCodeMapBank target target K K)
    (supplyT : fiveRailSwitch (X := X) C ∈ D.neutralCodeMapBank source target J K)
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, read (D.presentation.block x y ^ (mirror.period-1)) = star (read (D.presentation.block x y)))
    (left : ∀ a x, read (D.presentation.leftFields.get (mirror.leftLabel a) x) =
      star (read (D.presentation.leftFields.get a x)))
    (right : ∀ a y, read (D.presentation.rightFields.get (mirror.rightLabel a) y) =
      star (read (D.presentation.rightFields.get a y)))
    (finite : (ResidueBoundaryGadget.rays D.residuePalette (operatorContour source source)).Finite) :
    ProbeHalfBraid C U V :=
  probeHalfBraid_of_finite_fiveRailReturn C U V ci cc uc vc copyCA copyCB copyU copyV
    units ξ live pointU pointV
    (D.fiveRailReturn_finite_powers ji ki C U V supplyA supplyB supplyT mirror edges left right finite)

end SymPlGH.TwoSorted.FramedProductData
