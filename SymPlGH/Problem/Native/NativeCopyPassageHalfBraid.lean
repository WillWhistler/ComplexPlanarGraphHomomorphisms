module

public import SymPlGH.Problem.Native.NativeFiveRailControl
public import SymPlGH.Problem.Native.NativeFiveRailBraid

/-!
# The native five-rail braid from the original passages

The two controlled placements are built from COPY and the
host passages. The exterior switch uses the original probe
exchange and its adjoint. The finite-ray hypothesis is on
the literal input contour of the composed five-strand return.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r a b n : ℕ} {A B X : Type}
  [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq X]
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}
  {H : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}

/-- Every original supported chart remains an isometry on the
ordered product of five strands. -/
theorem fiveRailChart_isometry (ji : Jᴴ*J=1) (ki : Kᴴ*K=1) (hi : Hᴴ*H=1) :
    (fiveRailChart J K H)ᴴ * fiveRailChart J K H = 1 :=
  orderedProductChart_isometry _ _
    (orderedProductChart_isometry J K ji ki)
    (orderedProductChart_isometry H _ hi (orderedProductChart_isometry K J ki ji))

namespace FramedProductData

variable {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {p : Fin a → Bool} {q : Fin b → Bool} {x : Fin n → Bool}

local notation "read" => D.presentation.field.complexEmbedding
local notation "Id[" T "]" => (1 : Matrix T T ℂ)

/-- The half-braid of an actual probe exchange and two actual
host passages natural for COPY, at finite type on the exact
ordered five-strand return contour. -/
theorem probeHalfBraid_of_nativeCopyPassages [Nonempty A] [Nonempty B]
    (ji : Jᴴ*J=1) (ki : Kᴴ*K=1) (hi : Hᴴ*H=1)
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
    (pointU : ∀ i, passageBlock U i i *ᵥ ξ = ξ)
    (pointV : ∀ j, passageBlock V j j *ᵥ ξ = ξ)
    (nativeC : C ∈ D.neutralCodeMapBank (Fin.append p q) (Fin.append q p)
      (orderedProductChart J K) (orderedProductChart K J))
    (nativeU : U ∈ D.neutralCodeMapBank (Fin.append p x) (Fin.append x p)
      (orderedProductChart J H) (orderedProductChart H J))
    (nativeV : V ∈ D.neutralCodeMapBank (Fin.append q x) (Fin.append x q)
      (orderedProductChart K H) (orderedProductChart H K))
    (copyA : coordinateCopy (C := A) ∈ D.neutralCodeMapBank p (Fin.append p p) J (orderedProductChart J J))
    (copyB : coordinateCopy (C := B) ∈ D.neutralCodeMapBank q (Fin.append q q) K (orderedProductChart K K))
    (wireA : Id[A] ∈ D.neutralCodeMapBank p p J J)
    (wireB : Id[B] ∈ D.neutralCodeMapBank q q K K)
    (wireX : Id[X] ∈ D.neutralCodeMapBank x x H H)
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ i j, read (D.presentation.block i j ^ (mirror.period-1)) = star (read (D.presentation.block i j)))
    (left : ∀ i a, read (D.presentation.leftFields.get (mirror.leftLabel i) a) =
      star (read (D.presentation.leftFields.get i a)))
    (right : ∀ i b, read (D.presentation.rightFields.get (mirror.rightLabel i) b) =
      star (read (D.presentation.rightFields.get i b)))
    (finite : (ResidueBoundaryGadget.rays D.residuePalette (operatorContour (fiveRailWord p q x)
      (fiveRailWord p q x))).Finite) :
    ProbeHalfBraid C U V := by
  have first := D.native_five_rail_control ji ki hi V nativeV copyB wireA wireB wireX mirror edges left right
  have second := D.native_five_rail_control ki ji hi U nativeU copyA wireB wireA wireX mirror edges left right
  have switch := D.native_five_rail_switch C nativeC (by
    convert wireX using 1
    ext i j
    by_cases same : i = j <;> simp [Matrix.one_apply,same]) mirror edges left right
  exact D.probeHalfBraid_of_nativeFiveRail (fiveRailChart_isometry ji ki hi) (fiveRailChart_isometry ki ji hi)
    C U V ci cc uc vc copyCA copyCB copyU copyV units ξ live pointU pointV
    first second (by
      convert switch using 1
      ext i j
      by_cases same : i.2.1 = j.2.1 <;> simp [fiveRailSwitch_apply,same]) mirror edges left right finite

end FramedProductData
end SymPlGH.TwoSorted
