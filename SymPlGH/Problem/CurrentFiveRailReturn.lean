module

public import SymPlGH.Problem.CurrentFiveRailPlacement
public import SymPlGH.Problem.Native.NativeCopyPassageHalfBraid

/-!
# A finite five-rail return on a marked host

The positive return is a native series composition on the fixed
input contour. Its repeated returns keep all of the occupied
currents and the same physical charts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r a b n : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
  [DecidableEq A] [DecidableEq B] [DecidableEq X]
  {p : Fin a → Bool} {q : Fin b → Bool} {x : Fin n → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}
  {H : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}

local notation "read" => P.field.complexEmbedding
local notation "Id[" T "]" => (1 : Matrix T T ℂ)
variable {pCur : Fin a → R.PortCurrent} {qCur : Fin b → R.PortCurrent}
  {xCur : Fin n → R.PortCurrent}

local notation "inputWord" => fiveRailWord p q x
local notation "outputWord" => fiveRailWord q p x
local notation "inputCur" => fiveRailCurrents pCur qCur xCur
local notation "outputCur" => fiveRailCurrents qCur pCur xCur
local notation "inputChart" => fiveRailChart J K H
local notation "output_chart" => fiveRailChart K J H

/-- The two actual controlled projections and the actual exchange
supply all positive return powers at their stated currents. -/
theorem currentFiveRailReturn_finite_powers
    (ji : Jᴴ * J = 1) (ki : Kᴴ * K = 1) (hi : Hᴴ * H = 1)
    (C : Matrix (B×A) (A×B) ℂ) (U : Matrix (X×A) (A×X) ℂ) (V : Matrix (X×B) (B×X) ℂ)
    (supplyA : fiveRailControl (P := A) V ∈ R.currentCodeMapBank inputWord inputWord
      inputCur inputCur inputChart inputChart)
    (supplyB : fiveRailControl (P := B) U ∈ R.currentCodeMapBank outputWord outputWord
      outputCur outputCur output_chart output_chart)
    (supplyT : fiveRailSwitch (X := X) C ∈ R.currentCodeMapBank inputWord outputWord
      inputCur outputCur inputChart output_chart)
    (mirror : MarkedMirrorPlacement R)
    (edges : ∀ i j, read (P.block i j ^ (mirror.period-1)) = star (read (P.block i j)))
    (left : ∀ i a, read (P.leftFields.get (mirror.leftLabel i) a) =
      star (read (P.leftFields.get i a)))
    (right : ∀ i b, read (P.rightFields.get (mirror.rightLabel i) b) =
      star (read (P.rightFields.get i b)))
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, read (conj z) = star (read z))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour inputWord inputWord)).Finite) :
    (Set.range fun k : ℕ => projectiveRay ℂ ((fiveRailReturn C U V)^(k+1))).Finite := by
  have inputIso := fiveRailChart_isometry ji ki hi
  have outputIso := fiveRailChart_isometry ki ji hi
  have adjoint := R.currentCodeMapBank_adjoint mirror edges left right conj compatible supplyT
  have crossed := R.currentCodeMapBank_series (by convert outputIso) supplyT supplyB
  have returned := R.currentCodeMapBank_series (by convert outputIso) crossed adjoint
  have actual : fiveRailReturn C U V ∈ R.currentCodeMapBank inputWord inputWord
      inputCur inputCur inputChart inputChart := by
    unfold fiveRailReturn
    have first := R.currentCodeMapBank_series (by convert inputIso) returned supplyA
    have last := R.currentCodeMapBank_series (by convert inputIso) supplyA first
    simpa only [Matrix.mul_assoc] using last
  obtain ⟨G,s,live,table⟩ := actual
  exact G.finite_serialPowerRays_of_supportedRead read inputChart inputIso _ (read s)
    ((map_ne_zero read).mpr live) table finite

/-- The half-braid through a marked host, from the original two
passages and the original source exchange. -/
theorem probeHalfBraid_of_currentHost [Nonempty A] [Nonempty B]
    (ji : Jᴴ * J = 1) (ki : Kᴴ * K = 1) (hi : Hᴴ * H = 1)
    (C : Matrix (B×A) (A×B) ℂ) (U : Matrix (X×A) (A×X) ℂ) (V : Matrix (X×B) (B×X) ℂ)
    (ci : Cᴴ * C = 1) (cc : C * Cᴴ = 1) (uc : U * Uᴴ = 1) (vc : V * Vᴴ = 1)
    (copyCA : MatrixPassNatural (successiveCablePassage C C) C (coordinateCopy (C := A))ᴴ)
    (copyCB : MatrixPassNatural (successiveCablePassage (secondProbeExchange C) (secondProbeExchange C))
      (secondProbeExchange C) (coordinateCopy (C := B))ᴴ)
    (copyU : MatrixPassNatural (successiveCablePassage U U) U (coordinateCopy (C := A))ᴴ)
    (copyV : MatrixPassNatural (successiveCablePassage V V) V (coordinateCopy (C := B))ᴴ)
    (units : ProbeExchangeUnits C)
    (ξ : X → ℂ) (live : ξ ≠ 0)
    (pointU : ∀ i, passageBlock U i i *ᵥ ξ = ξ) (pointV : ∀ j, passageBlock V j j *ᵥ ξ = ξ)
    (nativeC : C ∈ R.currentCodeMapBank (Fin.append p q) (Fin.append q p)
      (Fin.append pCur qCur) (Fin.append qCur pCur) (orderedProductChart J K) (orderedProductChart K J))
    (nativeU : U ∈ R.currentCodeMapBank (Fin.append p x) (Fin.append x p)
      (Fin.append pCur xCur) (Fin.append xCur pCur) (orderedProductChart J H) (orderedProductChart H J))
    (nativeV : V ∈ R.currentCodeMapBank (Fin.append q x) (Fin.append x q)
      (Fin.append qCur xCur) (Fin.append xCur qCur) (orderedProductChart K H) (orderedProductChart H K))
    (copyA : coordinateCopy (C := A) ∈ R.currentCodeMapBank p (Fin.append p p) pCur (Fin.append pCur pCur)
      J (orderedProductChart J J))
    (copyB : coordinateCopy (C := B) ∈ R.currentCodeMapBank q (Fin.append q q) qCur (Fin.append qCur qCur)
      K (orderedProductChart K K))
    (wireA : Id[A] ∈ R.currentCodeMapBank p p pCur pCur J J)
    (wireB : Id[B] ∈ R.currentCodeMapBank q q qCur qCur K K)
    (wireX : Id[X] ∈ R.currentCodeMapBank x x xCur xCur H H)
    (mirror : MarkedMirrorPlacement R)
    (edges : ∀ i j, read (P.block i j ^ (mirror.period-1)) = star (read (P.block i j)))
    (left : ∀ i a, read (P.leftFields.get (mirror.leftLabel i) a) =
      star (read (P.leftFields.get i a)))
    (right : ∀ i b, read (P.rightFields.get (mirror.rightLabel i) b) =
      star (read (P.rightFields.get i b)))
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, read (conj z) = star (read z))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour inputWord inputWord)).Finite) :
    ProbeHalfBraid C U V := by
  have first := R.currentFiveRailControl ji ki hi V nativeV copyB wireA wireB wireX mirror edges left right
    conj compatible
  have second := R.currentFiveRailControl ki ji hi U nativeU copyA wireB wireA wireX mirror edges left right
    conj compatible
  have switch := R.currentFiveRailSwitch C nativeC wireX mirror edges left right conj compatible
  exact probeHalfBraid_of_finite_fiveRailReturn C U V ci cc uc vc copyCA copyCB copyU copyV
    units ξ live pointU pointV (R.currentFiveRailReturn_finite_powers ji ki hi C U V first second switch
      mirror edges left right conj compatible finite)

end SymPlGH.TwoSorted.ResiduePalette

namespace SymPlGH.TwoSorted.FramedProductData

@[inherit_doc ResiduePalette.currentFiveRailReturn_finite_powers]
abbrev currentFiveRailReturn_finite_powers {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
    {A B X : Type} [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq X] :=
  @ResiduePalette.currentFiveRailReturn_finite_powers l r a b n D.presentation D.residuePalette A B X _ _ _ _ _ _

@[inherit_doc ResiduePalette.probeHalfBraid_of_currentHost]
abbrev probeHalfBraid_of_currentHost {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
    {A B X : Type} [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq X] :=
  @ResiduePalette.probeHalfBraid_of_currentHost l r a b n D.presentation D.residuePalette A B X _ _ _ _ _ _

end SymPlGH.TwoSorted.FramedProductData
