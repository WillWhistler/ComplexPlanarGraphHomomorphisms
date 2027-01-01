module

public import SymPlGH.Problem.CurrentDoubledProbe
public import SymPlGH.Problem.CurrentMatrixHostCube

/-!
# The host cube from actual one-site passages

The matrix-host wire is the product of the occupied projector
and its literal dual. The two cables retain this same chart
and the same pair of opposite currents on every cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {C X : Type} [Fintype C] [Fintype X] [DecidableEq C] [DecidableEq X] [Nonempty C] [Nonempty X]
  {p q x : Fin 1 → Bool} {xCur : Fin 1 → D.residuePalette.PortCurrent}
  {J K : Matrix (Fin 1 → Fin l ⊕ Fin r) C ℂ}
  {H : Matrix (Fin 1 → Fin l ⊕ Fin r) X ℂ}

local notation "read" => D.presentation.field.complexEmbedding
local notation "zeroCur" => (0 : Fin 1 → D.residuePalette.PortCurrent)
local notation "twoZero" => Fin.append zeroCur zeroCur
local notation "Id[" T "]" => (1 : Matrix T T ℂ)
local notation "host" => Fin.append x x
local notation "hostChart" => orderedProductChart H (H.map star)

/-- The original two probe passages on a charged carrier give
its first-source matrix-host cube with no separately supplied
matrix-host crossings, projection or braid. -/
theorem checkerboardMatrixHostCube_of_markedOneSitePassages
    (ji : Jᴴ * J = 1) (ki : Kᴴ * K = 1) (hi : Hᴴ * H = 1)
    (jReal : J.map star = J) (kReal : K.map star = K)
    {S : Matrix C C ℂ} (hadamard : S.IsHadamard)
    {L Q : Matrix (X × C) (C × X) ℂ}
    (lBlocks : CheckerboardBlockProjections L) (rBlocks : CheckerboardBlockProjections Q)
    (exchange : checkerboardSourceCrossing S ∈ D.currentCodeMapBank (Fin.append p q) (Fin.append q p)
      twoZero twoZero (orderedProductChart J K) (orderedProductChart K J))
    (rightPass : Q ∈ D.currentCodeMapBank (Fin.append p x) (Fin.append x p)
      (Fin.append zeroCur xCur) (Fin.append xCur zeroCur) (orderedProductChart J H) (orderedProductChart H J))
    (leftPass : L ∈ D.currentCodeMapBank (Fin.append q x) (Fin.append x q)
      (Fin.append zeroCur xCur) (Fin.append xCur zeroCur) (orderedProductChart K H) (orderedProductChart H K))
    (copyR : coordinateCopy (C := C) ∈ D.currentCodeMapBank p (Fin.append p p) zeroCur twoZero
      J (orderedProductChart J J))
    (copyL : coordinateCopy (C := C) ∈ D.currentCodeMapBank q (Fin.append q q) zeroCur twoZero
      K (orderedProductChart K K))
    (wireR : Id[C] ∈ D.currentCodeMapBank p p zeroCur zeroCur J J)
    (wireL : Id[C] ∈ D.currentCodeMapBank q q zeroCur zeroCur K K)
    (wire : Id[X] ∈ D.currentCodeMapBank x x xCur xCur H H)
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ i j, read (D.presentation.block i j ^ (mirror.period-1)) = star (read (D.presentation.block i j)))
    (left : ∀ i a, read (D.presentation.leftFields.get (mirror.leftLabel i) a) =
      star (read (D.presentation.leftFields.get i a)))
    (right : ∀ i b, read (D.presentation.rightFields.get (mirror.rightLabel i) b) =
      star (read (D.presentation.rightFields.get i b)))
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, read (conj z) = star (read z))
    (finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (fiveRailWord p q host) (fiveRailWord p q host))).Finite) :
    successiveCablePassage (mixedProbePassage L L) (mixedProbePassage Q Q) *
        (checkerboardSourceCrossing S ⊗ₖ Id[X × X]) =
      (Id[X × X] ⊗ₖ checkerboardSourceCrossing S) *
        successiveCablePassage (mixedProbePassage Q Q) (mixedProbePassage L L) := by
  have rightCable := D.currentCodeMapBank_doubledOneSiteProbe hi ji jReal rightPass wire
  have leftCable := D.currentCodeMapBank_doubledOneSiteProbe hi ki kReal leftPass wire
  have dual := D.currentCodeMapBank_oneSiteDualWire wire
  have originalWire := D.currentCodeMapBank_parallel wire dual
  rw [Matrix.one_kronecker_one] at originalWire
  have hostIso : hostChartᴴ * hostChart = 1 :=
    orderedProductChart_isometry H _ hi (conjugateChart_isometry H hi)
  exact D.checkerboardMatrixHostCube_of_markedCables ji ki hostIso hadamard lBlocks rBlocks exchange
    rightCable leftCable copyR copyL wireR wireL originalWire mirror edges left right conj compatible finite

end SymPlGH.TwoSorted.FramedProductData
