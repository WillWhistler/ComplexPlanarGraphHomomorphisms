module

public import SymPlGH.Problem.Marked.MarkedSelfDualProbe
public import SymPlGH.Problem.Native.NativeProbeFromPassages
public import SymPlGH.Core.MixedProbeCopyNaturality

/-!
# The original placed probe and its matrix-host cable

The physical data specify the one-site passage, supported probe
identity and COPY with their exact coefficient-field scales.
A self-dual chart supplies the mate without changing either scale.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r b : ℕ} {P : Presentation l r}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "H" => physicalPinChart pins
local notation "K" => physicalPinChart (singleHostNumbering colour)
local notation "η" => (fun _ : I => (1 : ℂ))

/-- An actual neutral probe through one physical shore, with a
literal self-dual probe chart and its original COPY placement. -/
structure NativeProbePlacement (R : ResiduePalette P) (colour : I ↪ (Fin l ⊕ Fin r))
    (embed : P.field.K →+* ℂ) (side : Bool) (probe : Fin b → Bool)
    (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ) where
  chartIso : Jᴴ*J=1
  reversedWord : probe ∘ Fin.rev = probe
  chartDual : reverseDualProbeChart J = J
  passage : Matrix (I×D) (D×I) ℂ
  iso : passageᴴ*passage=1
  coiso : passage*passageᴴ=1
  hostUnit : ∀ k i, passageBlock passage k i *ᵥ η = if k = i then η else 0
  probeUnit : ∀ k, ∑ i, passageBlock passage k i = 1
  copyNatural : MatrixPassNatural (successiveCablePassage passage passage) passage (coordinateCopy (C := D))ᴴ
  identity : MarkedRectangularOperator R probe probe 0 0
  identityScale : P.field.K
  identityLive : identityScale ≠ 0
  identityRead : identity.table.map embed = embed identityScale • (J*Jᴴ)
  copy : MarkedRectangularOperator R probe (Fin.append probe probe) 0 0
  copyScale : P.field.K
  copyLive : copyScale ≠ 0
  copyRead : copy.table.map embed = embed copyScale •
    (orderedProductChart J J * (coordinateCopy (C := D)) * Jᴴ)
  placement : MarkedRectangularOperator R (Fin.append probe (fun _ : Fin 1 => side))
    (Fin.append (fun _ : Fin 1 => side) probe) 0 0
  placementScale : P.field.K
  placementLive : placementScale ≠ 0
  placementRead : placement.table.map embed = embed placementScale •
    (orderedProductChart (physicalPinChart (singleHostNumbering colour)) J * passage *
      (orderedProductChart J (physicalPinChart (singleHostNumbering colour)))ᴴ)

namespace NativeProbePlacement

variable {R : ResiduePalette P} (A : NativeProbePlacement R colour embed side probe J)

/-- The one-site COPY law makes every block of the original
probe passage Hermitian. -/
theorem hermitian_block (k i : D) : (passageBlock A.passage k i).IsHermitian :=
  (passageBlock_projection_of_copyNatural A.passage A.coiso A.copyNatural k i).1

/-- Pass the probe through both sites of the matrix host. -/
def matrixPassage : Matrix ((I×I)×D) (D×(I×I)) ℂ :=
  mixedProbePassage A.passage A.passage

/-- Both one-site passages and both idle wires contribute to
the field scalar of the original two-site cable. -/
def matrixPlacementScale (t : P.field.K) : P.field.K :=
  t^2*A.placementScale*A.placementScale

/-- The matrix placement scale is nonzero for a nonzero scalar. -/
theorem matrixPlacementScale_ne_zero {t : P.field.K} (live : t ≠ 0) :
    A.matrixPlacementScale t ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ live) A.placementLive) A.placementLive

/-- The mixed cable of the original passage and its genuine dual
has the product of their scales and the two idle wire scales. -/
theorem exists_nativeMatrixProbe
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (wire : MarkedRectangularOperator R site site 0 0) (t : P.field.K)
    (identity : ∀ i j : I, wire.table (singleHostNumbering colour i) (singleHostNumbering colour j) =
      if i = j then t else 0) :
    ∃ L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0,
      L.table.map embed = embed (A.matrixPlacementScale t) •
        (orderedProductChart H J * mixedProbePassage A.passage A.passage * (orderedProductChart J H)ᴴ) := by
  obtain ⟨dual,dualRead⟩ :=
    exists_dualProbe_of_selfDualChart colour J A.reversedWord A.chartDual
      A.passage A.placement embed A.placementScale A.placementRead
  obtain ⟨wireOut,wireIn⟩ := singleHostIdentity_bothReads colour complete wire t identity
  exact exists_placedMixedProbe colour J complete A.chartIso A.passage A.passage wire A.placement dual
    embed t A.placementScale A.placementScale wireOut wireIn A.placementRead dualRead

variable {Z : Type} [Fintype Z] [Nonempty I] [Nonempty D]

/-- The same literal cable is onto each native saturated
current, on the original occupied host space. -/
theorem matrixProbe_image_saturated
    (C : NativeUniformCodeModel R side colour embed)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (U : Matrix (I×I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (source : NativeAnchoredChannel R host pins embed (normalizedGramChannel U mass))
    (saturation : normalizedGramChannel U mass * C.expectation = normalizedGramChannel U mass)
    (L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0)
    (s : P.field.K) (live : s ≠ 0)
    (readL : L.table.map embed = embed s •
      (orderedProductChart H J * mixedProbePassage A.passage A.passage * (orderedProductChart J H)ᴴ))
    (mirror : MarkedMirrorPlacement R) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conjugate (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conjugate (P.leftFields.get m x))
    (right : ∀ m x, P.rightFields.get (mirror.rightLabel m) x = conjugate (P.rightFields.get m x)) :
    (mixedProbePassage A.passage A.passage *ᵥ ·) ''
        (probeCurrent (D := D) (krausColumnSpan U) : Set (D×(I×I) → ℂ)) =
      {v | ∀ j, (fun p => v (p,j)) ∈ krausColumnSpan U} := by
  obtain ⟨jBar,eBar,sBar,L',E',eRead,lRead'⟩ :=
    exists_conjugatedMixedProbeResources colour J A.chartIso A.passage A.passage L A.identity mirror
      embed conjugate compatible edge left right A.identityScale s A.identityLive live A.identityRead readL
  have e (i j) := (congrArg embed (edge i j)).trans (compatible (P.block i j))
  have l (m j) := (congrArg embed (left m j)).trans (compatible (P.leftFields.get m j))
  have r (m j) := (congrArg embed (right m j)).trans (compatible (P.rightFields.get m j))
  exact (C.nativeSaturatedProbeCable_of_placement complete finite A.passage A.passage A.iso A.coiso A.iso A.coiso
    A.hermitian_block A.hostUnit A.hostUnit A.probeUnit A.probeUnit U positive source saturation
    (J.map (starRingEnd ℂ)) jBar E' L' mirror conjugate compatible e l r
    (conjugate A.identityScale) (conjugate s) eBar sBar eRead lRead').2.2

end NativeProbePlacement
end SymPlGH.TwoSorted
