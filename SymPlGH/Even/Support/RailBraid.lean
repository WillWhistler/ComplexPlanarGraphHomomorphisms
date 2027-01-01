module

public import SymPlGH.Even.Direct.OppositeSourceFree
public import SymPlGH.Even.Support.StrandCopy
public import SymPlGH.Even.Support.CodeCube
public import SymPlGH.Problem.Native.NativeOneSourceRailBraid
public import SymPlGH.Problem.Native.NativeBankCodeRange
public import SymPlGH.Problem.NativeRight.NativeRightFineHostPayments
public import SymPlGH.Problem.CurrentMatrixHostCube
public import SymPlGH.Core.MixedProbeSourceRailBraid
public import SymPlGH.Core.ProbeHalfBraidRangeChart
public import SymPlGH.Even.Support.CarryGates

/-!
# The opposite gate of a bank current

See Lemma 14.24: with the current on the opposite strand, A = A_(s') and X = M, p_M is the
restriction of the cable of the crossing s through End(A_s) (Lemma 14.13). On each rail, Lemma 13.9 with
C := c_(P,A_(s')), R := c_(P,A_s), S := the crossing of A_(s') with A_s, and the transparent state eta_s of A_s
gives the braid relation at each source; bending the second rail by the genuine cup and composing the two relations
gives the square for the two cables on End(A_s), which both map M onto M, with one passage `c_(P,T)` on both
rails.

* `NativeProbePlacement.toExchange`: a probe placement natural for the COPY of its strand is a placed exchange of the
  code with the host of the strand.
* `crossingProbe`: the placed crossing of the strand `T` with the strand `S`, read as a probe placement of the host of
  `T` through `S`.
* `FramedProductData.label_oppositeGate`: for a passage `C` of a code through `T` natural for both COPYs and probe
  placements of the code through `S` at two sources `a`, `b`, the passage `C` braids with the restrictions to a
  current of the bank of `S` of the mixed cables of the code and of the crossings at `(a, b)`: the opposite gate of
  the current (Section 14). The braid on each rail is the five-rail braid at one source
  (`native_one_source_probe_half_braid`), the second rail is bent (`ProbeHalfBraid.mixed_source_rails`), and both cables keep
  the carried atom range of the current (`label_mixedSourceProbe_keeps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

namespace NativeProbePlacement

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

/-- **A probe placement natural for the COPY of its strand is a placed exchange of the code with the host of the
strand.** -/
def toExchange (V : NativeProbePlacement R colour embed side probe J)
    (copyRight : MatrixPassNatural (successiveCablePassage (secondProbeExchange V.passage)
      (secondProbeExchange V.passage)) (secondProbeExchange V.passage) (coordinateCopy (C := I))ᴴ) :
    NativeProbeExchange R embed probe (fun _ : Fin 1 => side) J (physicalPinChart (singleHostNumbering colour)) where
  exchange := V.passage
  iso := V.iso
  coiso := V.coiso
  copyLeft := V.copyNatural
  copyRight := copyRight
  units := V.exchangeUnits
  placement := V.placement
  scale := V.placementScale
  scaleLive := V.placementLive
  read := V.placementRead

end NativeProbePlacement

section Crossing

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {sideS sideT : Bool} {colS colT : I ↪ Fin l ⊕ Fin r}


/-- **The crossing of a strand with another as a probe placement of its host** (Section 13): the placed crossing
of `T` with `S`, read as a probe of the host of `T` through `S`, with the wire and the COPY of the host of `T`. -/
def crossingProbe (control : CheckerboardEncoderControl R sideT colT embed)
    (S : PlacedCheckerboardSource R sideS sideT colS colT embed) :
    NativeProbePlacement R colS embed sideS (fun _ : Fin 1 => sideT) (physicalPinChart (singleHostNumbering colT)) where
  chartIso := physicalPinChart_isometry _
  reversedWord := by funext i; rfl
  chartDual := reverseDualProbeChart_oneSite _ fun p i => by
    simp only [physicalPinChart, Matrix.of_apply]
    split_ifs <;> simp
  passage := checkerboardSourceCrossing S.matrix
  iso := (checkerboardSourceCrossing_unitary S.hadamard).1
  coiso := (checkerboardSourceCrossing_unitary S.hadamard).2
  hostUnit k i := by
    funext u
    have h := (checkerboardSourceCrossing_exchangeUnits S.hadamard).second u k i
    by_cases e : k = i <;> simpa [Matrix.mulVec, dotProduct, passageBlock, e] using h
  probeUnit k := (checkerboardSourceCrossing_blocks S.hadamard).rowSum k
  copyNatural := (matrixPassNatural_copyProduct_iff _).mpr (checkerboardSourceCrossing_blocks S.hadamard).rowProduct
  identity := control.wire
  identityScale := control.wireScale
  identityLive := control.wireScale.ne_zero
  identityRead := control.table_map_wireProjection
  copy := control.paidHostCopy.placed.castWordsAndCurrents rfl rfl rfl SymPlGH.Even.Support.fin_append_zero_one
  copyScale := control.paidHostCopy.scale
  copyLive := control.paidHostCopy.scale.ne_zero
  copyRead := by
    rw [table_castWordsAndCurrents, control.paidHostCopy.read]
    simp [NativePacketCut.multiplier, CheckerboardEncoderControl.hostPacketCut, NativePacketCut.tensor]
  placement := S.placed
  placementScale := S.scale
  placementLive := S.scale.ne_zero
  placementRead := S.read

/-- The passage of the crossing probe is the source crossing. -/
theorem crossingProbe_passage (control : CheckerboardEncoderControl R sideT colT embed)
    (S : PlacedCheckerboardSource R sideS sideT colS colT embed) :
    (crossingProbe control S).passage = checkerboardSourceCrossing S.matrix := rfl

end Crossing

/-- **A half braid is a gate square with one passage at both ends** (Sections 13 and 14): the half braid of a
passage `C` with a code `R` and a strand `S` through a site is the cube of the strand and the code with `C` at both
sources. -/
theorem successiveCablePassage_cube_of_probeHalfBraid {X Q P : Type} [Fintype X] [DecidableEq X] [Fintype Q]
    [DecidableEq Q] [Fintype P] [DecidableEq P] {Cx : Matrix (Q × P) (P × Q) ℂ} {R : Matrix (X × P) (P × X) ℂ}
    {S : Matrix (X × Q) (Q × X) ℂ} (h : ProbeHalfBraid Cx R S) :
    successiveCablePassage S R * (Cx ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ Cx) * successiveCablePassage R S :=
  (SymPlGH.Even.Support.cube_iff_blocks S R Cx Cx).mpr fun b z y x => (h y z x b).symm

namespace FramedProductData

variable {l r a : ℕ} {P : Presentation l r} {R₀ : ResiduePalette P} (D : FramedProductData P R₀)
  {I A : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [DecidableEq A] [Nonempty A]
  {sideS sideT : Bool} {colS colT : I ↪ Fin l ⊕ Fin r} {p : Fin a → Bool} {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ}

local notation "embed" => D.presentation.field.complexEmbedding
local notation "palette" => D.residuePalette

/-- **The braid of one rail at one source** (Section 13): a passage `C` of a code through the strand `T`, natural for
both COPYs, braids with the probe of the code through the strand `S` and the crossing of `T` with `S`. -/
theorem label_rail {Q : NativeUniformCodeModel palette sideS colS embed} (B : NativeBankShoreData Q)
    (U₀ : NativeProbePlacement palette colS embed sideS p J)
    (S₀ : PlacedCheckerboardSource palette sideS sideT colS colT embed)
    (controlT : CheckerboardEncoderControl palette sideT colT embed)
    (X : NativeProbeExchange palette embed p (fun _ : Fin 1 => sideT) J (physicalPinChart (singleHostNumbering colT)))
    (finite : (ResidueBoundaryGadget.rays palette (operatorContour
      (fiveRailWord p (fun _ : Fin 1 => sideT) (fun _ : Fin 1 => sideS))
      (fiveRailWord p (fun _ : Fin 1 => sideT) (fun _ : Fin 1 => sideS)))).Finite) :
    ProbeHalfBraid X.exchange U₀.passage (checkerboardSourceCrossing S₀.matrix) := by
  have wire : (1 : Matrix I I ℂ) ∈ D.neutralCodeMapBank (fun _ : Fin 1 => sideS) (fun _ : Fin 1 => sideS)
      (physicalPinChart (singleHostNumbering colS)) (physicalPinChart (singleHostNumbering colS)) :=
    ⟨B.control.wire, embed (B.control.wireScale : D.presentation.field.K),
      (map_ne_zero embed).mpr B.control.wireScale.ne_zero,
      by simpa only [Matrix.mul_one] using B.control.table_map_wireProjection⟩
  have h : ProbeHalfBraid X.exchange U₀.passage (crossingProbe controlT S₀).passage :=
    D.native_one_source_probe_half_braid U₀ (crossingProbe controlT S₀) X wire B.control.mirror B.control.edge
      B.control.left B.control.right finite
  rwa [crossingProbe_passage] at h

/-- **The opposite gate of a current of a bank** (Section 14): a passage `C` of a code through the
strand `T`, natural for both COPYs, braids with the restrictions to a current `x` of the bank of `S` of the mixed
cable of the code through `S` at the sources `a`, `b` and of the mixed cable of the crossings of `T` with `S` at
`a`, `b`. -/
theorem label_oppositeGate {Q : NativeUniformCodeModel palette sideS colS embed} (B : NativeBankShoreData Q)
    (x : B.Label) {Src : Type} (U : Src → NativeProbePlacement palette colS embed sideS p J)
    (S : Src → PlacedCheckerboardSource palette sideS sideT colS colT embed)
    (controlT : CheckerboardEncoderControl palette sideT colT embed)
    (X : NativeProbeExchange palette embed p (fun _ : Fin 1 => sideT) J (physicalPinChart (singleHostNumbering colT)))
    (s t : Src)
    (finite : (ResidueBoundaryGadget.rays palette (operatorContour
      (fiveRailWord p (fun _ : Fin 1 => sideT) (fun _ : Fin 1 => sideS))
      (fiveRailWord p (fun _ : Fin 1 => sideT) (fun _ : Fin 1 => sideS)))).Finite) :
    ProbeHalfBraid X.exchange
      (restrictProbePassage (Q.carriedAtomProbeChart x.selected.representative B.root)
        (mixedProbePassage (U s).passage (U t).passage))
      (restrictProbePassage (Q.carriedAtomProbeChart x.selected.representative B.root)
        (mixedProbePassage (checkerboardSourceCrossing (S s).matrix) (checkerboardSourceCrossing (S t).matrix))) := by
  have : Nonempty (Fin Q.split.blockCount) := ⟨B.root⟩
  have railS := D.label_rail B (U s) (S s) controlT X finite
  have railT := D.label_rail B (U t) (S t) controlT X finite
  have unitT := checkerboardSourceCrossing_unitary (S t).hadamard
  have mixed := ProbeHalfBraid.mixed_source_rails (p := fun u => (U u).passage)
    (q := fun u => checkerboardSourceCrossing (S u).matrix) (a := s) (b := t) railS railT (U t).iso (U t).coiso
    unitT.1 unitT.2 (U t).hermitian_block (checkerboardSourceCrossing_blocks (S t).hadamard).hermitian
  have keepsCode := B.label_mixedSourceProbe_keeps x (U s) (U t)
  have keepsCross := B.label_mixedSourceProbe_keeps x (crossingProbe controlT (S s)) (crossingProbe controlT (S t))
  simp only [crossingProbe_passage] at keepsCross
  exact mixed.restrict_ranges _ (Q.carriedAtomProbeChart_isometry x.selected.representative x.selected.iso
    x.selected.coiso B.root) keepsCode keepsCross

/-- **The opposite gate of a current of a bank as a gate square** (Section 14): the restriction to the
current of the mixed cable of the crossings and the restriction of the mixed cable of the code braid, with the passage
`C` of the code through the strand `T` at both ends. -/
theorem label_oppositeCube {Q : NativeUniformCodeModel palette sideS colS embed} (B : NativeBankShoreData Q)
    (x : B.Label) {Src : Type} (U : Src → NativeProbePlacement palette colS embed sideS p J)
    (S : Src → PlacedCheckerboardSource palette sideS sideT colS colT embed)
    (controlT : CheckerboardEncoderControl palette sideT colT embed)
    (X : NativeProbeExchange palette embed p (fun _ : Fin 1 => sideT) J (physicalPinChart (singleHostNumbering colT)))
    (s t : Src)
    (finite : (ResidueBoundaryGadget.rays palette (operatorContour
      (fiveRailWord p (fun _ : Fin 1 => sideT) (fun _ : Fin 1 => sideS))
      (fiveRailWord p (fun _ : Fin 1 => sideT) (fun _ : Fin 1 => sideS)))).Finite) :
    successiveCablePassage
        (restrictProbePassage (Q.carriedAtomProbeChart x.selected.representative B.root)
          (mixedProbePassage (checkerboardSourceCrossing (S s).matrix) (checkerboardSourceCrossing (S t).matrix)))
        (restrictProbePassage (Q.carriedAtomProbeChart x.selected.representative B.root)
          (mixedProbePassage (U s).passage (U t).passage)) *
        (X.exchange ⊗ₖ (1 : Matrix (Fin Q.split.blockCount) (Fin Q.split.blockCount) ℂ)) =
      ((1 : Matrix (Fin Q.split.blockCount) (Fin Q.split.blockCount) ℂ) ⊗ₖ X.exchange) *
        successiveCablePassage
          (restrictProbePassage (Q.carriedAtomProbeChart x.selected.representative B.root)
            (mixedProbePassage (U s).passage (U t).passage))
          (restrictProbePassage (Q.carriedAtomProbeChart x.selected.representative B.root)
            (mixedProbePassage (checkerboardSourceCrossing (S s).matrix) (checkerboardSourceCrossing (S t).matrix))) :=
  successiveCablePassage_cube_of_probeHalfBraid (D.label_oppositeGate B x U S controlT X s t finite)

end FramedProductData

end SymPlGH.TwoSorted
