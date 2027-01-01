module

public import SymPlGH.Core.Checkerboard.CheckerboardMixedPassageBlocks
public import SymPlGH.Problem.Native.NativeRestrictedMatrixProbe

/-!
# A marked probe through two different source rails

The first rail uses the original passage at its own source. The
second rail uses the genuine dual from its source. The carrier cut
keeps its original ordered host chart and projector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeProbePlacement

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "H" => physicalPinChart pins

/-- The mixed placement pays both original source scales and both
copies of the actual idle wire. -/
theorem exists_nativeMixedMatrixProbe
    (A B : NativeProbePlacement R colour embed side probe J)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (wire : MarkedRectangularOperator R site site 0 0) (t : P.field.K)
    (identity : ∀ i j : I, wire.table (singleHostNumbering colour i) (singleHostNumbering colour j) =
      if i = j then t else 0) :
    ∃ L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0,
      L.table.map embed = embed (t^2 * A.placementScale * B.placementScale) •
        (orderedProductChart H J * mixedProbePassage A.passage B.passage * (orderedProductChart J H)ᴴ) := by
  obtain ⟨dual,dualRead⟩ :=
    exists_dualProbe_of_selfDualChart colour J B.reversedWord B.chartDual
      B.passage B.placement embed B.placementScale B.placementRead
  obtain ⟨wireOut,wireIn⟩ := singleHostIdentity_bothReads colour complete wire t identity
  exact exists_placedMixedProbe colour J complete A.chartIso A.passage B.passage wire A.placement dual
    embed t A.placementScale B.placementScale wireOut wireIn A.placementRead dualRead

/-- The two independent rail laws give the original mixed passage the
orthogonal block resolutions of the probe COPY. -/
theorem nativeMixedMatrixProbe_blocks (A B : NativeProbePlacement R colour embed side probe J) :
    CheckerboardBlockProjections (mixedProbePassage A.passage B.passage) :=
  mixedProbePassage_blocks A.passage B.passage
    (checkerboardBlockProjections_of_copyNatural A.passage A.iso A.coiso A.copyNatural A.probeUnit)
    (checkerboardBlockProjections_of_copyNatural B.passage B.iso B.coiso B.copyNatural B.probeUnit)

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- An actual projector on a common invariant range makes the mixed
passage a native placed probe on that range, with its original COPY. -/
theorem restricted_mixed_matrix_probe
    (A B : NativeProbePlacement R colour embed side probe J)
    (V : Matrix (I × I) Y ℂ) (iso : Vᴴ * V = 1)
    (keeps : ∀ j i (v : Y → ℂ), ∃ w,
      passageBlock (mixedProbePassage A.passage B.passage) j i *ᵥ (V *ᵥ v) = V *ᵥ w)
    (L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0)
    (Q : MarkedRectangularOperator R host host 0 0)
    (s q : P.field.K) (sLive : s ≠ 0) (qLive : q ≠ 0)
    (readL : L.table.map embed = embed s •
      (orderedProductChart H J * mixedProbePassage A.passage B.passage * (orderedProductChart J H)ᴴ))
    (readQ : Q.table.map embed = embed q • ((H * V) * (H * V)ᴴ)) :
    NativeRestrictedProbe R embed host probe (H * V) J (s * (A.identityScale * q))
      (restrictProbePassage V (mixedProbePassage A.passage B.passage)) := by
  let T := mixedProbePassage A.passage B.passage
  let U := restrictProbePassage V T
  have hIso := physicalPinChart_isometry pins
  have occupied : (H * V)ᴴ * (H * V) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Hᴴ, hIso, Matrix.one_mul, iso]
  have read := table_nativeSupportedProbePassage H J hIso A.chartIso V T
    (restrictProbePassage_block_slide V iso T keeps) A.identity Q L
    embed A.identityScale q s A.identityRead readQ readL
  have block := (A.nativeMixedMatrixProbe_blocks B).restrictProbe V iso keeps
  exact ⟨mul_ne_zero sLive (mul_ne_zero A.identityLive qLive), occupied, ⟨_,read⟩,
    block.unitary.1, block.unitary.2, (matrixPassNatural_copyProduct_iff U).mpr block.rowProduct,
    block.rowSum⟩

end SymPlGH.TwoSorted.NativeProbePlacement
