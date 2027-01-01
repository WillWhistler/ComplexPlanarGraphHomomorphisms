module

public import SymPlGH.Problem.Marked.MarkedLetterEnvelopePassage
public import SymPlGH.Problem.Native.NativeMixedSourceProbe
public import SymPlGH.Core.RestrictedProbePassageLaw

/-!
# The placed mixed-source passage on a marked letter

The two physical rails are chosen independently. The letter cut
uses its own envelope maps, coefficients and current labels. The
same restriction has the probe COPY and its original unit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeProbePlacement

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D Y : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype Y] [DecidableEq Y]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} {word : Fin c → Bool} {current : Fin c → R.PortCurrent}
  {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "H" => physicalPinChart pins

/-- The occupied range of a letter gives a passage on its original
marked ports as soon as the two-rail cable keeps that range. -/
theorem exists_nativeMixedLetterProbe
    (A B : NativeProbePlacement R colour embed side probe J)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (wire : MarkedRectangularOperator R site site 0 0) (t : P.field.K) (tLive : t ≠ 0)
    (identity : ∀ i j : I, wire.table (singleHostNumbering colour i) (singleHostNumbering colour j) =
      if i = j then t else 0)
    (V : Matrix (I × I) Y ℂ) (iso : Vᴴ * V = 1)
    (letter : Matrix (Fin c → Fin l ⊕ Fin r) Y ℂ)
    (enter : MarkedRectangularOperator R word host current 0)
    (exit : MarkedRectangularOperator R host word 0 current)
    (v u : P.field.K) (vLive : v ≠ 0) (uLive : u ≠ 0)
    (readIn : enter.table.map embed = embed v • (H * V * letterᴴ))
    (readOut : exit.table.map embed = embed u • (letter * Vᴴ * Hᴴ))
    (keeps : ∀ j i (x : Y → ℂ), ∃ y,
      passageBlock (mixedProbePassage A.passage B.passage) j i *ᵥ (V *ᵥ x) = V *ᵥ y) :
    let M := restrictProbePassage V (mixedProbePassage A.passage B.passage)
    let scale := (u * A.identityScale) *
      ((t^2 * A.placementScale * B.placementScale) * (A.identityScale * v))
    scale ≠ 0 ∧ CheckerboardBlockProjections M ∧
      ∃ S : MarkedRectangularOperator R (Fin.append probe word) (Fin.append word probe)
          (Fin.append 0 current) (Fin.append current 0),
        S.table.map embed = embed scale • (orderedProductChart letter J * M * (orderedProductChart J letter)ᴴ) := by
  intro M s
  obtain ⟨G,readG⟩ := A.exists_nativeMixedMatrixProbe B complete wire t identity
  have checked := (A.nativeMixedMatrixProbe_blocks B).restrictProbe V iso keeps
  have baseLive := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 tLive) A.placementLive) B.placementLive
  exact ⟨mul_ne_zero (mul_ne_zero uLive A.identityLive)
      (mul_ne_zero baseLive (mul_ne_zero A.identityLive vLive)), checked,
    exists_placedLetterEnvelopePassage H J letter (physicalPinChart_isometry pins) A.chartIso
      V (mixedProbePassage A.passage B.passage) A.identity G enter exit embed
      A.identityScale (t^2 * A.placementScale * B.placementScale) v u A.identityRead readG readIn readOut⟩

end SymPlGH.TwoSorted.NativeProbePlacement
