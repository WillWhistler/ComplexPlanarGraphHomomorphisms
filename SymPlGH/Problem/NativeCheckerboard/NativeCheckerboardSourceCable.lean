module

public import SymPlGH.Core.Checkerboard.CheckerboardSourceCrossingBlocks
public import SymPlGH.Problem.Native.NativeProbeFromPassages
public import SymPlGH.Problem.Marked.MarkedSelfDualProbe

/-!
# The checkerboard source on the native saturated current

Use the marked source crossing of each physical host rail.
The reverse rail takes the genuine dual of its own crossing
in the original one-colour chart. The two Hadamard resolutions
supply the units needed by the finite-ray cable.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {Z : Type} [Fintype Z]
  {side probeSide : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "site" => (fun _ : Fin 1 => side)
local notation "probe" => (fun _ : Fin 1 => probeSide)
local notation "J[" c "]" => physicalPinChart (singleHostNumbering c)
local notation "K" => physicalPinChart (singleHostNumbering colour)

/-- Two placed source crossings supply the original mixed cable
and its exact image on the saturated current. -/
theorem checkerboardMixedSourceCable_read
    {H₀ H₁ : Matrix I I ℂ} (hadamard₀ : H₀.IsHadamard) (hadamard₁ : H₁.IsHadamard)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (F : Matrix (I × I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (native : NativeAnchoredChannel R host pins embed (normalizedGramChannel F mass))
    (absorbs : normalizedGramChannel F mass * C.expectation = normalizedGramChannel F mass)
    (probeColour : I ↪ (Fin l ⊕ Fin r))
    (crossing₀ crossing₁ : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe) 0 0)
    (probeIdentity : MarkedRectangularOperator R probe probe 0 0)
    (wire : MarkedRectangularOperator R site site 0 0)
    (e t s₀ s₁ : P.field.K) (eLive : e ≠ 0) (tLive : t ≠ 0) (s₀Live : s₀ ≠ 0) (s₁Live : s₁ ≠ 0)
    (readE : probeIdentity.table.map embed = embed e • (J[probeColour] * J[probeColour]ᴴ))
    (identity : ∀ i j : I, wire.table (singleHostNumbering colour i) (singleHostNumbering colour j) =
      if i = j then t else 0)
    (read₀ : crossing₀.table.map embed = embed s₀ • (orderedProductChart K J[probeColour] *
      checkerboardSourceCrossing H₀ * (orderedProductChart J[probeColour] K)ᴴ))
    (read₁ : crossing₁.table.map embed = embed s₁ • (orderedProductChart K J[probeColour] *
      checkerboardSourceCrossing H₁ * (orderedProductChart J[probeColour] K)ᴴ))
    (mirror : MarkedMirrorPlacement R) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conjugate (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conjugate (P.leftFields.get m x))
    (right : ∀ m x, P.rightFields.get (mirror.rightLabel m) x = conjugate (P.rightFields.get m x)) :
    let S₀ := checkerboardSourceCrossing H₀
    let S₁ := checkerboardSourceCrossing H₁
    (mixedProbePassage S₀ S₁ *ᵥ ·) '' (probeCurrent (D := I) (krausColumnSpan F) :
      Set (I × (I × I) → ℂ)) = {v | ∀ j, (fun p => v (p,j)) ∈ krausColumnSpan F} ∧
    ∃ L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0,
      L.table.map embed = embed (t^2*s₀*s₁) •
        (orderedProductChart (physicalPinChart pins) J[probeColour] * mixedProbePassage S₀ S₁ *
          (orderedProductChart J[probeColour] (physicalPinChart pins))ᴴ) := by
  let S₀ := checkerboardSourceCrossing H₀
  let S₁ := checkerboardSourceCrossing H₁
  let J := J[probeColour]
  have selfDual : reverseDualProbeChart J = J := by
    ext p i
    have same : p ∘ Fin.rev = p := funext fun k => by fin_cases k; rfl
    simp only [J,reverseDualProbeChart,Matrix.of_apply,same,physicalPinChart]
    split_ifs <;> simp only [star_zero,star_one]
  have reversed : probe ∘ Fin.rev = probe := rfl
  obtain ⟨dual,readDual⟩ :=
    exists_dualProbe_of_selfDualChart colour J reversed selfDual S₁ crossing₁ embed s₁ read₁
  obtain ⟨iso₀,coiso₀⟩ := checkerboardSourceCrossing_unitary hadamard₀
  obtain ⟨iso₁,coiso₁⟩ := checkerboardSourceCrossing_unitary hadamard₁
  exact (C.nativeSaturatedProbeCable_of_actualPassages complete finite S₀ S₁ iso₀ coiso₀ iso₁ coiso₁
    (checkerboardSourceCrossing_block_hermitian H₀)
    (checkerboardSourceCrossing_hostUnit hadamard₀) (checkerboardSourceCrossing_hostUnit hadamard₁)
    (checkerboardSourceCrossing_probeUnit hadamard₀) (checkerboardSourceCrossing_probeUnit hadamard₁)
    F positive native absorbs J (physicalPinChart_isometry _) probeIdentity crossing₀ dual wire mirror conjugate
    compatible edge left right e t s₀ s₁ eLive tLive s₀Live s₁Live identity readE read₀ readDual).2.2

end SymPlGH.TwoSorted.NativeUniformCodeModel
