module

public import SymPlGH.Hardness.Sorted.ThreadClauseProof
public import SymPlGH.Hardness.Sorted.FrameClassify
public import SymPlGH.Hardness.Sorted.CyclesExtractFactor
public import SymPlGH.Hardness.Sorted.CutBinariesProof
public import SymPlGH.Hardness.Sorted.PumpThreadAccess
public import SymPlGH.Hardness.Sorted.PumpBasePal

/-!
# The chart and the Cycles hypotheses of the pump palette frame

Lemma 21.5, Theorem 28.6 and Section 27 at the
pump palette `pumpPal a ρ T` of a drawn threaded atom.

* The chart (`threadChartHyp`): the plane graphs over the tied-free binaries
  of the pump palette reduce to the nonhard sorted edge
  (`PumpCtor.paletteAccess_frameActual_pumpPal`), so the positive points of
  the frame are in the nonnegative class, and with the uniform half point
  they are weighted cubes (`PumpOne.chart_frameZero`).
* The Cycles hypotheses (`fourLegCycles_pumpPal`), on a cube with at least
  one bit: the cut binaries hold in every plane class (`cut_binaries`), and
  the one-bit signatures of the normalized four-leg members are matchgates
  by the extraction of Lemma 27.12 (`Extract.matchgateExtraction`) with base
  access of the pump palette for the tie group of the frame
  (`PumpCtor.baseAccess_pumpPal`).
* With both, the per-gadget clause of Theorems 28.6 and 29.2 (`threadClause`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.ThreadClauseProof

open Channel Cycles
open PlanarHom.Boolean (Cube)
open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Structure.Rectangular
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.IsingProbes SymPlGH
open ThreadPumpAtom
open scoped ComplexConjugate Matrix

/-- **The chart of the frame** of the pump palette of a drawn atom Lemma 21.5. -/
theorem threadChartHyp : ThreadChartHyp := by
  intro e F a ρ T hS hpal half premise
  obtain ⟨F₀, old, l, r, q, B, D, κ, w, k, lab, Rc, d, cube, blk, S, i₀, hρ, hK, hfix, tors, hpos,
    hcube, hold, hκ, scaled, hwid, hw, notHard, hdr, hdrm⟩ := premise
  exact PumpOne.chart_frameZero _ notHard F (pumpPal a ρ T) half
    (PumpCtor.paletteAccess_frameActual_pumpPal F a ρ T F₀ old l r q B D κ w k lab Rc d cube blk hρ hK
      hfix tors S i₀ hpos hcube hold hκ scaled hwid hw notHard hdr hdrm)

/-- **The hypotheses of Theorem 27.1 for the pump palette classes** (Lemma 27.12, at
arity four), on a cube with at least one bit. -/
theorem fourLegCycles_pumpPal {e : ℕ} (he : 0 < e) (F : ExactFieldPresentation) (a : ℕ)
    (ρ : Fin e → ℝ) (T : Cycles.Tensor e) (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pumpPal a ρ T n → ∀ l : List (Cube e),
      l.length = n → f l ∈ coeffField F)
    (premise : AtomPremise F a ρ T) (m : ℕ) (grp : Fin e → Fin m) (frame : TiedBinaryFrame grp F.K)
    (hframe : frame.matrices = frameZero F (pumpPal a ρ T)) :
    FourLegCycles (PlaneClass.ofFrame F (pumpPal a ρ T) hS hpal frame hframe) := by
  obtain ⟨F₀, old, l, r, q, B, D, κ, w, k, lab, Rc, d, cube, blk, S, i₀, hρ, hK, hfix, tors, hpos,
    hcube, hold, hκ, scaled, hwid, hw, notHard, hdr, hdrm⟩ := premise
  have hbase := PumpCtor.baseAccess_pumpPal F a ρ T F₀ old l r q B D κ w k lab Rc d cube blk hρ hK hfix
    tors S i₀ hpos hcube hold hκ scaled hwid hw notHard hdr hdrm grp frame hframe he
  refine ⟨cut_binaries _, fun Q hQ hnorm hone F₁ g => ?_⟩
  exact Extract.matchgateExtraction _ notHard grp (PlaneClass.ofFrame F (pumpPal a ρ T) hS hpal frame hframe)
    (pumpPal a ρ T) (fun _ _ => Iff.rfl) F rfl cube hbase (cut_binaries _) 4 Q hQ hnorm hone F₁ g

/-- **The Cycles hypotheses** of the pump palette classes. -/
theorem thread_cycles_hyp : ThreadCyclesHyp :=
  fun F a ρ T hS hpal he premise m grp frame hframe =>
    fourLegCycles_pumpPal he F a ρ T hS hpal premise m grp frame hframe

/-- **Theorems 28.6 and 29.2 at one gadget** (Lemma 29.5). -/
theorem threadClause : ThreadClause :=
  threadClause_of threadChartHyp thread_cycles_hyp

end SymPlGH.Hardness.Sorted.ThreadClauseProof
