module

public import SymPlGH.Paper.RealHadamard.CofacialPinsTwist
public import SymPlGH.Paper.Witnesses.FaceSurgeryStarInput

/-!
# Pins on one face of a rotation system

A pinned plane input is a connected multigraph with a genus-zero rotation system
whose pins are tails of darts of one face. Joining a new vertex to all pinned
vertices keeps it planar (the star surgery of the witness appendix), so its pins
lie on one face in the sense of the apex graph, and the evaluation formula
applies.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.Witnesses
open SymPlGH.Complexity.Structured

variable {q : ℕ}

/-- The pinned vertices of a pinned plane input. -/
def pinnedFaceSet (input : PinnedFaceInput q) : Finset (Fin input.graph.vertices) :=
  (input.pins.map Prod.fst).toFinset

/-- **The pins of a pinned plane input lie on one face**: its apex graph is plane. -/
theorem apexGraph_isPlane_of_pinnedFaceInput (input : PinnedFaceInput q) :
    (apexGraph (input.graph.toGraph input.valid) (pinnedFaceSet input)).IsPlane := by
  classical
  have hstar := input.starCodeEquiv.planar_iff.mpr input.starCode_planar
  have hmem : ∀ p : (pinnedFaceSet input), p.1 ∈ input.pinnedVertices := fun p => by
    have := p.2
    simp only [pinnedFaceSet, List.mem_toFinset] at this
    simpa [PinnedFaceInput.pinnedVertices] using this
  let index : (pinnedFaceSet input) → Fin input.pinnedVertices.length := fun p =>
    ⟨input.pinnedVertices.idxOf p.1, List.idxOf_lt_length_iff.mpr (hmem p)⟩
  have hindex : ∀ p, input.pinnedVertices.get (index p) = p.1 := fun p =>
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem p))
  refine fromPlanarHomGraph_isPlane (planarHom_of_injectiveGraphMap hstar
    (H := toPlanarHomGraph (apexGraph (input.graph.toGraph input.valid) (pinnedFaceSet input)))
    (Sum.elim some fun _ => none) (Sum.map id index) ?_ ?_ ?_ ?_)
  · rintro (a | a) (b | b) h <;> simp_all
  · rintro (a | a) (b | b) h
    · simpa using h
    · simp at h
    · simp at h
    · simp only [Sum.map_inr, Sum.inr.injEq] at h
      have := congrArg input.pinnedVertices.get h
      simp only [hindex] at this
      exact congrArg Sum.inr (Subtype.ext this)
  · rintro (e | p) <;> rfl
  · rintro (e | p)
    · rfl
    · show some (input.pinnedVertices.get (index p)) = some p.1
      rw [hindex]

/-- **Elimination with cofacial pins on a pinned plane input.** For a pinned plane
input whose pins prescribe the colours `κ` of the twinned double of the twist, the
evaluation formula of `pinnedPartitionFunction_twist16_cofacial` holds. -/
theorem pinnedPartitionFunction_twist16_pinnedFace (input : PinnedFaceInput q)
    (κ : Fin input.graph.vertices → Colour 16) {K : Type} [CommRing K] (ι : K) (hι : ι ^ 2 = -1)
    {s₀ : Fin input.graph.vertices → ZMod 2 × ZMod 2}
    (hs₀ : s₀ ∈ solutionSet (input.graph.toGraph input.valid) (pinnedFaceSet input)
      (pinLabelBits twistDecode κ)) {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2)
      (directionSpace (input.graph.toGraph input.valid) (pinnedFaceSet input))) :
    ((pinnedPartitionFunction (input.graph.toGraph input.valid) (twinnedDouble twist16)
        (pinnedFaceSet input) κ : ℤ) : K) =
      shoreCount (input.graph.toGraph input.valid) (pinnedFaceSet input) (fun v => (κ v).1) *
        twinFactor (input.graph.toGraph input.valid) (pinnedFaceSet input) (fun v => (κ v).2.2) *
          4 ^ (pinnedFaceSet input)ᶜ.card *
        (bitSign K (pinPhase (input.graph.toGraph input.valid) (pinnedFaceSet input)
            (pinIndexBits twistDecode κ) s₀) *
          gaussianPairValue ι (booleanFullPhaseGaussianPair
            (booleanMatrixOfFn (polarMatrix (pinPhase (input.graph.toGraph input.valid)
                (pinnedFaceSet input) (pinIndexBits twistDecode κ)) s₀
                fun i => (b i : Fin input.graph.vertices → ZMod 2 × ZMod 2)),
              List.ofFn (phaseRow (pinPhase (input.graph.toGraph input.valid) (pinnedFaceSet input)
                (pinIndexBits twistDecode κ)) s₀
                fun i => (b i : Fin input.graph.vertices → ZMod 2 × ZMod 2))))) :=
  pinnedPartitionFunction_twist16_cofacial (apexGraph_isPlane_of_pinnedFaceInput input) κ ι hι hs₀ b

end SymPlGH.Paper.RealHadamard
