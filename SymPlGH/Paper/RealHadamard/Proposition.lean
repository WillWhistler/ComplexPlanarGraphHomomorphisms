module

public import SymPlGH.Paper.RealHadamard.CofacialPinsFace
public import SymPlGH.Paper.RealHadamard.Failures

/-!
# The proposition on pins for the twist of order sixteen

For the twinned double `M(H)` of the twist `H` of order sixteen (Section 49):
* with any number of prescribed colours on one face, the pinned partition function
  is given by the elimination formula: known factors times `(-1)` to a phase at one
  solution times the pair-completion value of a quadratic form over `𝔽₂`;
* the same holds with the pins on any fixed number of specified faces, as a sum over
  the sectors of the face groups;
* with point pins adjoined freely, the tables of parallel copies of a pinned star lie
  on infinitely many rays, so the test of finite type fails.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Core
open SymPlGH.Complexity.Structured SymPlGH.Paper.Witnesses

open Classical in
/-- **Pins on faces for the twist of order sixteen** (Section 49). One face, several faces, and the
failure of freely adjoined pins. -/
theorem pins_twist16 :
    (∀ {q : ℕ} (input : PinnedFaceInput q) (κ : Fin input.graph.vertices → Colour 16) {K : Type}
      [CommRing K] (ι : K) (_ : ι ^ 2 = -1) {s₀ : Fin input.graph.vertices → ZMod 2 × ZMod 2}
      (_ : s₀ ∈ solutionSet (input.graph.toGraph input.valid) (pinnedFaceSet input)
        (pinLabelBits twistDecode κ)) {n : ℕ}
      (b : Module.Basis (Fin n) (ZMod 2)
        (directionSpace (input.graph.toGraph input.valid) (pinnedFaceSet input))),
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
                List.ofFn (phaseRow (pinPhase (input.graph.toGraph input.valid)
                  (pinnedFaceSet input) (pinIndexBits twistDecode κ)) s₀
                  fun i => (b i : Fin input.graph.vertices → ZMod 2 × ZMod 2)))))) ∧
    (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {ι : Type} [Fintype ι] [DecidableEq ι]
      {G : MultiGraph V E} {P : Finset V} (f : V → ι) (_ : (faceApexGraph G P f).IsPlane)
      (κ : V → Colour 16) {K : Type} [CommRing K] (ι₀ : K) (_ : ι₀ ^ 2 = -1)
      (sc : (GroupKey ι → ZMod 2 × ZMod 2) → V → ZMod 2 × ZMod 2)
      (_ : ∀ c, (∃ ℓ, ℓ ∈ sectorSet G P f (fun v => (κ v).1) (pinLabelBits twistDecode κ) c) →
        sc c ∈ sectorSet G P f (fun v => (κ v).1) (pinLabelBits twistDecode κ) c) {n : ℕ}
      (b : Module.Basis (Fin n) (ZMod 2)
        (sectorDirectionSpace G P f (fun v => (κ v).1) (pinLabelBits twistDecode κ))),
      ((pinnedPartitionFunction G (twinnedDouble twist16) P κ : ℤ) : K) =
        shoreCount G P (fun v => (κ v).1) * twinFactor G P (fun v => (κ v).2.2) * 4 ^ Pᶜ.card *
          ∑ c : GroupKey ι → ZMod 2 × ZMod 2,
            if ∃ ℓ, ℓ ∈ sectorSet G P f (fun v => (κ v).1) (pinLabelBits twistDecode κ) c then
              bitSign K (pinPhase G P (pinIndexBits twistDecode κ) (sc c)) *
                gaussianPairValue ι₀ (booleanFullPhaseGaussianPair
                  (booleanMatrixOfFn (polarMatrix (pinPhase G P (pinIndexBits twistDecode κ))
                      (sc c) fun i => (b i : V → ZMod 2 × ZMod 2)),
                    List.ofFn (phaseRow (pinPhase G P (pinIndexBits twistDecode κ)) (sc c)
                      fun i => (b i : V → ZMod 2 × ZMod 2))))
            else 0) ∧
    (∀ a b : Bits, a ≠ b → ¬ ∃ F : Finset (Matrix (Colour 16) (Colour 16) ℤ),
      ∀ k, ∃ B ∈ F, SameRay (starCopies a b k) B) :=
  ⟨fun input κ _ _ ι hι _ hs₀ _ b => pinnedPartitionFunction_twist16_pinnedFace input κ ι hι hs₀ b,
    fun f hplane κ _ _ ι₀ hι sc hsc _ b =>
      pinnedPartitionFunction_twist16_faces f hplane κ ι₀ hι sc hsc b,
    fun a b hab => starCopies_infinitely_many_rays a b hab⟩

end SymPlGH.Paper.RealHadamard
