module

public import SymPlGH.Paper.RealHadamard.Proposition
public import SymPlGH.Paper.RealHadamard.CofacialPinsProgram
public import SymPlGH.Paper.RealHadamard.CofacialPinsFacesValue

/-!
# The proposition on pins for the twist of order sixteen: the algorithms

The two formulas of `pins_twist16` give polynomial-time algorithms (Theorem 49.1):
* one machine reads a planar multigraph with prescribed colours of the twinned
  double of the twist of order sixteen at vertices of one face, and returns the
  pinned partition function;
* for each fixed number `k ≥ 1` of faces, one machine does the same with the
  prescribed colours on vertices of `k` specified faces.

`pins_twist16_full` collects these with the three statements of `pins_twist16`.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Core
open SymPlGH.Complexity.Structured SymPlGH.Paper.Witnesses
open SymPlGH.Problem.GraphMatrix SymPlGH.Complexity

/-- **The algorithms of the proposition on pins for the twist of order sixteen**
(Theorem 49.1). A standard polynomial-time bit machine
computes the pinned value of the twinned double of the twist of order sixteen on
every pinned graph code whose vertices are pinned at most once and whose pins lie
on one face. For each number `k ≥ 1`, a standard polynomial-time bit machine
computes it on every code meeting the promise that the pins lie on `k` specified
faces. -/
theorem pins_twist16_polytime :
    (∃ evaluate : PinnedGraphCode 64 → ℤ,
      PolytimeComputable (pinnedGraphCodeBitEncoding 64) intBitEncoding evaluate ∧
        ∀ source, CofacialPinsPromise source →
          evaluate source = pinnedGraphValue twistDoubleTable source) ∧
    (∀ (k : ℕ) (hk : 0 < k), ∃ evaluate : PinnedGraphCode (64 * k) → ℤ,
      PolytimeComputable (pinnedGraphCodeBitEncoding (64 * k)) intBitEncoding evaluate ∧
        ∀ source, FacesPromise hk source →
          evaluate source = pinnedGraphValue twistDoubleTable (colourOnlyCode source)) :=
  ⟨cofacialPinnedTwist_polytime, cofacialPinnedTwistFaces_polytime⟩

open Classical in
/-- **The proposition on pins for the twist of order sixteen, in full** (Theorem 49.1): the one-face formula, the
several-faces formula and the failure of freely adjoined pins (`pins_twist16`), together with the
polynomial-time algorithms for one face and for any fixed number of faces
(`pins_twist16_polytime`). -/
theorem pins_twist16_full :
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
      ∀ k, ∃ B ∈ F, SameRay (starCopies a b k) B) ∧
    (∃ evaluate : PinnedGraphCode 64 → ℤ,
      PolytimeComputable (pinnedGraphCodeBitEncoding 64) intBitEncoding evaluate ∧
        ∀ source, CofacialPinsPromise source →
          evaluate source = pinnedGraphValue twistDoubleTable source) ∧
    (∀ (k : ℕ) (hk : 0 < k), ∃ evaluate : PinnedGraphCode (64 * k) → ℤ,
      PolytimeComputable (pinnedGraphCodeBitEncoding (64 * k)) intBitEncoding evaluate ∧
        ∀ source, FacesPromise hk source →
          evaluate source = pinnedGraphValue twistDoubleTable (colourOnlyCode source)) :=
  ⟨pins_twist16.1, pins_twist16.2.1, pins_twist16.2.2, pins_twist16_polytime⟩

end SymPlGH.Paper.RealHadamard
