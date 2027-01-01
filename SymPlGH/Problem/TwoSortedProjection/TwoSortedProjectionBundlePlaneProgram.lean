module

public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleGraphNumericProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicSwapWriter

/-!
# Source-paid plane graph of the root-order bundle

The numeric graph program is transported to the proof-erased public
plane word and then swaps shores so each private centre lies on the
left. The source drawing supplies the output plane certificate.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.GraphMatrix

/-- The source codes whose multigraph is planar. -/
abbrev RootBundlePlaneSource :=
  {source : Code // source.toPlanarHomMultiGraph.Planar}

/-- The bit encoding of `RootBundlePlaneSource`. -/
noncomputable def rootBundlePlaneSourceBits :
    SymPlGH.BitEncoding RootBundlePlaneSource :=
  bitEncoding.restrict
    (fun source : Code => source.toPlanarHomMultiGraph.Planar)

/-- The same typed bundled graph with the source drawing witness. -/
noncomputable def rootBundleUnswappedPlaneInput
    (source : RootBundlePlaneSource) (k : ℕ) : PlaneInput :=
  ⟨rootBundleTypedGraph source.val k,
    ⟨graphCodeOfTypedLabelledEdges_valid _,
      gramTwoCentreRootBundle_plane source.val source.property k⟩⟩

/-- The checked source word prints the planar unswapped bundled graph
in standard-TM2 polynomial time. -/
noncomputable def rootBundleUnswappedPlaneProgram (k : ℕ) :
    Program RootBundlePlaneSource PlaneInput
      rootBundlePlaneSourceBits publicInputBits := by
  let numeric := (rootBundleGraphNumericProgram k).restrictInput
    (predicate := fun source : Code =>
      source.toPlanarHomMultiGraph.Planar)
  let raw := GraphCode.numericToPublicProgram.comp numeric
  exact {
    run := fun source => rootBundleUnswappedPlaneInput source k
    outputSize := by
      apply PolynomialOutputSize.transport_encoding
        (inputMap := id)
        (function := fun source : RootBundlePlaneSource =>
          rootBundleUnswappedPlaneInput source k)
        (raw := raw.outputSize)
      · intro _; rfl
      · intro _; rfl
    polytime := by
      apply PolytimeComputable.transport_encoding
        (inputMap := id)
        (function := fun source : RootBundlePlaneSource =>
          rootBundleUnswappedPlaneInput source k)
        (raw := raw.polytime)
      · intro _; rfl
      · intro _; rfl
  }

/-- Running `rootBundleUnswappedPlaneProgram` on `source` returns `rootBundleUnswappedPlaneInput
    source k`. -/
@[simp] theorem rootBundleUnswappedPlaneProgram_run
    (source : RootBundlePlaneSource) (k : ℕ) :
    (rootBundleUnswappedPlaneProgram k).run source =
      rootBundleUnswappedPlaneInput source k := rfl

/-- The official shore-swapped plane graph has the private marked
centres on the left shore. -/
noncomputable def rootBundlePlaneProgram (k : ℕ) :
    Program RootBundlePlaneSource PlaneInput
      rootBundlePlaneSourceBits publicInputBits :=
  PlaneInput.swapShoresProgram.comp
    (rootBundleUnswappedPlaneProgram k)

/-- The root bundle plane program computes the two-centre root bundle plane input. -/
@[simp] theorem rootBundlePlaneProgram_run
    (source : RootBundlePlaneSource) (k : ℕ) :
    (rootBundlePlaneProgram k).run source =
      gramTwoCentreRootBundlePlaneInput
        source.val source.property k := by
  apply Subtype.ext
  rfl

end SymPlGH.TwoSorted
