module

public import SymPlGH.Problem.Ising.IsingSpinSiteProgram

/-!
# Requested-site Ising computation on promised plane inputs

The graphInput input contains the graph and one insertion bit per vertex.
The encoded solver and FKT program return the exact spin-inserted sum
for every fixed algebraic weight.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Algorithm.Pfaffian

local instance (K : Type) : DecidableEq K := Classical.decEq K

/-- A planar graph word and one ordered insertion bit per vertex. -/
abbrev SitePlaneGraphInput :=
  {p : PlanarHom.Complexity.GraphCode × List Bool //
    p.1.PlanarValid ∧ p.2.length = p.1.vertices}

/-- The encoding of site plane inputs. -/
abbrev sitePlaneEncoding :=
  (PlanarHom.Complexity.GraphCode.encoding.prod
    BitEncoding.bool.list).restrict
      (fun p : PlanarHom.Complexity.GraphCode × List Bool =>
        p.1.PlanarValid ∧ p.2.length = p.1.vertices)

/-- The public graph of a site input. -/
def SitePlaneGraphInput.publicGraph
    (input : SitePlaneGraphInput) : PlaneGraphInput :=
  PlaneGraphInput.ofPlanarHomPlanarValid
    input.val.1 input.property.1

/-- The requested sites of a site input. -/
def SitePlaneGraphInput.sites
    (input : SitePlaneGraphInput) :
    Fin input.publicGraph.val.vertices → Bool :=
  fun vertex => input.val.2.get ⟨vertex.val, by
    have hv : vertex.val < input.val.1.vertices := by
      simpa [SitePlaneGraphInput.publicGraph,
        PlaneGraphInput.ofPlanarHomPlanarValid,
        GraphCode.ofPlanarHomCode] using vertex.isLt
    simpa only [input.property.2] using hv⟩

/-- The code of the public graph of a site input is the first component of the input. -/
theorem SitePlaneGraphInput.code_eq
    (input : SitePlaneGraphInput) :
    input.publicGraph.val.toPlanarHomCode = input.val.1 := by
  simp [SitePlaneGraphInput.publicGraph]

/-- The sites of a site input list its site word. -/
theorem SitePlaneGraphInput.sites_ofFn
    (input : SitePlaneGraphInput) :
    List.ofFn input.sites = input.val.2 := by
  apply List.ext_getElem
  · rw [List.length_ofFn]
    simpa [SitePlaneGraphInput.publicGraph,
      PlaneGraphInput.ofPlanarHomPlanarValid,
      GraphCode.ofPlanarHomCode] using input.property.2.symm
  · intro index hleft hright
    simp [SitePlaneGraphInput.sites, List.getElem_ofFn]

/-- The total solver/FKT program equals the public insertion sum on
the promised plane-graph and aligned-site inputs. -/
theorem requestedSpinIsingProgramValue_correct
    (field : ExactFieldPresentation) (weight : field.K)
    (input : SitePlaneGraphInput) :
    requestedSpinIsingProgramValue field weight input.val =
      requestedSpinIsingValue field weight
        input.publicGraph input.sites := by
  classical
  let graphInput := input.publicGraph
  let sites := input.sites
  have hcode : graphInput.val.toPlanarHomCode = input.val.1 :=
    input.code_eq
  have hsites : List.ofFn sites = input.val.2 :=
    input.sites_ofFn
  cases hsolver : graphSpinSitesSolver input.val with
  | none =>
      have hzero := requestedSpinIsingValue_zero_of_solver_none
        field weight graphInput sites (by
          simpa [hcode, hsites] using hsolver)
      simpa [requestedSpinIsingProgramValue, hsolver]
        using hzero.symm
  | some mask =>
      have hsolution := graphSpinSitesSolver_sound
        input.val.1 input.val.2 mask hsolver
      have hlength : mask.length = graphInput.val.edges.length := by
        simpa [graphInput, SitePlaneGraphInput.publicGraph,
          PlaneGraphInput.ofPlanarHomPlanarValid,
          GraphCode.ofPlanarHomCode] using hsolution.1
      let bits : Fin graphInput.val.edges.length → Bool :=
        fun edge => mask.get (Fin.cast hlength.symm edge)
      have hbits : List.ofFn bits = mask := by
        apply List.ext_getElem
        · simp [hlength]
        · intro index hleft hright
          simp [bits, Fin.cast, List.get_eq_getElem,
            List.getElem_ofFn]
      have hnumeric : NumericIncidenceSolution
          (List.ofFn sites) graphInput.val.edges (List.ofFn bits) := by
        change NumericIncidenceSolution (List.ofFn sites)
          input.val.1.edges (List.ofFn bits)
        rw [hbits, hsites]
        exact hsolution
      have hboundary : SiteBoundary
          (graphInput.val.toGraph (Classical.choose graphInput.property))
          sites (Finset.univ.filter fun edge => bits edge) :=
        (numericIncidenceSolution_iff_siteBoundary graphInput sites bits).1
          hnumeric
      have hrecover :
          PlanarHom.MaterializedPolynomialInterpolationMachines.recover
              (-weight)
              (isingTwoLabelOuterTable field weight
                (twoLabelFromMaskCode (input.val.1, mask))) =
            twoWeightIsingValue field weight (-weight) graphInput bits := by
        simpa only [← hcode, ← hbits,
          twoLabelFromMaskCode_eq_public] using
          (isingTwoLabelRecover_correct
            field weight (-weight) graphInput bits)
      calc
        requestedSpinIsingProgramValue field weight input.val =
            PlanarHom.MaterializedPolynomialInterpolationMachines.recover
              (-weight)
              (isingTwoLabelOuterTable field weight
                (twoLabelFromMaskCode (input.val.1, mask))) := by
              simp [requestedSpinIsingProgramValue, hsolver]
        _ = twoWeightIsingValue field weight (-weight) graphInput bits :=
          hrecover
        _ = spinInsertedIsingValue field weight graphInput bits := by
          rw [← signedEdgeIsingValue_eq_twoWeight,
            signedEdgeIsingValue_eq_spinInserted]
        _ = requestedSpinIsingValue field weight graphInput sites :=
          (requestedSpinIsingValue_eq_spinInserted_of_boundary
            field weight graphInput sites bits hboundary).symm

/-- Arbitrary encoded spin-site requests on planar graphs are in FP
for every fixed exact algebraic weight. -/
theorem fp_requestedSpinIsingValue
    (field : ExactFieldPresentation) (weight : field.K) :
    FP sitePlaneEncoding
      (numberFieldEncoding field.planarHomBasis)
      (fun input : SitePlaneGraphInput =>
        requestedSpinIsingValue field weight
          input.publicGraph input.sites) := by
  have hrestricted : FP sitePlaneEncoding
      (numberFieldEncoding field.planarHomBasis)
      (fun input : SitePlaneGraphInput =>
        requestedSpinIsingProgramValue field weight input.val) :=
    (fp_requestedSpinIsingProgramValue field weight).transportInput
      (ea := sitePlaneEncoding) Subtype.val (fun _ => rfl)
  exact hrestricted.congr
    (requestedSpinIsingProgramValue_correct field weight)

end SymPlGH.GHStatement
