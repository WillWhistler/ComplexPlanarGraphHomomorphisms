module

public import SymPlGH.Algorithm.Pfaffian.FaceRegionLocalCrossings
public import SymPlGH.Algorithm.Pfaffian.MatchingSubselectionParity

/-!
# Vertices strictly inside a face region

A vertex with no incident boundary row sees the same region-side bit
at every dart in its rotation orbit. This gives a combinatorial notion
of a vertex strictly inside a face region. Its comparison with the
vertices covered by selected internal rows is the matching part of the
disk parity argument.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Source
open SymPlGH.Source.Permutation
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]
variable (system : PermutationSystem (E × Fin 2))

/-- No dart at the vertex belongs to a boundary row. -/
def FaceRegionVertexBoundaryFree
    (region : Finset (FaceOrbit system))
    (vertex : OrbitQuotient system.left) : Prop :=
  ∀ dart : E × Fin 2,
    vertexOrbitOfDart system dart = vertex →
      dart.1 ∉ faceRegionBoundaryRows system region

/-- Every dart of a boundary-free vertex sees the same region-side
indicator. -/
theorem faceRegionDartIndicator_eq_of_boundaryFree
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (vertex : OrbitQuotient system.left)
    (hfree : FaceRegionVertexBoundaryFree system region vertex)
    (first second : E × Fin 2)
    (hfirst : vertexOrbitOfDart system first = vertex)
    (hsecond : vertexOrbitOfDart system second = vertex) :
    faceRegionDartIndicator system region first =
      faceRegionDartIndicator system region second := by
  have hstep (dart : E × Fin 2)
      (hdart : vertexOrbitOfDart system dart = vertex) :
      faceRegionDartIndicator system region (system.left dart) =
        faceRegionDartIndicator system region dart := by
    have hno := hfree dart hdart
    have hiff := mem_faceRegionBoundaryRows_iff_successorChange
      system hflag region dart
    have hsame : faceRegionDartIndicator system region dart =
        faceRegionDartIndicator system region (system.left dart) := by
      by_contra hne
      exact hno (hiff.mpr hne)
    exact hsame.symm
  have hsame : system.left.SameCycle first second :=
    Quotient.exact (hfirst.trans hsecond.symm)
  obtain ⟨count, hreach⟩ := hsame.exists_nat_pow_eq
  have hpow (n : ℕ) :
      faceRegionDartIndicator system region ((system.left ^ n) first) =
        faceRegionDartIndicator system region first := by
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          faceRegionDartIndicator system region
              ((system.left ^ (n + 1)) first) =
            faceRegionDartIndicator system region
              (system.left ((system.left ^ n) first)) := by
                rw [pow_succ', Equiv.Perm.mul_apply]
          _ = faceRegionDartIndicator system region
              ((system.left ^ n) first) := by
                apply hstep
                have horbit : vertexOrbitOfDart system
                    ((system.left ^ n) first) =
                    vertexOrbitOfDart system first := by
                  apply Quotient.sound
                  exact (show system.left.SameCycle first
                    ((system.left ^ n) first) from ⟨n, rfl⟩).symm
                exact horbit.trans hfirst
          _ = faceRegionDartIndicator system region first := ih
  have h := hpow count
  rw [hreach] at h
  exact h.symm

/-- Region membership of the adjacent face is independent of the
chosen dart at a boundary-free vertex. -/
theorem faceSource_mem_iff_of_boundaryFree
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (vertex : OrbitQuotient system.left)
    (hfree : FaceRegionVertexBoundaryFree system region vertex)
    (first second : E × Fin 2)
    (hfirst : vertexOrbitOfDart system first = vertex)
    (hsecond : vertexOrbitOfDart system second = vertex) :
    faceSource system first ∈ region ↔
      faceSource system second ∈ region := by
  have h := faceRegionDartIndicator_eq_of_boundaryFree
    system hflag region vertex hfree first second hfirst hsecond
  by_cases hfirstSide : faceSource system first ∈ region <;>
    by_cases hsecondSide : faceSource system second ∈ region <;>
      simp_all [faceRegionDartIndicator]

/-- A strict interior vertex has no incident boundary row and sees
an adjacent face in the chosen region. -/
def faceRegionStrictInteriorVertices
    (region : Finset (FaceOrbit system)) :
    Finset (OrbitQuotient system.left) :=
  Finset.univ.filter fun vertex =>
    FaceRegionVertexBoundaryFree system region vertex ∧
      ∃ dart : E × Fin 2,
        vertexOrbitOfDart system dart = vertex ∧
          faceSource system dart ∈ region

/-- A row adjacent to two region faces is never on the region boundary. -/
theorem faceRegionInternalRows_not_boundary
    (region : Finset (FaceOrbit system)) (row : E)
    (hinternal : row ∈ faceRegionInternalRows system region) :
    row ∉ faceRegionBoundaryRows system region := by
  have hboth : rowFaceSource system row ∈ region ∧
      rowFaceTarget system row ∈ region := by
    simpa only [faceRegionInternalRows, Finset.mem_filter,
      Finset.mem_univ, true_and] using hinternal
  simp only [faceRegionBoundaryRows, Finset.mem_filter,
    Finset.mem_univ, true_and]
  intro hne
  exact hne (propext ⟨fun _ => hboth.2, fun _ => hboth.1⟩)

/-- Under the boundary-coverage condition, matching-theoretic
interior vertices are exactly the boundary-free vertices on the
region side. The condition is satisfied when the boundary is one
alternating matching cycle: each boundary vertex uses one of its
boundary rows in either matching. -/
theorem faceRegionStrictInteriorVertices_eq_matched
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (selected : Finset E)
    (hone : ∀ vertex : OrbitQuotient system.left,
      ∃ flag : {flag : E × Fin 2 //
        endpointFlagVertex
          (rowVertexSource system) (rowVertexTarget system) flag = vertex ∧
          flag.1 ∈ selected},
        ∀ other, other = flag)
    (hboundaryCovered : ∀ dart : E × Fin 2,
      dart.1 ∈ faceRegionBoundaryRows system region →
        ∃ chosen : E × Fin 2,
          vertexOrbitOfDart system chosen =
            vertexOrbitOfDart system dart ∧
          chosen.1 ∈ selected ∧
          chosen.1 ∈ faceRegionBoundaryRows system region) :
    faceRegionStrictInteriorVertices system region =
      faceRegionMatchedInteriorVertices system region selected := by
  classical
  ext vertex
  constructor
  · intro hvertex
    obtain ⟨_, hfree, ⟨dart, hdartVertex, hdartSide⟩⟩ :=
      Finset.mem_filter.mp hvertex
    obtain ⟨chosen, _⟩ := hone vertex
    have hchosenVertex : vertexOrbitOfDart system chosen.val = vertex := by
      rw [← endpointFlagVertex_rowVertex_eq_vertexOrbitOfDart]
      exact chosen.property.1
    have hchosenSide : faceSource system chosen.val ∈ region :=
      (faceSource_mem_iff_of_boundaryFree system hflag region vertex
        hfree dart chosen.val hdartVertex hchosenVertex).mp hdartSide
    have hnotBoundary :
        chosen.val.1 ∉ faceRegionBoundaryRows system region :=
      hfree chosen.val hchosenVertex
    have hrowInternal :
        chosen.val.1 ∈ faceRegionInternalRows system region := by
      have heq : (rowFaceSource system chosen.val.1 ∈ region) =
          (rowFaceTarget system chosen.val.1 ∈ region) := by
        by_contra hne
        exact hnotBoundary (by
          simp only [faceRegionBoundaryRows, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact hne)
      have hboth : rowFaceSource system chosen.val.1 ∈ region ∧
          rowFaceTarget system chosen.val.1 ∈ region := by
        have hcases : chosen.val.2 = 0 ∨ chosen.val.2 = 1 := by
          omega
        rcases hcases with hzero | hone
        · have hdart : chosen.val = (chosen.val.1, (0 : Fin 2)) :=
            Prod.ext rfl hzero
          have hsrc : rowFaceSource system chosen.val.1 ∈ region := by
            rw [hdart] at hchosenSide
            exact hchosenSide
          exact ⟨hsrc, heq ▸ hsrc⟩
        · have hdart : chosen.val = (chosen.val.1, (1 : Fin 2)) :=
            Prod.ext rfl hone
          have htgt : rowFaceTarget system chosen.val.1 ∈ region := by
            rw [hdart, faceSource_flag_one system hflag] at hchosenSide
            exact hchosenSide
          exact ⟨heq.symm ▸ htgt, htgt⟩
      simpa only [faceRegionInternalRows, Finset.mem_filter,
        Finset.mem_univ, true_and] using hboth
    unfold faceRegionMatchedInteriorVertices endpointVerticesOfRows
    apply Finset.mem_image.mpr
    refine ⟨chosen.val, Finset.mem_product.mpr
      ⟨Finset.mem_inter.mpr ⟨chosen.property.2, hrowInternal⟩,
        Finset.mem_univ _⟩, ?_⟩
    exact (endpointFlagVertex_rowVertex_eq_vertexOrbitOfDart
      system chosen.val).trans hchosenVertex
  · intro hvertex
    unfold faceRegionMatchedInteriorVertices endpointVerticesOfRows at hvertex
    obtain ⟨chosen, hchosenRows, hchosenVertex⟩ :=
      Finset.mem_image.mp hvertex
    have hrowMem : chosen.1 ∈
        selected ∩ faceRegionInternalRows system region :=
      (Finset.mem_product.mp hchosenRows).1
    have hselected : chosen.1 ∈ selected :=
      (Finset.mem_inter.mp hrowMem).1
    have hinternal : chosen.1 ∈
        faceRegionInternalRows system region :=
      (Finset.mem_inter.mp hrowMem).2
    have hchosenOrbit : vertexOrbitOfDart system chosen = vertex :=
      (endpointFlagVertex_rowVertex_eq_vertexOrbitOfDart
        system chosen).symm.trans hchosenVertex
    have hfree : FaceRegionVertexBoundaryFree
        system region vertex := by
      intro dart hdartVertex hboundary
      obtain ⟨boundaryChosen, hboundaryVertex,
        hboundarySelected, hboundaryRow⟩ :=
        hboundaryCovered dart hboundary
      obtain ⟨unique, hunique⟩ := hone vertex
      have hboundaryOrbit : vertexOrbitOfDart system boundaryChosen =
          vertex := hboundaryVertex.trans hdartVertex
      have hboundaryEndpoint :
          endpointFlagVertex (rowVertexSource system)
            (rowVertexTarget system) boundaryChosen = vertex :=
        (endpointFlagVertex_rowVertex_eq_vertexOrbitOfDart
          system boundaryChosen).trans hboundaryOrbit
      have hsame : chosen = boundaryChosen := by
        have hchosenEq := hunique
          ⟨chosen, hchosenVertex, hselected⟩
        have hboundaryEq := hunique
          ⟨boundaryChosen, hboundaryEndpoint, hboundarySelected⟩
        exact congrArg Subtype.val (hchosenEq.trans hboundaryEq.symm)
      have hnot := faceRegionInternalRows_not_boundary
        system region chosen.1 hinternal
      exact hnot (hsame ▸ hboundaryRow)
    have hboth : rowFaceSource system chosen.1 ∈ region ∧
        rowFaceTarget system chosen.1 ∈ region := by
      simpa only [faceRegionInternalRows, Finset.mem_filter,
        Finset.mem_univ, true_and] using hinternal
    have hside : faceSource system chosen ∈ region := by
      rcases chosen with ⟨row, flag⟩
      fin_cases flag
      · exact hboth.1
      · change faceSource system (row, (1 : Fin 2)) ∈ region
        rw [faceSource_flag_one system hflag row]
        exact hboth.2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hfree, ⟨chosen, hchosenOrbit, hside⟩⟩

/-- A perfect matching makes the number of strict interior vertices
even whenever it covers every boundary vertex with a boundary row. -/
theorem even_card_faceRegionStrictInteriorVertices_of_matching
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (selected : Finset E)
    (hone : ∀ vertex : OrbitQuotient system.left,
      ∃ flag : {flag : E × Fin 2 //
        endpointFlagVertex
          (rowVertexSource system) (rowVertexTarget system) flag = vertex ∧
          flag.1 ∈ selected},
        ∀ other, other = flag)
    (hboundaryCovered : ∀ dart : E × Fin 2,
      dart.1 ∈ faceRegionBoundaryRows system region →
        ∃ chosen : E × Fin 2,
          vertexOrbitOfDart system chosen =
            vertexOrbitOfDart system dart ∧
          chosen.1 ∈ selected ∧
          chosen.1 ∈ faceRegionBoundaryRows system region) :
    Even (faceRegionStrictInteriorVertices system region).card := by
  rw [faceRegionStrictInteriorVertices_eq_matched
    system hflag region selected hone hboundaryCovered]
  exact even_card_faceRegionMatchedInteriorVertices
    (system := system) region selected hone

end
end SymPlGH.Algorithm.Pfaffian
