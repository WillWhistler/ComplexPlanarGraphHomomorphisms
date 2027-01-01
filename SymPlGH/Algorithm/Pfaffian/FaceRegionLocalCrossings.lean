module

public import SymPlGH.Algorithm.Pfaffian.FaceCutRegion
public import SymPlGH.Algorithm.Pfaffian.PermutationOrbitParity

/-!
# Local direction of two face-boundary crossings

At a rotation vertex, crossing a face-region boundary changes the
region-side bit as the darts are followed around the vertex. If only
two darts at that vertex cross the boundary, their directed changes
have opposite signs. This is the local combinatorial fact needed to
align the two edges of a simple alternating cycle at each vertex.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Source
open SymPlGH.Source.Permutation
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]
variable (system : PermutationSystem (E × Fin 2))

/-- The integer indicator of the region-side face of a dart. -/
def faceRegionDartIndicator
    (region : Finset (FaceOrbit system))
    (dart : E × Fin 2) : ℤ :=
  if faceSource system dart ∈ region then 1 else 0

/-- A dart belongs to a boundary row exactly when its region-side
indicator changes under one step of vertex rotation. -/
theorem mem_faceRegionBoundaryRows_iff_successorChange
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (dart : E × Fin 2) :
    dart.1 ∈ faceRegionBoundaryRows system region ↔
      faceRegionDartIndicator system region dart ≠
        faceRegionDartIndicator system region (system.left dart) := by
  have hpair : Function.Involutive system.right :=
    rowPairing_involutive system hflag
  rcases dart with ⟨row, flag⟩
  fin_cases flag
  · simp [faceRegionBoundaryRows, faceRegionDartIndicator,
      rowFaceSource, rowFaceTarget,
      faceSource_left_eq_faceTarget system hpair];
      (by_cases hsource : faceSource system (row, 0) ∈ region <;>
        by_cases htarget : faceTarget system (row, 0) ∈ region <;>
          simp [hsource, htarget])
  · simp [faceRegionBoundaryRows, faceRegionDartIndicator,
      rowFaceSource, rowFaceTarget,
      faceSource_left_eq_faceTarget system hpair,
      faceSource_flag_one system hflag,
      faceTarget_flag_one system hflag, ne_comm];
      (by_cases hsource : faceSource system (row, 0) ∈ region <;>
        by_cases htarget : faceTarget system (row, 0) ∈ region <;>
          simp [hsource, htarget])

/-- The two flags of a boundary row see opposite sides of a face
region. -/
theorem faceRegion_boundaryPairing_oppositeSides
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (dart : E × Fin 2)
    (hboundary : dart.1 ∈ faceRegionBoundaryRows system region) :
    faceSource system (system.right dart) ∈ region ↔
      faceSource system dart ∉ region := by
  rcases dart with ⟨row, flag⟩
  have hneq : (rowFaceSource system row ∈ region) ≠
      (rowFaceTarget system row ∈ region) := by
    simpa only [faceRegionBoundaryRows, Finset.mem_filter,
      Finset.mem_univ, true_and] using hboundary
  fin_cases flag
  · rw [faceSource_pairing]
    change (rowFaceTarget system row ∈ region) ↔
      (rowFaceSource system row ∉ region)
    tauto
  · rw [faceSource_pairing]
    change (faceTarget system (row, (1 : Fin 2)) ∈ region) ↔
      (faceSource system (row, (1 : Fin 2)) ∉ region)
    rw [faceTarget_flag_one system hflag,
      faceSource_flag_one system hflag]
    tauto

/-- If exactly two boundary darts occur at one vertex, the signed
face-region changes at those darts sum to zero. -/
theorem faceRegion_twoBoundaryDarts_delta_sum_zero
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (vertex : OrbitQuotient system.left)
    (first second : E × Fin 2)
    (hfirst : vertexOrbitOfDart system first = vertex)
    (hsecond : vertexOrbitOfDart system second = vertex)
    (hne : first ≠ second)
    (honly : ∀ dart : E × Fin 2,
      vertexOrbitOfDart system dart = vertex →
      dart.1 ∈ faceRegionBoundaryRows system region →
        dart = first ∨ dart = second) :
    (faceRegionDartIndicator system region first -
        faceRegionDartIndicator system region (system.left first)) +
      (faceRegionDartIndicator system region second -
        faceRegionDartIndicator system region (system.left second)) = 0 := by
  apply successorDelta_two_crossings_opposite
    system.left vertex (faceRegionDartIndicator system region)
    first second hfirst hsecond hne
  intro dart horbit hneFirst hneSecond
  by_contra hchange
  have hboundary :=
    (mem_faceRegionBoundaryRows_iff_successorChange
      system hflag region dart).mpr hchange
  rcases honly dart horbit hboundary with heq | heq
  · exact hneFirst heq
  · exact hneSecond heq

/-- The region-side bits of the two boundary darts at a vertex are
opposite. The two darts may be either order around the rotation
orbit; the statement uses only that no other dart at the vertex is a
boundary crossing. -/
theorem faceRegion_twoBoundaryDarts_oppositeSides
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (vertex : OrbitQuotient system.left)
    (first second : E × Fin 2)
    (hfirst : vertexOrbitOfDart system first = vertex)
    (hsecond : vertexOrbitOfDart system second = vertex)
    (hne : first ≠ second)
    (hfirstBoundary : first.1 ∈ faceRegionBoundaryRows system region)
    (hsecondBoundary : second.1 ∈ faceRegionBoundaryRows system region)
    (honly : ∀ dart : E × Fin 2,
      vertexOrbitOfDart system dart = vertex →
      dart.1 ∈ faceRegionBoundaryRows system region →
        dart = first ∨ dart = second) :
    faceSource system first ∈ region ↔
      faceSource system second ∉ region := by
  have hdelta := faceRegion_twoBoundaryDarts_delta_sum_zero
    system hflag region vertex first second hfirst hsecond hne honly
  have hcrossFirst :=
    (mem_faceRegionBoundaryRows_iff_successorChange
      system hflag region first).mp hfirstBoundary
  have hcrossSecond :=
    (mem_faceRegionBoundaryRows_iff_successorChange
      system hflag region second).mp hsecondBoundary
  by_cases hfirstSource : faceSource system first ∈ region <;>
    by_cases hfirstNext : faceSource system (system.left first) ∈ region <;>
      by_cases hsecondSource : faceSource system second ∈ region <;>
        by_cases hsecondNext :
            faceSource system (system.left second) ∈ region <;>
          simp_all [faceRegionDartIndicator]

end
end SymPlGH.Algorithm.Pfaffian
