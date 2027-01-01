module

public import SymPlGH.Algorithm.Pfaffian.FaceRegionStrictOrbit

/-!
# Boundary rows meet every non-interior region orbit

If a partial-rotation orbit never encounters a boundary row, every
step on it agrees with the original vertex rotation. It consequently
covers the entire original vertex orbit, and that vertex is strict
interior. Thus every boundary-sector orbit contains a genuine
boundary dart. This is independent of planarity and edge multiplicity.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Source
open SymPlGH.Source.Permutation
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]
variable (system : PermutationSystem (E × Fin 2))

/-- An orbit of the partial rotation outside the strict interior
cannot avoid every boundary row. -/
theorem faceRegionBoundarySector_reaches_boundaryRow
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (dart : FaceRegionDart system region)
    (hnotStrict : vertexOrbitOfDart system dart.val ∉
      faceRegionStrictInteriorVertices system region) :
    ∃ boundary : FaceRegionDart system region,
      (faceRegionRotation system
        (rowPairing_involutive system hflag) region).SameCycle
          dart boundary ∧
      boundary.val.1 ∈ faceRegionBoundaryRows system region := by
  classical
  let rotation := faceRegionRotation system
    (rowPairing_involutive system hflag) region
  by_contra hnone
  have hnoBoundary (other : FaceRegionDart system region)
      (hsame : rotation.SameCycle dart other) :
      other.val.1 ∉ faceRegionBoundaryRows system region := by
    intro hboundary
    exact hnone ⟨other, hsame, hboundary⟩
  have htarget (other : FaceRegionDart system region)
      (hsame : rotation.SameCycle dart other) :
      faceSource system (system.right other.val) ∈ region := by
    by_contra houtside
    apply hnoBoundary other hsame
    exact (faceRegionBoundaryRows_iff_pairSideChange
      system hflag region other.val).mpr (by
        intro hequal
        exact houtside (Eq.mp hequal other.property))
  have hiterates (n : ℕ) :
      ((rotation ^ n) dart).val = (system.left ^ n) dart.val := by
    induction n with
    | zero => simp
    | succ n ih =>
        have hsame : rotation.SameCycle dart ((rotation ^ n) dart) :=
          ⟨n, rfl⟩
        calc
          ((rotation ^ (n + 1)) dart).val =
              (rotation ((rotation ^ n) dart)).val := by
                rw [pow_succ', Equiv.Perm.mul_apply]
          _ = system.left ((rotation ^ n) dart).val :=
            faceRegionRotation_apply_internal system
              (rowPairing_involutive system hflag) region
              ((rotation ^ n) dart)
              (htarget ((rotation ^ n) dart) hsame)
          _ = system.left ((system.left ^ n) dart.val) := by rw [ih]
          _ = (system.left ^ (n + 1)) dart.val := by
            rw [pow_succ', Equiv.Perm.mul_apply]
  have hreach (other : E × Fin 2)
      (horbit : vertexOrbitOfDart system other =
        vertexOrbitOfDart system dart.val) :
      ∃ n : ℕ, ((rotation ^ n) dart).val = other := by
    have hsame : system.left.SameCycle dart.val other :=
      Quotient.exact horbit.symm
    obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
    exact ⟨n, (hiterates n).trans hn⟩
  have hfree : FaceRegionVertexBoundaryFree system region
      (vertexOrbitOfDart system dart.val) := by
    intro other horbit hboundary
    obtain ⟨n, hn⟩ := hreach other horbit
    have hsame : rotation.SameCycle dart ((rotation ^ n) dart) :=
      ⟨n, rfl⟩
    have hnot := hnoBoundary ((rotation ^ n) dart) hsame
    rw [hn] at hnot
    exact hnot hboundary
  have hstrict : vertexOrbitOfDart system dart.val ∈
      faceRegionStrictInteriorVertices system region := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hfree, ⟨dart.val, rfl, dart.property⟩⟩
  exact hnotStrict hstrict

/-- A region-side dart of a boundary row belongs to the boundary
sector, never to a strict interior vertex. -/
theorem faceRegionBoundaryDart_not_strict
    (region : Finset (FaceOrbit system))
    (dart : FaceRegionDart system region)
    (hboundary : dart.val.1 ∈
      faceRegionBoundaryRows system region) :
    vertexOrbitOfDart system dart.val ∉
      faceRegionStrictInteriorVertices system region := by
  intro hstrict
  have hfree := (Finset.mem_filter.mp hstrict).2.1
  exact (hfree dart.val rfl) hboundary

/-- A boundary row has exactly one dart on the selected face side. -/
theorem faceRegionBoundaryDart_uniqueForRow
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (first second : FaceRegionDart system region)
    (hrow : first.val.1 = second.val.1)
    (hboundary : first.val.1 ∈
      faceRegionBoundaryRows system region) :
    first = second := by
  rcases first with ⟨⟨firstRow, firstFlag⟩, hfirstSide⟩
  rcases second with ⟨⟨secondRow, secondFlag⟩, hsecondSide⟩
  change firstRow = secondRow at hrow
  subst secondRow
  apply Subtype.ext
  fin_cases firstFlag <;> fin_cases secondFlag
  · rfl
  · have htarget : faceSource system (firstRow, 1) ∈ region :=
      hsecondSide
    have hsource : faceSource system (firstRow, 0) ∈ region :=
      hfirstSide
    have hnot := (faceRegion_boundaryPairing_oppositeSides
      system hflag region (firstRow, 0) hboundary).mp (by
        simpa [hflag] using htarget)
    exact False.elim (hnot hsource)
  · have htarget : faceSource system (firstRow, 0) ∈ region :=
      hsecondSide
    have hsource : faceSource system (firstRow, 1) ∈ region :=
      hfirstSide
    have hnot := (faceRegion_boundaryPairing_oppositeSides
      system hflag region (firstRow, 1) hboundary).mp (by
        simpa [hflag] using htarget)
    exact False.elim (hnot hsource)
  · rfl

/-- If the region-side boundary darts all lie on one partial-rotation
orbit, then there is exactly one boundary-sector orbit. The generic
reachability theorem supplies every other dart in that sector. -/
theorem faceRegionBoundarySector_oneOrbit_of_boundaryDarts_connected
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (base : FaceRegionDart system region)
    (hbase : base.val.1 ∈ faceRegionBoundaryRows system region)
    (hconnected : ∀ first second : FaceRegionDart system region,
      first.val.1 ∈ faceRegionBoundaryRows system region →
      second.val.1 ∈ faceRegionBoundaryRows system region →
      (faceRegionRotation system
        (rowPairing_involutive system hflag) region).SameCycle
          first second) :
    orbitCount ((faceRegionRotation system
      (rowPairing_involutive system hflag) region).subtypePerm
        (fun dart => not_congr
          (faceRegionStrictDart_invariant system hflag region dart)) :
            Equiv.Perm (FaceRegionBoundarySectorDart system region)) = 1 := by
  classical
  let rotation := faceRegionRotation system
    (rowPairing_involutive system hflag) region
  let restricted : Equiv.Perm
      (FaceRegionBoundarySectorDart system region) :=
    rotation.subtypePerm (fun dart => not_congr
      (faceRegionStrictDart_invariant system hflag region dart))
  let baseSector : FaceRegionBoundarySectorDart system region :=
    ⟨base, faceRegionBoundaryDart_not_strict system region base hbase⟩
  have hall (dart : FaceRegionBoundarySectorDart system region) :
      rotation.SameCycle dart.val base := by
    obtain ⟨boundary, hreach, hboundary⟩ :=
      faceRegionBoundarySector_reaches_boundaryRow system hflag
        region dart.val dart.property
    exact hreach.trans (hconnected boundary base hboundary hbase)
  have hcard : Nat.card (OrbitQuotient restricted) = 1 := by
    rw [Nat.card_eq_fintype_card]
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨(⟦baseSector⟧ : OrbitQuotient restricted), ?_⟩
    intro orbit
    refine Quotient.inductionOn orbit ?_
    intro dart
    apply Quotient.sound
    exact Equiv.Perm.sameCycle_subtypePerm.mpr (hall dart)
  exact (card_orbitQuotient restricted).symm.trans hcard

/-- Connectivity of all region-side boundary darts is sufficient for
the odd Euler parity used in the Kasteleyn sign argument. -/
theorem faceRegionOddEuler_of_boundaryDarts_connected
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (base : FaceRegionDart system region)
    (hbase : base.val.1 ∈ faceRegionBoundaryRows system region)
    (hconnected : ∀ first second : FaceRegionDart system region,
      first.val.1 ∈ faceRegionBoundaryRows system region →
      second.val.1 ∈ faceRegionBoundaryRows system region →
      (faceRegionRotation system
        (rowPairing_involutive system hflag) region).SameCycle
          first second) :
    FaceRegionOddEuler system region := by
  exact faceRegionOddEuler_of_oneBoundarySectorOrbit system hflag region
    (faceRegionBoundarySector_oneOrbit_of_boundaryDarts_connected
      system hflag region base hbase hconnected)

/-- At a vertex with exactly two boundary darts, the partial rotation
follows the selected region sector from an incoming boundary edge to
the outgoing one. The incoming dart itself starts at the previous
vertex; its paired dart is the first boundary crossing at this vertex.
-/
theorem faceRegionPartialRotation_incoming_sameCycle_outgoing
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (incoming outgoing : E × Fin 2)
    (hincomingSide : faceSource system incoming ∈ region)
    (houtgoingSide : faceSource system outgoing ∈ region)
    (hincomingBoundary : incoming.1 ∈
      faceRegionBoundaryRows system region)
    (hcommon : vertexOrbitOfDart system (system.right incoming) =
      vertexOrbitOfDart system outgoing)
    (honly : ∀ dart : E × Fin 2,
      vertexOrbitOfDart system dart =
        vertexOrbitOfDart system outgoing →
      dart.1 ∈ faceRegionBoundaryRows system region →
        dart = system.right incoming ∨ dart = outgoing) :
    (faceRegionRotation system
      (rowPairing_involutive system hflag) region).SameCycle
        (⟨incoming, hincomingSide⟩ : FaceRegionDart system region)
        (⟨outgoing, houtgoingSide⟩ : FaceRegionDart system region) := by
  classical
  let rotation := faceRegionRotation system
    (rowPairing_involutive system hflag) region
  let first : FaceRegionDart system region := ⟨incoming, hincomingSide⟩
  let last : FaceRegionDart system region := ⟨outgoing, houtgoingSide⟩
  have hpairedOutside :
      faceSource system (system.right incoming) ∉ region := by
    intro hinside
    have hnot := (faceRegion_boundaryPairing_oppositeSides
      system hflag region incoming hincomingBoundary).mp hinside
    exact hnot hincomingSide
  let start := rotation first
  have hstart : start.val = system.left (system.right incoming) := by
    exact faceRegionRotation_apply_boundary system
      (rowPairing_involutive system hflag) region first hpairedOutside
  have hstartVertex : vertexOrbitOfDart system start.val =
      vertexOrbitOfDart system outgoing := by
    rw [hstart]
    have horbit : vertexOrbitOfDart system
        (system.left (system.right incoming)) =
          vertexOrbitOfDart system (system.right incoming) := by
      apply Quotient.sound
      exact (show system.left.SameCycle
        (system.right incoming)
        (system.left (system.right incoming)) from ⟨1, by simp⟩).symm
    exact horbit.trans hcommon
  by_contra hseparate
  have hnotLast (candidate : FaceRegionDart system region)
      (hsame : rotation.SameCycle start candidate) :
      candidate.val ≠ outgoing := by
    intro heq
    have hcandidate : candidate = last := Subtype.ext heq
    have hfirstStart : rotation.SameCycle first start := ⟨1, rfl⟩
    exact hseparate (by
      rw [hcandidate] at hsame
      exact hfirstStart.trans hsame)
  have hnoBoundary (candidate : FaceRegionDart system region)
      (hsame : rotation.SameCycle start candidate)
      (hvertex : vertexOrbitOfDart system candidate.val =
        vertexOrbitOfDart system outgoing) :
      candidate.val.1 ∉ faceRegionBoundaryRows system region := by
    intro hboundary
    rcases honly candidate.val hvertex hboundary with heq | heq
    · have hselected := candidate.property
      rw [heq] at hselected
      exact hpairedOutside hselected
    · exact hnotLast candidate hsame heq
  have hiterates (n : ℕ) :
      ((rotation ^ n) start).val = (system.left ^ n) start.val := by
    induction n with
    | zero => simp
    | succ n ih =>
        let candidate := (rotation ^ n) start
        have hsame : rotation.SameCycle start candidate := ⟨n, rfl⟩
        have hvertex : vertexOrbitOfDart system candidate.val =
            vertexOrbitOfDart system outgoing := by
          rw [ih]
          have horbit : vertexOrbitOfDart system
              ((system.left ^ n) start.val) =
                vertexOrbitOfDart system start.val := by
            apply Quotient.sound
            exact (show system.left.SameCycle
              start.val ((system.left ^ n) start.val) from ⟨n, rfl⟩).symm
          exact horbit.trans hstartVertex
        have hnotBoundary := hnoBoundary candidate hsame hvertex
        have htarget : faceSource system
            (system.right candidate.val) ∈ region := by
          by_contra houtside
          apply hnotBoundary
          exact (faceRegionBoundaryRows_iff_pairSideChange
            system hflag region candidate.val).mpr (by
              intro hequal
              exact houtside (Eq.mp hequal candidate.property))
        calc
          ((rotation ^ (n + 1)) start).val =
              (rotation candidate).val := by
                rw [pow_succ', Equiv.Perm.mul_apply]
          _ = system.left candidate.val :=
            faceRegionRotation_apply_internal system
              (rowPairing_involutive system hflag) region
              candidate htarget
          _ = system.left ((system.left ^ n) start.val) := by rw [ih]
          _ = (system.left ^ (n + 1)) start.val := by
            rw [pow_succ', Equiv.Perm.mul_apply]
  have hvertexCycle : system.left.SameCycle start.val outgoing :=
    Quotient.exact hstartVertex
  obtain ⟨n, hn⟩ := hvertexCycle.exists_nat_pow_eq
  have hreach : ((rotation ^ n) start).val = outgoing :=
    (hiterates n).trans hn
  exact hnotLast ((rotation ^ n) start) ⟨n, rfl⟩ hreach

end
end SymPlGH.Algorithm.Pfaffian
