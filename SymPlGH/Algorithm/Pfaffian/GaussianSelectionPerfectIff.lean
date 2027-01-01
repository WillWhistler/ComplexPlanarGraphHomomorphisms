module

public import SymPlGH.Algorithm.Pfaffian.GaussianMatchingSelectionSplit

/-!
# Perfect combined selections from local complement matchings

A wire mask and local labelled edge set assemble to a perfect matching
exactly when the local edges stay off the wire-covered pairs and cover
every remaining physical mode uniquely. This gives a combinatorial
parametrization of the perfect edge sets in the canonical-cup Pfaffian
expansion. Sign comparison with Fock coefficients is still separate.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

/-- The canonical wire of a pair is incident exactly to the two modes of the pair. -/
theorem canonicalWireEdge_incident_iff
    {K : Type} {m : ℕ}
    (weight : Fin m → K)
    (pair : Fin m) (mode : Fin (2 * m)) :
    (canonicalWireEdgeFamily m weight pair).Incident mode ↔
      canonicalPairIndex mode = pair := by
  constructor
  · rintro (hfirst | hsecond)
    · rw [hfirst]
      simp [canonicalWireEdgeFamily]
    · rw [hsecond]
      simp [canonicalWireEdgeFamily]
  · intro hpair
    rcases mode_eq_canonicalPair_endpoint mode with hfirst | hsecond
    · left
      simpa [canonicalWireEdgeFamily, hpair] using hfirst
    · right
      simpa [canonicalWireEdgeFamily, hpair] using hsecond

/-- A local labelled edge set pairs precisely the modes outside a
specified canonical wire mask. -/
structure LocalMatchingOnMask
    {K : Type} {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (localRows : Finset (Fin localCount))
    (wireMask : Finset (Fin m)) : Prop where
  avoids : ∀ row ∈ localRows,
    canonicalPairIndex (localEdges row).source ∉ wireMask ∧
      canonicalPairIndex (localEdges row).target ∉ wireMask
  covers : ∀ mode : Fin (2 * m),
    canonicalPairIndex mode ∉ wireMask →
      ∃! row : {row : Fin localCount // row ∈ localRows},
        (localEdges row.val).Incident mode

/-- If the assembled selection is perfect, then the local rows form a matching of the modes outside
    the wire mask. -/
theorem perfectSelection_assemble_implies_localMatching
    {K : Type} {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (weight : Fin m → K)
    (localRows : Finset (Fin localCount))
    (wireMask : Finset (Fin m))
    (hperfect : IsPerfectSelection
      (combinedGaussianEdges localEdges
        (canonicalWireEdgeFamily m weight))
      (assembleGaussianSelection localRows wireMask)) :
    LocalMatchingOnMask localEdges localRows wireMask := by
  let selected := assembleGaussianSelection localRows wireMask
  have hlocal : selectedLocalRows selected = localRows :=
    selectedLocalRows_assembleGaussianSelection localRows wireMask
  have hmask : selectedCanonicalWirePairs selected = wireMask :=
    selectedCanonicalWirePairs_assembleGaussianSelection localRows wireMask
  constructor
  · intro row hrow
    have h := perfectSelection_selectedLocalEdge_avoids_wireMask
      localEdges weight selected hperfect row
      (by simpa [hlocal] using hrow)
    simpa [hmask] using h
  · intro mode hmode
    have h := perfectSelection_localRows_unique_on_complement
      localEdges weight selected hperfect mode
      (by simpa [hmask] using hmode)
    rw [← hlocal]
    exact h

private theorem localIncident_avoids_mask
    {K : Type} {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (localRows : Finset (Fin localCount))
    (wireMask : Finset (Fin m))
    (hlocal : LocalMatchingOnMask localEdges localRows wireMask)
    (row : Fin localCount) (hrow : row ∈ localRows)
    (mode : Fin (2 * m))
    (hincident : (localEdges row).Incident mode) :
    canonicalPairIndex mode ∉ wireMask := by
  rcases hincident with hsource | htarget
  · simpa [hsource] using (hlocal.avoids row hrow).1
  · simpa [htarget] using (hlocal.avoids row hrow).2

private theorem combinedEdgeIndex_split
    {m localCount : ℕ}
    (edge : Fin (localCount + m)) :
    (∃ row : Fin localCount, edge = Fin.castAdd m row) ∨
      (∃ wire : Fin m, edge = Fin.natAdd localCount wire) := by
  induction edge using Fin.addCases with
  | left row => exact Or.inl ⟨row, rfl⟩
  | right wire => exact Or.inr ⟨wire, rfl⟩

/-- A local matching on a wire mask assembles with that mask into a perfect selection of the
    combined Gaussian edge family. -/
theorem localMatching_implies_perfectSelection_assemble
    {K : Type} {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (weight : Fin m → K)
    (localRows : Finset (Fin localCount))
    (wireMask : Finset (Fin m))
    (hlocal : LocalMatchingOnMask
      localEdges localRows wireMask) :
    IsPerfectSelection
      (combinedGaussianEdges localEdges
        (canonicalWireEdgeFamily m weight))
      (assembleGaussianSelection localRows wireMask) := by
  intro mode
  by_cases hmask : canonicalPairIndex mode ∈ wireMask
  · let pair := canonicalPairIndex mode
    have hselected : Fin.natAdd localCount pair ∈
        assembleGaussianSelection localRows wireMask :=
      (mem_assembleGaussianSelection_wire
        localRows wireMask pair).2 hmask
    let chosen : {edge : Fin (localCount + m) //
        edge ∈ assembleGaussianSelection localRows wireMask} :=
      ⟨Fin.natAdd localCount pair, hselected⟩
    have hchosen :
        (combinedGaussianEdges localEdges
          (canonicalWireEdgeFamily m weight) chosen.val).Incident mode := by
      simpa [chosen, combinedGaussianEdges, pair] using
        (canonicalWireEdge_incident_iff weight pair mode).2 rfl
    refine ⟨chosen, hchosen, ?_⟩
    intro other hother
    apply Subtype.ext
    rcases combinedEdgeIndex_split other.val with
      ⟨row, hedge⟩ | ⟨wire, hedge⟩
    ·
        have hrow : row ∈ localRows :=
          (mem_assembleGaussianSelection_local
            localRows wireMask row).1 (by
              simpa [hedge] using other.property)
        have hinc : (localEdges row).Incident mode := by
          simpa [hedge, combinedGaussianEdges] using hother
        exact False.elim
          ((localIncident_avoids_mask
            localEdges localRows wireMask hlocal
            row hrow mode hinc) hmask)
    ·
        have hinc :
            (canonicalWireEdgeFamily m weight wire).Incident mode := by
          simpa [hedge, combinedGaussianEdges] using hother
        have hwire : canonicalPairIndex mode = wire :=
          (canonicalWireEdge_incident_iff weight wire mode).1 hinc
        simp [chosen, pair, hedge, ← hwire]
  · obtain ⟨row, hincident, hunique⟩ :=
      hlocal.covers mode hmask
    have hselected : Fin.castAdd m row.val ∈
        assembleGaussianSelection localRows wireMask :=
      (mem_assembleGaussianSelection_local
        localRows wireMask row.val).2 row.property
    let chosen : {edge : Fin (localCount + m) //
        edge ∈ assembleGaussianSelection localRows wireMask} :=
      ⟨Fin.castAdd m row.val, hselected⟩
    have hchosen :
        (combinedGaussianEdges localEdges
          (canonicalWireEdgeFamily m weight) chosen.val).Incident mode := by
      simpa [chosen, combinedGaussianEdges] using hincident
    refine ⟨chosen, hchosen, ?_⟩
    intro other hother
    apply Subtype.ext
    rcases combinedEdgeIndex_split other.val with
      ⟨otherRow, hedge⟩ | ⟨wire, hedge⟩
    ·
        have hotherRow : otherRow ∈ localRows :=
          (mem_assembleGaussianSelection_local
            localRows wireMask otherRow).1 (by
              simpa [hedge] using other.property)
        have hinc : (localEdges otherRow).Incident mode := by
          simpa [hedge, combinedGaussianEdges] using hother
        have heq : (⟨otherRow, hotherRow⟩ :
            {row : Fin localCount // row ∈ localRows}) = row :=
          hunique _ hinc
        simpa [chosen, hedge] using
          congrArg (Fin.castAdd m) (congrArg Subtype.val heq)
    ·
        have hwire : wire ∈ wireMask :=
          (mem_assembleGaussianSelection_wire
            localRows wireMask wire).1 (by
              simpa [hedge] using other.property)
        have hinc :
            (canonicalWireEdgeFamily m weight wire).Incident mode := by
          simpa [hedge, combinedGaussianEdges] using hother
        have heq := (canonicalWireEdge_incident_iff
          weight wire mode).1 hinc
        exact False.elim (hmask (heq ▸ hwire))

/-- Perfect combined labelled edge sets are exactly canonical wire
masks together with perfect local matchings on their complementary
physical modes. -/
noncomputable def perfectSelectionEquivLocalMatching
    {K : Type} {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (weight : Fin m → K) :
    {selected : Finset (Fin (localCount + m)) //
      IsPerfectSelection
        (combinedGaussianEdges localEdges
          (canonicalWireEdgeFamily m weight)) selected} ≃
    Σ wireMask : Finset (Fin m),
      {localRows : Finset (Fin localCount) //
        LocalMatchingOnMask localEdges localRows wireMask} where
  toFun selected :=
    ⟨selectedCanonicalWirePairs selected.val,
      ⟨selectedLocalRows selected.val,
        perfectSelection_assemble_implies_localMatching
          localEdges weight
          (selectedLocalRows selected.val)
          (selectedCanonicalWirePairs selected.val)
          (by
            rw [assembleGaussianSelection_projections]
            exact selected.property)⟩⟩
  invFun bundle :=
    ⟨assembleGaussianSelection bundle.2.val bundle.1,
      localMatching_implies_perfectSelection_assemble
        localEdges weight bundle.2.val bundle.1 bundle.2.property⟩
  left_inv selected := by
    apply Subtype.ext
    exact assembleGaussianSelection_projections selected.val
  right_inv bundle := by
    rcases bundle with ⟨wireMask, ⟨localRows, hlocal⟩⟩
    dsimp
    apply Sigma.ext
      (selectedCanonicalWirePairs_assembleGaussianSelection
        localRows wireMask)
    have hpred : ∀ rows : Finset (Fin localCount),
        LocalMatchingOnMask localEdges rows
            (selectedCanonicalWirePairs
              (assembleGaussianSelection localRows wireMask)) ↔
          LocalMatchingOnMask localEdges rows wireMask := by
      intro rows
      rw [selectedCanonicalWirePairs_assembleGaussianSelection]
    exact (Subtype.heq_iff_coe_eq hpred).2
      (selectedLocalRows_assembleGaussianSelection
        localRows wireMask)

end SymPlGH.Algorithm.Pfaffian.Gaussian
