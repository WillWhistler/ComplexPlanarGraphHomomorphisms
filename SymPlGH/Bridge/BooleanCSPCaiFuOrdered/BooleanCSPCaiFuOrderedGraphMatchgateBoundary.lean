module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePublicIdentity
public import SymPlGH.Problem.Matching.MatchingBoundarySignature
public import SymPlGH.Problem.Binary.BinaryMatchgateIdentityParity

/-!
# Ordered graph matchgate values in the boundary-signature API

External vertices have their original increasing order and internal
vertices follow them. Each edge occurrence retains its weight. The two
signature conventions differ by complementing every boundary bit.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.Gaussian SymPlGH.Problem
open SymPlGH.Algorithm.Pfaffian SymPlGH.GHStatement
open scoped Classical

noncomputable section

namespace OrderedOpenWeightedGraph

variable {K : Type} [Field K] {n m e : ℕ} (graph : OrderedOpenWeightedGraph K n m e)

/-- The same ordered graph with its vertices numbered externally first. -/
def boundaryEdges (row : Fin e) : Edge K (n + m) where
  source := finSumFinEquiv (graph.source row)
  target := finSumFinEquiv (graph.target row)
  distinct := fun h => graph.distinct row (finSumFinEquiv.injective h)
  weight := graph.weight row

/-- The graph signature in the convention where bit one retains a port. -/
def retainedBoundarySignature : Statement.Signature K 2 :=
  matchingBoundarySignature graph.boundaryEdges
    (borderedAuxiliaryModes n m) (borderedPhysicalOrder n m)

omit [Field K] in
private theorem boundarySet_mem_iff (assignment : Fin n → Fin 2) (vertex : Fin n ⊕ Fin m) :
    finSumFinEquiv vertex ∈
        pfaffianBoundarySet (borderedAuxiliaryModes n m) (borderedPhysicalOrder n m)
          (binaryXor assignment (fun _ => 1)) ↔
      graph.active assignment vertex := by
  cases vertex with
  | inl port =>
      change borderedPhysicalOrder n m port ∈
        pfaffianBoundarySet (borderedAuxiliaryModes n m) (borderedPhysicalOrder n m)
          (binaryXor assignment (fun _ => 1)) ↔ assignment port = 0
      rw [pfaffianBoundarySet, Finset.mem_union]
      have external :
          borderedPhysicalOrder n m port ∈ Finset.image (borderedPhysicalOrder n m)
            (binaryOneSupport (binaryXor assignment (fun _ => 1))) ↔
          port ∈ binaryOneSupport (binaryXor assignment (fun _ => 1)) := by
        rw [Finset.mem_image]
        constructor
        · rintro ⟨other, member, equal⟩
          rwa [(borderedPhysicalOrder n m).injective equal] at member
        · intro member
          exact ⟨port, member, rfl⟩
      rw [or_iff_right (borderedPhysicalOrder_notMem_auxiliary n m port), external]
      have bit : assignment port + 1 = 1 ↔ assignment port = 0 :=
        (show ∀ bit : Fin 2, bit + 1 = 1 ↔ bit = 0 by decide) (assignment port)
      constructor
      · intro member
        exact bit.mp (Finset.mem_filter.mp member).2
      · intro zero
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, bit.mpr zero⟩
  | inr internal =>
      constructor
      · intro _
        trivial
      · intro _
        apply Finset.mem_union_left
        exact Finset.mem_map.mpr ⟨internal, Finset.mem_univ _, rfl⟩

omit [Field K] in
private theorem boundaryEdges_incident (row : Fin e) (vertex : Fin n ⊕ Fin m) :
    (graph.boundaryEdges row).Incident (finSumFinEquiv vertex) ↔
      graph.source row = vertex ∨ graph.target row = vertex := by
  simp [Edge.Incident, boundaryEdges, eq_comm]

omit [Field K] in
private theorem isPerfectSelectionOn_boundaryEdges_iff
    (assignment : Fin n → Fin 2) (selected : Finset (Fin e)) :
    IsPerfectSelectionOn graph.boundaryEdges
        (pfaffianBoundarySet (borderedAuxiliaryModes n m) (borderedPhysicalOrder n m)
          (binaryXor assignment (fun _ => 1))) selected ↔
      graph.IsPerfectMatching assignment selected := by
  have cover (vertex : Fin n ⊕ Fin m) :
      (∃! row : {row : Fin e // row ∈ selected},
        (graph.boundaryEdges row.val).Incident (finSumFinEquiv vertex)) ↔
        (selected.filter (fun row => graph.source row = vertex ∨ graph.target row = vertex)).card = 1 := by
    rw [Finset.card_eq_one_iff_existsUnique]
    constructor
    · rintro ⟨⟨row, member⟩, hit, unique⟩
      refine ⟨row, Finset.mem_filter.mpr ⟨member, (graph.boundaryEdges_incident row vertex).mp hit⟩, ?_⟩
      intro other hother
      obtain ⟨hmember, hhit⟩ := Finset.mem_filter.mp hother
      exact congrArg Subtype.val (unique ⟨other, hmember⟩ ((graph.boundaryEdges_incident other vertex).mpr hhit))
    · rintro ⟨row, member, unique⟩
      obtain ⟨hrow, hit⟩ := Finset.mem_filter.mp member
      refine ⟨⟨row, hrow⟩, (graph.boundaryEdges_incident row vertex).mpr hit, ?_⟩
      intro other hother
      exact Subtype.ext (unique other.val (Finset.mem_filter.mpr
        ⟨other.property, (graph.boundaryEdges_incident other.val vertex).mp hother⟩))
  constructor
  · intro perfect
    constructor
    · intro row hrow
      have hends := perfect.1 row hrow
      exact ⟨(graph.boundarySet_mem_iff assignment (graph.source row)).mp hends.1,
        (graph.boundarySet_mem_iff assignment (graph.target row)).mp hends.2⟩
    · intro vertex active
      exact (cover vertex).mp (perfect.2 (finSumFinEquiv vertex)
        ((graph.boundarySet_mem_iff assignment vertex).mpr active))
  · intro perfect
    constructor
    · intro row hrow
      have hends := perfect.1 row hrow
      exact ⟨(graph.boundarySet_mem_iff assignment (graph.source row)).mpr hends.1,
        (graph.boundarySet_mem_iff assignment (graph.target row)).mpr hends.2⟩
    · intro index active
      obtain ⟨vertex, rfl⟩ := finSumFinEquiv.surjective index
      exact (cover vertex).mpr (perfect.2 vertex ((graph.boundarySet_mem_iff assignment vertex).mp active))

theorem signature_eq_retainedBoundarySignature (assignment : Fin n → Fin 2) :
    graph.signature assignment =
      graph.retainedBoundarySignature.table (binaryXor assignment (fun _ => 1)) := by
  unfold signature retainedBoundarySignature matchingBoundarySignature matchingBoundaryValue
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro selected _
  rw [graph.isPerfectSelectionOn_boundaryEdges_iff]
  rfl

/-- Transfer the ordered identities across the literal bit convention
of a Cai–Fu graph matchgate. -/
theorem deletionSignature_hasBinaryMatchgateIdentities_of_retained
    (identity : HasBinaryMatchgateIdentities graph.retainedBoundarySignature) :
    HasBinaryMatchgateIdentities (⟨n, graph.signature⟩ : Statement.Signature K 2) := by
  have formula : (⟨n, graph.signature⟩ : Statement.Signature K 2) =
      binaryXorShiftSignature graph.retainedBoundarySignature (fun _ => 1) := by
    change (⟨n, graph.signature⟩ : Statement.Signature K 2) =
      ⟨n, fun assignment => graph.retainedBoundarySignature.table (binaryXor assignment (fun _ => 1))⟩
    congr 1
    funext assignment
    exact graph.signature_eq_retainedBoundarySignature assignment
  rw [formula]
  exact HasBinaryMatchgateIdentities.xorShift _ identity _

end OrderedOpenWeightedGraph

/-- An identity on a scaled graph table over an extension field
descends to the original exact coefficients. -/
theorem caiFuMatchgateChart_of_scaledFieldMap
    (P : Statement.Presentation 2) {F : Type} [Field F] (map : P.K →+* F)
    (signature : Statement.Signature P.K 2)
    (table : (Fin signature.arity → Fin 2) → F)
    (identity : HasBinaryMatchgateIdentities (⟨signature.arity, table⟩ : Statement.Signature F 2))
    (scale : F) (realizes : ∀ word, map (signature.table word) = scale * table word) :
    Nonempty (OrdinaryBorderedMatchgateChart P signature) := by
  apply (caiFuMatchgateChart_iff_hasBinaryMatchgateIdentities P signature).mpr
  intro width position ordered first second cover
  apply map.injective
  simp only [map_zero, map_sum, map_mul, map_pow, map_neg, map_one, realizes]
  have hsum := identity width position ordered first second cover
  change (∑ t : Fin width, (-1 : F) ^ (t.val + 1) *
    table (binaryToggleAt first (position t)) * table (binaryToggleAt second (position t))) = 0 at hsum
  calc
    _ = scale ^ 2 * (∑ t : Fin width, (-1 : F) ^ (t.val + 1) *
        table (binaryToggleAt first (position t)) * table (binaryToggleAt second (position t))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = 0 := by rw [hsum, mul_zero]

/-- Retained-boundary identities for graph realizations of the
transformed symbols provide the checked Hadamard easy-side class. The
realizing graph weights may lie in an extension of the exact field. -/
theorem fixedLanguageCaiFuH2MChartClass_of_retainedBoundaryIdentities
    (P : Statement.Presentation 2) (language : WeightedLanguage P.K 2)
    {F : Type} [Field F] (map : P.K →+* F)
    (internalCount edgeCount : Fin language.signatureCount → ℕ)
    (scale : Fin language.signatureCount → F)
    (graphs : ∀ label : Fin language.signatureCount,
      OrderedOpenWeightedGraph F (language.arity label) (internalCount label) (edgeCount label))
    (identity : ∀ label, HasBinaryMatchgateIdentities (graphs label).retainedBoundarySignature)
    (realizes : ∀ label : Fin language.signatureCount,
      ∀ word : Fin (language.arity label) → Fin 2,
      map ((Holographic.rightSignature (caiFuHadamardMatrix (F := P.K))
        (fixedLanguageSymbolSignature P language label)).table word) =
        scale label * (graphs label).signature word) :
    FixedLanguageCaiFuH2MChartClass P language := by
  intro label
  exact caiFuMatchgateChart_of_scaledFieldMap
    (Holographic.presentation (caiFuCanonicalH2MPresentation P language) (caiFuHadamardMatrix (F := P.K)))
    map (Holographic.rightSignature (caiFuHadamardMatrix (F := P.K))
      (fixedLanguageSymbolSignature P language label)) (graphs label).signature
    ((graphs label).deletionSignature_hasBinaryMatchgateIdentities_of_retained (identity label))
    (scale label) (realizes label)

end

end SymPlGH.Bridge
