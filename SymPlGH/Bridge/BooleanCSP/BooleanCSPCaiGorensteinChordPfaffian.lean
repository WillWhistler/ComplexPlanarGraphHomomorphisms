module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinChordSum
public import SymPlGH.Algorithm.Pfaffian.GaussianSkewMatrixEdgeFamily
public import SymPlGH.Problem.Matching.MatchingOriginalEdgeCrossingPfaffian

/-!
# Complete boundary chords and skew-matrix edge labels

The upper-triangular skew-matrix edge enumeration is equivalent to the
geometric chords of the boundary. The crossing orientation by left
endpoint and the orientation by edge label count the same sites.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

open SymPlGH.Algorithm.Pfaffian SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.GHStatement
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

/-- The edge labels for an upper-triangular matrix are exactly the ordered chords. -/
def skewMatrixEdgeChord (n : ℕ) : Fin (upperModePairs n).card ≃ BoundaryChord n :=
  (upperModePairEquiv n).trans (Equiv.subtypeEquiv (Equiv.refl _)
    (mem_upperModePairs_iff (n := n)))

private theorem skewMatrixEdgeChord_source {K : Type} (matrix : Matrix (Fin n) (Fin n) K)
    (row : Fin (upperModePairs n).card) :
    (skewMatrixEdges matrix row).source = (skewMatrixEdgeChord n row).val.1 := rfl

private theorem skewMatrixEdgeChord_target {K : Type} (matrix : Matrix (Fin n) (Fin n) K)
    (row : Fin (upperModePairs n).card) :
    (skewMatrixEdges matrix row).target = (skewMatrixEdgeChord n row).val.2 := rfl

private theorem skewMatrixEdgeChord_weight {K : Type} (matrix : Matrix (Fin n) (Fin n) K)
    (row : Fin (upperModePairs n).card) :
    (skewMatrixEdges matrix row).weight =
      matrix (skewMatrixEdgeChord n row).val.1 (skewMatrixEdgeChord n row).val.2 := rfl

private theorem filter_card_eq_one_iff_unique {α : Type} (selected : Finset α) (incident : α → Prop) :
    (selected.filter incident).card = 1 ↔ ∃! row : {x // x ∈ selected}, incident row.val := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨row, unique⟩
    have h := Finset.eq_singleton_iff_unique_mem.mp unique
    have inside := Finset.mem_filter.mp h.1
    refine ⟨⟨row, inside.1⟩, inside.2, ?_⟩
    intro other near
    exact Subtype.ext (h.2 other.val (Finset.mem_filter.mpr ⟨other.property, near⟩))
  · rintro ⟨row, near, unique⟩
    refine ⟨row.val, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨row.property, near⟩, ?_⟩⟩
    intro other present
    have inside := Finset.mem_filter.mp present
    exact congrArg Subtype.val (unique ⟨other, inside.1⟩ inside.2)

private theorem skewMatrixEdgeChord_perfect_iff {K : Type} (matrix : Matrix (Fin n) (Fin n) K)
    (active : Finset (Fin n)) (selected : Finset (Fin (upperModePairs n).card)) :
    IsPerfectSelectionOn (skewMatrixEdges matrix) active selected ↔
      ChordPerfect active (selected.map (skewMatrixEdgeChord n).toEmbedding) := by
  let family := skewMatrixEdges matrix
  have filterCard (port : Fin n) :
      chordDegree (selected.map (skewMatrixEdgeChord n).toEmbedding) port =
        (selected.filter (fun row => (family row).Incident port)).card := by
    unfold chordDegree
    rw [Finset.filter_map, Finset.card_map]
    apply congrArg Finset.card
    ext row
    simp only [Finset.mem_filter]
    refine and_congr_right (fun _ => ?_)
    change ((skewMatrixEdgeChord n row).val.1 = port ∨ (skewMatrixEdgeChord n row).val.2 = port) ↔
      (skewMatrixEdges matrix row).Incident port
    rw [Edge.Incident, skewMatrixEdgeChord_source, skewMatrixEdgeChord_target]
    exact or_congr eq_comm eq_comm
  change IsPerfectSelectionOn family active selected ↔ _
  constructor
  · intro perfect port
    rw [filterCard]
    by_cases keep : port ∈ active
    · rw [ite_eq_left keep, filter_card_eq_one_iff_unique]
      exact perfect.2 port keep
    · rw [ite_eq_right keep, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro row member incident
      have ends := perfect.1 row member
      rcases incident with source | target
      · exact keep (source ▸ ends.1)
      · exact keep (target ▸ ends.2)
  · intro perfect
    have empty (port : Fin n) (drop : port ∉ active) :=
      Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp (by
        rw [← filterCard, perfect, ite_eq_right drop]))
    constructor
    · intro row member
      constructor
      · by_contra drop
        exact empty (family row).source drop member (Or.inl rfl)
      · by_contra drop
        exact empty (family row).target drop member (Or.inr rfl)
    · intro port keep
      apply (filter_card_eq_one_iff_unique selected (fun row => (family row).Incident port)).mp
      rw [← filterCard, perfect, ite_eq_left keep]

private theorem interleaves_not_reverse {first second : BoundaryChord n}
    (crosses : first.Interleaves second) : ¬ second.Interleaves first :=
  fun reverse => (not_lt_of_ge (le_of_lt crosses.1)) reverse.1

private def sortedCrossingLabels (site : BoundaryCrossing n) :
    Fin (upperModePairs n).card × Fin (upperModePairs n).card :=
  let index := (skewMatrixEdgeChord n).symm
  if index site.val.1 < index site.val.2 then (index site.val.1, index site.val.2)
  else (index site.val.2, index site.val.1)

private theorem sortedCrossingLabels_injective :
    Function.Injective (sortedCrossingLabels (n := n)) := by
  intro a b eq
  let index := (skewMatrixEdgeChord n).symm
  have same (one two : BoundaryCrossing n)
      (first : index one.val.1 = index two.val.1) (second : index one.val.2 = index two.val.2) :
      one = two :=
    Subtype.ext (Prod.ext (index.injective first) (index.injective second))
  have flipped (one two : BoundaryCrossing n)
      (first : index one.val.1 = index two.val.2) (second : index one.val.2 = index two.val.1) :
      False := by
    apply interleaves_not_reverse one.property
    rw [index.injective first, index.injective second]
    exact two.property
  change (if index a.val.1 < index a.val.2 then (index a.val.1, index a.val.2)
      else (index a.val.2, index a.val.1)) =
    (if index b.val.1 < index b.val.2 then (index b.val.1, index b.val.2)
      else (index b.val.2, index b.val.1)) at eq
  split_ifs at eq
  · exact same a b (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  · exact (flipped a b (congrArg Prod.fst eq) (congrArg Prod.snd eq)).elim
  · exact (flipped a b (congrArg Prod.snd eq) (congrArg Prod.fst eq)).elim
  · exact same a b (congrArg Prod.snd eq) (congrArg Prod.fst eq)

private theorem skewMatrixEdgeChord_strictlyAlternate_iff {K : Type} (matrix : Matrix (Fin n) (Fin n) K)
    (first second : Fin (upperModePairs n).card) :
    MatchingChordsStrictlyAlternate
      (skewMatrixEdges matrix first).source.val (skewMatrixEdges matrix first).target.val
      (skewMatrixEdges matrix second).source.val (skewMatrixEdges matrix second).target.val ↔
      (skewMatrixEdgeChord n first).Interleaves (skewMatrixEdgeChord n second) ∨
        (skewMatrixEdgeChord n second).Interleaves (skewMatrixEdgeChord n first) := Iff.rfl

private theorem selectedCrossingSites_card_eq_labels {K : Type} (matrix : Matrix (Fin n) (Fin n) K)
    (selected : Finset (Fin (upperModePairs n).card)) :
    (selectedCrossingSites (selected.map (skewMatrixEdgeChord n).toEmbedding)).card =
      (matchingStrictCrossingPairs (skewMatrixEdges matrix) selected).card := by
  let code := (skewMatrixEdgeChord n).symm
  have compare (site : BoundaryCrossing n) : code site.val.1 ≠ code site.val.2 := by
    intro equal
    have same := congrArg (fun e : BoundaryChord n => e.val.1) (code.injective equal)
    exact (ne_of_lt site.property.1) same
  apply Finset.card_bij (fun site _ => sortedCrossingLabels site)
  · intro site contained
    have members := (mem_selectedCrossingSites _ site).mp contained
    have left : code site.val.1 ∈ selected := Finset.mem_map_equiv.mp members.1
    have right : code site.val.2 ∈ selected := Finset.mem_map_equiv.mp members.2
    simp only [matchingStrictCrossingPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold sortedCrossingLabels
    by_cases less : code site.val.1 < code site.val.2
    · rw [ite_eq_left less]
      refine ⟨less, left, right, (skewMatrixEdgeChord_strictlyAlternate_iff matrix _ _).mpr (Or.inl ?_)⟩
      simpa only [code, Equiv.apply_symm_apply] using site.property
    · rw [ite_eq_right less]
      refine ⟨lt_of_le_of_ne (le_of_not_gt less) (compare site).symm, right, left,
        (skewMatrixEdgeChord_strictlyAlternate_iff matrix _ _).mpr (Or.inr ?_)⟩
      simpa only [code, Equiv.apply_symm_apply] using site.property
  · intro a _ b _ same
    exact sortedCrossingLabels_injective same
  · rintro ⟨first, second⟩ member
    rw [mem_matchingStrictCrossingPairs] at member
    obtain ⟨order, presentFirst, presentSecond, alternate⟩ := member
    rw [skewMatrixEdgeChord_strictlyAlternate_iff] at alternate
    rcases alternate with forward | reverse
    · let site : BoundaryCrossing n := ⟨(skewMatrixEdgeChord n first, skewMatrixEdgeChord n second), forward⟩
      refine ⟨site, (mem_selectedCrossingSites _ site).mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_map.mpr ⟨first, presentFirst, rfl⟩
      · exact Finset.mem_map.mpr ⟨second, presentSecond, rfl⟩
      · simp [sortedCrossingLabels, site, order]
    · let site : BoundaryCrossing n := ⟨(skewMatrixEdgeChord n second, skewMatrixEdgeChord n first), reverse⟩
      refine ⟨site, (mem_selectedCrossingSites _ site).mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_map.mpr ⟨second, presentSecond, rfl⟩
      · exact Finset.mem_map.mpr ⟨first, presentFirst, rfl⟩
      · simp [sortedCrossingLabels, site, not_lt_of_ge order.le]

/-- The selected complete chords with their geometric crossing signs
give the principal Pfaffian of every skew matrix and retained port set. -/
theorem pfaffianSet_eq_crossingSignedChordSum {K : Type} [Field K] [CharZero K]
    (matrix : Matrix (Fin n) (Fin n) K) (skew : ∀ i j, matrix j i = -matrix i j)
    (active : Finset (Fin n)) :
    pfaffianSet matrix active = crossingSignedChordSum matrix active := by
  let := Fintype.ofFinite (BoundaryChord n)
  conv_lhs => rw [← skewAdjacency_skewMatrixEdges_of_charZero matrix skew]
  rw [pfaffianSet_eq_edgeCrossingSignedOriginalMatchings _ active
    (fun row => (skewMatrixEdgeChord n row).property)]
  unfold crossingSignedChordSum
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := ChordPerfect active) _ (fun selected => by simp) (fun selected =>
    (-1 : K) ^ (selectedCrossingSites selected).card *
      ∏ chord ∈ selected, matrix chord.val.1 chord.val.2)]
  let assignments := (skewMatrixEdgeChord n).finsetCongr.subtypeEquiv
    (skewMatrixEdgeChord_perfect_iff matrix active)
  apply Fintype.sum_equiv assignments
  intro selected
  change (-1 : K) ^ (matchingStrictCrossingPairs (skewMatrixEdges matrix) selected.val).card *
      (∏ row ∈ selected.val, (skewMatrixEdges matrix row).weight) =
    (-1 : K) ^ (selectedCrossingSites (selected.val.map (skewMatrixEdgeChord n).toEmbedding)).card *
      (∏ chord ∈ selected.val.map (skewMatrixEdgeChord n).toEmbedding, matrix chord.val.1 chord.val.2)
  rw [selectedCrossingSites_card_eq_labels matrix, Finset.prod_map]
  rfl

end
end SymPlGH.Bridge.CaiGorenstein
