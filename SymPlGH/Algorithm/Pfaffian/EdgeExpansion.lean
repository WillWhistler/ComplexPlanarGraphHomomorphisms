module

public import SymPlGH.Algorithm.Pfaffian.BlockExpansion

/-!
# Expanding a skew adjacency matrix over labelled edges

A planar matching reduction can create parallel edges.  This file therefore
keeps edge identities rather than collapsing them into an unweighted simple
graph.  A permutation pairs all vertices; the independent edge choice for
each pair expands the Pfaffian of the skew adjacency matrix.  The Kasteleyn
sign property and a polynomial time evaluation of this expression are not
part of this file.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

noncomputable section
open Finset
open scoped Classical

/-- An oriented, non-loop edge with an exact weight. Parallel edges are
represented by distinct elements of the finite edge index type. -/
structure Edge (K : Type*) (n : ℕ) where
  source : Fin n
  target : Fin n
  distinct : source ≠ target
  weight : K

/-- The signed contribution of a single oriented edge to a matrix entry. -/
def edgeEntry {K : Type*} [AddGroup K] {n : ℕ}
    (edge : Edge K n) (i j : Fin n) : K :=
  if i = edge.source ∧ j = edge.target then edge.weight
  else if i = edge.target ∧ j = edge.source then -edge.weight
  else 0

/-- An edge fits a pair if it joins its two vertices in either direction. -/
def Edge.Fits {K : Type*} {n : ℕ}
    (edge : Edge K n) (i j : Fin n) : Prop :=
  (i = edge.source ∧ j = edge.target) ∨
    (i = edge.target ∧ j = edge.source)

/-- The entry of an edge at a position it does not occupy is zero. -/
theorem edgeEntry_eq_zero_of_not_fits
    {K : Type*} [AddGroup K] {n : ℕ}
    (edge : Edge K n) (i j : Fin n) (h : ¬edge.Fits i j) :
    edgeEntry edge i j = 0 := by
  have hforward : ¬(i = edge.source ∧ j = edge.target) :=
    fun hij => h (Or.inl hij)
  have hreverse : ¬(i = edge.target ∧ j = edge.source) :=
    fun hij => h (Or.inr hij)
  simp [edgeEntry, hforward, hreverse]

/-- Direction of one oriented edge relative to an ordered matching pair. -/
def directionSign {K : Type*} {n : ℕ}
    (edge : Edge K n) (i j : Fin n) : ℤ :=
  if i = edge.source ∧ j = edge.target then 1 else -1

/-- The entry of an edge at a position it occupies is its direction sign times its weight. -/
theorem edgeEntry_eq_directionSign_mul_weight
    {K : Type*} [Ring K] {n : ℕ}
    (edge : Edge K n) (i j : Fin n) (h : edge.Fits i j) :
    edgeEntry edge i j = (directionSign edge i j : ℤ) * edge.weight := by
  by_cases hforward : i = edge.source ∧ j = edge.target
  · simp [edgeEntry, directionSign, hforward]
  · have hreverse : i = edge.target ∧ j = edge.source :=
      h.resolve_left hforward
    simp [edgeEntry, directionSign, hreverse]

/-- The entries of an edge form a skew matrix. -/
theorem edgeEntry_skew {K : Type*} [AddCommGroup K] {n : ℕ}
    (edge : Edge K n) (i j : Fin n) :
    edgeEntry edge j i = -edgeEntry edge i j := by
  by_cases hforward : i = edge.source ∧ j = edge.target
  · rcases hforward with ⟨rfl, rfl⟩
    simp [edgeEntry, edge.distinct, edge.distinct.symm]
  · by_cases hreverse : i = edge.target ∧ j = edge.source
    · rcases hreverse with ⟨rfl, rfl⟩
      simp [edgeEntry, edge.distinct, edge.distinct.symm]
    · have hforward' : ¬(j = edge.source ∧ i = edge.target) := by
        rintro ⟨hj, hi⟩
        exact hreverse ⟨hi, hj⟩
      have hreverse' : ¬(j = edge.target ∧ i = edge.source) := by
        rintro ⟨hj, hi⟩
        exact hforward ⟨hi, hj⟩
      simp [edgeEntry, hforward, hreverse, hforward', hreverse']

/-- Sum all edge contributions. An empty graph has the zero matrix. -/
def skewAdjacency {K : Type*} [AddCommGroup K] {n e : ℕ}
    (edges : Fin e → Edge K n) : Matrix (Fin n) (Fin n) K :=
  fun i j => ∑ edge : Fin e, edgeEntry (edges edge) i j

/-- The skew adjacency matrix of a labelled edge list is skew-symmetric. -/
theorem skewAdjacency_skew {K : Type*} [AddCommGroup K] {n e : ℕ}
    (edges : Fin e → Edge K n) (i j : Fin n) :
    skewAdjacency edges j i = -skewAdjacency edges i j := by
  change (∑ edge : Fin e, edgeEntry (edges edge) j i) =
    -(∑ edge : Fin e, edgeEntry (edges edge) i j)
  rw [← sum_neg_distrib]
  exact sum_congr rfl (fun edge _ => edgeEntry_skew (edges edge) i j)

/-- An ordered perfect pairing and a choice of one labelled edge for each
pair. A non-fitting choice contributes zero to `signedEdgeTerm`. -/
def signedEdgeTerm {K : Type*} [CommRing K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (σ : Equiv.Perm (Fin (2 * m))) (choice : Fin m → Fin e) : K :=
  (Equiv.Perm.sign σ : ℤ) *
    ∏ i : Fin m,
      edgeEntry (edges (choice i)) (σ (blockFirst i)) (σ (blockSecond i))

/-- A labelled edge choice is a perfect matching exactly when every chosen
edge joins the corresponding distinct pair of vertices. -/
def IsMatchingChoice {K : Type*} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (σ : Equiv.Perm (Fin (2 * m))) (choice : Fin m → Fin e) : Prop :=
  ∀ i : Fin m,
    (edges (choice i)).Fits (σ (blockFirst i)) (σ (blockSecond i))

/-- The sign of a valid ordered labelled matching, before its edge
weights are multiplied. By Kasteleyn's theorem this sign is constant
across all matchings of a plane graph with a Kasteleyn orientation. -/
def matchingSign {K : Type*} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (σ : Equiv.Perm (Fin (2 * m))) (choice : Fin m → Fin e) : ℤ :=
  (Equiv.Perm.sign σ : ℤ) *
    ∏ i : Fin m,
      directionSign (edges (choice i))
        (σ (blockFirst i)) (σ (blockSecond i))

/-- A signed edge term whose choice is a matching for the permutation is the matching sign times
    the product of the chosen edge weights. -/
theorem signedEdgeTerm_eq_matchingSign_mul_weights
    {K : Type*} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (σ : Equiv.Perm (Fin (2 * m))) (choice : Fin m → Fin e)
    (h : IsMatchingChoice edges σ choice) :
    signedEdgeTerm edges σ choice =
      (matchingSign edges σ choice : ℤ) *
        ∏ i : Fin m, (edges (choice i)).weight := by
  classical
  unfold signedEdgeTerm matchingSign
  have hentries :
      (∏ i : Fin m,
        edgeEntry (edges (choice i)) (σ (blockFirst i)) (σ (blockSecond i))) =
        ∏ i : Fin m,
          ((directionSign (edges (choice i))
            (σ (blockFirst i)) (σ (blockSecond i)) : ℤ) : K) *
            (edges (choice i)).weight := by
    apply Finset.prod_congr rfl
    intro i _
    exact edgeEntry_eq_directionSign_mul_weight _ _ _ (h i)
  rw [hentries, Finset.prod_mul_distrib]
  simp only [Int.cast_mul, Int.cast_prod]
  ring

/-- A signed edge term whose choice of edges is not a matching for the permutation vanishes. -/
theorem signedEdgeTerm_eq_zero_of_not_matching
    {K : Type*} [CommRing K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (σ : Equiv.Perm (Fin (2 * m))) (choice : Fin m → Fin e)
    (h : ¬IsMatchingChoice edges σ choice) :
    signedEdgeTerm edges σ choice = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin m,
      ¬(edges (choice i)).Fits (σ (blockFirst i)) (σ (blockSecond i)) := by
    simpa only [IsMatchingChoice, not_forall] using h
  unfold signedEdgeTerm
  rw [Finset.prod_eq_zero (Finset.mem_univ i)
    (edgeEntry_eq_zero_of_not_fits _ _ _ hi), mul_zero]

/-- The Pfaffian of a weighted multigraph is the normalized signed sum
over permutations and edge choices. Each edge choice represents an actual
labelled edge, so multiplicity and parallel edges are retained. -/
theorem pfaffian_skewAdjacency {K : Type*} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) :
    pfaffian (skewAdjacency edges) =
      (2 ^ m * (Nat.factorial m : K))⁻¹ *
        ∑ σ : Equiv.Perm (Fin (2 * m)),
          ∑ choice : Fin m → Fin e, signedEdgeTerm edges σ choice := by
  classical
  rw [pfaffian_eq_block]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  simp only [blockSummand, skewAdjacency, signedEdgeTerm, Fintype.prod_sum, mul_sum]

/-- The same signed expansion restricted to genuine labelled matchings.
The subtype excludes exactly the zero terms of the unrestricted sum. -/
theorem pfaffian_skewAdjacency_matching {K : Type*} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) :
    pfaffian (skewAdjacency edges) =
      (2 ^ m * (Nat.factorial m : K))⁻¹ *
        ∑ σ : Equiv.Perm (Fin (2 * m)),
          ∑ choice : {choice : Fin m → Fin e // IsMatchingChoice edges σ choice},
            signedEdgeTerm edges σ choice.val := by
  classical
  rw [pfaffian_skewAdjacency]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  let matching : (Fin m → Fin e) → Prop := IsMatchingChoice edges σ
  have hsum :
      ∑ choice : Fin m → Fin e, signedEdgeTerm edges σ choice =
        ∑ choice ∈ (Finset.univ.filter matching), signedEdgeTerm edges σ choice := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro choice _ hchoice
    exact signedEdgeTerm_eq_zero_of_not_matching edges σ choice
      (by simpa [matching] using hchoice)
  rw [hsum]
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]

/-- In the signed matching expansion, the sign is independent of the edge
weights; all weights occur in a separate product. -/
theorem pfaffian_skewAdjacency_matching_sign
    {K : Type*} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) :
    pfaffian (skewAdjacency edges) =
      (2 ^ m * (Nat.factorial m : K))⁻¹ *
        ∑ σ : Equiv.Perm (Fin (2 * m)),
          ∑ choice : {choice : Fin m → Fin e // IsMatchingChoice edges σ choice},
            (matchingSign edges σ choice.val : ℤ) *
              ∏ i : Fin m, (edges (choice.val i)).weight := by
  classical
  rw [pfaffian_skewAdjacency_matching]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro choice _
  exact signedEdgeTerm_eq_matchingSign_mul_weights
    edges σ choice.val choice.property

/-- The unsigned weighted matching sum in the same normalized ordered
pairing representation as the Pfaffian. A later quotient theorem can
identify it with a sum over unordered matchings. -/
def normalizedMatchingPartition {K : Type*} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) : K :=
  (2 ^ m * (Nat.factorial m : K))⁻¹ *
    ∑ σ : Equiv.Perm (Fin (2 * m)),
      ∑ choice : {choice : Fin m → Fin e // IsMatchingChoice edges σ choice},
        ∏ i : Fin m, (edges (choice.val i)).weight

end

end SymPlGH.Algorithm.Pfaffian
