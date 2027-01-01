module

public import SymPlGH.Paper.TwistedQuadRepresentation
public import SymPlGH.Statement.PlaneGraphInjectiveSubgraph
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.FunLike.Fintype

/-!
# The strongly regular graphs of the matrices `Q_g`

For `g : 𝔽₂^r → 𝔽₂` with `g(0) = 0`, the diagonal of `Q_g` is `1`, and the matrix `(J - Q_g)/2`
is the adjacency matrix of the simple graph on the colours `(a, k)` in which two distinct colours
are adjacent when the entry of `Q_g` between them is `-1`. This file proves the corollary of
Section 46 on these graphs:

* the graph is strongly regular with parameters
  `(4^r, 2^(2r-1) - 2^(r-1), 4^(r-1) - 2^(r-1), 4^(r-1) - 2^(r-1))`: the row sums of `Q_g` are
  `2^r` and `Q_g² = 4^r I`;
* every plane multigraph has as many homomorphisms into the graph of `g` as into the graph of
  `0`: expanding `∏ₑ (1 - Q_g)` over the edges writes the count as a signed sum of values of
  `Q_g` on the spanning subgraphs, which are plane, and the theorem on the planar values of `Q_g`
  (Section 50.7) applies to each;
* if `g` has a monomial of degree at least four, the graphs of `g` and of `0` are not isomorphic,
  since an isomorphism would relabel `Q_g` into `Q_0`.
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Paper.Example Finset Matrix TwistedQuad

namespace TwistedQuad

variable {r : ℕ}

theorem vec_add_self (v : Fin r → ZMod 2) : v + v = 0 :=
  funext fun i => zmod2_add_self (v i)

theorem col_add_self (x : Col r) : x + x = 0 :=
  Prod.ext (vec_add_self x.1) (vec_add_self x.2)

theorem col_add_eq_zero_iff {x y : Col r} : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = x + (y + y) := by rw [col_add_self, add_zero]
      _ = (x + y) + y := by rw [add_assoc]
      _ = y := by rw [h, zero_add]
  · rintro rfl
    exact col_add_self x

theorem bitSign_one : bitSign 1 = -1 := rfl

/-- The bent function `F(a, k) = a·k + g(k)` with `Q_g(x, y) = (-1)^F(x + y)`. -/
def bentExp (g : (Fin r → ZMod 2) → ZMod 2) (w : Col r) : ZMod 2 := w.1 ⬝ᵥ w.2 + g w.2

theorem entryExp_eq_bentExp (g : (Fin r → ZMod 2) → ZMod 2) (x y : Col r) :
    entryExp g x y = bentExp g (x + y) := rfl

theorem entryExp_self (g : (Fin r → ZMod 2) → ZMod 2) (x : Col r) : entryExp g x x = g 0 := by
  rw [entryExp_eq_bentExp, col_add_self, bentExp]
  simp

/-- The sum of the signs of the bent function is `2^r (-1)^g(0)`. -/
theorem sum_bitSign_bentExp (g : (Fin r → ZMod 2) → ZMod 2) :
    ∑ w : Col r, bitSign (bentExp g w) = 2 ^ r * bitSign (g 0) := by
  classical
  simp only [bentExp, bitSign_add]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_sign_dotProduct, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (0 : Fin r → ZMod 2), ite_eq_left (mem_univ _)]

/-- The sign sum of a difference of the bent function: `4^r` at `d = 0` and `0` otherwise. -/
theorem sum_bitSign_bentExp_add (g : (Fin r → ZMod 2) → ZMod 2) (d : Col r) :
    ∑ w : Col r, bitSign (bentExp g w + bentExp g (w + d)) = if d = 0 then 4 ^ r else 0 := by
  classical
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hexp : ∀ w : Col r, bentExp g w + bentExp g (w + d) =
      w.1 ⬝ᵥ d.2 + (d.1 ⬝ᵥ w.2 + d.1 ⬝ᵥ d.2 + g w.2 + g (d.2 + w.2)) := by
    intro w
    simp only [bentExp, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
    rw [add_comm w.2 d.2, dotProduct_comm d.1 w.2]
    linear_combination (w.1 ⬝ᵥ w.2) * h2
  simp only [hexp, bitSign_add]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_sign_dotProduct, ite_mul, zero_mul]
  by_cases hd2 : d.2 = 0
  · simp only [hd2, ite_true, dotProduct_zero, zero_add, ← bitSign_add]
    simp only [add_zero]
    rw [← Finset.mul_sum]
    simp only [add_assoc, zmod2_add_self, add_zero, dotProduct_comm d.1, sum_sign_dotProduct]
    by_cases hd1 : d.1 = 0
    · rw [ite_eq_left hd1, ite_eq_left (Prod.ext hd1 hd2),
        show (4 : ℤ) ^ r = 2 ^ r * 2 ^ r by rw [← mul_pow]; norm_num]
    · rw [ite_eq_right hd1, ite_eq_right fun h => hd1 (by rw [h]; rfl), mul_zero]
  · simp only [hd2, ite_false, Finset.sum_const_zero]
    rw [ite_eq_right fun h => hd2 (by rw [h]; rfl)]

/-- The row sums of `Q_g` are `2^r (-1)^g(0)`. -/
theorem sum_twistedQuad_row (g : (Fin r → ZMod 2) → ZMod 2) (x : Col r) :
    ∑ y, twistedQuad r g x y = 2 ^ r * bitSign (g 0) := by
  simp only [twistedQuad_apply, entryExp_eq_bentExp]
  rw [← sum_bitSign_bentExp]
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl

/-- **`Q_g` is a Hadamard matrix**: `Q_g Q_g = 4^r I`. -/
theorem sum_twistedQuad_mul (g : (Fin r → ZMod 2) → ZMod 2) (x y : Col r) :
    ∑ z, twistedQuad r g x z * twistedQuad r g z y = if x = y then 4 ^ r else 0 := by
  simp only [twistedQuad_apply, ← bitSign_add, entryExp_eq_bentExp]
  have key : ∑ z, bitSign (bentExp g (x + z) + bentExp g (z + y)) =
      if x + y = 0 then 4 ^ r else 0 := by
    rw [← sum_bitSign_bentExp_add g (x + y)]
    refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun w => ?_).symm
    simp only [Equiv.coe_addLeft, ← add_assoc, col_add_self, zero_add, add_comm w x]
  rw [key]
  by_cases hxy : x = y
  · rw [ite_eq_left hxy, ite_eq_left (col_add_eq_zero_iff.mpr hxy)]
  · rw [ite_eq_right hxy, ite_eq_right (mt col_add_eq_zero_iff.mp hxy)]

end TwistedQuad

open TwistedQuad

/-- **The graph of `Q_g`**: two distinct colours are adjacent when the entry of `Q_g` between them
is `-1`. For `g(0) = 0` its adjacency matrix is `(J - Q_g)/2`. -/
def twistedQuadGraph (r : ℕ) (g : (Fin r → ZMod 2) → ZMod 2) : SimpleGraph (Col r) where
  Adj x y := x ≠ y ∧ entryExp g x y = 1
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [exponent_symm]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

instance (r : ℕ) (g : (Fin r → ZMod 2) → ZMod 2) : DecidableRel (twistedQuadGraph r g).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ entryExp g x y = 1))

namespace TwistedQuad

variable {r : ℕ}

/-- Twice the adjacency indicator is `1 - Q_g`. -/
theorem adj_indicator {g : (Fin r → ZMod 2) → ZMod 2} (hg : g 0 = 0) (x y : Col r) :
    (if (twistedQuadGraph r g).Adj x y then 2 else 0 : ℤ) = 1 - twistedQuad r g x y := by
  rw [twistedQuad_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_right (SimpleGraph.irrefl _), entryExp_self, hg, bitSign_zero, sub_self]
  · rcases zmod2_cases (entryExp g x y) with h | h
    · rw [ite_eq_right (show ¬ (twistedQuadGraph r g).Adj x y from fun hA => absurd ((hA : x ≠ y ∧ entryExp g x y = 1).2.symm.trans h) (by decide)), h, bitSign_zero,
        sub_self]
    · rw [ite_eq_left ⟨hxy, h⟩, h, bitSign_one]
      norm_num

theorem adj_iff_twistedQuad {g : (Fin r → ZMod 2) → ZMod 2} (hg : g 0 = 0) (x y : Col r) :
    (twistedQuadGraph r g).Adj x y ↔ twistedQuad r g x y = -1 := by
  have h := adj_indicator hg x y
  constructor
  · intro hA
    rw [ite_eq_left hA] at h
    linarith
  · intro hQ
    by_contra hA
    rw [ite_eq_right hA, hQ] at h
    norm_num at h

/-- The degree of every vertex, doubled. -/
theorem two_mul_degree {g : (Fin r → ZMod 2) → ZMod 2} (hg : g 0 = 0) (x : Col r) :
    2 * ((twistedQuadGraph r g).degree x : ℤ) = 4 ^ r - 2 ^ r := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  have h : ∀ y, 2 * (((if (twistedQuadGraph r g).Adj x y then 1 else 0 : ℕ)) : ℤ) =
      1 - twistedQuad r g x y := fun y => by
    rw [← adj_indicator hg]; split_ifs <;> norm_num
  simp only [h, Finset.sum_sub_distrib, sum_twistedQuad_row, hg, bitSign_zero, mul_one,
    Finset.sum_const, Finset.card_univ]
  simp [Fintype.card_prod, ZMod.card, Fintype.card_fin, ← mul_pow]

/-- The number of common neighbours of two distinct vertices, times four. -/
theorem four_mul_card_commonNeighbors {g : (Fin r → ZMod 2) → ZMod 2} (hg : g 0 = 0)
    {x y : Col r} (hxy : x ≠ y) :
    4 * (Fintype.card ((twistedQuadGraph r g).commonNeighbors x y) : ℤ) =
      4 ^ r - 2 * 2 ^ r := by
  classical
  have hcard : Fintype.card ((twistedQuadGraph r g).commonNeighbors x y) =
      (univ.filter fun z => (twistedQuadGraph r g).Adj x z ∧
        (twistedQuadGraph r g).Adj y z).card := by
    rw [← Set.toFinset_card]
    congr 1
    ext z
    simp [SimpleGraph.mem_commonNeighbors]
  rw [hcard, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  have h : ∀ z, 4 * (((if (twistedQuadGraph r g).Adj x z ∧ (twistedQuadGraph r g).Adj y z
      then 1 else 0 : ℕ)) : ℤ) =
      (1 - twistedQuad r g x z) * (1 - twistedQuad r g z y) := fun z => by
    rw [← adj_indicator hg, twistedQuad_symm g z y, ← adj_indicator hg]
    by_cases h1 : (twistedQuadGraph r g).Adj x z <;>
      by_cases h2 : (twistedQuadGraph r g).Adj y z <;> simp [h1, h2]
  simp only [h]
  have hexp : ∀ z, (1 - twistedQuad r g x z) * (1 - twistedQuad r g z y) =
      1 - twistedQuad r g x z - twistedQuad r g y z +
        twistedQuad r g x z * twistedQuad r g z y := fun z => by
    rw [twistedQuad_symm g y z]; ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_twistedQuad_row,
    sum_twistedQuad_mul, ite_eq_right hxy, hg, bitSign_zero, mul_one, Finset.sum_const,
    Finset.card_univ]
  simp [Fintype.card_prod, ZMod.card, Fintype.card_fin, ← mul_pow]
  ring

theorem degree_param (r : ℕ) :
    2 * ((2 ^ (2 * r - 1) - 2 ^ (r - 1) : ℕ) : ℤ) = 4 ^ r - 2 ^ r := by
  rcases r with _ | s
  · norm_num
  · have h1 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
    have hle : 2 ^ s ≤ 2 ^ (2 * s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h1, Nat.add_sub_cancel, Nat.cast_sub hle]
    push_cast
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
    ring

theorem common_param (s : ℕ) :
    4 * ((4 ^ (s + 1 - 1) - 2 ^ (s + 1 - 1) : ℕ) : ℤ) = 4 ^ (s + 1) - 2 * 2 ^ (s + 1) := by
  have hle : 2 ^ s ≤ 4 ^ s := Nat.pow_le_pow_left (by norm_num) s
  rw [Nat.add_sub_cancel, Nat.cast_sub hle]
  push_cast
  ring

end TwistedQuad

/-- **The adjacency matrix of the graph of `Q_g`.** For `g(0) = 0`, twice the adjacency matrix is
`J - Q_g`. -/
theorem two_smul_adjMatrix_twistedQuadGraph {r : ℕ} {g : (Fin r → ZMod 2) → ZMod 2}
    (hg : g 0 = 0) :
    (2 : ℤ) • (twistedQuadGraph r g).adjMatrix ℤ = Matrix.of (fun _ _ => 1) - twistedQuad r g := by
  ext x y
  rw [Matrix.smul_apply, SimpleGraph.adjMatrix_apply, Matrix.sub_apply, Matrix.of_apply,
    ← adj_indicator hg]
  split_ifs <;> norm_num

/-- **The graph of `Q_g` is strongly regular.** For `g(0) = 0` it has the parameters
`(4^r, 2^(2r-1) - 2^(r-1), 4^(r-1) - 2^(r-1), 4^(r-1) - 2^(r-1))`. -/
theorem isSRGWith_twistedQuadGraph {r : ℕ} {g : (Fin r → ZMod 2) → ZMod 2} (hg : g 0 = 0) :
    (twistedQuadGraph r g).IsSRGWith (4 ^ r) (2 ^ (2 * r - 1) - 2 ^ (r - 1))
      (4 ^ (r - 1) - 2 ^ (r - 1)) (4 ^ (r - 1) - 2 ^ (r - 1)) := by
  have hcommon : ∀ x y : Col r, x ≠ y →
      Fintype.card ((twistedQuadGraph r g).commonNeighbors x y) = 4 ^ (r - 1) - 2 ^ (r - 1) := by
    intro x y hxy
    rcases r with _ | s
    · exact absurd (Subsingleton.elim x y) hxy
    · have h := four_mul_card_commonNeighbors hg hxy
      rw [← common_param s] at h
      exact_mod_cast mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Fintype.card_prod, ZMod.card, Fintype.card_fin, ← mul_pow]
  · intro x
    have h := two_mul_degree hg x
    rw [← degree_param r] at h
    exact_mod_cast mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h
  · intro x y hA
    exact hcommon x y hA.ne
  · intro x y hxy _
    exact hcommon x y hxy

section Hom

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- The number of homomorphisms from a multigraph `G` to a simple graph `H`: the maps on vertices
that send the two ends of every edge occurrence to adjacent vertices. A loop admits none. -/
def multiGraphHomCount {C : Type} [Fintype C] (G : MultiGraph V E) (H : SimpleGraph C)
    [DecidableRel H.Adj] : ℕ :=
  Fintype.card {σ : V → C // ∀ e, H.Adj (σ (G.src e)) (σ (G.dst e))}

/-- The number of homomorphisms is the value of the adjacency matrix. -/
theorem multiGraphHomCount_eq_partitionFunction {C : Type} [Fintype C] [DecidableEq C]
    (G : MultiGraph V E) (H : SimpleGraph C) [DecidableRel H.Adj] :
    (multiGraphHomCount G H : ℤ) = partitionFunction G (H.adjMatrix ℤ) := by
  classical
  rw [multiGraphHomCount, Fintype.card_subtype, partitionFunction, Finset.card_filter,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [SimpleGraph.adjMatrix_apply]
  rw [Finset.prod_boole]
  simp

/-- The spanning subgraph of a multigraph on a set of edge occurrences. -/
def spanningEdgeSubgraph (G : MultiGraph V E) (S : Finset E) : MultiGraph V S where
  src e := G.src e
  dst e := G.dst e

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem isPlane_spanningEdgeSubgraph {G : MultiGraph V E} (hG : G.IsPlane) (S : Finset E) :
    (spanningEdgeSubgraph G S).IsPlane :=
  hG.of_injectiveGraphMap id Subtype.val Function.injective_id Subtype.val_injective
    (fun _ => rfl) (fun _ => rfl)

/-- Expanding the value of `J - M` over the edge occurrences. -/
theorem partitionFunction_one_sub {C : Type} [Fintype C] (G : MultiGraph V E)
    (M : Matrix C C ℤ) :
    partitionFunction G (Matrix.of (fun _ _ => 1) - M) =
      ∑ S ∈ (univ : Finset E).powerset,
        (-1) ^ S.card * partitionFunction (spanningEdgeSubgraph G S) M := by
  classical
  simp only [partitionFunction, Matrix.sub_apply, Matrix.of_apply]
  have h : ∀ σ : V → C, ∏ e, (1 - M (σ (G.src e)) (σ (G.dst e))) =
      ∑ S ∈ (univ : Finset E).powerset,
        (-1) ^ S.card * ∏ e : S, M (σ ((spanningEdgeSubgraph G S).src e)) (σ ((spanningEdgeSubgraph G S).dst e)) :=
    fun σ => by
      simp only [sub_eq_neg_add]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
      congr 1
      exact (Finset.prod_coe_sort S (fun e => M (σ (G.src e)) (σ (G.dst e)))).symm
  simp only [h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]

/-- **Equal homomorphism counts from plane multigraphs.** For `g(0) = 0`, every plane multigraph has
as many homomorphisms into the graph of `Q_g` as into the graph of `Q_0`. -/
theorem multiGraphHomCount_twistedQuadGraph_eq_of_isPlane {r : ℕ}
    {g : (Fin r → ZMod 2) → ZMod 2} (hg : g 0 = 0) (G : MultiGraph V E) (hG : G.IsPlane) :
    multiGraphHomCount G (twistedQuadGraph r g) = multiGraphHomCount G (twistedQuadGraph r 0) := by
  have hpf : ∀ g' : (Fin r → ZMod 2) → ZMod 2, g' 0 = 0 →
      (2 : ℤ) ^ Fintype.card E * multiGraphHomCount G (twistedQuadGraph r g') =
        ∑ S ∈ (univ : Finset E).powerset,
          (-1) ^ S.card * partitionFunction (spanningEdgeSubgraph G S) (twistedQuad r g') := by
    intro g' hg'
    rw [multiGraphHomCount_eq_partitionFunction, ← partitionFunction_one_sub,
      ← two_smul_adjMatrix_twistedQuadGraph hg', partitionFunction, partitionFunction,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have h := (hpf g hg).trans ((Finset.sum_congr rfl fun S _ => by
    rw [partitionFunction_twistedQuad_eq_of_isPlane hg _ (isPlane_spanningEdgeSubgraph hG S)]).trans
    (hpf 0 rfl).symm)
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)) h

end Hom

/-- **The graphs of `Q_g` and `Q_0` are not isomorphic** when `g(0) = 0` and `g` has a monomial of
degree at least four. -/
theorem not_nonempty_twistedQuadGraph_iso {r : ℕ} {g : (Fin r → ZMod 2) → ZMod 2} (hg : g 0 = 0)
    (hdeg : ∃ T : Finset (Fin r), 4 ≤ T.card ∧ anfCoeff g T ≠ 0) :
    ¬ Nonempty (twistedQuadGraph r g ≃g twistedQuadGraph r 0) := by
  rintro ⟨φ⟩
  refine twistedQuad_not_relabel_zero hdeg ⟨φ.symm.toEquiv, fun x y => ?_⟩
  have hA : (twistedQuadGraph r g).Adj (φ.symm x) (φ.symm y) ↔ (twistedQuadGraph r 0).Adj x y :=
    φ.symm.map_adj_iff
  have h1 := adj_indicator hg (φ.symm x) (φ.symm y)
  have h0 := adj_indicator (g := 0) rfl x y
  rw [if_congr hA rfl rfl] at h1
  change twistedQuad r g (φ.symm x) (φ.symm y) = twistedQuad r 0 x y
  linarith

/-- **The strongly regular graphs of `Q_g`** (the corollary of Section 46). Let `g(0) = 0` and let
`g` have a monomial of degree at least four. The graph with adjacency matrix `(J - Q_g)/2` is
strongly regular with parameters
`(4^r, 2^(2r-1) - 2^(r-1), 4^(r-1) - 2^(r-1), 4^(r-1) - 2^(r-1))`; every plane multigraph has as
many homomorphisms into it as into the graph of the group-type matrix `Q_0`; and the two graphs
are not isomorphic. -/
theorem twistedQuadGraph_stronglyRegular_planarHom_not_iso_core {r : ℕ}
    {g : (Fin r → ZMod 2) → ZMod 2} (hg : g 0 = 0)
    (hdeg : ∃ T : Finset (Fin r), 4 ≤ T.card ∧ anfCoeff g T ≠ 0) :
    (2 : ℤ) • (twistedQuadGraph r g).adjMatrix ℤ = Matrix.of (fun _ _ => 1) - twistedQuad r g ∧
    (twistedQuadGraph r g).IsSRGWith (4 ^ r) (2 ^ (2 * r - 1) - 2 ^ (r - 1))
      (4 ^ (r - 1) - 2 ^ (r - 1)) (4 ^ (r - 1) - 2 ^ (r - 1)) ∧
    (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      multiGraphHomCount G (twistedQuadGraph r g) =
        multiGraphHomCount G (twistedQuadGraph r 0)) ∧
    ¬ Nonempty (twistedQuadGraph r g ≃g twistedQuadGraph r 0) :=
  ⟨two_smul_adjMatrix_twistedQuadGraph hg, isSRGWith_twistedQuadGraph hg,
    fun G hG => multiGraphHomCount_twistedQuadGraph_eq_of_isPlane hg G hG,
    not_nonempty_twistedQuadGraph_iso hg hdeg⟩

end SymPlGH.Paper
