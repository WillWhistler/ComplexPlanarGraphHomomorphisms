module

public import SymPlGH.Paper.Witnesses.OrdinaryPinCorrection

/-!
# Private leaves and loops on a graph code

Pinned one-face evaluation of ordinary sheets with a nonzero odd moment, for the one-face theorem of
Section 48. The correction adds private
leaves and loops to the pinned graph. On a graph code they are appended: the leaf `j` is the
vertex `n + j`, joined to `att j`, and `ℓ w` loops `(w, w)` are listed at every vertex `w`.

Summing out the leaves turns the code back into the original graph with vertex weights
(`weightedValue_pendantCode`): a vertex `v` coloured `x` carries `T(x, x)^{ℓ v}` for its loops and
`∑_z T(x, z) T(z, z)^{ℓ(n + j)}` for each of its leaves `j`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement
open scoped BigOperators

section Code

variable {Q K : Type} [Fintype Q] [DecidableEq Q] [Inhabited Q] [CommRing K]

/-- The colour of the vertex `i` of a colouring of `Fin N`, read on the natural numbers. -/
def readColour {N : ℕ} (σ : Fin N → Q) (i : ℕ) : Q :=
  if h : i < N then σ ⟨i, h⟩ else default

/-- The product of the entries of `T` along a list of edges. -/
def edgeListProd (T : Matrix Q Q K) {N : ℕ} (σ : Fin N → Q) (l : List (ℕ × ℕ)) : K :=
  (l.map fun e => T (readColour σ e.1) (readColour σ e.2)).prod

/-- The weighted value of the graph of a code is a sum of edge-list products. -/
theorem weightedValue_toGraph (g : GraphCode) (hg : g.Valid) (T : Matrix Q Q K)
    (ω : Fin g.vertices → Q → K) :
    weightedValue (g.toGraph hg) T ω =
      ∑ σ : Fin g.vertices → Q, (∏ v, ω v (σ v)) * edgeListProd T σ g.edges := by
  unfold weightedValue edgeListProd
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Fin.prod_univ_fun_getElem g.edges (fun e => T (readColour σ e.1) (readColour σ e.2))]
  refine Finset.prod_congr rfl fun e _ => ?_
  have h := hg e
  simp only [List.get_eq_getElem] at h
  simp [GraphCode.toGraph, readColour, h.1, h.2]

theorem prod_flatMap {α β : Type} {M : Type} [CommMonoid M] (f : α → List β) (F : β → M) :
    ∀ l : List α, ((l.flatMap f).map F).prod = (l.map fun a => ((f a).map F).prod).prod
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, List.prod_append, prod_flatMap f F l, List.map_cons,
      List.prod_cons]

theorem prod_map_range {M : Type} [CommMonoid M] (f : ℕ → M) :
    ∀ n, ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_map_range f n,
      Finset.prod_range_succ]
    simp

/-- The code with private leaves `n + j` attached at `att j` and `ℓ w` loops at every vertex. -/
def pendantCode (g : GraphCode) {k : ℕ} (att : Fin k → Fin g.vertices) (ℓ : ℕ → ℕ) :
    GraphCode where
  vertices := g.vertices + k
  edges := g.edges ++ List.ofFn (fun j : Fin k => ((att j : ℕ), g.vertices + j)) ++
    (List.range (g.vertices + k)).flatMap fun w => List.replicate (ℓ w) (w, w)

theorem pendantCode_valid (g : GraphCode) (hg : g.Valid) {k : ℕ} (att : Fin k → Fin g.vertices)
    (ℓ : ℕ → ℕ) : (pendantCode g att ℓ).Valid := by
  intro e
  have hmem : (pendantCode g att ℓ).edges.get e ∈ (pendantCode g att ℓ).edges := List.get_mem _ _
  simp only [pendantCode, List.mem_append, List.mem_ofFn, List.mem_flatMap, List.mem_range,
    List.mem_replicate] at hmem ⊢
  rcases hmem with (h | ⟨j, hj⟩) | ⟨w, hw, -, hwe⟩
  · obtain ⟨i, hi⟩ := List.get_of_mem h
    have := hg i
    rw [hi] at this
    omega
  · rw [← hj]; simp only; omega
  · rw [hwe]; simp only; omega

theorem readColour_append_left {n k : ℕ} (σ₁ : Fin n → Q) (σ₂ : Fin k → Q) {i : ℕ} (h : i < n) :
    readColour (Fin.append σ₁ σ₂) i = σ₁ ⟨i, h⟩ := by
  unfold readColour
  split_ifs with h'
  · exact Fin.append_left σ₁ σ₂ ⟨i, h⟩
  · omega

theorem readColour_append_right {n k : ℕ} (σ₁ : Fin n → Q) (σ₂ : Fin k → Q) (j : Fin k) :
    readColour (Fin.append σ₁ σ₂) (n + j) = σ₂ j := by
  unfold readColour
  split_ifs with h'
  · exact Fin.append_right σ₁ σ₂ j
  · omega

/-- The weight of a vertex of the original code: its loops and the sums over its leaves. -/
def pendantWeight (T : Matrix Q Q K) {n k : ℕ} (att : Fin k → Fin n) (ℓ : ℕ → ℕ) (v : Fin n)
    (x : Q) : K :=
  T x x ^ ℓ v * ∏ j : Fin k, if att j = v then ∑ z, T x z * T z z ^ ℓ (n + j) else 1

/-- **Summing out the private leaves.** The value of the code with leaves and loops is the value
of the original code with the pendant weights. -/
theorem weightedValue_pendantCode (g : GraphCode) (hg : g.Valid) {k : ℕ}
    (att : Fin k → Fin g.vertices) (ℓ : ℕ → ℕ) (T : Matrix Q Q K) :
    weightedValue ((pendantCode g att ℓ).toGraph (pendantCode_valid g hg att ℓ)) T
        (fun _ _ => 1) =
      weightedValue (g.toGraph hg) T (pendantWeight T att ℓ) := by
  rw [weightedValue_toGraph, weightedValue_toGraph]
  show ∑ σ : Fin (g.vertices + k) → Q, (∏ _v : Fin (g.vertices + k), (1 : K)) *
      edgeListProd (N := g.vertices + k) T σ (pendantCode g att ℓ).edges = _
  rw [← (Fin.appendEquiv g.vertices k).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ₁ _ => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Finset.prod_const_one, one_mul]
  -- the three parts of the edge list
  have hbase : ∀ σ₂ : Fin k → Q, edgeListProd T (Fin.append σ₁ σ₂) g.edges =
      edgeListProd T σ₁ g.edges := by
    intro σ₂
    unfold edgeListProd
    congr 1
    refine List.map_congr_left fun e he => ?_
    obtain ⟨i, hi⟩ := List.get_of_mem he
    have h := hg i
    rw [hi] at h
    rw [readColour_append_left σ₁ σ₂ h.1, readColour_append_left σ₁ σ₂ h.2]
    have h1 : e.1 < g.vertices := h.1
    have h2 : e.2 < g.vertices := h.2
    simp [readColour, h1, h2]
  have hleaf : ∀ σ₂ : Fin k → Q,
      edgeListProd T (Fin.append σ₁ σ₂) (List.ofFn fun j : Fin k => ((att j : ℕ), g.vertices + j)) =
        ∏ j, T (σ₁ (att j)) (σ₂ j) := by
    intro σ₂
    unfold edgeListProd
    rw [List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Function.comp_apply]
    rw [readColour_append_left σ₁ σ₂ (att j).2, readColour_append_right σ₁ σ₂ j]
  have hloop : ∀ σ₂ : Fin k → Q,
      edgeListProd T (Fin.append σ₁ σ₂)
        ((List.range (g.vertices + k)).flatMap fun w => List.replicate (ℓ w) (w, w)) =
        (∏ v : Fin g.vertices, T (σ₁ v) (σ₁ v) ^ ℓ v) * ∏ j : Fin k, T (σ₂ j) (σ₂ j) ^ ℓ
            (g.vertices + j) := by
    intro σ₂
    unfold edgeListProd
    rw [prod_flatMap]
    simp only [List.map_replicate, List.prod_replicate]
    rw [prod_map_range, Finset.prod_range_add,
      ← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
    congr 1
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [readColour_append_left σ₁ σ₂ v.2]
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [readColour_append_right σ₁ σ₂ j]
  have hedges : ∀ σ₂ : Fin k → Q, edgeListProd T (Fin.append σ₁ σ₂) (pendantCode g att ℓ).edges =
      edgeListProd T σ₁ g.edges * (∏ v : Fin g.vertices, T (σ₁ v) (σ₁ v) ^ ℓ v) *
        ∏ j, T (σ₁ (att j)) (σ₂ j) * T (σ₂ j) (σ₂ j) ^ ℓ (g.vertices + j) := by
    intro σ₂
    have happ : ∀ l l' : List (ℕ × ℕ), edgeListProd T (Fin.append σ₁ σ₂) (l ++ l') =
        edgeListProd T (Fin.append σ₁ σ₂) l * edgeListProd T (Fin.append σ₁ σ₂) l' := by
      intro l l'; unfold edgeListProd; rw [List.map_append, List.prod_append]
    simp only [pendantCode]
    rw [happ, happ, hbase, hleaf, hloop, Finset.prod_mul_distrib]
    ring
  simp_rw [hedges]
  rw [← Finset.mul_sum, ← Fintype.prod_sum
    (fun j z => T (σ₁ (att j)) z * T z z ^ ℓ (g.vertices + j))]
  -- the pendant weights
  have hw : (∏ v, pendantWeight T att ℓ v (σ₁ v)) =
      (∏ v : Fin g.vertices, T (σ₁ v) (σ₁ v) ^ ℓ v) *
        ∏ j : Fin k, ∑ z, T (σ₁ (att j)) z * T z z ^ ℓ (g.vertices + j) := by
    unfold pendantWeight
    rw [Finset.prod_mul_distrib, Finset.prod_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_ite_eq Finset.univ (att j), ite_eq_left (Finset.mem_univ _)]
  rw [hw]
  ring

end Code

end SymPlGH.Paper.Witnesses
