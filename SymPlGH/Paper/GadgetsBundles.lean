module

public import SymPlGH.Paper.Gadgets
public import SymPlGH.Paper.Statement.LibGraph
public import SymPlGH.Problem.CycleKernelAlgebra

/-!
# Bundles, the conjugate edge and the equality path

The two-terminal plane gadgets of the dictionary of a twinned Hadamard matrix
(Section 6), drawn as strip gadgets of the library and
read as gadgets with two ordered terminals:

* a bundle of `k` parallel edges has the value `M (x 0) (x 1) ^ k` and adds
  `k` to the degree of each end (`gadgetValue_bundle`, `vertexDegree_bundle`);
  for a period `ℓ`, `ℓ - 1` edges give the conjugate edge
  (`IsPeriod.entry_pow_pred`, `IsPeriod.complex_entry_pow_pred`) and `ℓ`
  edges a constant (`IsPeriod.entry_pow_period`);
* the equality path, an edge from the first terminal to a middle vertex and a
  conjugate edge from the middle vertex to the second terminal, has the value
  `c ^ ℓ m t [a x = a x'] θ x / θ x'` and adds `1` and `ℓ - 1` to the degrees
  of its ends (`IsPeriod.gadgetValue_equalityPath`,
  `vertexDegree_equalityPath_zero`, `vertexDegree_equalityPath_one`).

The paper takes the scalar `c` to be one; here it is kept.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.FiniteType
open scoped BigOperators

/-! ### Library graphs and drawings as statement gadgets -/

theorem gadgetValue_ofLibGraph {K C : Type} [CommRing K] [Fintype C] {n : ℕ} {V E : Type}
    [Fintype V] [Fintype E] (M : Matrix C C K) (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) :
    gadgetValue M (ofLibGraph G) = SymPlGH.boundaryGraphValue G (fun _ => M) (fun _ => 1) := by
  funext x
  simp only [gadgetValue, SymPlGH.boundaryGraphValue, Finset.prod_const_one, one_mul]
  rfl

theorem vertexDegree_ofLibGraph {W E : Type} [Fintype E] (G : PlanarHom.MultiGraph W E) (w : W) :
    vertexDegree (ofLibGraph G) w = G.degree w := rfl

/-! ### Bundles -/

/-- **A bundle of `k` edges**: `k` parallel edges between two terminals. -/
def bundle (k : ℕ) : MultiGraph (Fin 2 ⊕ (Gad.edges k).I) (Gad.edges k).E :=
  ofLibGraph (Gad.edges k).toGraph

theorem bundle_drawing (k : ℕ) : Nonempty (TerminalDrawing (bundle k)) :=
  (Gad.toGraph_drawing (Gad.edges k)).map TerminalDrawing.ofOrdered

/-- **The value of a bundle** of `k` edges is the entrywise `k`th power. -/
theorem gadgetValue_bundle {K C : Type} [CommRing K] [Fintype C] (M : Matrix C C K) (k : ℕ)
    (x : Fin 2 → C) : gadgetValue M (bundle k) x = M (x 0) (x 1) ^ k := by
  rw [bundle, gadgetValue_ofLibGraph, Gad.toGraph_value, Gad.sig_edges]

/-- A bundle of `k` edges adds `k` to the degree of each end. -/
theorem vertexDegree_bundle (k : ℕ) (i : Fin 2) : vertexDegree (bundle k) (.inl i) = k := by
  rw [bundle, vertexDegree_ofLibGraph, Gad.toGraph_degree, Gad.deg_edges]

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M}

/-- **The conjugate edge**: at a period `ℓ`, `ℓ - 1` parallel edges have the
entry `c ^ ℓ / M x y`, the inverse entry up to the constant `c ^ ℓ`. -/
theorem IsPeriod.entry_pow_pred {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (x y : Fin q) :
    M x y ^ (ℓ - 1) = T.scale ^ ℓ * (M x y)⁻¹ := by
  have hc : T.scale ^ ℓ = T.scale ^ (ℓ - 1) * T.scale := by
    rw [← pow_succ, Nat.sub_add_cancel hℓ.pos]
  rw [T.entry, mul_pow, mul_pow, mul_pow, hℓ.phase_pow_pred, hℓ.phase_pow_pred,
    hℓ.core_pow_pred, hc]
  have := T.scale_ne_zero
  have := T.phase_ne_zero x
  have := T.phase_ne_zero y
  have := T.core_ne_zero (T.twinClass x) (T.twinClass y)
  field_simp

/-- **A bundle of `ℓ` edges is constant**: `M x y ^ ℓ = c ^ ℓ`. -/
theorem IsPeriod.entry_pow_period {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (x y : Fin q) :
    M x y ^ ℓ = T.scale ^ ℓ := by
  rw [T.entry, mul_pow, mul_pow, mul_pow, hℓ.phase_pow, hℓ.phase_pow, hℓ.core_pow]
  ring

/-- **The conjugate edge, read in the complex numbers**: under any complex
embedding the entry of a bundle of `ℓ - 1` edges is the complex conjugate of
the entry, times `c ^ (ℓ - 1) / c̄` (one when `c = 1`). -/
theorem IsPeriod.complex_entry_pow_pred {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
    (x y : Fin q) :
    ι (M x y ^ (ℓ - 1)) = ι T.scale ^ (ℓ - 1) / star (ι T.scale) * star (ι (M x y)) := by
  have root : ∀ z : Qbar, z ^ ℓ = 1 → star (ι z) = ι z ^ (ℓ - 1) := fun z hz =>
    SymPlGH.GHStatement.finiteOrderPhase_conjugate_eq_power _ ℓ hℓ.pos (by
        rw [← map_pow, hz, map_one])
  have hc : ι T.scale ≠ 0 := (map_ne_zero ι).mpr T.scale_ne_zero
  have hsc : star (ι T.scale) ≠ 0 := star_ne_zero.mpr hc
  rw [T.entry, map_pow, map_mul, map_mul, map_mul, star_mul, star_mul, star_mul,
    root _ (hℓ.phase_pow x), root _ (hℓ.phase_pow y), root _ (hℓ.core_pow _ _)]
  field_simp
  ring

end TwinnedHadamard

/-! ### The equality path -/

/-- The two-terminal gadget of the equality path: one edge from the first
terminal to a middle vertex, then `ℓ - 1` parallel edges to the second. -/
abbrev equalityPathGad (ℓ : ℕ) : Gad := (Gad.edges 1).series (Gad.edges (ℓ - 1))

/-- **The equality path** with ends the two terminals: an edge from the first
terminal to a middle vertex and a conjugate edge (`ℓ - 1` parallel edges)
from the middle vertex to the second terminal. -/
def equalityPath (ℓ : ℕ) : MultiGraph (Fin 2 ⊕ (equalityPathGad ℓ).I) (equalityPathGad ℓ).E :=
  ofLibGraph (equalityPathGad ℓ).toGraph

/-- The equality path adds `1` to the degree of its first end. -/
theorem vertexDegree_equalityPath_zero (ℓ : ℕ) : vertexDegree (equalityPath ℓ) (.inl 0) = 1 := by
  rw [equalityPath, vertexDegree_ofLibGraph, Gad.toGraph_degree]
  exact (Gad.deg_series_false _ _).trans (Gad.deg_edges 1 false)

/-- The equality path adds `ℓ - 1` to the degree of its second end. -/
theorem vertexDegree_equalityPath_one (ℓ : ℕ) :
    vertexDegree (equalityPath ℓ) (.inl 1) = ℓ - 1 := by
  rw [equalityPath, vertexDegree_ofLibGraph, Gad.toGraph_degree]
  exact (Gad.deg_series_true _ _).trans (Gad.deg_edges (ℓ - 1) true)

theorem gadgetValue_equalityPath_eq_sum {K C : Type} [CommRing K] [Fintype C] (M : Matrix C C K)
    (ℓ : ℕ) (x : Fin 2 → C) :
    gadgetValue M (equalityPath ℓ) x = ∑ k, M (x 0) k * M k (x 1) ^ (ℓ - 1) := by
  rw [equalityPath, gadgetValue_ofLibGraph, Gad.toGraph_value, Gad.sig_series]
  simp only [Gad.sig_edges, pow_one]

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M}

/-- **The value of the equality path** at colours `x 0, x 1`:
`c ^ ℓ m t θ (x 0) / θ (x 1)` if the two colours are twins, and zero
otherwise. It identifies twin classes, not colours. -/
theorem IsPeriod.gadgetValue_equalityPath {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (x : Fin 2 → Fin q) :
    gadgetValue (Matrix.of M) (equalityPath ℓ) x =
      if T.twinClass (x 0) = T.twinClass (x 1) then
        T.scale ^ ℓ * T.order * T.twinSize * T.phase (x 0) * (T.phase (x 1))⁻¹
      else 0 := by
  rw [gadgetValue_equalityPath_eq_sum]
  have key : ∀ k, Matrix.of M (x 0) k * Matrix.of M k (x 1) ^ (ℓ - 1) =
      T.scale ^ ℓ * T.phase (x 0) * (T.phase (x 1))⁻¹ *
        (T.core (T.twinClass (x 0)) (T.twinClass k) *
          (T.core (T.twinClass (x 1)) (T.twinClass k))⁻¹) := by
    intro k
    rw [Matrix.of_apply, Matrix.of_apply, hℓ.entry_pow_pred, T.entry, T.entry,
      T.core_symmetric (T.twinClass k) (T.twinClass (x 1))]
    have := T.scale_ne_zero
    have := T.phase_ne_zero k
    have := T.phase_ne_zero (x 1)
    have := T.core_ne_zero (T.twinClass (x 1)) (T.twinClass k)
    field_simp
  simp only [key]
  rw [← Finset.mul_sum, T.sum_comp_twinClass
    (fun b => T.core (T.twinClass (x 0)) b * (T.core (T.twinClass (x 1)) b)⁻¹),
    T.core_orthogonal]
  split_ifs <;> ring

end TwinnedHadamard

end SymPlGH.Paper
