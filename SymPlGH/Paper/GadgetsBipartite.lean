module

public import SymPlGH.Paper.GadgetsConjugate
public import SymPlGH.Paper.TypesGluing

@[expose] public section

attribute [local simp] Function.swap

/-!
# Bundles, the equality path and the conjugate gadget: the bipartite kind

A twinned Hadamard block `B x y = c θ x θ' y H (a x) (a' y)`
(`TwinnedHadamardBlock`) is evaluated on gadgets with a side at every vertex
(`blockGadgetValue`): the rows of `B` are the colours of the left side (side
`0`), its columns those of the right side (side `1`). A *period* is a positive
even `ℓ` such that every phase of either side and every entry of `H` is an
`ℓ`th root of unity (`TwinnedHadamardBlock.IsPeriod`); it is arbitrary, not
necessarily the least or the full period. This file proves, for the bipartite
kind and every period, the identities that `GadgetsBundles.lean` and
`GadgetsConjugate.lean` prove for the nonbipartite kind.

* **Bundles and the conjugate edge.** A bundle of `k` edges between a left and
  a right terminal has the value `B x y ^ k` (`blockGadgetValue_bundle_inl_inr`,
  `blockGadgetValue_bundle_inr_inl`) and adds `k` to the degree of each end
  (`vertexDegree_bundle`). At a period `ℓ`, under any complex embedding,
  `B ^ (ℓ - 1) = (c ^ (ℓ - 1) / c̄) B̄` entrywise
  (`IsPeriod.complex_entry_pow_pred`), so a bundle of `ℓ - 1` edges carries
  the conjugate block (`IsPeriod.complex_blockGadgetValue_conjugateEdge`).
* **The equality path.** Between two left terminals, through a right middle
  vertex, the equality path has the value `c ^ ℓ m t' [a x = a x'] θ x / θ x'`
  (`IsPeriod.blockGadgetValue_equalityPath_left`); between two right
  terminals, through a left middle vertex, `c ^ ℓ m t [a' y = a' y'] θ' y / θ' y'`
  (`IsPeriod.blockGadgetValue_equalityPath_right`). It adds `1` to the degree
  of its first end and `ℓ - 1` to that of its second.
* **The conjugate of a gadget.** For a gadget `Ψ` with sides, `Ψ*` (the mirror
  image with every edge replaced by `ℓ - 1` parallel edges, each vertex keeping
  the side of its mirror vertex) has, under any complex embedding, the value
  `(c ^ (ℓ - 1) / c̄) ^ |E|` times the complex conjugate of the value of `Ψ`
  at the reversed colours (`IsPeriod.blockGadgetValue_conjGadget`); so the
  complex conjugate of the value of `Ψ` is a nonzero multiple of the value of
  the plane gadget `Ψ*` with its terminals read in the order of `Ψ`
  (`IsPeriod.exists_star_blockGadgetValue_eq`).
-/

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.FiniteType
open scoped BigOperators

/-! ### Two-terminal strip gadgets with sides -/

section Strip

variable {K L R : Type} [CommRing K] [Fintype L] [Fintype R]

open scoped Classical in
/-- The value with sides of a two-terminal strip gadget whose inner vertices
all lie on the side `s`: the indicator of the sides of the terminals times the
two-terminal signature of the double table with the indicator of the side `s`
as the weight of every inner vertex. -/
theorem blockGadgetValue_toGraph (B : Matrix L R K) (A : Gad) (word : Fin 2 → Fin 2) (s : Fin 2)
    (x : Fin 2 → L ⊕ R) :
    blockGadgetValue B (ofLibGraph A.toGraph) (Sum.elim word fun _ => s) x =
      (∏ i, shoreWeight (word i) (x i)) *
        PlanarHom.TwoTerminal.signature A.G (blockTable B) (shoreWeight s) (x 0) (x 1) := by
  rw [blockGadgetValue_eq_weighted]
  congr 1
  simp only [PlanarHom.TwoTerminal.signature, PlanarHom.TwoTerminal.assignmentWeight,
    PlanarHom.TwoTerminal.edgeWeight, ofLibGraph, Gad.toGraph, PlanarHom.MultiGraph.reindex]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  have key : ∀ u : Bool ⊕ A.I, Sum.elim x σ ((Equiv.sumCongr finTwoEquiv.symm (Equiv.refl _)) u) =
      PlanarHom.TwoTerminal.extend (x 0) (x 1) σ u := by
    rintro ((_ | _) | v) <;> rfl
  simp only [Equiv.refl_symm, Equiv.refl_apply, key]

omit [Fintype L] [Fintype R] in
theorem shoreWeight_inl (l : L) : (shoreWeight (R := R) 0 (.inl l) : K) = 1 := by
  simp [shoreWeight, shore]

omit [Fintype L] [Fintype R] in
theorem shoreWeight_inr (r : R) : (shoreWeight (L := L) 1 (.inr r) : K) = 1 := by
  simp [shoreWeight, shore]

omit [Fintype L] [Fintype R] in
theorem shoreWeight_zero_inr (r : R) : (shoreWeight (L := L) 0 (.inr r) : K) = 0 := by
  simp [shoreWeight, shore]

omit [Fintype L] [Fintype R] in
theorem shoreWeight_one_inl (l : L) : (shoreWeight (R := R) 1 (.inl l) : K) = 0 := by
  simp [shoreWeight, shore]

open scoped Classical in
/-- **A bundle of `k` edges with sides**: the indicator of the sides of its
two terminals times the `k`th power of the entry of the double table. -/
theorem blockGadgetValue_bundle (B : Matrix L R K) (k : ℕ) (word : Fin 2 → Fin 2)
    (sort : (Gad.edges k).I → Fin 2) (x : Fin 2 → L ⊕ R) :
    blockGadgetValue B (bundle k) (Sum.elim word sort) x =
      (∏ i, shoreWeight (word i) (x i)) * blockTable B (x 0) (x 1) ^ k := by
  obtain rfl : sort = fun _ => 0 := Subsingleton.elim _ _
  rw [bundle, blockGadgetValue_toGraph]
  simp [PlanarHom.TwoTerminal.signature_parallelEdges]

open scoped Classical in
/-- **A bundle of `k` edges from a left to a right terminal** has the value
`B x y ^ k` at the row `x` and the column `y`. -/
theorem blockGadgetValue_bundle_inl_inr (B : Matrix L R K) (k : ℕ)
    (sort : (Gad.edges k).I → Fin 2) (x : L) (y : R) :
    blockGadgetValue B (bundle k) (Sum.elim ![0, 1] sort) ![.inl x, .inr y] = B x y ^ k := by
  rw [blockGadgetValue_bundle, Fin.prod_univ_two]
  simp [shoreWeight_inl, shoreWeight_inr, blockTable, Matrix.fromBlocks_apply₁₂]

open scoped Classical in
/-- **A bundle of `k` edges from a right to a left terminal** has the value
`B x y ^ k` at the column `y` and the row `x`. -/
theorem blockGadgetValue_bundle_inr_inl (B : Matrix L R K) (k : ℕ)
    (sort : (Gad.edges k).I → Fin 2) (x : L) (y : R) :
    blockGadgetValue B (bundle k) (Sum.elim ![1, 0] sort) ![.inr y, .inl x] = B x y ^ k := by
  rw [blockGadgetValue_bundle, Fin.prod_univ_two]
  simp [shoreWeight_inl, shoreWeight_inr, blockTable, Matrix.fromBlocks_apply₂₁]

open scoped Classical in
/-- The equality path with sides, its middle vertex on the side `s`: the
indicator of the sides of its terminals times the sum over the colours `k` of
the middle vertex on the side `s` of the entry to the first terminal times the
`(ℓ - 1)`th power of the entry to the second. -/
theorem blockGadgetValue_equalityPath (B : Matrix L R K) (ℓ : ℕ) (word : Fin 2 → Fin 2)
    (s : Fin 2) (x : Fin 2 → L ⊕ R) :
    blockGadgetValue B (equalityPath ℓ) (Sum.elim word fun _ => s) x =
      (∏ i, shoreWeight (word i) (x i)) *
        ∑ k, blockTable B (x 0) k * shoreWeight s k * blockTable B k (x 1) ^ (ℓ - 1) := by
  rw [equalityPath, blockGadgetValue_toGraph]
  congr 1
  rw [PlanarHom.TwoTerminal.signature_series]
  simp [PlanarHom.TwoTerminal.signature_parallelEdges]

end Strip

/-! ### Periods of a twinned Hadamard block -/

namespace TwinnedHadamardBlock

variable {l r : ℕ} {B : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock B)

/-- **A period** of a twinned Hadamard block with its presentation: a positive
even `ℓ` such that every phase of either side and every entry of the Hadamard
factor is an `ℓ`th root of unity. -/
structure IsPeriod (ℓ : ℕ) : Prop where
  pos : 0 < ℓ
  even : Even ℓ
  rowPhase_pow : ∀ x, T.rowPhase x ^ ℓ = 1
  colPhase_pow : ∀ y, T.colPhase y ^ ℓ = 1
  core_pow : ∀ a b, T.core a b ^ ℓ = 1

theorem rowPhase_ne_zero (x : Fin l) : T.rowPhase x ≠ 0 := (T.rowPhase_root x).ne_zero

theorem colPhase_ne_zero (y : Fin r) : T.colPhase y ≠ 0 := (T.colPhase_root y).ne_zero

theorem core_ne_zero (a b : Fin T.order) : T.core a b ≠ 0 :=
  (T.core_hadamard.1 a b).ne_zero

/-- A sum over the rows of a function of the row class is `t` times the sum
over the classes. -/
theorem sum_comp_rowClass (f : Fin T.order → Qbar) :
    ∑ x, f (T.rowClass x) = T.rowSize * ∑ a, f a := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ T.rowClass (fun x => f (T.rowClass x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
    Finset.sum_const, ← Fintype.card_subtype, T.rowClass_card, nsmul_eq_mul]

/-- A sum over the columns of a function of the column class is `t'` times
the sum over the classes. -/
theorem sum_comp_colClass (f : Fin T.order → Qbar) :
    ∑ y, f (T.colClass y) = T.colSize * ∑ a, f a := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ T.colClass (fun y => f (T.colClass y)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]),
    Finset.sum_const, ← Fintype.card_subtype, T.colClass_card, nsmul_eq_mul]

/-- The rows of the Hadamard factor are orthogonal. -/
theorem core_orthogonal (a b : Fin T.order) :
    ∑ k, T.core a k * (T.core b k)⁻¹ = if a = b then (T.order : Qbar) else 0 :=
  T.core_hadamard.2 a b

/-- The columns of the Hadamard factor are orthogonal: a square matrix with
`H H* = m I` also has `H* H = m I`. -/
theorem core_orthogonal_col (b b' : Fin T.order) :
    ∑ a, T.core a b * (T.core a b')⁻¹ = if b = b' then (T.order : Qbar) else 0 := by
  classical
  have hm : (T.order : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr T.order_pos.ne'
  let Kt : Matrix (Fin T.order) (Fin T.order) Qbar := fun c a => (T.core a c)⁻¹
  have hHK : T.core * ((T.order : Qbar)⁻¹ • Kt) = 1 := by
    ext a a'
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply]
    simp only [Kt, smul_eq_mul]
    rw [T.core_orthogonal a a']
    split_ifs <;> simp [hm]
  have hKH0 : ((T.order : Qbar)⁻¹ • Kt) * T.core = 1 := mul_eq_one_comm.mp hHK
  have hKH := congrFun (congrFun hKH0 b') b
  rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply] at hKH
  simp only [Kt, smul_eq_mul] at hKH
  have hsum : ∑ a, T.core a b * (T.core a b')⁻¹ = ∑ a, (T.core a b')⁻¹ * T.core a b :=
    Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [hsum]
  by_cases h : b = b'
  · subst h
    rw [ite_eq_left rfl] at hKH
    rw [ite_eq_left rfl]
    exact ((inv_mul_eq_one₀ hm).mp hKH).symm
  · rw [ite_eq_right (Ne.symm h)] at hKH
    rw [ite_eq_right h]
    simpa [hm] using hKH

variable {T}

theorem IsPeriod.two_le {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) : 2 ≤ ℓ := by
  obtain ⟨k, hk⟩ := hℓ.even
  have := hℓ.pos
  omega

theorem IsPeriod.rowPhase_pow_pred {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (x : Fin l) :
    T.rowPhase x ^ (ℓ - 1) = (T.rowPhase x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hℓ.pos, hℓ.rowPhase_pow])

theorem IsPeriod.colPhase_pow_pred {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (y : Fin r) :
    T.colPhase y ^ (ℓ - 1) = (T.colPhase y)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hℓ.pos, hℓ.colPhase_pow])

theorem IsPeriod.core_pow_pred {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (a b : Fin T.order) :
    T.core a b ^ (ℓ - 1) = (T.core a b)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hℓ.pos, hℓ.core_pow])

/-! ### Bundles and the conjugate edge -/

/-- **The conjugate edge**: at a period `ℓ`, `ℓ - 1` parallel edges have the
entry `c ^ ℓ / B x y`. -/
theorem IsPeriod.entry_pow_pred {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (x : Fin l) (y : Fin r) :
    B x y ^ (ℓ - 1) = T.scale ^ ℓ * (B x y)⁻¹ := by
  have hc : T.scale ^ ℓ = T.scale ^ (ℓ - 1) * T.scale := by
    rw [← pow_succ, Nat.sub_add_cancel hℓ.pos]
  rw [T.entry, mul_pow, mul_pow, mul_pow, hℓ.rowPhase_pow_pred, hℓ.colPhase_pow_pred,
    hℓ.core_pow_pred, hc]
  have := T.scale_ne_zero
  have := T.rowPhase_ne_zero x
  have := T.colPhase_ne_zero y
  have := T.core_ne_zero (T.rowClass x) (T.colClass y)
  field_simp

/-- **A bundle of `ℓ` edges is constant**: `B x y ^ ℓ = c ^ ℓ`. -/
theorem IsPeriod.entry_pow_period {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (x : Fin l) (y : Fin r) :
    B x y ^ ℓ = T.scale ^ ℓ := by
  rw [T.entry, mul_pow, mul_pow, mul_pow, hℓ.rowPhase_pow, hℓ.colPhase_pow, hℓ.core_pow]
  ring

/-- **The conjugate edge, read in the complex numbers**: at every period `ℓ`,
under any complex embedding, the `(ℓ - 1)`th power of an entry is the complex
conjugate of the entry times `c ^ (ℓ - 1) / c̄` (one when `c = 1`). -/
theorem IsPeriod.complex_entry_pow_pred {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
    (x : Fin l) (y : Fin r) :
    ι (B x y ^ (ℓ - 1)) = ι T.scale ^ (ℓ - 1) / star (ι T.scale) * star (ι (B x y)) := by
  have root : ∀ z : Qbar, z ^ ℓ = 1 → star (ι z) = ι z ^ (ℓ - 1) := fun z hz =>
    SymPlGH.GHStatement.finiteOrderPhase_conjugate_eq_power _ ℓ hℓ.pos (by
        rw [← map_pow, hz, map_one])
  have hc : ι T.scale ≠ 0 := (map_ne_zero ι).mpr T.scale_ne_zero
  have hsc : star (ι T.scale) ≠ 0 := star_ne_zero.mpr hc
  rw [T.entry, map_pow, map_mul, map_mul, map_mul, star_mul, star_mul, star_mul,
    root _ (hℓ.rowPhase_pow x), root _ (hℓ.colPhase_pow y), root _ (hℓ.core_pow _ _)]
  field_simp
  ring

/-- The same for every entry of the double table, the zero entries between
two colours of one side included. -/
theorem IsPeriod.complex_blockTable_pow_pred {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
    (u v : Fin l ⊕ Fin r) :
    ι (blockTable (Matrix.of B) u v ^ (ℓ - 1)) =
      ι T.scale ^ (ℓ - 1) / star (ι T.scale) * star (ι (blockTable (Matrix.of B) u v)) := by
  have h1 : ℓ - 1 ≠ 0 := by have := hℓ.two_le; omega
  rcases u with x | y <;> rcases v with x' | y'
  · simp [blockTable, Matrix.fromBlocks_apply₁₁, zero_pow h1]
  · simpa [blockTable, Matrix.fromBlocks_apply₁₂] using hℓ.complex_entry_pow_pred ι x y'
  · simpa [blockTable, Matrix.fromBlocks_apply₂₁] using hℓ.complex_entry_pow_pred ι x' y
  · simp [blockTable, Matrix.fromBlocks_apply₂₂, zero_pow h1]

open scoped Classical in
/-- **The conjugate edge with sides**: at every period `ℓ`, under any complex
embedding, a bundle of `ℓ - 1` edges from a left to a right terminal has the
value `c ^ (ℓ - 1) / c̄` times the complex conjugate of the block. -/
theorem IsPeriod.complex_blockGadgetValue_conjugateEdge {ℓ : ℕ} (hℓ : T.IsPeriod ℓ)
    (ι : Qbar →+* ℂ) (sort : (Gad.edges (ℓ - 1)).I → Fin 2) (x : Fin l) (y : Fin r) :
    ι (blockGadgetValue (Matrix.of B) (bundle (ℓ - 1)) (Sum.elim ![0, 1] sort) ![.inl x, .inr y]) =
      ι T.scale ^ (ℓ - 1) / star (ι T.scale) * star (ι (B x y)) := by
  rw [blockGadgetValue_bundle_inl_inr, Matrix.of_apply, hℓ.complex_entry_pow_pred]

/-! ### The equality path -/

open scoped Classical in
/-- **The equality path between two left terminals**, through a right middle
vertex, with the conjugate edge at the second terminal: at every period `ℓ`
its value at rows `x, x'` is `c ^ ℓ m t' θ x / θ x'` if the two rows are in one
class, and zero otherwise. -/
theorem IsPeriod.blockGadgetValue_equalityPath_left {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (x x' : Fin l) :
    blockGadgetValue (Matrix.of B) (equalityPath ℓ) (Sum.elim ![0, 0] fun _ => 1)
        ![.inl x, .inl x'] =
      if T.rowClass x = T.rowClass x' then
        T.scale ^ ℓ * T.order * T.colSize * T.rowPhase x * (T.rowPhase x')⁻¹
      else 0 := by
  rw [blockGadgetValue_equalityPath, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, shoreWeight_inl, one_mul,
    Fintype.sum_sum_type, shoreWeight_one_inl, shoreWeight_inr, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add, mul_one, blockTable, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.of_apply]
  have key : ∀ z, B x z * B x' z ^ (ℓ - 1) =
      T.scale ^ ℓ * T.rowPhase x * (T.rowPhase x')⁻¹ *
        (T.core (T.rowClass x) (T.colClass z) * (T.core (T.rowClass x') (T.colClass z))⁻¹) := by
    intro z
    rw [hℓ.entry_pow_pred, T.entry, T.entry]
    have := T.scale_ne_zero
    have := T.colPhase_ne_zero z
    have := T.rowPhase_ne_zero x'
    have := T.core_ne_zero (T.rowClass x') (T.colClass z)
    field_simp
  simp only [key]
  rw [← Finset.mul_sum, T.sum_comp_colClass
    (fun b => T.core (T.rowClass x) b * (T.core (T.rowClass x') b)⁻¹), T.core_orthogonal]
  split_ifs <;> ring

open scoped Classical in
/-- **The equality path between two right terminals**, through a left middle
vertex, with the conjugate edge at the second terminal: at every period `ℓ`
its value at columns `y, y'` is `c ^ ℓ m t θ' y / θ' y'` if the two columns are
in one class, and zero otherwise. -/
theorem IsPeriod.blockGadgetValue_equalityPath_right {ℓ : ℕ} (hℓ : T.IsPeriod ℓ)
    (y y' : Fin r) :
    blockGadgetValue (Matrix.of B) (equalityPath ℓ) (Sum.elim ![1, 1] fun _ => 0)
        ![.inr y, .inr y'] =
      if T.colClass y = T.colClass y' then
        T.scale ^ ℓ * T.order * T.rowSize * T.colPhase y * (T.colPhase y')⁻¹
      else 0 := by
  rw [blockGadgetValue_equalityPath, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, shoreWeight_inr, one_mul,
    Fintype.sum_sum_type, shoreWeight_zero_inr, shoreWeight_inl, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, mul_one, blockTable, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.of_apply]
  have key : ∀ z, B z y * B z y' ^ (ℓ - 1) =
      T.scale ^ ℓ * T.colPhase y * (T.colPhase y')⁻¹ *
        (T.core (T.rowClass z) (T.colClass y) * (T.core (T.rowClass z) (T.colClass y'))⁻¹) := by
    intro z
    rw [hℓ.entry_pow_pred, T.entry, T.entry]
    have := T.scale_ne_zero
    have := T.rowPhase_ne_zero z
    have := T.colPhase_ne_zero y'
    have := T.core_ne_zero (T.rowClass z) (T.colClass y')
    field_simp
  simp only [key]
  rw [← Finset.mul_sum, T.sum_comp_rowClass
    (fun a => T.core a (T.colClass y) * (T.core a (T.colClass y'))⁻¹), T.core_orthogonal_col]
  split_ifs <;> ring

open scoped Classical in
/-- **The equality path, bipartite kind**, all clauses at once: at every
period `ℓ`, between two left terminals it has the value
`c ^ ℓ m t' [a x = a x'] θ x / θ x'`, between two right terminals the value
`c ^ ℓ m t [a' y = a' y'] θ' y / θ' y'`, and it adds `1` to the degree of the
first terminal and `ℓ - 1` to that of the second. -/
theorem IsPeriod.equalityPath_bipartite {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) :
    (∀ x x' : Fin l, blockGadgetValue (Matrix.of B) (equalityPath ℓ)
        (Sum.elim ![0, 0] fun _ => 1) ![.inl x, .inl x'] =
      if T.rowClass x = T.rowClass x' then
        T.scale ^ ℓ * T.order * T.colSize * T.rowPhase x * (T.rowPhase x')⁻¹
      else 0) ∧
    (∀ y y' : Fin r, blockGadgetValue (Matrix.of B) (equalityPath ℓ)
        (Sum.elim ![1, 1] fun _ => 0) ![.inr y, .inr y'] =
      if T.colClass y = T.colClass y' then
        T.scale ^ ℓ * T.order * T.rowSize * T.colPhase y * (T.colPhase y')⁻¹
      else 0) ∧
    vertexDegree (equalityPath ℓ) (.inl 0) = 1 ∧
    vertexDegree (equalityPath ℓ) (.inl 1) = ℓ - 1 :=
  ⟨hℓ.blockGadgetValue_equalityPath_left, hℓ.blockGadgetValue_equalityPath_right,
    vertexDegree_equalityPath_zero ℓ, vertexDegree_equalityPath_one ℓ⟩

/-! ### The conjugate of a gadget with sides -/

theorem star_map_shoreWeight (ι : Qbar →+* ℂ) (k : Fin 2) (c : Fin l ⊕ Fin r) :
    star (ι (shoreWeight k c)) = ι (shoreWeight k c) := by
  unfold shoreWeight
  split_ifs <;> simp

open scoped Classical in
/-- **The value of the conjugate gadget, bipartite kind**: at every period
`ℓ`, under any complex embedding, the value of `Ψ*`, each vertex keeping the
side of its mirror vertex, at colours `x` is the complex conjugate of the
value of `Ψ` at the reversed colours, times `(c ^ (ℓ - 1) / c̄) ^ |E|` (one
when `c = 1`). -/
theorem IsPeriod.blockGadgetValue_conjGadget {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
    {k : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin k ⊕ V) E)
    (word : Fin k → Fin 2) (sort : V → Fin 2) (x : Fin k → Fin l ⊕ Fin r) :
    ι (blockGadgetValue (Matrix.of B) (conjGadget G ℓ) (Sum.elim (word ∘ Fin.rev) sort) x) =
      (ι T.scale ^ (ℓ - 1) / star (ι T.scale)) ^ Fintype.card E *
        star (ι (blockGadgetValue (Matrix.of B) G (Sum.elim word sort) (x ∘ Fin.rev))) := by
  rw [blockGadgetValue_eq_weighted, blockGadgetValue_eq_weighted]
  have hterm : ι (∏ i, shoreWeight ((word ∘ Fin.rev) i) (x i)) =
      star (ι (∏ i, shoreWeight (word i) ((x ∘ Fin.rev) i))) := by
    rw [map_prod, map_prod, star_prod]
    simp only [star_map_shoreWeight]
    exact Fintype.prod_equiv Fin.revPerm _ _ fun i => by simp
  have hedge : ∀ σ : V → Fin l ⊕ Fin r,
      ι (∏ p : Σ _ : E, Fin (ℓ - 1),
          blockTable (Matrix.of B) (Sum.elim x σ ((conjGadget G ℓ).src p))
            (Sum.elim x σ ((conjGadget G ℓ).dst p))) =
        (ι T.scale ^ (ℓ - 1) / star (ι T.scale)) ^ Fintype.card E *
          star (ι (∏ e, blockTable (Matrix.of B) (Sum.elim (x ∘ Fin.rev) σ (G.src e))
            (Sum.elim (x ∘ Fin.rev) σ (G.dst e)))) := by
    intro σ
    rw [map_prod, map_prod, star_prod, Fintype.prod_sigma, ← Finset.card_univ,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [conjGadget_src, conjGadget_dst, elim_mirrorVertex, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← map_pow, hℓ.complex_blockTable_pow_pred]
  have hσ : ∀ σ : V → Fin l ⊕ Fin r,
      ι ((∏ v, shoreWeight (sort v) (σ v)) *
          ∏ p : Σ _ : E, Fin (ℓ - 1),
            blockTable (Matrix.of B) (Sum.elim x σ ((conjGadget G ℓ).src p))
              (Sum.elim x σ ((conjGadget G ℓ).dst p))) =
        (ι T.scale ^ (ℓ - 1) / star (ι T.scale)) ^ Fintype.card E *
          star (ι ((∏ v, shoreWeight (sort v) (σ v)) *
            ∏ e, blockTable (Matrix.of B) (Sum.elim (x ∘ Fin.rev) σ (G.src e))
              (Sum.elim (x ∘ Fin.rev) σ (G.dst e)))) := by
    intro σ
    rw [map_mul, map_mul, star_mul', hedge σ, map_prod, star_prod]
    simp only [star_map_shoreWeight]
    ring
  rw [map_mul, map_mul, star_mul', hterm, map_sum, map_sum, star_sum,
    Finset.sum_congr rfl fun σ _ => hσ σ, ← Finset.mul_sum]
  ring

open scoped Classical in
/-- **The conjugate of a gadget, bipartite kind**: at every period `ℓ`, under
any complex embedding, the complex conjugate of the value of a plane gadget
`Ψ` with sides is a nonzero multiple of the value of a plane gadget at the
same terminals, namely of `Ψ*` with its terminals read in the order of `Ψ`,
each vertex of `Ψ*` keeping the side of its mirror vertex. -/
theorem IsPeriod.exists_star_blockGadgetValue_eq {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
    {k : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin k ⊕ V) E)
    (hG : Nonempty (TerminalDrawing G)) (word : Fin k → Fin 2) (sort : V → Fin 2) :
    Nonempty (TerminalDrawing (conjGadget G ℓ)) ∧
      ∃ s : ℂ, s ≠ 0 ∧ ∀ x : Fin k → Fin l ⊕ Fin r,
        star (ι (blockGadgetValue (Matrix.of B) G (Sum.elim word sort) x)) =
          s * ι (blockGadgetValue (Matrix.of B) (conjGadget G ℓ)
            (Sum.elim (word ∘ Fin.rev) sort) (x ∘ Fin.rev)) := by
  refine ⟨conjGadget_drawing G hG ℓ, ?_⟩
  have hc : ι T.scale ≠ 0 := (map_ne_zero ι).mpr T.scale_ne_zero
  have hsc : star (ι T.scale) ≠ 0 := star_ne_zero.mpr hc
  have hq : (ι T.scale ^ (ℓ - 1) / star (ι T.scale)) ^ Fintype.card E ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (pow_ne_zero _ hc) hsc)
  refine ⟨((ι T.scale ^ (ℓ - 1) / star (ι T.scale)) ^ Fintype.card E)⁻¹, inv_ne_zero hq,
    fun x => ?_⟩
  rw [hℓ.blockGadgetValue_conjGadget ι G word sort (x ∘ Fin.rev), inv_mul_cancel_left₀ hq]
  congr 3
  funext i
  simp

end TwinnedHadamardBlock

end SymPlGH.Paper
