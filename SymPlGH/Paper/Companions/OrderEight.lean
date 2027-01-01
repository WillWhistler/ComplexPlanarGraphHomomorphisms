module

public import SymPlGH.Paper.Companions.Main
public import SymPlGH.Paper.OrderEight.GroupTypeComparison

/-!
# Section 46.4: no companion of character-table type has the values of `C₈`

No twinned Hadamard matrix whose Hadamard factor is the character table of a finite abelian
group has the values of the matrix `C₈` of order eight on all plane multigraphs
(`not_hasCharacterTableCompanionOrderEight`). The matrix may be of the nonbipartite kind
(`TwinnedHadamard`) or of the bipartite kind (`TwinnedHadamardBlock`, whose problem is that of
the symmetric matrix `bip(B)`, `blockTable B`), and nothing is asked of its phases.

The proof follows the paper. In the nonbipartite kind, a symmetric matrix that is the character
table of a group `Ξ`, with its rows named by the elements and its columns by the characters, is
the matrix of a nondegenerate symmetric bicharacter of `Ξ` on its rows; so the twinned Hadamard
matrix has the bicharacter form onto `Ξ` (through the classes of twins), and Lemma 50.11 excludes
it (`not_hasPlanarValuesOf_orderEight_of_bicharacterFormOnto`). In the bipartite kind the problem
is that of a matrix with zero diagonal, whose value on a vertex with one loop is `0`, whereas that
of `C₈` is its trace `4 + 4i`.

The matrix `C₈` is read in `Q̄` through the embedding `toQbar` of `ℚ(i)`; the values are compared
in `ℂ` through an embedding of `Q̄` that sends the chosen square root of `-1` to `i`.
-/

@[expose] public section

namespace SymPlGH.Paper.Companions

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.Paper.Example SymPlGH.Paper.OrderEight

/-! ### The statement -/

/-- The matrix `C₈` of order eight, with its entries in `Q̄`. -/
noncomputable def orderEightQbar : Matrix (Fin 8) (Fin 8) Qbar := fun a b => toQbar (orderEight a b)

/-- `N` has, on every plane multigraph (loops and parallel edges allowed), the value of the
matrix `C₈` of order eight. -/
def HasPlanarValuesOfOrderEight {C : Type} [Fintype C] (N : Matrix C C Qbar) : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
    partitionFunction G N = partitionFunction G orderEightQbar

/-- **A companion of character-table type** of `C₈`: a twinned Hadamard matrix of the
nonbipartite kind, or of the bipartite kind with its problem that of `bip(B)`, whose Hadamard
factor is, for some choice of the factor and of the phases (the presentation `T`), the character
table of a finite abelian group, and whose problem has the value of `C₈` on every plane
multigraph. -/
def HasCharacterTableCompanionOrderEight : Prop :=
  (∃ (q : ℕ) (M : Fin q → Fin q → Qbar) (T : TwinnedHadamard M),
      IsAbelianCharacterTable T.core ∧ HasPlanarValuesOfOrderEight (Matrix.of M)) ∨
    ∃ (l r : ℕ) (B : Fin l → Fin r → Qbar) (T : TwinnedHadamardBlock B),
      IsAbelianCharacterTable T.core ∧ HasPlanarValuesOfOrderEight (blockTable (Matrix.of B))

/-! ### From `Q̄` to `ℂ` -/

/-- An embedding of `Q̄` into `ℂ` that sends the chosen square root `qbarI` of `-1` to `i`. -/
theorem exists_ringHom_qbarI : ∃ φ : Qbar →+* ℂ, φ qbarI = Complex.I := by
  let φ₀ : Qbar →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := ℂ)).toRingHom
  have h : φ₀ qbarI * φ₀ qbarI = -1 := by rw [← map_mul, qbarI_mul_self, map_neg, map_one]
  have h' : (φ₀ qbarI - Complex.I) * (φ₀ qbarI + Complex.I) = 0 := by
    linear_combination h - Complex.I_sq
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact ⟨φ₀, sub_eq_zero.mp h1⟩
  · refine ⟨(starRingEnd ℂ).comp φ₀, ?_⟩
    rw [RingHom.comp_apply, eq_neg_of_add_eq_zero_left h1, map_neg, Complex.conj_I, neg_neg]

/-- A ring homomorphism carries the partition function to the partition function of the image
matrix. -/
theorem partitionFunction_map_ringHom {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype C] (φ : Qbar →+* ℂ) (G : MultiGraph V E) (N : Matrix C C Qbar) :
    partitionFunction G (N.map φ) = φ (partitionFunction G N) := by
  simp only [partitionFunction, map_sum, map_prod, Matrix.map_apply]

theorem toQbar_gaussI : toQbar gaussI = qbarI := by
  simp [toQbar]

theorem orderEightQbar_map {φ : Qbar →+* ℂ} (hφ : φ qbarI = Complex.I) :
    orderEightQbar.map φ = orderEightComplex := by
  ext a b
  simp only [Matrix.map_apply, orderEightQbar, orderEightComplex, orderEight, ipow, map_pow,
    toQbar_gaussI, hφ, toComplex_gaussI]

theorem HasPlanarValuesOfOrderEight.map {C : Type} [Fintype C] {N : Matrix C C Qbar}
    (h : HasPlanarValuesOfOrderEight N) {φ : Qbar →+* ℂ} (hφ : φ qbarI = Complex.I) :
    HasPlanarValuesOf (N.map φ) orderEightComplex := by
  intro V E _ _ _ G hG
  rw [partitionFunction_map_ringHom, h V E G hG, ← partitionFunction_map_ringHom,
    orderEightQbar_map hφ]

/-! ### The bipartite kind -/

/-- **The bipartite kind**: the matrix `bip(B)` has zero diagonal, so its value on one vertex with
one loop is `0`, whereas that of `C₈` is its trace `4 + 4i`. -/
theorem not_hasPlanarValuesOfOrderEight_blockTable {L R : Type} [Fintype L] [Fintype R]
    (B : Matrix L R Qbar) : ¬ HasPlanarValuesOfOrderEight (blockTable B) := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_ringHom_qbarI
  have h1 := (h.map hφ) _ _ (loopGraph 1) (loopGraph_isPlane 1)
  rw [partitionFunction_loopGraph, partitionFunction_loopGraph] at h1
  simp only [pow_one, sum_orderEightComplex_diag] at h1
  have h0 : ∑ x : L ⊕ R, (blockTable B).map φ x x = 0 := by
    simp [blockTable, Matrix.map_apply, Fintype.sum_sum_type]
  rw [h0] at h1
  have := congrArg Complex.re h1
  simp at this

/-! ### The nonbipartite kind -/

/-- **The nonbipartite kind**: a twinned Hadamard matrix whose Hadamard factor is the character
table of a finite abelian group `Ξ` has, in `ℂ`, the bicharacter form onto `Ξ`, and so, by
Lemma 50.11, not the values of `C₈` on all plane multigraphs. Nothing is asked of the phases. -/
theorem not_hasPlanarValuesOfOrderEight_twinnedHadamard {q : ℕ} {M : Fin q → Fin q → Qbar}
    (T : TwinnedHadamard M) (hT : IsAbelianCharacterTable T.core) :
    ¬ HasPlanarValuesOfOrderEight (Matrix.of M) := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_ringHom_qbarI
  obtain ⟨Ξ, _, σ, χ, hχ⟩ := hT
  let _ : Fintype Ξ := Fintype.ofEquiv _ σ
  -- the symmetric character table read on the elements of `Ξ`
  have hrow : ∀ g h : Ξ, T.core (σ.symm g) (σ.symm h) = (χ (σ.symm g) h : Qbar) := by
    intro g h
    rw [hχ, σ.apply_symm_apply]
  have hcol : ∀ g h : Ξ, T.core (σ.symm g) (σ.symm h) = (χ (σ.symm h) g : Qbar) := by
    intro g h
    rw [T.core_symmetric, hrow]
  -- the trivial character is the one at the element `1`
  have htriv : χ (σ.symm 1) = 1 := by
    ext g
    have := hrow 1 g
    rw [hcol, map_one, Units.val_one] at this
    exact this.symm
  let b : Additive Ξ → Additive Ξ → ℂ := fun g h =>
    φ (T.core (σ.symm g.toMul) (σ.symm h.toMul))
  have hb : IsNondegenerateSymmetricBicharacter b := by
    refine ⟨fun x x' y => ?_, fun x y => ?_, fun x y => ?_, fun x hx => ?_⟩
    · simp only [b, hcol, toMul_add, map_mul, Units.val_mul]
    · simp only [b, T.core_symmetric]
    · simp only [b, hrow]
      exact (map_ne_zero φ).mpr (Units.ne_zero _)
    · have hχx : χ (σ.symm x.toMul) = 1 := by
        ext g
        have := hx (Additive.ofMul g)
        simp only [b, hrow, toMul_ofMul] at this
        rw [MonoidHom.one_apply, Units.val_one]
        exact φ.injective (this.trans (map_one φ).symm)
      have hx1 : σ.symm x.toMul = σ.symm 1 := χ.injective (hχx.trans htriv.symm)
      have : x.toMul = 1 := σ.symm.injective hx1
      rw [← ofMul_toMul x, this, ofMul_one]
  have hsurj : Function.Surjective T.twinClass := by
    intro k
    have hpos : 0 < Fintype.card {x // T.twinClass x = k} := by
      rw [T.twinClass_card k]; exact T.twinSize_pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨x, hx⟩
  have hform : HasBicharacterFormOnto ((Matrix.of M).map φ) (Additive Ξ) := by
    refine ⟨fun x => Additive.ofMul (σ (T.twinClass x)), b, φ T.scale, fun x => φ (T.phase x),
      ?_, hb, (map_ne_zero φ).mpr T.scale_ne_zero, fun x => ?_, fun x x' => ?_⟩
    · intro g
      obtain ⟨x, hx⟩ := hsurj (σ.symm g.toMul)
      exact ⟨x, by simp only [hx, σ.apply_symm_apply, ofMul_toMul]⟩
    · refine (map_ne_zero φ).mpr ?_
      obtain ⟨n, hn, hpow⟩ := T.phase_root x
      intro h0
      rw [h0, zero_pow hn.ne'] at hpow
      exact zero_ne_one hpow
    · simp only [Matrix.map_apply, Matrix.of_apply, T.entry, map_mul, b, toMul_ofMul,
        Equiv.symm_apply_apply]
  exact not_hasPlanarValuesOf_orderEight_of_bicharacterFormOnto hform (h.map hφ)

/-! ### The statement of Section 46.4 -/

/-- **Section 46.4, the companions of group type**: no twinned Hadamard matrix, of the
nonbipartite or of the bipartite kind, whose Hadamard factor is, for some choice of the factor
and of the phases, the character table of a finite abelian group, has the values of the matrix
`C₈` of order eight on all plane multigraphs. -/
theorem not_hasCharacterTableCompanionOrderEight : ¬ HasCharacterTableCompanionOrderEight := by
  rintro (⟨q, M, T, hT, hv⟩ | ⟨l, r, B, T, -, hv⟩)
  · exact not_hasPlanarValuesOfOrderEight_twinnedHadamard T hT hv
  · exact not_hasPlanarValuesOfOrderEight_blockTable _ hv

end SymPlGH.Paper.Companions
