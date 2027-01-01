module

public import SymPlGH.FiniteType.ReturnExtractSheet
public import SymPlGH.Paper.PumpNeutral

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pump theorem names its pump (Theorem 26.7)

Theorem 26.7 of the paper. For a two-terminal value `F`, read on the indices, and `k ≥ 1` put
`B_k := F^{∘k}`, `G_k := conj(B_k)ᵀ B_k` (`colGram`) and `Q_k := G_k ∘ conj(G_k)` (`colPump`).
Suppose that every one-terminal value at a neutral terminal is torsion.

* (i) If `F` is a two-terminal value that is not torsion, then for some `k ≤ m` the matrix `Q_k`
  is a pump, a complex multiple of a two-terminal value; and `G_k` is positive semidefinite and
  a complex multiple of a two-terminal value (`EdgeProblem.columnPump_of_not_torsion`).
* (ii) If the matrix has infinite type, it has a pump that is a nonzero multiple of `F ∘ F̄` for a
  two-terminal value `F` which is a complex multiple of a positive semidefinite matrix
  (`EdgeProblem.secondFormPump_of_infinite`).

The two-terminal values are the tables at two distinct cofacial terminals of the chosen shore,
both of degree exactly the full period, of a connected gadget. They are closed under the
exchange of the two terminals (`ordinary_transpose_mem`, `sorted_transpose_mem`); `Q_k` and
`Gᵀ_k` are the candidate `P_k` and its Gram matrix for the transposed table, so the pump comes
from the step on rows of the transposed table (`ordinary_pumpAmong`, `sorted_pumpAmong`).
-/

noncomputable section

namespace SymPlGH.Paper.PumpNamed

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

section General

variable {C K : Type} [Fintype C] [Field K] (ι : K →+* ℂ)

/-- `G_k = conj(B_k)ᵀ B_k` for `B_k = F^{∘k}`, `F = ι ∘ t`. -/
def colGram (t : Matrix C C K) (k : ℕ) : Matrix C C ℂ :=
  Matrix.of fun x y => ∑ a, conj (ι (t a x) ^ k) * ι (t a y) ^ k

/-- `Q_k = G_k ∘ conj(G_k)`, a real matrix. -/
def colPump (t : Matrix C C K) (k : ℕ) : Matrix C C ℝ :=
  Matrix.of fun x y => Complex.normSq (colGram ι t k x y)

theorem colGram_posSemidef (t : Matrix C C K) (k : ℕ) : (colGram ι t k).PosSemidef := by
  have e : colGram ι t k = (Matrix.of fun a x => ι (t a x) ^ k)ᴴ * Matrix.of fun a x => ι (t a x) ^ k := by
    ext x y
    simp [colGram, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [e]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem colGram_eq (t : Matrix C C K) (k : ℕ) :
    colGram ι t k = (gram fun x y => ι (tᵀ x y) ^ k)ᵀ := by
  ext x y
  simp only [colGram, gram, cdot, Matrix.of_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem colPump_eq (t : Matrix C C K) (k : ℕ) : colPump ι t k = pumpCandidate ι tᵀ k := by
  ext x y
  simp only [colPump, pumpCandidate, schur, Matrix.of_apply, colGram_eq, Matrix.transpose_apply]
  rw [gram_swap, Complex.normSq_conj]

variable {Ex : Set (Matrix C C K)}

theorem realizedBy_transpose (hT : ∀ t ∈ Ex, tᵀ ∈ Ex) {D : Matrix C C ℂ} (hD : RealizedBy ι Ex D) :
    RealizedBy ι Ex Dᵀ := by
  obtain ⟨u, hu, c, rfl⟩ := hD
  exact ⟨uᵀ, hT u hu, c, by ext x y; rfl⟩

theorem not_torsion_transpose {t : Matrix C C K}
    (bad : ¬ HasTorsionRatios (fun p : C × C => t p.1 p.2)) :
    ¬ HasTorsionRatios (fun p : C × C => tᵀ p.1 p.2) := by
  intro h
  apply bad
  rintro ⟨a, b⟩ ⟨a', b'⟩ h1 h2
  exact h (b, a) (b', a') h1 h2

/-- **The column pump from the row pump of the transposed table.** -/
theorem columnPump_of_pumpAmong [DecidableEq C] (hT : ∀ t ∈ Ex, tᵀ ∈ Ex) (hP : PowClosed ι Ex)
    (hG : ConjGramClosed ι Ex) {t : Matrix C C K} (ht : t ∈ Ex) {n : ℕ}
    (h : PumpAmong ι Ex tᵀ n) :
    ∃ k, 0 < k ∧ k ≤ n ∧ IsPump (colPump ι t k) ∧ RealizedBy ι Ex ((colPump ι t k).map (↑)) ∧
      (colGram ι t k).PosSemidef ∧ RealizedBy ι Ex (colGram ι t k) := by
  obtain ⟨k, hk, hkn, hpump, hreal, -⟩ := h
  refine ⟨k, hk, hkn, by rw [colPump_eq]; exact hpump, by rw [colPump_eq]; exact hreal,
    colGram_posSemidef ι t k, ?_⟩
  rw [colGram_eq]
  exact realizedBy_transpose ι hT (realizedBy_gram_pow (ι := ι) (Ex := Ex) hP hG (hT t ht) hk)

/-- **The second form of the pump** among the tables `Ex`: a pump `P`, a nonzero complex multiple
of a table of `Ex`, which is a nonzero multiple of `F ∘ F̄` for a table `F` of `Ex` that is a
complex multiple of a positive semidefinite matrix. -/
def SecondFormPump [DecidableEq C] (Ex : Set (Matrix C C K)) : Prop :=
  ∃ P : Matrix C C ℝ, IsPump P ∧ RealizedBy ι Ex (P.map (↑)) ∧
    ∃ F ∈ Ex, (∃ (c : ℂ) (N : Matrix C C ℂ), N.PosSemidef ∧ F.map ι = c • N) ∧
      ∃ κ : ℂ, κ ≠ 0 ∧ P.map (↑) = κ • Matrix.of fun x y => ι (F x y) * conj (ι (F x y))

theorem secondFormPump_of_column [DecidableEq C] {t : Matrix C C K} {k : ℕ}
    (hpump : IsPump (colPump ι t k)) (hreal : RealizedBy ι Ex ((colPump ι t k).map (↑)))
    (hG : RealizedBy ι Ex (colGram ι t k)) : SecondFormPump ι Ex := by
  obtain ⟨u, hu, c, hc⟩ := hG
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hzero : colPump ι t k = 0 := by
      ext x y
      simp only [colPump, Matrix.of_apply, hc, zero_smul, Matrix.zero_apply, map_zero]
    exact SymPlGH.Paper.PumpNeutral.isPump_ne_zero hpump hzero
  refine ⟨colPump ι t k, hpump, hreal, u, hu, ⟨c⁻¹, colGram ι t k, colGram_posSemidef ι t k, ?_⟩,
    (Complex.normSq c : ℂ), Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hc0).ne', ?_⟩
  · rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · ext x y
    simp only [colPump, Matrix.map_apply, Matrix.of_apply, hc, Matrix.smul_apply, smul_eq_mul,
      Complex.normSq_mul, Complex.ofReal_mul, ← Complex.mul_conj]

end General

section Transpose

theorem degree_reflected {a : ℕ} {V E : Type} [Fintype E] (G : MultiGraph (Fin a ⊕ V) E)
    (i : Fin a) : (reflectedBoundaryGraph G).degree (.inl i) = G.degree (.inl (Fin.rev i)) := by
  classical
  have e : ∀ w, ((Fin.revPerm (n := a)).sumCongr (Equiv.refl V)) w = Sum.inl i ↔
      w = Sum.inl (Fin.rev i) := by
    intro w
    rcases w with j | v
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq, Fin.revPerm_apply]
      constructor
      · intro h; rw [← h, Fin.rev_rev]
      · intro h; rw [h, Fin.rev_rev]
    · simp
  simp only [MultiGraph.degree, reflectedBoundaryGraph, MultiGraph.reindex, Equiv.refl_symm,
    Equiv.refl_apply, e]
  congr 1 <;> exact Finset.card_bij (fun x _ => x) (by simp) (by simp) (by simp)

theorem connected_reflected {a : ℕ} {V E : Type} [Fintype V] (G : MultiGraph (Fin a ⊕ V) E)
    (hG : GraphConnected G) : GraphConnected (reflectedBoundaryGraph G) := by
  let σ := (Fin.revPerm (n := a)).sumCongr (Equiv.refl V)
  have step : ∀ u v, SymPlGH.Algorithm.Pfaffian.EndpointStep G.src G.dst u v →
      SymPlGH.Algorithm.Pfaffian.EndpointStep (reflectedBoundaryGraph G).src
        (reflectedBoundaryGraph G).dst (σ u) (σ v) := by
    rintro u v ⟨e, hs, hd⟩
    exact ⟨e, by simp [reflectedBoundaryGraph, MultiGraph.reindex, σ, hs],
      by simp [reflectedBoundaryGraph, MultiGraph.reindex, σ, hd]⟩
  have lift : ∀ u v, Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep G.src G.dst) u v →
      Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep (reflectedBoundaryGraph G).src
        (reflectedBoundaryGraph G).dst) (σ u) (σ v) := by
    intro u v h
    induction h with
    | rel u v h => exact Relation.EqvGen.rel _ _ (step u v h)
    | refl u => exact Relation.EqvGen.refl _
    | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans u v w _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  intro u v
  have := lift (σ.symm u) (σ.symm v) (hG _ _)
  simpa using this

variable {q : ℕ} {K : Type} [Field K]

/-- The exact tables of the ordinary mode are closed under the exchange of the two terminals. -/
theorem ordinary_transpose_mem (M : Matrix (Fin q) (Fin q) K) (h : ℕ) {t : Matrix (Fin q) (Fin q) K}
    (ht : t ∈ ordinaryExactTables M h) : tᵀ ∈ ordinaryExactTables M h := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, conn, deg, rfl⟩ := ht
  refine ⟨V, E, inferInstance, inferInstance, reflectedBoundaryGraph G, ⟨D.reflectBoundary⟩,
    connected_reflected G conn, fun i => by rw [degree_reflected, deg], ?_⟩
  ext x y
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [reflectedBoundaryGraph, boundaryGraphValue_reindex_ports]
  congr 1
  funext i
  fin_cases i <;> rfl

variable {l r : ℕ}

/-- The exact tables of the sorted mode are closed under the exchange of the two terminals. -/
theorem sorted_transpose_mem (B : Matrix (Fin l) (Fin r) K) (h : ℕ) {t : Matrix (Fin l) (Fin l) K}
    (ht : t ∈ sortedExactTables B h) : tᵀ ∈ sortedExactTables B h := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, conn, deg, sort, rfl⟩ := ht
  refine ⟨V, E, inferInstance, inferInstance, reflectedBoundaryGraph G, ⟨D.reflectBoundary⟩,
    connected_reflected G conn, fun i => by rw [degree_reflected, deg], sort, ?_⟩
  ext x y
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [typedBoundaryGraphValue_portMap G (reflectedBoundaryGraph G) (Fin.revPerm (n := 2))
    Fin.rev_surjective (fun _ => rfl) (fun _ => rfl)]
  congr 1
  funext i
  fin_cases i <;> rfl

end Transpose

/-- **Theorem 26.7(i), the named pump**, for a sheet: every exact table with a ratio of infinite
order has some `k ≤ m` (`m` the order of the Hadamard factor) for which `Q_k` is a pump, a
complex multiple of a two-terminal value, and `G_k` is positive semidefinite and a complex
multiple of a two-terminal value. -/
def _root_.SymPlGH.Assembly.EdgeProblem.ColumnPumps : (S : EdgeProblem) → S.IsSheet → Prop
  | .ordinary (q := q) P, h =>
      ∀ t ∈ ordinaryExactTables (Matrix.of P.interaction.table)
          ((EdgeProblem.ordinary P).sheetPeriod h),
        ¬ HasTorsionRatios (fun p : Fin q × Fin q => t p.1 p.2) →
        ∃ k, 0 < k ∧ k ≤ (Classical.choice h).order ∧
          IsPump (colPump P.field.complexEmbedding t k) ∧
          RealizedBy P.field.complexEmbedding (ordinaryExactTables (Matrix.of P.interaction.table)
            ((EdgeProblem.ordinary P).sheetPeriod h)) ((colPump P.field.complexEmbedding t k).map (↑)) ∧
          (colGram P.field.complexEmbedding t k).PosSemidef ∧
          RealizedBy P.field.complexEmbedding (ordinaryExactTables (Matrix.of P.interaction.table)
            ((EdgeProblem.ordinary P).sheetPeriod h)) (colGram P.field.complexEmbedding t k)
  | .sorted (l := l) F B, h =>
      ∀ t ∈ sortedExactTables (Matrix.of B) ((EdgeProblem.sorted F B).sheetPeriod h),
        ¬ HasTorsionRatios (fun p : Fin l × Fin l => t p.1 p.2) →
        ∃ k, 0 < k ∧ k ≤ (Classical.choice h).order ∧
          IsPump (colPump F.complexEmbedding t k) ∧
          RealizedBy F.complexEmbedding (sortedExactTables (Matrix.of B)
            ((EdgeProblem.sorted F B).sheetPeriod h)) ((colPump F.complexEmbedding t k).map (↑)) ∧
          (colGram F.complexEmbedding t k).PosSemidef ∧
          RealizedBy F.complexEmbedding (sortedExactTables (Matrix.of B)
            ((EdgeProblem.sorted F B).sheetPeriod h)) (colGram F.complexEmbedding t k)

/-- **Theorem 26.7(i).** If every one-terminal value at a neutral terminal is torsion, every
two-terminal value that is not torsion names a pump `Q_k`, `k ≤ m`. -/
theorem _root_.SymPlGH.Assembly.EdgeProblem.columnPump_of_not_torsion (S : EdgeProblem)
    (h : S.IsSheet) (neutral : S.NeutralUnaryTest h) : S.ColumnPumps h := by
  have unary := S.unaryTest_of_neutralUnaryTest h neutral
  cases S with
  | ordinary P =>
    intro t ht bad
    let L := Classical.choice h
    have hU := ordinary_rowColTest L unary
    have hT : ∀ s ∈ ordinaryExactTables (Matrix.of P.interaction.table) L.period,
        sᵀ ∈ ordinaryExactTables (Matrix.of P.interaction.table) L.period :=
      fun s hs => ordinary_transpose_mem _ _ hs
    exact columnPump_of_pumpAmong _ hT (ordinary_powClosed L) (ordinary_conjGramClosed L) ht
      (ordinary_pumpAmong L hU (hT t ht) (not_torsion_transpose bad))
  | sorted F B =>
    intro t ht bad
    let P := Classical.choice h
    have hU := sorted_rowColTest P unary
    have hT : ∀ s ∈ sortedExactTables (Matrix.of B) P.period,
        sᵀ ∈ sortedExactTables (Matrix.of B) P.period :=
      fun s hs => sorted_transpose_mem _ _ hs
    exact columnPump_of_pumpAmong _ hT (sorted_powClosed P) (sorted_conjGramClosed P) ht
      (sorted_pumpAmong P hU (hT t ht) (not_torsion_transpose bad))

/-- The second form of the pump for a sheet, among its exact tables. -/
def _root_.SymPlGH.Assembly.EdgeProblem.SecondFormPumpOf : (S : EdgeProblem) → S.IsSheet → Prop
  | .ordinary P, h => SecondFormPump P.field.complexEmbedding
      (ordinaryExactTables (Matrix.of P.interaction.table) ((EdgeProblem.ordinary P).sheetPeriod h))
  | .sorted F B, h => SecondFormPump F.complexEmbedding
      (sortedExactTables (Matrix.of B) ((EdgeProblem.sorted F B).sheetPeriod h))

/-- **Theorem 26.7(ii).** If every one-terminal value at a neutral terminal is torsion and the
matrix has infinite type, it has a pump; and it has one that is a nonzero multiple of `F ∘ F̄`
for a two-terminal value `F` which is a complex multiple of a positive semidefinite matrix. -/
theorem _root_.SymPlGH.Assembly.EdgeProblem.secondFormPump_of_infinite (S : EdgeProblem)
    (h : S.IsSheet) (neutral : S.NeutralUnaryTest h) (infinite : ¬ S.FRT) :
    S.SecondFormPumpOf h := by
  have hcol := S.columnPump_of_not_torsion h neutral
  rw [S.frt_iff_exactFlat_isSheet h] at infinite
  cases S with
  | ordinary P =>
    change ¬ OrdinaryExactFlat _ _ at infinite
    simp only [OrdinaryExactFlat, not_forall] at infinite
    obtain ⟨t, ht, bad⟩ := infinite
    obtain ⟨k, -, -, hpump, hreal, -, hG⟩ := hcol t ht bad
    exact secondFormPump_of_column _ hpump hreal hG
  | sorted F B =>
    change ¬ SortedExactFlat _ _ at infinite
    simp only [SortedExactFlat, not_forall] at infinite
    obtain ⟨t, ht, bad⟩ := infinite
    obtain ⟨k, -, -, hpump, hreal, -, hG⟩ := hcol t ht bad
    exact secondFormPump_of_column _ hpump hreal hG

end SymPlGH.Paper.PumpNamed
