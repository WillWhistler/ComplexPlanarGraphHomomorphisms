module

public import SymPlGH.FiniteType.ReturnSorted
public import SymPlGH.FiniteType.ReturnExtract
public import SymPlGH.Decision.Arithmetic.Torsion

@[expose] public section

attribute [local simp] Function.swap

/-!
# A pump from one nonflat table of a sheet

The pump extraction of Section 26 in both modes, on the connected tables at
two distinct cofacial marks of the chosen shore, both of degree exactly
the full period `h` (`ordinaryExactTables`, `sortedExactTables`; the row
shore in sorted mode). The bound `q` of the text is the order of the
core, the number of twin classes of the chosen shore; the tables are
constant on twin classes (`ordinary_exact_twinConstant`,
`sorted_exact_twinConstant`), so the count runs over classes.

* `ordinary_powClosed`, `sorted_powClosed`: positive entrywise powers,
  by parallel copies, are exact tables up to a scalar after the reset
  of Lemma 7.5 (`ordinaryConnect`, `sortedConnect`).
* `ordinary_conjGramClosed`, `sorted_conjGramClosed`: the complex Gram
  `t t^*`. The conjugate table is the same graph with `h - 1` parallel
  copies of each edge (`ordinary_conj`, `sorted_conj`); its second mark
  is joined to the second mark of `t` (the seam join, which makes the
  joined vertex an inner vertex of the chosen shore with the empty
  placement), and the reset restores degree `h` at both ends.
* `ordinary_pumpAmong`, `sorted_pumpAmong`: The pump extraction of Section 26. If the caps of
  the exact tables are flat (`RowColTest`, the actual neutral unaries
  of the proof), every nonflat exact table has a candidate `P_k`,
  `1 ≤ k ≤ q`, which is an actual pump.
* `ordinary_extractAlternative`, `sorted_extractAlternative`: the finite
  alternative of Section 26 with no unary hypothesis, at `e = T(b)`
  (`torsionExp b`) when the complex images of the edge entries lie in a
  subfield of `ℂ` of degree at most `b` over `ℚ`.
* `EdgeProblem.PumpAmongCandidates`, `EdgeProblem.pump_among_candidates`:
  The pump extraction of Section 26 for a sheet under the unary test of Theorem 26.1;
  `EdgeProblem.neutralReturn_of_nonflat`: a nonflat exact table gives an
  actual neutral return; `EdgeProblem.ExtractAlternatives`: the finite
  alternative for every nonflat exact table of a sheet.
-/

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.Decision.Arithmetic
open scoped BigOperators ComplexConjugate

section Field

variable {K : Type} [Field K] (ι : K →+* ℂ) (F : IntermediateField ℚ ℂ)

/-- An exponent `T(b)` kills the torsion ratio of two numbers of a
subfield of `ℂ` of degree at most `b` (Section 40). -/
theorem pow_torsionExp_div_eq_one [FiniteDimensional ℚ F] {b : ℕ}
    (hb : Module.finrank ℚ F ≤ b) {u v : ℂ} (hu : u ∈ F) (hv : v ∈ F)
    (h : IsOfFinOrder (u / v)) : (u / v) ^ torsionExp b = 1 := by
  let z : F := ⟨u / v, F.div_mem hu hv⟩
  have hz : IsOfFinOrder z := by
    obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext (by simpa [z] using hp)⟩
  have h1 := congrArg Subtype.val (pow_torsionExp_eq_one hb hz)
  simpa [z] using h1

/-- A graph value lies in every subfield of `ℂ` containing the complex
images of the edge entries. -/
theorem boundaryGraphValue_mem {I V E C : Type} [Fintype V] [Fintype E] [Fintype C]
    (G : MultiGraph (I ⊕ V) E) (M : Matrix C C K) (hM : ∀ a b, ι (M a b) ∈ F) (p : I → C) :
    ι (boundaryGraphValue G (fun _ => M) (fun _ => 1) p) ∈ F := by
  unfold boundaryGraphValue
  rw [map_sum]
  refine sum_mem fun colour _ => ?_
  rw [map_mul, map_prod, map_prod]
  refine mul_mem (prod_mem fun v _ => ?_) (prod_mem fun e _ => hM _ _)
  rw [map_one]
  exact one_mem F

/-- A typed graph value lies in every subfield of `ℂ` containing the
complex images of the entries of the edge tables. -/
theorem typedBoundaryGraphValue_mem {I V E C S : Type} [Fintype I] [Fintype V] [Fintype E]
    [Fintype C] (G : MultiGraph (I ⊕ V) E) (W : E → Matrix C C K)
    (hW : ∀ e a b, ι (W e a b) ∈ F) (tag : C → S) (sort : I ⊕ V → S) (p : I → C) :
    ι (typedBoundaryGraphValue G W tag sort p) ∈ F := by
  classical
  rw [typedBoundaryGraphValue_eq_taggedSum, map_sum]
  refine sum_mem fun f _ => ?_
  rw [map_mul, map_prod, map_prod]
  refine mul_mem (prod_mem fun i _ => ?_) (prod_mem fun e _ => hW _ _ _)
  split_ifs
  · rw [map_one]; exact one_mem F
  · rw [map_zero]; exact zero_mem F

/-- The entries of the doubled table of a rectangular edge. -/
theorem doubleTable_mem {L R : Type} (B : Matrix L R K) (hB : ∀ x y, ι (B x y) ∈ F) :
    ∀ a b, ι (doubleTable B a b) ∈ F := by
  rintro (x | y) (x' | y')
  · simp only [doubleTable, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, map_zero]
    exact zero_mem F
  · simp only [doubleTable, Matrix.fromBlocks_apply₁₂]
    exact hB x y'
  · simp only [doubleTable, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply]
    exact hB x' y
  · simp only [doubleTable, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, map_zero]
    exact zero_mem F

end Field

section Ordinary

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **Parallel copies, ordinary mode** (Section 26): a positive entrywise power of an exact table is an exact
table up to a scalar, after the reset. -/
theorem ordinary_powClosed : PowClosed ι (ordinaryExactTables M L.period) := by
  intro t ht k hk
  obtain ⟨f, hf, htf⟩ := ordinary_exact_mem ht
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hp := pow_mem_orderedBoundaryGraphValues_two _ hf j
  have tw := ordinary_exact_twinConstant L ht
  have key := ordinaryConnect L _ hp (by
    intro x x' y y' hx hy
    have e := tw x x' y y' hx hy
    simp only [Matrix.of_apply] at e ⊢
    rw [map_pow, map_pow, ← htf, ← htf, e])
  convert key using 1
  ext x y
  simp only [Matrix.of_apply, map_pow, htf]

/-- **The complex Gram, ordinary mode** (Section 26):
`t t^*` is an exact table up to a scalar. The conjugate copy is the
conjugate bundle of `ordinary_conj`, joined at the second marks by the
seam join, then reset. -/
theorem ordinary_conjGramClosed : ConjGramClosed ι (ordinaryExactTables M L.period) := by
  intro t ht
  obtain ⟨f, hf, htf⟩ := ordinary_exact_mem ht
  obtain ⟨g, hg, s, hs, hconj⟩ := ordinary_conj L hf
  have hc := ordinaryBoundaryGraphValues_joinSeam (a := 1) (b := 1) (c := 1)
    ({M} : Set (Matrix (Fin q) (Fin q) K)) hf hg
  have hval : ∀ x y, boundarySeamContraction (a := 1) (b := 1) (c := 1) f g ![x, y] =
      ∑ z, f ![x, z] * g ![y, z] := by
    intro x y
    simp only [boundarySeamContraction, vec_two_eq, vec_two_eq']
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin q)) _ _ fun z => rfl
  have hgv : ∀ y z, ι (g ![y, z]) = s⁻¹ * conj (ι (t y z)) := by
    intro y z
    rw [htf, hconj, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  have himg : ∀ x y, ι (boundarySeamContraction (a := 1) (b := 1) (c := 1) f g ![x, y]) =
      s⁻¹ * ∑ z, ι (t x z) * conj (ι (t y z)) := by
    intro x y
    rw [hval, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, hgv, ← htf]
    ring
  have tw := ordinary_exact_twinConstant L ht
  have key := ordinaryConnect L _ hc (by
    intro x x' y y' hx hy
    simp only [Matrix.of_apply, himg]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    have e1 := tw x x' z z hx rfl
    have e2 := tw y y' z z hy rfl
    simp only [Matrix.of_apply] at e1 e2
    rw [e1, e2])
  have e : (Matrix.of fun x y => ∑ z, ι (t x z) * conj (ι (t y z))) =
      s • Matrix.of fun x y =>
        ι (boundarySeamContraction (a := 1) (b := 1) (c := 1) f g ![x, y]) := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [himg, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  rw [e]
  exact realizedBy_smul key s

/-- **The pump extraction of Section 26, ordinary mode.** If the caps of the exact tables are
flat, every exact table `t` with a ratio of infinite order has a
candidate `P_k = G_k ∘ Ḡ_k`, `1 ≤ k ≤ q` (`q` the order of the core),
which is an actual pump. -/
theorem ordinary_pumpAmong (hU : RowColTest (ordinaryExactTables M L.period))
    {t : Matrix (Fin q) (Fin q) K} (ht : t ∈ ordinaryExactTables M L.period)
    (bad : ¬ HasTorsionRatios (fun p : Fin q × Fin q => t p.1 p.2)) :
    PumpAmong ι (ordinaryExactTables M L.period) t L.order := by
  have h := pumpCandidate_of_nonflat L.rowClass hU (ordinary_powClosed L)
    (ordinary_conjGramClosed L) (ordinary_schurClosed L) ht (fun x x' y y' hx hy => by
      have e := ordinary_exact_twinConstant L ht x x' y y' hx hy
      simpa only [Matrix.of_apply] using e) bad
  rwa [Fintype.card_fin] at h

/-- The entries of an exact table lie in every subfield of `ℂ` containing
the complex images of the edge entries. -/
theorem ordinary_exact_mem_field (F : IntermediateField ℚ ℂ) (hF : ∀ a b, ι (M a b) ∈ F)
    {h : ℕ} {t : Matrix (Fin q) (Fin q) K} (ht : t ∈ ordinaryExactTables M h) (x y : Fin q) :
    ι (t x y) ∈ F := by
  obtain ⟨V, E, _, _, G, -, -, -, rfl⟩ := ht
  exact boundaryGraphValue_mem ι F G M hF _

/-- **The finite alternative of Section 26, ordinary mode.** Let the
complex images of the edge entries lie in a subfield of `ℂ` of degree at
most `b`. For every exact table `t` with a ratio of infinite order, one
of the squared row norms of the `X_k`, the row sums of the `G_k^{∘r}`
(`1 ≤ k, r ≤ q`) and the column sums of `A^{∘e}` and `A^{∘2e}`,
`e = T(b)`, fails to have torsion ratios, or some `P_k` is an actual
pump. -/
theorem ordinary_extractAlternative (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    {b : ℕ} (hb : Module.finrank ℚ F ≤ b) (hF : ∀ a b, ι (M a b) ∈ F)
    {t : Matrix (Fin q) (Fin q) K} (ht : t ∈ ordinaryExactTables M L.period)
    (bad : ¬ HasTorsionRatios (fun p : Fin q × Fin q => t p.1 p.2)) :
    ExtractAlternative ι (ordinaryExactTables M L.period) t (torsionExp b) L.order := by
  have h := extractAlternative_of_nonflat L.rowClass (ordinary_powClosed L)
    (ordinary_conjGramClosed L) (ordinary_schurClosed L) ht (fun x x' y y' hx hy => by
      have e := ordinary_exact_twinConstant L ht x x' y y' hx hy
      simpa only [Matrix.of_apply] using e) (torsionExp_pos b)
    (fun x z y _ _ hr => pow_torsionExp_div_eq_one F hb (ordinary_exact_mem_field F hF ht x y)
      (ordinary_exact_mem_field F hF ht z y) hr) bad
  rwa [Fintype.card_fin] at h

end Ordinary

section Sorted

variable {l r : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y))

/-- **Parallel copies, sorted mode**: a positive entrywise power of an
exact table at two row marks is an exact table up to a scalar. -/
theorem sorted_powClosed : PowClosed ι (sortedExactTables (Matrix.of B) P.period) := by
  intro t ht k hk
  obtain ⟨f, hf, htf⟩ := sorted_exact_mem ht
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hp := rowTensors_pow _ hf j
  have tw := sorted_exact_twinConstant P ht
  have key := sortedConnect P _ hp (by
    intro x x' y y' hx hy
    have e := tw x x' y y' hx hy
    simp only [Matrix.of_apply] at e ⊢
    rw [map_pow, map_pow, ← htf, ← htf, e])
  convert key using 1
  ext x y
  simp only [Matrix.of_apply, map_pow, htf]

/-- **The complex Gram, sorted mode**: `t t^*` is an exact table at two
row marks up to a scalar. The joined vertex is an inner vertex of the
row shore, so the seam sum runs over row colours. -/
theorem sorted_conjGramClosed : ConjGramClosed ι (sortedExactTables (Matrix.of B) P.period) := by
  intro t ht
  obtain ⟨f, hf, htf⟩ := sorted_exact_mem ht
  obtain ⟨g, hg, s, hs, hconj⟩ := sorted_conj P hf
  have hc := rowTensors_joinSeam (a := 1) (b := 1) (c := 1) (Matrix.of B) hf hg
  have hval : ∀ x y, boundarySeamContraction (a := 1) (b := 1) (c := 1) f g
      ![Sum.inl x, Sum.inl y] = ∑ z, f ![Sum.inl x, Sum.inl z] * g ![Sum.inl y, Sum.inl z] := by
    intro x y
    simp only [boundarySeamContraction, vec_two_eq, vec_two_eq']
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin l ⊕ Fin r)) _
      (fun w => f ![Sum.inl x, w] * g ![Sum.inl y, w]) fun z => rfl).trans ?_
    rw [Fintype.sum_sum_type]
    have hz : ∑ w : Fin r, f ![Sum.inl x, Sum.inr w] * g ![Sum.inl y, Sum.inr w] = 0 :=
      Finset.sum_eq_zero fun w _ => by
        rw [rowTensors_zero hf _ 1 w rfl, zero_mul]
    rw [hz, add_zero]
  have hgv : ∀ y z, ι (g ![Sum.inl y, Sum.inl z]) = s⁻¹ * conj (ι (t y z)) := by
    intro y z
    rw [htf, hconj, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  have himg : ∀ x y, ι (boundarySeamContraction (a := 1) (b := 1) (c := 1) f g
      ![Sum.inl x, Sum.inl y]) = s⁻¹ * ∑ z, ι (t x z) * conj (ι (t y z)) := by
    intro x y
    rw [hval, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, hgv, ← htf]
    ring
  have tw := sorted_exact_twinConstant P ht
  have key := sortedConnect P _ hc (by
    intro x x' y y' hx hy
    simp only [Matrix.of_apply, himg]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    have e1 := tw x x' z z hx rfl
    have e2 := tw y y' z z hy rfl
    simp only [Matrix.of_apply] at e1 e2
    rw [e1, e2])
  have e : (Matrix.of fun x y => ∑ z, ι (t x z) * conj (ι (t y z))) =
      s • Matrix.of fun x y => ι (boundarySeamContraction (a := 1) (b := 1) (c := 1) f g
        ![Sum.inl x, Sum.inl y]) := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [himg, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  rw [e]
  exact realizedBy_smul key s

/-- **The pump extraction of Section 26, sorted mode**, on the row shore: if the caps of the
exact tables are flat, every exact table `t` at two row marks with a
ratio of infinite order has a candidate `P_k`, `1 ≤ k ≤ q` (`q` the
order of the core), which is an actual pump. -/
theorem sorted_pumpAmong (hU : RowColTest (sortedExactTables (Matrix.of B) P.period))
    {t : Matrix (Fin l) (Fin l) K} (ht : t ∈ sortedExactTables (Matrix.of B) P.period)
    (bad : ¬ HasTorsionRatios (fun p : Fin l × Fin l => t p.1 p.2)) :
    PumpAmong ι (sortedExactTables (Matrix.of B) P.period) t P.order := by
  have h := pumpCandidate_of_nonflat P.rowClass hU (sorted_powClosed P)
    (sorted_conjGramClosed P) (sorted_schurClosed P) ht (fun x x' y y' hx hy => by
      have e := sorted_exact_twinConstant P ht x x' y y' hx hy
      simpa only [Matrix.of_apply] using e) bad
  rwa [Fintype.card_fin] at h

/-- The entries of an exact table at two row marks lie in every subfield
of `ℂ` containing the complex images of the edge entries. -/
theorem sorted_exact_mem_field (F : IntermediateField ℚ ℂ) (hF : ∀ a b, ι (B a b) ∈ F)
    {h : ℕ} {t : Matrix (Fin l) (Fin l) K} (ht : t ∈ sortedExactTables (Matrix.of B) h)
    (x y : Fin l) : ι (t x y) ∈ F := by
  obtain ⟨V, E, _, _, G, -, -, -, sort, rfl⟩ := ht
  exact typedBoundaryGraphValue_mem ι F G _ (fun _ => doubleTable_mem ι F (Matrix.of B) hF) _ _ _

/-- **The finite alternative of Section 26, sorted mode**, at
`e = T(b)` when the complex images of the edge entries lie in a subfield
of `ℂ` of degree at most `b`. -/
theorem sorted_extractAlternative (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    {b : ℕ} (hb : Module.finrank ℚ F ≤ b) (hF : ∀ a b, ι (B a b) ∈ F)
    {t : Matrix (Fin l) (Fin l) K} (ht : t ∈ sortedExactTables (Matrix.of B) P.period)
    (bad : ¬ HasTorsionRatios (fun p : Fin l × Fin l => t p.1 p.2)) :
    ExtractAlternative ι (sortedExactTables (Matrix.of B) P.period) t (torsionExp b)
      P.order := by
  have h := extractAlternative_of_nonflat P.rowClass (sorted_powClosed P)
    (sorted_conjGramClosed P) (sorted_schurClosed P) ht (fun x x' y y' hx hy => by
      have e := sorted_exact_twinConstant P ht x x' y y' hx hy
      simpa only [Matrix.of_apply] using e) (torsionExp_pos b)
    (fun x z y _ _ hr => pow_torsionExp_div_eq_one F hb (sorted_exact_mem_field F hF ht x y)
      (sorted_exact_mem_field F hF ht z y) hr) bad
  rwa [Fintype.card_fin] at h

end Sorted

end SymPlGH.FiniteType

namespace SymPlGH.Assembly

open SymPlGH.FiniteType SymPlGH

/-- **The pump extraction of Section 26 for a sheet**: every exact table of the sheet (two
distinct cofacial marks of the chosen shore, both of degree exactly the
full period, connected) with a ratio of infinite order has a candidate
`P_k = G_k ∘ Ḡ_k` with `1 ≤ k ≤ q`, `q` the order of the core, which is
an actual pump. -/
def EdgeProblem.PumpAmongCandidates : (S : EdgeProblem) → S.IsSheet → Prop
  | .ordinary (q := q) P, h =>
      ∀ t ∈ ordinaryExactTables (Matrix.of P.interaction.table)
          ((EdgeProblem.ordinary P).sheetPeriod h),
        ¬ HasTorsionRatios (fun p : Fin q × Fin q => t p.1 p.2) →
        PumpAmong P.field.complexEmbedding (ordinaryExactTables (Matrix.of P.interaction.table)
          ((EdgeProblem.ordinary P).sheetPeriod h)) t (Classical.choice h).order
  | .sorted (l := l) F B, h =>
      ∀ t ∈ sortedExactTables (Matrix.of B) ((EdgeProblem.sorted F B).sheetPeriod h),
        ¬ HasTorsionRatios (fun p : Fin l × Fin l => t p.1 p.2) →
        PumpAmong F.complexEmbedding (sortedExactTables (Matrix.of B)
          ((EdgeProblem.sorted F B).sheetPeriod h)) t (Classical.choice h).order

/-- **The finite alternative of Section 26 for a sheet** at the
exponent `e`: for every exact table with a ratio of infinite order, one
of the `q + q^2 + 2` listed unaries fails to have torsion ratios or one
of the `q` candidates is an actual pump. -/
def EdgeProblem.ExtractAlternatives : (S : EdgeProblem) → S.IsSheet → ℕ → Prop
  | .ordinary (q := q) P, h, e =>
      ∀ t ∈ ordinaryExactTables (Matrix.of P.interaction.table)
          ((EdgeProblem.ordinary P).sheetPeriod h),
        ¬ HasTorsionRatios (fun p : Fin q × Fin q => t p.1 p.2) →
        ExtractAlternative P.field.complexEmbedding (ordinaryExactTables
          (Matrix.of P.interaction.table) ((EdgeProblem.ordinary P).sheetPeriod h)) t e
          (Classical.choice h).order
  | .sorted (l := l) F B, h, e =>
      ∀ t ∈ sortedExactTables (Matrix.of B) ((EdgeProblem.sorted F B).sheetPeriod h),
        ¬ HasTorsionRatios (fun p : Fin l × Fin l => t p.1 p.2) →
        ExtractAlternative F.complexEmbedding (sortedExactTables (Matrix.of B)
          ((EdgeProblem.sorted F B).sheetPeriod h)) t e (Classical.choice h).order

/-- **The pump extraction of Section 26 for a sheet**, from the unary test of Theorem 26.1. -/
theorem EdgeProblem.pump_among_candidates (S : EdgeProblem) (h : S.IsSheet)
    (unary : S.UnaryTest) : S.PumpAmongCandidates h := by
  cases S with
  | ordinary P =>
    simp only [EdgeProblem.PumpAmongCandidates]
    intro t ht bad
    exact ordinary_pumpAmong (Classical.choice h)
      (ordinary_rowColTest (Classical.choice h) unary) ht bad
  | sorted F B =>
    simp only [EdgeProblem.PumpAmongCandidates]
    intro t ht bad
    exact sorted_pumpAmong (Classical.choice h)
      (sorted_rowColTest (Classical.choice h) unary) ht bad

/-- **An actual neutral return from one nonflat exact table** (Section 26): under the unary test, failure of exact
flatness gives an actual neutral return. By the criterion `frt_iff_exactFlat_isSheet` the
hypothesis is failure of FRT. -/
theorem EdgeProblem.neutralReturn_of_nonflat (S : EdgeProblem) (h : S.IsSheet)
    (unary : S.UnaryTest) (notFlat : ¬ S.ExactFlat (S.sheetPeriod h)) : S.NeutralReturn h := by
  have hp := S.pump_among_candidates h unary
  cases S with
  | ordinary P =>
    simp only [EdgeProblem.PumpAmongCandidates] at hp
    change ¬ OrdinaryExactFlat _ _ at notFlat
    simp only [OrdinaryExactFlat, not_forall] at notFlat
    obtain ⟨t, ht, bad⟩ := notFlat
    exact (hp t ht bad).actual_return
  | sorted F B =>
    simp only [EdgeProblem.PumpAmongCandidates] at hp
    change ¬ SortedExactFlat _ _ at notFlat
    simp only [SortedExactFlat, not_forall] at notFlat
    obtain ⟨t, ht, bad⟩ := notFlat
    exact (hp t ht bad).actual_return

end SymPlGH.Assembly
