module

public import SymPlGH.Paper.Section15ShoreVacuum
public import SymPlGH.Decision.Even.Exist.Replica

/-!
# Lemmas 15.16 and 15.17 for every cyclic datum of finite type

A cyclic datum of finite type has a presentation of the same weighted matrix (the same entries, the same normalized
source, the same fields of the two sides with their grades, the same tag period and framed orders) over a field with a
conjugation and the square roots, again of finite type (`exists_rootsPresentation`, the replica of degree one). The
statements at the support pairs and at the cells, which read their matrices in the field of the presentation, are
taken at this presentation.

* `RootsPresentationOf`: the presentation `(D', C')` presents the same weighted matrix as `(D, C)`;
* `exists_rootsPresentation`: such a presentation with a conjugation and the square roots, of finite type, exists;
* `lemma_15_12_b_finiteType`: **Lemma 15.16(b)** for every cyclic datum of finite type, with no condition on its
  field.

Paper: Lemma 15.16(b), Lemma 15.17 (`Let whm have finite type`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.ReplicaDatum
  FramedCyclicPresentation

/-- **A presentation of the same weighted matrix**: the entries, the normalized source and the fields of the two sides
of `(D', C')` (of order `q ^ 1`) are those of `(D, C)`, with the same grades, tag period and framed orders. -/
def RootsPresentationOf {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
    {period : ℕ} (C : FramedCyclicPresentation D period) {P' : Presentation (q ^ 1) (q ^ 1)} {R' : ResiduePalette P'}
    (D' : FramedProductData P' R') (C' : FramedCyclicPresentation D' period) : Prop :=
  (∀ x y, P'.field.complexEmbedding (D'.presentation.block x y) =
    ∏ i, P.field.complexEmbedding (D.presentation.block (digits q 1 x i) (digits q 1 y i))) ∧
  (∀ x y, C'.field.complexEmbedding
      (((D'.presentation.coefficientExtend C'.embed.toRingHom).edgeScaled C'.root⁻¹).block x y) =
    ∏ i, C.field.complexEmbedding
      (((D.presentation.coefficientExtend C.embed.toRingHom).edgeScaled C.root⁻¹).block
        (digits q 1 x i) (digits q 1 y i))) ∧
  (∀ μ, ∃ ν, D.residuePalette.left_grade ν = D'.residuePalette.left_grade μ ∧
    ∀ x, P'.field.complexEmbedding (D'.presentation.leftFields.get μ x) =
      ∏ i, P.field.complexEmbedding (D.presentation.leftFields.get ν (digits q 1 x i))) ∧
  (∀ ν, ∃ μ, D'.residuePalette.left_grade μ = D.residuePalette.left_grade ν ∧
    ∀ x, P'.field.complexEmbedding (D'.presentation.leftFields.get μ x) =
      ∏ i, P.field.complexEmbedding (D.presentation.leftFields.get ν (digits q 1 x i))) ∧
  (∀ μ, ∃ ν, D.residuePalette.right_grade ν = D'.residuePalette.right_grade μ ∧
    ∀ y, P'.field.complexEmbedding (D'.presentation.rightFields.get μ y) =
      ∏ i, P.field.complexEmbedding (D.presentation.rightFields.get ν (digits q 1 y i))) ∧
  (∀ ν, ∃ μ, D'.residuePalette.right_grade μ = D.residuePalette.right_grade ν ∧
    ∀ y, P'.field.complexEmbedding (D'.presentation.rightFields.get μ y) =
      ∏ i, P.field.complexEmbedding (D.presentation.rightFields.get ν (digits q 1 y i))) ∧
  C'.tagPeriod = C.tagPeriod ∧
  D'.leftFramedOrder = D.leftFramedOrder ∧ D'.rightFramedOrder = D.rightFramedOrder

/-- A cyclic datum has at least one colour: its root `√q` is nonzero. -/
theorem colours_pos_of_cyclic {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {frame : FramedProductData P R} {period : ℕ} (C : FramedCyclicPresentation frame period) : 0 < q := by
  rcases Nat.eq_zero_or_pos q with zero | positive
  · exfalso
    have read := C.readRoot
    have vanish : ((Real.sqrt (q : ℝ) : ℝ) : ℂ) = 0 := by
      rw [zero, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero]
    rw [vanish] at read
    exact C.rootNonzero ((map_eq_zero _).mp read)
  · exact positive

/-- **Every cyclic datum of finite type is presented, with the same weighted matrix, over a field with a conjugation
and the square roots, with finite type.** -/
theorem exists_rootsPresentation {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} (C : FramedCyclicPresentation D period) (raw : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period),
      D'.ConjugationRoots ∧ C'.HasFiniteRawType ∧ RootsPresentationOf D C D' C' := by
  obtain ⟨P', R', D', C', roots, raw', -, block, source, left₁, left₂, right₁, right₂, tag, lo, ro, -, -, -⟩ :=
    SymPlGH.Decision.Even.Exist.exists_replicaBanks C raw (colours_pos_of_cyclic C) 1 Nat.one_pos
  exact ⟨P', R', D', C', roots, raw', block, source, left₁, left₂, right₁, right₂, tag, lo, ro⟩

/-- **Lemma 15.16(b)** for every cyclic datum of finite type: at the presentation of the same weighted matrix over a
field with a conjugation and the square roots (`exists_rootsPresentation`), which has finite type, at every support
pair and every pair of charts, both sides have a realisable projection `P₀` fixing the unit and a number `s > 0` with
`μ (P₀ ⊗ 1) μ^* = 1/s` and `μ (P₀ ⊗ P₀) μ^* = P₀/s`. -/
theorem lemma_15_12_b_finiteType {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} (C : FramedCyclicPresentation D period) (raw : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period) (finite' : C'.HasFiniteRawType),
      RootsPresentationOf D C D' C' ∧
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D' period)) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport]
        (charts : DoubleHadamardCharts D'.presentation pair.rightSupport pair.leftSupport),
      ∃ (M : pair.ShoreMatrices C' finite' charts) (d : FineCodeData M.X charts.right charts.left),
        (∃ ν : M.leftSide.Vacuum, ν.P₀ = d.vacuumProj false ∧ ν.s = d.s false ∧
          d.vacuumProj false ∈ M.X.palette.currentCodeMapBank (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) 0 0
            (d.F.chart false) (d.F.chart false)) ∧
        (∃ ν : M.rightSide.Vacuum, ν.P₀ = d.vacuumProj true ∧ ν.s = d.s true ∧
          d.vacuumProj true ∈ M.X.palette.currentCodeMapBank (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) 0 0
            (d.F.chart true) (d.F.chart true)) := by
  obtain ⟨P', R', D', C', roots, raw', same⟩ := exists_rootsPresentation C raw
  exact ⟨P', R', D', C', raw', same, fun pair _ _ charts => lemma_15_12_b C' raw' roots pair charts⟩

end SymPlGH.Paper.Section15
