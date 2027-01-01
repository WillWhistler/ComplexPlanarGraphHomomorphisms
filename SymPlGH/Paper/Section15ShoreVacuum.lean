module

public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuumProducers
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell

/-!
# Lemma 15.16(b): the projection `P₀` of the fine classes of a side

At the matrices of the shores of a support pair, with one fine family and its two maximal codes
(`FineCodeData`), the fine classes of each side carry a vacuum (`ShoreSide.Vacuum`): the projection
`P₀` onto the vacuum atom of the maximal code, with `s > 0` the number of its atoms. It is realisable
(actual at the chart of the fine strand), it fixes the unit `𝟙`, and for the product `μ = copyᴴ` of
the label wire of the fine classes

  `μ (P₀ ⊗ 1) μ^* = 1/s`,  `μ (P₀ ⊗ P₀) μ^* = P₀/s`.

* `shoreVacuum_of`: for every choice of the matrices of the shores and of the fine code data, both
  sides have such a vacuum;
* `lemma_15_12_b`: **Lemma 15.16(b)**: at every support pair of a cyclic datum of finite type the
  matrices of the shores and the fine code data exist, so both sides have such a vacuum.

Paper: Lemma 15.16(b).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}

/-- **The vacuum of the fine classes of both sides** at given matrices of the shores and fine code data: on each side
a realisable projection `P₀` (the vacuum projection of the fine strand, actual at its chart) fixing the unit, with
`s > 0` (the number of atoms of the maximal code) and `μ (P₀ ⊗ 1) μ^* = 1/s`, `μ (P₀ ⊗ P₀) μ^* = P₀/s`, natural for
the codes and passed by the passages of the side (`ShoreSide.Vacuum`). -/
theorem shoreVacuum_of {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
    [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
    (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left) :
    (∃ ν : M.leftSide.Vacuum, ν.P₀ = d.vacuumProj false ∧ ν.s = d.s false ∧
      d.vacuumProj false ∈ M.X.palette.currentCodeMapBank (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) 0 0
        (d.F.chart false) (d.F.chart false)) ∧
    (∃ ν : M.rightSide.Vacuum, ν.P₀ = d.vacuumProj true ∧ ν.s = d.s true ∧
      d.vacuumProj true ∈ M.X.palette.currentCodeMapBank (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) 0 0
        (d.F.chart true) (d.F.chart true)) :=
  ⟨⟨M.leftVacuum d, rfl, rfl, M.vacuumProj_actual_at d false⟩,
    ⟨M.rightVacuum d, rfl, rfl, M.vacuumProj_actual_at d true⟩⟩

/-- **Lemma 15.16(b)**: at every support pair of a cyclic datum of finite type with conjugation roots, and every
pair of charts of the support pair, there are matrices of the shores and fine code data at which the fine classes of
each side, with their label wire adjoined, have a realisable projection `P₀` fixing the unit and a number `s > 0` with
`μ (P₀ ⊗ 1) μ^* = 1/s` and `μ (P₀ ⊗ P₀) μ^* = P₀/s`. -/
theorem lemma_15_12_b (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (roots : D.ConjugationRoots) (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) :
    ∃ (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left),
      (∃ ν : M.leftSide.Vacuum, ν.P₀ = d.vacuumProj false ∧ ν.s = d.s false ∧
        d.vacuumProj false ∈ M.X.palette.currentCodeMapBank (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) 0 0
          (d.F.chart false) (d.F.chart false)) ∧
      (∃ ν : M.rightSide.Vacuum, ν.P₀ = d.vacuumProj true ∧ ν.s = d.s true ∧
        d.vacuumProj true ∈ M.X.palette.currentCodeMapBank (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) 0 0
          (d.F.chart true) (d.F.chart true)) := by
  obtain ⟨⟨conj, keep⟩, sqrts⟩ := roots.lower
  obtain ⟨M⟩ := pair.nonempty_shoreMatrices C finite charts conj keep sqrts
  obtain ⟨d⟩ := M.X.nonempty_fineCodeData charts.right charts.rightForm charts.left charts.leftForm
  exact ⟨M, d, shoreVacuum_of M d⟩

end SymPlGH.Paper.Section15
