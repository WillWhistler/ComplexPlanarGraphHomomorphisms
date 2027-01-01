module

public import SymPlGH.Evaluation.Odd.Fine.ExchangeAgreeMixed

@[expose] public section

attribute [local simp] Function.swap

/-!
# Two placed passages of a fine strand through the other strand agree on its vacuum (Section 15)

Lemma 15.16, at the word `P_0 D` of the
vacuum, Lemma 15.16.

* `FineCodeData.exchange_vacAgree_mixed`: **two placed passages of the strand `i` through the strand `j` have equal
  cuts `(1 ⊗ P_0) c (P_0 ⊗ 1)` by the vacuum of `i`**;
* `FineCodeData.doubleFineFourCycle_vacAgree`: the double fine compression `g` of the four-cycle and the host twist
  `τ` have equal cuts by the vacuum of `D_L`;
* `FineCodeData.mixedReverse_vacAgree`: the conjugate of the reverse compression and `R_0 = τ^*` have equal cuts by the
  vacuum of `D_R`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors MarkedRectangularOperator
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **Two placed passages of the strand `i` through the strand `j` have equal cuts by the vacuum of `i`** (Lemma 15.16
at the word `P_0 D`, `vacuumAgree_of_scaled`, with the column of ones of `j` as the common transparent state). -/
theorem exchange_vacAgree_mixed (i j : Bool) [Nonempty (FineProbeLabel S T j)]
    (E E' : NativeProbeExchange X.palette X.presentation.field.complexEmbedding (fun _ : Fin 1 => d.F.shore i)
      (fun _ : Fin 1 => d.F.shore j) (d.F.chart i) (d.F.chart j)) :
    cornerOneMat E.exchange (d.vacuumProj i) = cornerOneMat E'.exchange (d.vacuumProj i) := by
  have hn : (fun _ : FineProbeLabel S T j => (1 : ℂ)) ≠ 0 := by
    intro h
    obtain ⟨x⟩ := ‹Nonempty (FineProbeLabel S T j)›
    exact one_ne_zero (congrFun h x)
  have h := d.vacuumAgree_of_scaled i (K := ⟨FineProbeLabel S T j⟩) (matPassage E.exchange ⟨E.iso, E.coiso⟩)
    (matPassage E'.exchange ⟨E'.iso, E'.coiso⟩) (exchange_blocks E) (exchange_blocks E')
    (w := fun _ : Fin 1 => d.F.shore j) (c := 0) (Hc := d.F.chart j) (d.F.isometry j) (d.F.wire j)
    (d.exchange_scaledMem_mixed i j E) (d.exchange_scaledMem_mixed i j E') hn (exchange_flip E.units)
    (exchange_flip E'.units)
  have h' := d.vacuumAgree_compress i h
  simp only [cornerOneMat]
  exact h'

local notation "χ" => starRingEnd ℂ

/-- **The double fine compression of the four-cycle and the host twist `τ` have equal cuts by the vacuum of `D_L`**
(Lemma 15.16: `g = (J_R^* ⊗ 1) S (1 ⊗ J_R)` is the entrywise conjugate of `τ`, a placed passage by the
conjugate gadget). -/
theorem doubleFineFourCycle_vacAgree :
    cornerOneMat (doubleFineFourCycle CR CL) (d.vacuumProj false) =
      cornerOneMat (d.exch false true) (d.vacuumProj false) := by
  have : ∀ i, Nonempty (FineProbeLabel S T i) := d.nonempty
  have h := d.exchange_vacAgree_mixed false true
    ((d.F.exchange false true).conj X.mirror X.conj X.keep X.edge X.left X.right (d.chart_map_star false)
      (d.chart_map_star true)) (d.F.exchange false true)
  have e : ((d.F.exchange false true).conj X.mirror X.conj X.keep X.edge X.left X.right (d.chart_map_star false)
      (d.chart_map_star true)).exchange = doubleFineFourCycle CR CL := by
    change (d.F.exchange false true).exchange.map χ = _
    rw [d.twist, Matrix.map_map]
    ext a b
    simp
  rw [e] at h
  exact h

/-- **The conjugate of the reverse compression and `R_0 = τ^*` have equal cuts by the vacuum of `D_R`** (Lemma 15.16
for the passage of `D_R` through `D_L`). -/
theorem mixedReverse_vacAgree :
    cornerOneMat ((secondProbeExchange (doubleFineFourCycle CR CL)).map χ) (d.vacuumProj true) =
      cornerOneMat (d.exch true false) (d.vacuumProj true) := by
  have : ∀ i, Nonempty (FineProbeLabel S T i) := d.nonempty
  have h := d.exchange_vacAgree_mixed true false
    ((d.F.exchange true false).conj X.mirror X.conj X.keep X.edge X.left X.right (d.chart_map_star true)
      (d.chart_map_star false)) (d.F.exchange true false)
  rw [d.mixedReverse_eq]
  exact h

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
