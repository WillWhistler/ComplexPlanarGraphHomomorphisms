module

public import SymPlGH.Evaluation.Odd.Fine.ExchangeAgree
public import SymPlGH.Evaluation.Odd.Fine.ConjugateMirror

@[expose] public section

attribute [local simp] Function.swap

/-!
# Two placed passages of a fine strand through the other strand agree on its total-zero pair (Section 15)

Lemma 15.16 (the host twist `τ` and `τ^*` read from one plane
four-cycle).

* `FineCodeData.exchange_pairAgree_mixed`: **two placed passages of the strand `i` through the strand `j` have equal
  cuts `(1 ⊗ P_DD) c (P_DD ⊗ 1)` of their cables over the pair of `i`**;
* `FineCodeData.doubleFineFourCycle_pairAgree`: the double fine compression `g` of the four-cycle, the entrywise
  conjugate of `τ`, and `τ` have equal cuts by `P_DD` of `D_L`;
* `FineCodeData.mixedReverse_eq`, `FineCodeData.mixedReverse_pairAgree`: the reverse compression is the conjugate of
  `R_0 = τ^*`, and it has the cut of `R_0` by `P_DD` of `D_R`.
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

/-- A placed passage of one fine strand through another is a scaled member at the charts of the two strands. -/
theorem exchange_scaledMem_mixed (i j : Bool)
    (E : NativeProbeExchange X.palette X.presentation.field.complexEmbedding (fun _ : Fin 1 => d.F.shore i)
      (fun _ : Fin 1 => d.F.shore j) (d.F.chart i) (d.F.chart j)) :
    E.exchange ∈ X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore i) (fun _ : Fin 1 => d.F.shore j))
      (Fin.append (fun _ : Fin 1 => d.F.shore j) (fun _ : Fin 1 => d.F.shore i))
      (Fin.append (0 : Fin 1 → X.palette.PortCurrent) 0) (Fin.append (0 : Fin 1 → X.palette.PortCurrent) 0)
      (orderedProductChart (d.F.chart i) (d.F.chart j)) (orderedProductChart (d.F.chart j) (d.F.chart i)) := by
  rw [append_zero_current]
  exact ResiduePalette.scaledMem_of_mem (SymPlGH.Record.Direct.exchange_mem E)

/-- **Two placed passages of the strand `i` through the strand `j` have equal cuts of their cables over the pair by
the total-zero pair of `i`** (Lemma 15.16 at the word `D D`, `pairAgree_of_scaled`, with the column
of ones of `j` as the
common transparent state). -/
theorem exchange_pairAgree_mixed (i j : Bool) [Nonempty (FineProbeLabel S T j)]
    (E E' : NativeProbeExchange X.palette X.presentation.field.complexEmbedding (fun _ : Fin 1 => d.F.shore i)
      (fun _ : Fin 1 => d.F.shore j) (d.F.chart i) (d.F.chart j)) :
    cornerPairMat E.exchange (d.totalZeroPair i) = cornerPairMat E'.exchange (d.totalZeroPair i) := by
  have hn : (fun _ : FineProbeLabel S T j => (1 : ℂ)) ≠ 0 := by
    intro h
    obtain ⟨x⟩ := ‹Nonempty (FineProbeLabel S T j)›
    exact one_ne_zero (congrFun h x)
  have h := d.pairAgree_of_scaled i (K := ⟨FineProbeLabel S T j⟩) (matPassage E.exchange ⟨E.iso, E.coiso⟩)
    (matPassage E'.exchange ⟨E'.iso, E'.coiso⟩) (exchange_blocks E) (exchange_blocks E')
    (w := fun _ : Fin 1 => d.F.shore j) (c := 0) (Hc := d.F.chart j) (d.F.isometry j) (d.F.wire j)
    (d.exchange_scaledMem_mixed i j E) (d.exchange_scaledMem_mixed i j E') hn (exchange_flip E.units)
    (exchange_flip E'.units)
  have h' := d.pairAgree_compress i h
  simp only [cornerPairMat, pairCableMat_eq]
  exact h'

local notation "χ" => starRingEnd ℂ

/-- **The double fine compression of the four-cycle and the host twist `τ` have equal cuts by `P_DD` of `D_L`**
(Lemma 15.16: `g = (J_R^* ⊗ 1) S (1 ⊗ J_R)` is the entrywise conjugate of `τ`, a placed passage by the
conjugate gadget). -/
theorem doubleFineFourCycle_pairAgree :
    cornerPairMat (doubleFineFourCycle CR CL) (d.totalZeroPair false) =
      cornerPairMat (d.exch false true) (d.totalZeroPair false) := by
  have : ∀ i, Nonempty (FineProbeLabel S T i) := d.nonempty
  have h := d.exchange_pairAgree_mixed false true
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

/-- **The reverse compression is the conjugate of `R_0 = τ^*`**: `(secondProbeExchange g)‾ = R̄_0`, by the reflection
`τ(t', s'; s, t) = τ(t, s; s', t')` of a placed passage (Lemma 15.16: `τ^*` is the same gadget read with the
other adjacent pair of legs as input). -/
theorem mixedReverse_eq :
    (secondProbeExchange (doubleFineFourCycle CR CL)).map χ = (d.exch true false).map χ := by
  have hr := probeExchange_reflection (d.F.exchange false true).exchange (d.F.exchange false true).iso
    (d.F.exchange false true).coiso (d.F.exchange false true).copyLeft (d.F.exchange false true).copyRight
  have hg : doubleFineFourCycle CR CL = (d.exch false true).map χ := by
    change _ = (d.F.exchange false true).exchange.map χ
    rw [d.twist, Matrix.map_map]
    ext a b
    simp
  change _ = (d.F.exchange true false).exchange.map χ
  rw [d.back, hg]
  ext ⟨s, t⟩ ⟨t', s'⟩
  simp only [Matrix.map_apply, secondProbeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Matrix.conjTranspose_apply]
  rw [hr (t', s') (s, t)]
  rfl

/-- **The reverse compression and `R_0 = τ^*` have equal cuts by `P_DD` of `D_R`** (Lemma 15.16 for the passage of
`D_R` through `D_L`). -/
theorem mixedReverse_pairAgree :
    cornerPairMat ((secondProbeExchange (doubleFineFourCycle CR CL)).map χ) (d.totalZeroPair true) =
      cornerPairMat (d.exch true false) (d.totalZeroPair true) := by
  have : ∀ i, Nonempty (FineProbeLabel S T i) := d.nonempty
  have h := d.exchange_pairAgree_mixed true false
    ((d.F.exchange true false).conj X.mirror X.conj X.keep X.edge X.left X.right (d.chart_map_star true)
      (d.chart_map_star false)) (d.F.exchange true false)
  rw [d.mixedReverse_eq]
  exact h

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
