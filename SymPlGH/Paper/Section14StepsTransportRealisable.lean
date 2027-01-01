module

public import SymPlGH.Paper.Section14StepsTransportChannel
public import SymPlGH.Paper.Section14StepsBaseVectorMapWire
public import SymPlGH.Paper.Section14StepsFiveWirePassages

/-!
# The transport is realisable (Section 14.6, "Carrying a base vector past a wire")

Let the colour wire `V` of a side, equal to its dual, pass a string `𝕏` by a realisable passage `f` with the blocks
`L_{xz} = P_{xz}[f]`. The transport `π` on all matrices carries `𝕏` past the row leg and then past the column leg
by the inverse passage `f^*` (`pastMap_bank`): it is realisable from `𝕏 ⊗ (V ⊗ V^∨)` to `(V ⊗ V^∨) ⊗ 𝕏`. For
displacement wires `𝕄, 𝕹` with realisable projections, the restriction `π : 𝕏 ⊗ 𝕄 → 𝕹 ⊗ 𝕏` is the inclusion of
`𝕄`, then `π`, then the projection onto `𝕹` (`transR_eq`), and is realisable (`transR_realisable`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsTransport

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsBaseVector
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {l r₀ : ℕ} {P : Presentation l r₀} {R : ResiduePalette P} {D : FramedProductData P R}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [Fintype X] [DecidableEq X]
variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)

include positive periodic in
/-- **The transport on all matrices is realisable**: `𝕏` is carried past the row leg of `V ⊗ V^∨` and then past the
column leg, each time by the inverse `f^*` of the passage of the colour. -/
theorem pastMap_bank {V : FramedWire D ι} (selfWord : V.dualWord = V.word) (selfChart : V.dualChart = V.chart)
    (Vx : FramedWire D X) {f : Matrix (X × ι) (ι × X) ℂ} (hf : RealisablePassage V Vx f)
    (hb : CheckerboardBlockProjections f) :
    Realisable (Vx.prodWire V.matrices) (V.matrices.prodWire Vx) (pastMap (passageBlock f)) := by
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  have h₂ : RealisablePassage Vx V fᴴ := D.neutralCodeMapBank_adjoint mirror edges left right hf
  have g' : fᴴ ∈ D.neutralCodeMapBank (Fin.append Vx.word V.dualWord) (Fin.append V.dualWord Vx.word)
      (orderedProductChart Vx.chart V.dualChart) (orderedProductChart V.dualChart Vx.chart) := by
    rw [selfWord, selfChart]; exact h₂
  have p1 := D.neutralCodeMapBank_parallel h₂ V.dual.unit
  have p2 := D.neutralCodeMapBank_assocOutputRight (D.neutralCodeMapBank_assocInputRight p1)
  have q1 := D.neutralCodeMapBank_parallel V.unit g'
  have s1 := D.neutralCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ V.iso (orderedProductChart_isometry _ _ Vx.iso V.dual.iso)) p2 q1
  have s2 := bank_assocOutputLeft s1
  unfold Realisable
  convert s2 using 1
  · rfl
  ext ⟨⟨z, z'⟩, μ⟩ ⟨ν, ⟨x, x'⟩⟩
  simp only [pastMap, Matrix.of_apply, passageBlock, submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, Matrix.one_apply, conjTranspose_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, passage_herm hb]

variable {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

/-- The projection of the matrices onto a displacement wire is realisable into its framed wire. -/
theorem dispBasis_adj_bank [Nonempty ι] (V : FramedWire D ι) (N : DisplacementWire A)
    (proj : RealisableOnMatrices V (dispProj N)) :
    (dispBasis N)ᴴ ∈ D.neutralCodeMapBank V.matricesWord V.matricesWord V.matricesChart
      (V.matricesChart * dispBasis N) := by
  obtain ⟨G, s, hs, tab⟩ := proj
  refine ⟨G, s, hs, ?_⟩
  rw [tab, dispProj]
  simp only [Matrix.mul_assoc]

/-- **The restriction of the transport** is the inclusion of `𝕄`, the transport on all matrices, and the
projection onto `𝕹`. -/
theorem pastMap_mul_incl {f : Matrix (X × ι) (ι × X) ℂ} (M : DisplacementWire A) :
    pastMap (passageBlock f) * ((1 : Matrix X X ℂ) ⊗ₖ dispBasis M) =
      Matrix.of fun p q => pastC (passageBlock f) (basis M q.2) p.1.1 p.1.2 p.2 q.1 := by
  ext p ⟨ν, g⟩
  rw [Matrix.of_apply, ← pastMap_tvec]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun ⟨ν', x, x'⟩ _ => ?_
  simp only [kronecker_apply, Matrix.one_apply, dispBasis, Matrix.of_apply, tvec]
  split_ifs <;> simp_all

/-- **The restriction of the transport** is the inclusion of `𝕄`, the transport on all matrices, and the
projection onto `𝕹`. -/
theorem transR_eq {f : Matrix (X × ι) (ι × X) ℂ} (M N : DisplacementWire A) :
    transR (passageBlock f) M N =
      ((dispBasis N)ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * pastMap (passageBlock f) * ((1 : Matrix X X ℂ) ⊗ₖ dispBasis M) := by
  rw [Matrix.mul_assoc, pastMap_mul_incl]
  ext ⟨h, μ⟩ ⟨ν, g⟩
  simp only [transR, tf, ymat, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
    kronecker_apply, Matrix.one_apply, dispBasis, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_comm

include positive periodic in
/-- **The transport is a realisable map** `π : 𝕏 ⊗ 𝕄 → 𝕹 ⊗ 𝕏` (Section 14.6, "Carrying a base vector past a
wire"), for a colour wire equal to its dual and displacement wires with realisable projections. -/
theorem transR_realisable [Nonempty ι] {V : FramedWire D ι} (selfWord : V.dualWord = V.word)
    (selfChart : V.dualChart = V.chart) (Vx : FramedWire D X) {f : Matrix (X × ι) (ι × X) ℂ}
    (hf : RealisablePassage V Vx f) (hb : CheckerboardBlockProjections f) (M N : DisplacementWire A)
    (projM : RealisableOnMatrices V (dispProj M)) (projN : RealisableOnMatrices V (dispProj N)) :
    Realisable (Vx.prodWire (dispFrame V M projM)) ((dispFrame V N projN).prodWire Vx)
      (transR (passageBlock f) M N) := by
  have a1 := D.neutralCodeMapBank_parallel Vx.unit (StepsBaseVectorMap.dispBasis_bank V M projM)
  have a2 := pastMap_bank entryPeriod positive periodic selfWord selfChart Vx hf hb
  have a3 := D.neutralCodeMapBank_parallel (dispBasis_adj_bank V N projN) Vx.unit
  have t1 := D.neutralCodeMapBank_series
    (by rw [orderedProductChart_isometry _ _ Vx.iso (matricesChart_iso V)]; ext i j; by_cases h : i = j <;>
      simp [Matrix.one_apply, h]) a1 a2
  have t2 := D.neutralCodeMapBank_series
    (by rw [(V.matrices.prodWire Vx).iso]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) t1 a3
  unfold Realisable
  rw [transR_eq, Matrix.mul_assoc]
  exact t2

end SymPlGH.Paper.StepsTransport
