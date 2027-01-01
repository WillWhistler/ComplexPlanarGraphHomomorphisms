module

public import SymPlGH.Problem.PoweredHadamardBlowupFibres
public import SymPlGH.Problem.TwoSorted.TwoSortedDephasedCore

/-!
# Exact dephased charts for powered Hadamard blow-ups

Representative entries and their cross ratios define the quotient
and both phases in the original coefficient field. The construction
uses the given complex embedding only to certify orthogonality.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

set_option backward.isDefEq.respectTransparency false in
/-- The class maps of a complex Hadamard blow-up give a dephased
exact-field chart of the same powered interaction. -/
theorem exists_exactPoweredChart_of_hadamardBlowup {q period : ℕ}
    (F : ExactFieldPresentation) (A : Fin q → Fin q → F.K)
    (positive : 0 < q) (periodPositive : 0 < period) (torsion : ∀ i j, A i j ^ period = 1)
    (embed : F.K →+* ℂ) (B : HadamardBlowup (fun i j => embed (A i j)))
    (rowOnto : Function.Surjective B.rowClass) :
    ∃ (D : TwinPhaseCompletionData F q q B.order B.order) (i₀ j₀ : Fin B.order),
      D.period = period ∧ D.leftClass = B.rowClass ∧ D.rightClass = B.columnClass ∧
      (∀ i j, A i j = D.originalPresentation.block i j) ∧
      (Matrix.of (fun i j => embed (D.core i j))).IsHadamard ∧
      (∀ j, embed (D.core i₀ j) = 1) ∧ (∀ i, embed (D.core i j₀) = 1) := by
  let x₀ : Fin q := ⟨0, positive⟩
  let i₀ := B.rowClass x₀
  let j₀ := B.columnClass x₀
  let rowRep := Function.surjInv rowOnto
  let columnOnto := B.columnClass_surjective positive
  let columnRep := Function.surjInv columnOnto
  have rowRead (i : Fin B.order) : B.rowClass (rowRep i) = i :=
    Function.rightInverse_surjInv rowOnto i
  have colRead (j : Fin B.order) : B.columnClass (columnRep j) = j :=
    Function.rightInverse_surjInv columnOnto j
  let base i j := A (rowRep i) (columnRep j)
  let left i := A i (columnRep j₀)
  let right j := A (rowRep i₀) j / base i₀ j₀
  let D : TwinPhaseCompletionData F q q B.order B.order := {
    leftClass := B.rowClass
    rightClass := B.columnClass
    core := dephasedCore base i₀ j₀
    leftPhase := left
    rightPhase := right
    period := period
    period_pos := periodPositive
    leftPhase_pow := fun i => torsion i _
    rightPhase_pow := fun j => by dsimp [right, base]; rw [div_pow, torsion, torsion, div_one]
    couponExponent := period
  }
  have baseMapped : (fun i j => embed (base i j)) =
      gaugeCore B.core (B.left ∘ rowRep) (B.right ∘ columnRep) := by
    funext i j
    change embed (A (rowRep i) (columnRep j)) = _
    rw [B.table, rowRead, colRead]
    rfl
  have coreRead (i j : Fin B.order) : embed (D.core i j) = dephasedCore B.core i₀ j₀ i j := by
    change embed (dephasedCore base i₀ j₀ i j) = _
    rw [dephasedCore_apply, dephasedCore_apply]
    have mapped : embed (coreCrossRatio base i i₀ j j₀) =
        coreCrossRatio (fun i j => embed (base i j)) i i₀ j j₀ := by
      simp only [coreCrossRatio, map_div₀, map_mul]
    rw [mapped, baseMapped]
    exact coreCrossRatio_gaugeCore B.core (fun i j => nonzero_of_unitary (B.hadamard.apply_mem i j))
      (B.left ∘ rowRep) (B.right ∘ columnRep) (fun i => nonzero_of_unitary (B.leftUnit (rowRep i)))
      (fun j => nonzero_of_unitary (B.rightUnit (columnRep j))) i i₀ j j₀
  refine ⟨D, i₀, j₀, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro i j
    apply embed.injective
    change embed (A i j) = embed
      (left i * D.core (B.rowClass i) (B.columnClass j) * right j)
    simp only [left, right, base, map_mul, map_div₀, coreRead]
    simp only [B.table, rowRead, colRead, dephasedCore_apply, coreCrossRatio]
    field_simp [fun i j => nonzero_of_unitary (B.hadamard.apply_mem i j),
      fun i => nonzero_of_unitary (B.leftUnit i), fun j => nonzero_of_unitary (B.rightUnit j)]
  · have same : Matrix.of (fun i j => embed (D.core i j)) =
        (show Matrix (Fin B.order) (Fin B.order) ℂ from dephasedCore B.core i₀ j₀) := by
      ext i j
      exact coreRead i j
    rw [same]
    exact dephasedCore_isHadamard B.core B.hadamard i₀ j₀
  · intro j
    rw [coreRead]
    exact (dephasedCore_anchor B.core (fun i j => nonzero_of_unitary (B.hadamard.apply_mem i j)) i₀ j₀).2 j
  · intro i
    rw [coreRead]
    exact (dephasedCore_anchor B.core (fun i j => nonzero_of_unitary (B.hadamard.apply_mem i j)) i₀ j₀).1 i

end SymPlGH.TwoSorted
