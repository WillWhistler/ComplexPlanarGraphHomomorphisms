module

public import SymPlGH.Problem.Paid.PaidPositiveGridPublicTensor
public import SymPlGH.Problem.SharedPositiveIsingChart
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The common positive tensor chart of actual grid tables

Thickening a strict grid probe suppresses every off-diagonal
entry of a positive unit-diagonal table. Each sufficiently thick
sample has a pure cube chart by the positive public theorem.
Two samples with the same relabelling determine the original chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement (IsTuringHard publicInputBits value)
open PlanarHom.Boolean (Cube tensor tensor_pos tensor_symm tensor_diag)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open Filter
open scoped Classical Matrix Topology

variable {d q b u dt n hostSize : ℕ}

private theorem eventually_tensorPowers_mul_lt_one (ρ : Fin d → ℝ)
    (strict : ∀ j, 0 < ρ j ∧ ρ j < 1) (X : Matrix (Cube d) (Cube d) ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ x y, x ≠ y → tensor ρ x y ^ k * X x y < 1 := by
  apply Filter.eventually_all.mpr
  intro x
  apply Filter.eventually_all.mpr
  intro y
  by_cases equal : x = y
  · exact Filter.Eventually.of_forall fun _ diff => (diff equal).elim
  · have tending : Tendsto (fun k : ℕ => tensor ρ x y ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (tensor_pos (fun j => (strict j).1) _ _).le
        (strictTensor_lt_one_of_ne ρ strict _ _ equal)
    have window := (tending.mul_const (X x y)).eventually
      (gt_mem_nhds (by simp : 0 * X x y < 1))
    exact window.mono fun _ h _ => h

set_option backward.isDefEq.respectTransparency false in
/-- A positive symmetric unit-diagonal graph table is an Ising tensor
in the strict actual probe's coordinates, under public nonhardness. -/
theorem exists_commonPositiveGridTensor_of_notHard
    (host : SymPlGH.GHStatement.Presentation hostSize) (notHard : ¬ IsTuringHard host)
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (labels : Fin n → Fin b) (tag : Fin dt) (placed : ∀ l, B (labels l) tag tag)
    (projection : D tag → Cube d) (width : ℕ) (positiveWidth : 0 < width)
    (fibres : ∀ i, Nat.card {x : D tag // projection x = i} = width)
    (Y : Fin n → Matrix (Cube d) (Cube d) F.K)
    (read : ∀ l (x y : D tag), M (labels l) x.val y.val = Y l (projection x) (projection y))
    (paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding (value host))
    (R Z : Matrix (Cube d) (Cube d) F.K)
    (actualR : PlanarBinaryGraphValue (Set.range Y) R) (actualZ : PlanarBinaryGraphValue (Set.range Y) Z)
    (ρ : Fin d → ℝ) (strict : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (rRead : ∀ x y, F.complexEmbedding (R x y) = (tensor ρ x y : ℂ))
    (X : Matrix (Cube d) (Cube d) ℝ) (zRead : ∀ x y, F.complexEmbedding (Z x y) = (X x y : ℂ))
    (symmetric : ∀ x y, X x y = X y x) (positive : ∀ x y, 0 < X x y)
    (diagonal : ∀ x, X x x = 1) :
    ∃ τ : Fin d → ℝ, (∀ j, 0 < τ j) ∧ ∀ x y, X x y = tensor τ x y := by
  obtain ⟨cutoff,small⟩ := (eventually_tensorPowers_mul_lt_one ρ strict X).exists_forall_of_atTop
  apply exists_tensor_of_eventually_positiveIsingSamples ρ strict X (cutoff+1)
  intro k large
  have live : 0 < k := by omega
  let Q : Matrix (Cube d) (Cube d) F.K := fun x y => R x y ^ k * Z x y
  have actualQ : PlanarBinaryGraphValue (Set.range Y) Q := (actualR.pointwise_pow k live).hadamard actualZ
  let V : Matrix (Cube d) (Cube d) ℝ := fun x y => tensor ρ x y ^ k * X x y
  have val (x y : Cube d) : F.complexEmbedding (Q x y) = (V x y : ℂ) := by
    change F.complexEmbedding (R x y ^ k * Z x y) = _
    rw [map_mul,map_pow,rRead,zRead]
    exact (by simp only [V,Complex.ofReal_mul,Complex.ofReal_pow])
  obtain ⟨e,σ,parameters,paramRead,exactRead⟩ := actualGrid_strictTensor_of_notHard
    host notHard F M U D B T labels tag placed projection width positiveWidth fibres Y read paid
    Q actualQ V val
    (fun x y => by simp only [V,tensor_symm ρ x y,symmetric x y])
    (fun x y => mul_pos (pow_pos (tensor_pos (fun j => (strict j).1) x y) _) (positive x y))
    (fun x => by simp only [V,tensor_diag,one_pow,one_mul,diagonal])
    (small k (by omega))
  have counts : (2 : ℕ) ^ d = 2 ^ e := by
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using Fintype.card_congr σ
  have same : d = e := (Nat.pow_right_injective (by decide : (2 : ℕ) ≤ 2)) counts
  subst e
  exact ⟨σ,parameters,fun i => (paramRead i).1,exactRead⟩

end SymPlGH.TwoSorted
