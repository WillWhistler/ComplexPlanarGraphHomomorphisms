module

public import SymPlGH.Core.MixedProbeCablePoint
public import SymPlGH.Core.ProbeCopyBlocks
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Coordinate COPY on a two-site probe cable

The one-site COPY product makes the probe blocks projections.
Their column resolution supplies orthogonal columns, so composing
two blocks of the cable retains exactly the common COPY label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open ChannelProjection (entries)
open scoped Matrix Classical ComplexOrder

variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D]

/-- Self-adjoint projections summing to the identity are mutually orthogonal. -/
theorem product_eq_of_projection_sum
    (P : D → Matrix I I ℂ)
    (herm : ∀ a, (P a).IsHermitian)
    (proj : ∀ a, IsIdempotentElem (P a))
    (sum : (∑ a, P a) = 1) (i j : D) :
    P i * P j = if i = j then P i else 0 := by
  by_cases same : i = j
  · subst j
    simpa only [ite_true] using (proj i).eq
  let T (a : D) := P a * P j
  have square (a : D) : (T a)ᴴ * T a = P j * P a * P j := by
    rw [show T a = P a * P j from rfl,Matrix.conjTranspose_mul,
      show (P a)ᴴ = P a from herm a,show (P j)ᴴ = P j from herm j]
    calc
      _ = P j * (P a * P a) * P j := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [(proj a).eq]
  have all : (∑ a, (T a)ᴴ * T a) = P j := by
    simp only [square,← Matrix.sum_mul,← Matrix.mul_sum,sum,Matrix.mul_one,(proj j).eq]
  have last : (T j)ᴴ * T j = P j := by rw [square,(proj j).eq,(proj j).eq]
  have off : (∑ a ∈ (Finset.univ.erase j), (T a)ᴴ * T a) = 0 := by
    have h := Finset.sum_erase_add _ (fun a => (T a)ᴴ*T a) (Finset.mem_univ j)
    rw [last,all,add_eq_right] at h
    exact h
  have trace := congrArg Matrix.trace off
  rw [Matrix.trace_sum,Matrix.trace_zero] at trace
  have t := (Finset.sum_eq_zero_iff_of_nonneg
    (fun z _ => (Matrix.posSemidef_conjTranspose_mul_self (T z)).trace_nonneg)).mp
      trace i (Finset.mem_erase.mpr ⟨same,Finset.mem_univ _⟩)
  have zero := (Matrix.posSemidef_conjTranspose_mul_self (T i)).trace_eq_zero_iff.mp t
  rw [ite_eq_right same]
  exact Matrix.conjTranspose_mul_self_eq_zero.mp zero

/-- The cable from a unitary COPY passage and its own genuine
mate remains natural for the same probe COPY product. -/
theorem mixedProbePassage_copyNatural
    (A : Matrix (I×D) (D×I) ℂ) (iso : Aᴴ*A=1) (coiso : A*Aᴴ=1)
    (natural : MatrixPassNatural (successiveCablePassage A A) A (coordinateCopy (C := D))ᴴ)
    (unit : ∀ k, ∑ a, passageBlock A k a = 1) :
    MatrixPassNatural (successiveCablePassage (mixedProbePassage A A) (mixedProbePassage A A))
      (mixedProbePassage A A) (coordinateCopy (C := D))ᴴ := by
  let P (a b : D) := passageBlock A a b
  have row := passageBlock_mul_of_copyNatural A natural
  have projection := passageBlock_projection_of_copyNatural A coiso natural
  have herm (a b : D) : (P a b).IsHermitian := (projection a b).1
  have column (a b c : D) : P a c * P b c = if a = b then P a c else 0 :=
    product_eq_of_projection_sum (fun i => P i c) (fun i => herm i c) (fun i => (projection i c).2)
      (passageBlock_columnUnit A iso herm unit c) a b
  have retains (i j k : D) (X : Matrix I I ℂ) :
      mixedProbeBlock A A j k (mixedProbeBlock A A i k X) =
        if j = i then mixedProbeBlock A A j k X else 0 := by
    rw [mixedProbeBlock_apply A A j k (mixedProbeBlock A A i k X),mixedProbeBlock_apply A A i k X]
    calc
      _ = ∑ a, ∑ b, (P a j * P b i) * X * (P b k * P a k) := by
        simp only [P,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _ = ∑ a, (P a j * P a i) * X * P a k := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [column,mul_ite,Matrix.mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      _ = _ := by
        by_cases same : j = i
        · subst i
          simp only [P,row,ite_true,mixedProbeBlock_apply]
        · simp only [P,row,same,ite_false,Matrix.zero_mul,Finset.sum_const_zero]
  apply (matrixPassNatural_copyProduct_iff _).mpr
  intro k j i
  apply Matrix.mulVec_injective
  funext v
  let X : Matrix I I ℂ := Matrix.of fun a b => v (a,b)
  change _ *ᵥ entries X = _ *ᵥ entries X
  rw [← Matrix.mulVec_mulVec,mixedProbePassage_block_mulVec,mixedProbePassage_block_mulVec,retains]
  by_cases same : j = i
  · simp only [same,ite_true,mixedProbePassage_block_mulVec]
  · simp only [same,ite_false,Matrix.zero_mulVec]
    rfl

end SymPlGH.CopyPartition
