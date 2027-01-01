module

public import SymPlGH.Algebra.Super.Basic
public import SymPlGH.Algebra.Super.MinimalProjections

/-!
# (S4) The graded block decomposition

Lemma 15.21: the graded centre of a graded
`*`-subalgebra `A` of `End(ℂ^n)` (the elements of `A` supercommuting with `A`) is even
(`oddPart_eq_zero_of_supercentral`: an odd supercentral `z` has `z zᴴ = -zᴴ z`, so `Tr(zᴴ z) = 0`),
hence it is the commutative star algebra of the even central elements of `A`
(`supercentre`, `mem_supercentre_iff`); its minimal projections are the graded blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

/-- The odd part of a supercentral element vanishes. -/
theorem oddPart_eq_zero_of_supercentral {A : GradedStarSub par} {w : Matrix n n ℂ}
    (hw : w ∈ A.carrier) (hc : w ∈ gradedCommutant par A.carrier) : oddPart par w = 0 := by
  set z := oddPart par w with hz
  have zA : z ∈ A.carrier := oddPart_mem hw
  have zh : IsHom par 1 z := isHom_oddPart w
  have zsA : zᴴ ∈ A.carrier := A.star_mem z zA
  have h := (hc _ zsA).2.2
  rw [← hz, zh.conjTranspose.oddPart_eq] at h
  simp only [show (1 : ZMod 2) ≠ 0 by decide, ite_false] at h
  -- `z zᴴ = -zᴴ z`, so `Tr(zᴴ z) = 0`
  have tr := congrArg trace h
  rw [trace_neg, trace_mul_comm] at tr
  have t0 : (zᴴ * z).trace = 0 := by
    have : (2 : ℂ) * (zᴴ * z).trace = 0 := by rw [two_mul]; nth_rewrite 1 [tr]; ring
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  exact (trace_conjTranspose_mul_self_eq_zero_iff (A := z)).mp t0

/-- A supercentral element is even and central. -/
theorem mem_supercentre_iff {A : GradedStarSub par} {w : Matrix n n ℂ} :
    (w ∈ A.carrier ∧ w ∈ gradedCommutant par A.carrier) ↔
      (w ∈ A.carrier ∧ gradingOp par * w * gradingOp par = w ∧ ∀ y ∈ A.carrier, w * y = y * w) := by
  constructor
  · rintro ⟨hw, hc⟩
    have h0 := oddPart_eq_zero_of_supercentral hw hc
    have he : evenPart par w = w := by
      have := evenPart_add_oddPart (par := par) w; rwa [h0, add_zero] at this
    refine ⟨hw, ?_, fun y hy => ?_⟩
    · have := (isHom_evenPart (par := par) w).conj
      rwa [he, sgn_zero, one_smul] at this
    · have := (hc y hy).1; rwa [he] at this
  · rintro ⟨hw, he, hcomm⟩
    refine ⟨hw, fun y hy => ?_⟩
    have ev : evenPart par w = w := by rw [evenPart, he, ← two_smul ℂ, smul_smul]; norm_num
    have od : oddPart par w = 0 := by rw [oddPart, he, sub_self, smul_zero]
    unfold Supercommutes
    rw [ev, od]
    exact ⟨hcomm y hy, by simp, by simp⟩

/-- The graded centre as a commutative star subalgebra. -/
def supercentre (A : GradedStarSub par) : StarSubalgebra ℂ (Matrix n n ℂ) where
  carrier := {w | w ∈ A.carrier ∧ gradingOp par * w * gradingOp par = w ∧ ∀ y ∈ A.carrier, w * y = y * w}
  mul_mem' {a b} ha hb := ⟨A.carrier.mul_mem ha.1 hb.1, by
      calc gradingOp par * (a * b) * gradingOp par
          = (gradingOp par * a * gradingOp par) * (gradingOp par * b * gradingOp par) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (gradingOp par) (gradingOp par),
              gradingOp_mul_self, Matrix.one_mul]
        _ = a * b := by rw [ha.2.1, hb.2.1],
    fun y hy => by rw [Matrix.mul_assoc, hb.2.2 y hy, ← Matrix.mul_assoc, ha.2.2 y hy, Matrix.mul_assoc]⟩
  one_mem' := ⟨A.carrier.one_mem, by rw [Matrix.mul_one, gradingOp_mul_self], fun y _ => by simp⟩
  add_mem' {a b} ha hb := ⟨A.carrier.add_mem ha.1 hb.1, by
      rw [Matrix.mul_add, Matrix.add_mul, ha.2.1, hb.2.1],
    fun y hy => by rw [Matrix.add_mul, Matrix.mul_add, ha.2.2 y hy, hb.2.2 y hy]⟩
  zero_mem' := ⟨A.carrier.zero_mem, by simp, fun y _ => by simp⟩
  algebraMap_mem' c := ⟨by rw [Algebra.algebraMap_eq_smul_one]; exact A.carrier.smul_mem A.carrier.one_mem c,
    by rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      gradingOp_mul_self],
    fun y _ => by rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]⟩
  star_mem' {a} ha := ⟨by rw [star_eq_conjTranspose]; exact A.star_mem a ha.1, by
      have := congrArg conjTranspose ha.2.1
      simpa only [conjTranspose_mul, gradingOp_herm, Matrix.mul_assoc, star_eq_conjTranspose] using this,
    fun y hy => by
      have := congrArg conjTranspose (ha.2.2 _ (A.star_mem y hy))
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, star_eq_conjTranspose] using this.symm⟩

/-- **(S4) The graded block decomposition.** -/
theorem gradedBlocks : GradedBlocksStatement := by
  intro n _ _ par A
  have commZ : ∀ x ∈ supercentre A, ∀ y ∈ supercentre A, x * y = y * x :=
    fun x hx y hy => hx.2.2 y hy.1
  obtain ⟨r, P, Pmem, Pherm, Pmul, Pne, Psum, Pspan⟩ := exists_minimalProjections (supercentre A) commZ
  refine ⟨r, P, fun d => ?_, fun d e h => ?_, Psum, fun w hw hc => ?_⟩
  · have hz := Pmem d
    refine ⟨hz.1, Pne d, by rw [Pmul, ite_eq_left rfl], Pherm d, ?_,
      (mem_supercentre_iff.mpr hz).2⟩
    have := congrArg (gradingOp par * ·) hz.2.1
    simp only [← Matrix.mul_assoc, gradingOp_mul_self, Matrix.one_mul] at this
    exact this.symm
  · rw [Pmul, ite_eq_right h]
  · exact Pspan w (mem_supercentre_iff.mp ⟨hw, hc⟩)

end SymPlGH.Algebra.Super
