module

public import SymPlGH.Problem.Native.NativeCodeKrausAtoms
public import SymPlGH.Core.SplitExpectationAtomChannel
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCodeSpatial
public import Mathlib.Algebra.Module.Torsion.Free

/-!
# Individual native atoms are sums of common code atoms
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)
  {T : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I T)

local notation "Common" => Fin C.split.blockCount
local notation "Individual" => Fin D.blockCount
local notation "P₀" => C.split.codeAtom
local notation "E₀" => D.codeAtom

private theorem commonAtom_live (g : Common) : P₀ g ≠ 0 := by
  intro zero
  have read := congrArg Matrix.trace zero
  rw [C.split.codeAtom_trace,C.oneMultiplicity,mul_one,Matrix.trace_zero] at read
  exact (Nat.cast_ne_zero.mpr (C.split.size_pos g).ne') read

private theorem select_common_atom (c : Common → ℂ) (g : Common) :
    (∑ h, c h • P₀ h) * P₀ g = c g • P₀ g := by
  rw [Matrix.sum_mul]
  simp only [Matrix.smul_mul,C.split.codeAtom_mul]
  rw [Finset.sum_eq_single g]
  · rw [ite_eq_left rfl]
  · intro h _ off
    rw [ite_eq_right off,smul_zero]
  · simp

/-- The actual individual return determines an ordered map
from common atoms to the individual atom that contains each.
Every individual atom is the sum of its assigned common atoms. -/
theorem exists_individualCodeAtomPartition
    (member : T ∈ NativeAnchoredChannel.expectationFamily R
      (MarkedRectangularOperator.neutralChannelWord side) (physicalChannelNumbering colour) embed)
    (multiplicity : ∀ a, D.multiplicity a = 1) :
    ∃ owner : Common → Individual,
      ∀ a, E₀ a = ∑ g : Common, if owner g = a then P₀ g else 0 := by
  classical
  let U := checkerboardCodeAtomFactor E₀
  have factor : T = normalizedGramChannel U 1 := D.normalizedGramChannel_codeAtoms multiplicity
  have expand (a : Individual) : ∃ c : Common → ℂ, E₀ a = ∑ g, c g • P₀ g :=
    C.expectationKraus_eq_atom_sum member U Nat.one_pos factor a
  choose c read using expand
  have select (a : Individual) (g : Common) : E₀ a * P₀ g = c a g • P₀ g := by
    rw [read a]
    exact C.select_common_atom (c a) g
  have values (a : Individual) (g : Common) : c a g = 0 ∨ c a g = 1 := by
    have product : (c a g * c a g) • P₀ g = c a g • P₀ g := by
      calc
        _ = E₀ a * (E₀ a * P₀ g) := by
          rw [select a g,Matrix.mul_smul,select a g,smul_smul]
        _ = _ := by rw [← Matrix.mul_assoc,D.codeAtom_mul,ite_eq_left rfl,select]
    have scalar := smul_left_injective ℂ (C.commonAtom_live g) product
    have zero : c a g * (c a g - 1) = 0 := by rw [mul_sub,scalar,mul_one,sub_self]
    exact (mul_eq_zero.mp zero).imp id sub_eq_zero.mp
  have covers (g : Common) : ∃ a, c a g = 1 := by
    by_contra! absent
    have zeros (a : Individual) : c a g = 0 := (values a g).resolve_right (absent a)
    have h := congrArg (· * P₀ g) D.codeAtom_sum
    rw [Matrix.sum_mul,Matrix.one_mul] at h
    simp only [select,zeros,zero_smul,Finset.sum_const_zero] at h
    exact C.commonAtom_live g h.symm
  choose owner hit using covers
  have unique (g : Common) (a b : Individual) (inA : c a g = 1) (inB : c b g = 1) : a = b := by
    by_contra off
    have h : (E₀ a * E₀ b) * P₀ g = P₀ g := by
      rw [Matrix.mul_assoc,select b, inB,one_smul,select a,inA,one_smul]
    rw [D.codeAtom_mul,ite_eq_right off,Matrix.zero_mul] at h
    exact C.commonAtom_live g h.symm
  refine ⟨owner,fun a => ?_⟩
  rw [read a]
  apply Finset.sum_congr rfl
  intro g _
  by_cases same : owner g = a
  · rw [ite_eq_left same,← same,hit,one_smul]
  · rw [ite_eq_right same,(values a g).resolve_right (fun yes => same (unique g _ _ (hit g) yes)),zero_smul]

/-- The previously selected common uniform atom occupies its own
individual atom and determines that atom's uniform line. -/
theorem individualCodeAtomPartition_uniform
    (owner : Common → Individual)
    (read : ∀ a, E₀ a = ∑ g : Common, if owner g = a then P₀ g else 0)
    (root : Common) (line : ∀ a, P₀ a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) :
    ∀ a, E₀ a *ᵥ (1 : I → ℂ) = if a = owner root then 1 else 0 := by
  intro a
  have turn (g : Common) : (if owner g = a then P₀ g else 0) *ᵥ (1 : I → ℂ) =
      if g = root then (if a = owner root then 1 else 0) else 0 := by
    by_cases same : g = root
    · subst g
      by_cases hit : owner root = a
      · subst a
        simp [line]
      · simp [hit,Ne.symm hit,Matrix.zero_mulVec]
    · by_cases hit : owner g = a <;> simp [same,hit,line,Matrix.zero_mulVec]
  rw [read a, Matrix.sum_mulVec]
  simp only [turn,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Selecting one of the common coordinates in an individual atom
recovers that common projection on precisely its assigned slot. -/
theorem individualCodeAtomPartition_projector
    (owner : Common → Individual)
    (read : ∀ a, E₀ a = ∑ g : Common, if owner g = a then P₀ g else 0)
    (a : Individual) (g : Common) :
    E₀ a * P₀ g = if owner g = a then P₀ g else 0 := by
  rw [read a, Matrix.sum_mul,Finset.sum_eq_single g]
  · by_cases hit : owner g = a <;> simp [hit,C.split.codeAtom_mul]
  · intro h _ off
    by_cases hit : owner h = a <;> simp [hit,C.split.codeAtom_mul,off]
  · simp

end SymPlGH.TwoSorted.NativeUniformCodeModel
