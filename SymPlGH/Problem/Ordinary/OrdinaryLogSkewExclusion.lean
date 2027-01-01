module

public import SymPlGH.Problem.Tied.TiedSkewLogMatching
public import SymPlGH.Problem.MatchedPairLogCoordinates
public import SymPlGH.Problem.Ordinary.OrdinaryPairedLogTest

@[expose] public section

attribute [local simp] Function.swap

/-!
# The paired rotation excludes nonsymmetric physical logarithms

An asymmetric logarithm supplies a nonzero skew block. The
matching of that block supplies one physical pair, whose
rotation and tied disagreement can be tested while retaining
the complete spectator factor.
-/

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Boolean (Cube)
open SymPlGH.SheetSelector (bitSign)
open SymPlGH
open scoped Classical Matrix BigOperators

variable {d groups : ℕ} (group : Fin d → Fin groups)

private theorem false_of_matchedSkewLog
    (V : Submodule ℝ (Matrix (Cube d) (Cube d) ℝ))
    (series : ∀ A ∈ V, ∀ B ∈ V, logOfExpSeries A B ∈ V)
    (transpose : ∀ A ∈ V, Aᵀ ∈ V)
    (shape : ∀ A : Matrix (Cube d) (Cube d) ℝ, Aᵀ = A →
      (A ∈ V ↔ ∃ c β, (∀ i j, group i = group j → β i = β j) ∧ A = cubeDisagreementLog c β))
    (g : Fin groups) (B : Matrix (Cube d) (Cube d) ℝ) (inV : B ∈ V)
    (α : Matrix {i : Fin d // group i = g} {i : Fin d // group i = g} ℝ)
    (live : α ≠ 0) (skew : αᵀ = -α) (scale : ℝ) (scaleNe : scale ≠ 0)
    (read : ∀ x y, B x y = scale *
      ((fun j : {i : Fin d // group i = g} => bitSign (x j.val)) ⬝ᵥ
        α *ᵥ (fun j : {i : Fin d // group i = g} => bitSign (y j.val))))
    (matching : {i : Fin d // group i = g} ≃ {i : Fin d // group i = g})
    (involutive : Function.Involutive matching) (unfixed : ∀ j, matching j ≠ j)
    (support : ∀ i j, α i j ≠ 0 ↔ i = matching j) : False := by
  let J := {i : Fin d // group i = g}
  have inhabited : Nonempty J := by
    by_contra empty
    apply live
    ext i
    exact (empty ⟨i⟩).elim
  let a : J := Classical.choice inhabited
  let b := matching a
  have distinct : a.val ≠ b.val := fun equal => unfixed a (Subtype.ext equal.symm)
  let e := splitPhysicalBitPair a.val b.val distinct
  let β (i : Fin d) : ℝ := if group i = g then 1 else 0
  let H := cubeDisagreementLog 0 β
  have Hmem : H ∈ V := by
    have Hsymm : Hᵀ = H := by
      ext x y
      change 0 + (∑ j, if y j = x j then 0 else β j) = 0 + (∑ j, if x j = y j then 0 else β j)
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases equal : x j = y j <;> simp [equal,eq_comm]
    exact (shape H Hsymm).mpr ⟨0,β,fun i j equal => by simp only [β,equal],rfl⟩
  have entryNe : α a b ≠ 0 := (support a b).mpr (involutive a).symm
  let u := (Real.log 2 / 4) / (scale * α a b)
  let v := Real.log 2 / 2
  have factor : u * (scale * α a b) = Real.log 2 / 4 := by
    exact div_mul_cancel₀ _ (mul_ne_zero scaleNe entryNe)
  let A := u • B + v • H
  have member : A ∈ V := V.add_mem (V.smul_mem u inV) (V.smul_mem v Hmem)
  let R : Matrix (PairSpectatorBits a.val b.val) (PairSpectatorBits a.val b.val) ℝ :=
    fun x y => A (e.symm ((false,false),x)) (e.symm ((false,false),y))
  apply not_mem_of_pairedRotationLog a.val b.val distinct V series transpose
    (fun C inside symm => by
      obtain ⟨c,w,_,eq⟩ := (shape C symm).mp inside
      exact ⟨c,w,eq⟩) A R _ member
  intro x y
  let clear (x : Cube d) := e.symm ((false,false),(e x).2)
  let wedge : ℝ := bitSign (x a.val) * bitSign (y b.val) - bitSign (x b.val) * bitSign (y a.val)
  let hamming : ℝ := (if x a.val = y a.val then 0 else 1) + (if x b.val = y b.val then 0 else 1)
  have readB : B x y = (scale * α a b) * wedge + B (clear x) (clear y) := by
    rw [read x y, read (clear x) (clear y),
      matchedSkewLog_split_matchedPair group g α skew matching involutive support a distinct x y]
    change scale * ((α a b) * wedge + _) = _
    ring
  have readH : H x y = hamming + H (clear x) (clear y) :=
    tiedDisagreementLog_split_matchedPair group g a b distinct x y
  change u * B x y + v * H x y = v * hamming + (Real.log 2 / 4) * wedge +
    (u * B (clear x) (clear y) + v * H (clear x) (clear y))
  rw [readB,readH,← factor]
  ring

/-- The logarithmic space comprises exactly its tied symmetric part. -/
theorem all_log_symmetric_of_tied_disagreementPart_core
    (V : Submodule ℝ (Matrix (Cube d) (Cube d) ℝ))
    (mul : ∀ A ∈ V, ∀ B ∈ V, A * B ∈ V)
    (series : ∀ A ∈ V, ∀ B ∈ V, logOfExpSeries A B ∈ V)
    (transpose : ∀ A ∈ V, Aᵀ ∈ V)
    (rows : ∀ A ∈ V, ∀ i j, ∑ z, A i z = ∑ z, A j z)
    (shape : ∀ A : Matrix (Cube d) (Cube d) ℝ, Aᵀ = A →
      (A ∈ V ↔ ∃ c β, (∀ i j, group i = group j → β i = β j) ∧ A = cubeDisagreementLog c β))
    (A : Matrix (Cube d) (Cube d) ℝ) (member : A ∈ V) : Aᵀ = A := by
  by_contra nonsymmetric
  let S := A - Aᵀ
  have inside : S ∈ V := V.sub_mem member (transpose A member)
  have skew : Sᵀ = -S := by rw [Matrix.transpose_sub,Matrix.transpose_transpose,neg_sub]
  have live : S ≠ 0 := fun zero => nonsymmetric (sub_eq_zero.mp zero).symm
  obtain ⟨g,B,α,_,inV,nonzero,skewα,_,_,read,matching,back,unfixed,supported⟩ :=
    exists_tiedSkewLogMatching group V mul series shape S inside skew live (rows S inside)
  have scaleNe : (Real.sqrt ((2 : ℝ) ^ d))⁻¹ ^ 2 ≠ 0 := by positivity
  exact false_of_matchedSkewLog group V series transpose shape g B inV α nonzero skewα _ scaleNe
    read matching back unfixed supported

end SymPlGH.GHStatement
