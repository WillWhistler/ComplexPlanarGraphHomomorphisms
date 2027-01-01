module

public import SymPlGH.Problem.Native.NativeQuotientReturnCompletion
public import SymPlGH.Problem.Source.SourceDomainWordExpansionBatch
public import SymPlGH.Problem.Native.NativeNeutralUniformWidths
public import SymPlGH.Problem.ClassIncidenceGrid

/-!
# Paid positive row moments of full-diagonal quotient returns

A power uses a finite word of the selected chord at each occurrence.
This preserves its two placed endpoints and the original palette.
The paid unary readouts apply to the resulting class row moments.
-/

@[expose] public section

noncomputable section

set_option Elab.async false

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation PlanarHom.Structures
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q}
variable {tag : Fin 2}

local notation "Dom" => crossDomains l r

namespace PaidNativeSchurBinary

variable {A : Matrix (Fin (l+r)) (Fin (l+r)) F.K}

set_option backward.proofsInPublic true in
/-- The fixed parallel word leaves all old labels in their existing
places and appends the corresponding entrywise power. -/
def hadamardPowerPayment (Q : D.PaidNativeSchurBinary tag tag A) (n : ℕ) :
    D.PaidNativeSchurBinary tag tag (fun i j => A i j ^ n) := by
  let value : Matrix (Fin (l+r)) (Fin (l+r)) F.K := fun i j => Q.tables Q.selected i j ^ n
  let word : Fin (Q.count+1) → List (Fin Q.count) := appendOne (fun i => [i]) (List.replicate n Q.selected)
  let policy := Q.policy Q.selected
  have legal (i : Fin (Q.count+1)) (x y : Fin 2) (h : appendOne Q.policy policy i x y) :
      ∀ j ∈ word i, Q.policy j x y := by
    revert h
    refine Fin.lastCases ?_ ?_ i
    · intro h j hj
      have equals : j = Q.selected := List.eq_of_mem_replicate (by simpa only [word,appendOne_aux] using hj)
      simpa only [equals,appendOne_aux] using h
    · intro i
      rw [show i.castSucc = i.castAdd 1 from Fin.ext rfl]
      intro h j hj
      simp only [word,appendOne_old,List.mem_singleton] at hj
      simpa only [appendOne_old,hj] using h
  have tables : wordMatrices word Q.tables = appendOne Q.tables value := by
    funext i x y
    refine Fin.lastCases ?_ ?_ i
    · rw [appendOne_aux]
      simp only [wordMatrices,word,appendOne_aux,List.map_replicate,List.prod_replicate,value]
    · intro i
      rw [show i.castSucc = i.castAdd 1 from Fin.ext rfl]
      simp only [wordMatrices,word,appendOne_old,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have expanded := domainBinaryWordExpansionStructuredFiniteQuery F.planarHomBasis word Q.tables
    (fun i : Fin 0 => i.elim0) (fun _ => 1) Dom (appendOne Q.policy policy) Q.policy emptyPolicies legal
  rw [tables] at expanded
  refine {
    count := Q.count + 1
    tables := appendOne Q.tables value
    policy := appendOne Q.policy policy
    original := Fin.castAdd 1 Q.original
    selected := Fin.last Q.count
    originalTable := (appendOne_old _ _ _).trans Q.originalTable
    originalPolicy := (appendOne_old _ _ _).trans Q.originalPolicy
    selectedTable := by
      rw [appendOne_aux]
      change (fun i j => Q.tables Q.selected i j ^ n) = _
      rw [Q.selectedTable]
    placed := by rw [appendOne_aux]; exact Q.placed
    access := Q.access.comp expanded }

end PaidNativeSchurBinary

namespace PaidQuotientPump

/-- Positive full-diagonal class returns have equal row moments at
every positive order, by payment of the parallel word. -/
theorem uniformRowMoments_of_nonhard (Q : D.PaidQuotientPump tag)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (nonhard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (width : ℕ) (width_pos : 0 < width)
    (fibres : ∀ a, Nat.card {i : crossDomains l r tag // D.quotientClass i.val = a} = width)
    (diagonal : ∀ i, 0 < Q.real_table i i)
    (i j : Fin q) (n : ℕ) : ∑ x, Q.real_table i x ^ n = ∑ x, Q.real_table j x ^ n := by
  let project (s : Fin 2) (i : Dom s) := D.quotientClass i.val
  have onto (s : Fin 2) : Function.Surjective (project s) := D.quotientClass_surjective reduced s
  let _ : Nonempty (Dom 0) := ⟨(onto 0 i).choose⟩
  let _ : Nonempty (Dom 1) := ⟨(onto 1 i).choose⟩
  let A : Matrix (Fin q) (Fin q) ℝ := fun x y => Q.real_table x y ^ n
  have read (a b : Dom tag) : F.complexEmbedding (Q.ambientTable a.val b.val ^ n) =
      (A (project tag a) (project tag b) : ℂ) := by
    rw [map_pow,Q.pullback,Q.read,Complex.ofReal_pow]
  have nonnegative (x y : Fin q) : 0 ≤ A x y := pow_nonneg (Q.nonnegative x y) _
  have rowPositive (x : Fin q) : 0 < ∑ y, A x y :=
    (pow_pos (diagonal x) n).trans_le (Finset.single_le_sum (fun y _ => nonnegative x y) (Finset.mem_univ x))
  have uniform := D.paidNeutralClassReturn_positive_readouts_constant reduced zeroFree nonhard
    (Q.payment.hadamardPowerPayment n) (project tag) (onto tag)
    (fun a b => (D.nativeTwins_iff_quotientClass tag a b).mp) width width_pos fibres A read nonnegative
  exact uniform.1 i j (rowPositive i) (rowPositive j)

/-- Diagonal, support, and twin widths of the paid quotient table
are uniform on the whole live shore. -/
theorem uniformWidths_of_nonhard (Q : D.PaidQuotientPump tag)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (nonhard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (width : ℕ) (width_pos : 0 < width)
    (fibres : ∀ a, Nat.card {i : crossDomains l r tag // D.quotientClass i.val = a} = width)
    (diagonal : ∀ i, 0 < Q.real_table i i) (base : Fin q) :
    (∀ i, Q.real_table i i = Q.real_table base base) ∧
    (∀ i, Nat.card {j // Q.real_table i j ≠ 0} = Nat.card {j // Q.real_table base j ≠ 0}) ∧
    (∀ i, Nat.card {j // Q.real_table i = Q.real_table j} = Nat.card {j // Q.real_table base = Q.real_table j}) := by
  let project (s : Fin 2) (i : Dom s) := D.quotientClass i.val
  have onto (s : Fin 2) : Function.Surjective (project s) := D.quotientClass_surjective reduced s
  let _ : Nonempty (Dom 0) := ⟨(onto 0 base).choose⟩
  let _ : Nonempty (Dom 1) := ⟨(onto 1 base).choose⟩
  have read (a b : Dom tag) : F.complexEmbedding (Q.ambientTable a.val b.val) =
      (Q.real_table (project tag a) (project tag b) : ℂ) := by rw [Q.pullback,Q.read]
  have uniform := D.paidNeutralClassReturn_positive_readouts_constant reduced zeroFree nonhard
    Q.payment (project tag) (onto tag) (fun a b => (D.nativeTwins_iff_quotientClass tag a b).mp)
    width width_pos fibres Q.real_table read Q.nonnegative
  have same i := uniform.2.1 i base (diagonal i) (diagonal base)
  have moments (i : Fin q) (n : ℕ) (_ : 0 < n) :
      ∑ j, (Q.real_table i j ^ 2) ^ n = ∑ j, (Q.real_table base j ^ 2) ^ n := by
    simp only [← pow_mul]
    exact Q.uniformRowMoments_of_nonhard reduced zeroFree nonhard width width_pos fibres diagonal i base (2*n)
  refine ⟨same,fun i => rowSupportCard_eq_of_evenMoments _ _ (Q.nonnegative i) (Q.nonnegative base) (moments i),?_⟩
  let c := Q.real_table base base
  have level (i : Fin q) : {j // Q.real_table i = Q.real_table j} ≃ {j // Q.real_table i j = c} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun j => (posSemidef_entry_eq_diagonal_iff_row _ Q.psd c same i j).symm)
  intro i
  rw [Nat.card_congr (level i),Nat.card_congr (level base)]
  exact rowValueCard_eq_of_evenMoments _ _ (Q.nonnegative i) (Q.nonnegative base) (moments i) c (diagonal base).le

end PaidQuotientPump
end SymPlGH.TwoSorted.TwinPhaseCompletionData
