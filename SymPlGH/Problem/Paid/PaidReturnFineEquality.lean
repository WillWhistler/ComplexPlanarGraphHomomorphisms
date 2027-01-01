module

public import SymPlGH.Problem.Paid.PaidPlacedUnitLevel
public import SymPlGH.Problem.Flat.FlatGramUnitLevel
public import SymPlGH.Problem.Paid.PaidReturnScale
public import PlanarHom.Boolean
public import PlanarHom.ColoredGadgetReindex
public import PlanarHom.PlanarFaces

/-!
# Fine-label equality from a paid return

A normalized return reaches one precisely on the joint fine fibres.
The unit-level mask can then be paid by product interpolation. Only
entries in the placed domains are used in this construction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open PlanarHom PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.TypedGadgetAppend PlanarHom.HomogeneousSourceOrientation
open scoped BigOperators Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- Append the unit-level table of one normalized placed binary,
with a single certified payment for the old and new labels jointly. -/
theorem exists_paidUnitLevelMask
    {s t : Fin 2} {A : Matrix (Fin (l+r)) (Fin (l+r)) F.K}
    (Q : D.PaidNativeSchurBinary s t A) (scale : F.Kˣ)
    (range : ∀ i : Dom s, ∀ j : Dom t, ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
      F.complexEmbedding (A i.val j.val / (scale : F.K)) = (v : ℂ)) :
    ∃ E : Matrix (Fin (l+r)) (Fin (l+r)) F.K, ∃ P : D.PaidNativeSchurBinary s t E,
      (∃ rename : Fin Q.count → Fin P.count,
        ∀ i, P.tables (rename i) = Q.tables i ∧ P.policy (rename i) = Q.policy i) ∧
      ∀ i : Dom s, ∀ j : Dom t, E i.val j.val = unitValueMask (A i.val j.val / (scale : F.K)) := by
  have interval (x : Dom s) (y : Dom t) : ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
      F.complexEmbedding (Q.tables Q.selected x.val y.val / (scale : F.K)) = (v : ℂ) := by
    rw [Q.selectedTable]
    exact range x y
  obtain ⟨c,M,B,keep,mask,retains,placed,reads,⟨paid⟩⟩ := exists_paidPlacedUnitLevelMask
    F Q.tables (fun i : Fin 0 => i.elim0) Dom Q.policy emptyPolicies
    Q.selected s t Q.placed (scale : F.K) interval Q.access
  let P : D.PaidNativeSchurBinary s t (M mask) :=
    { count := c
      tables := M
      policy := B
      original := keep Q.original
      selected := mask
      originalTable := (retains Q.original).1.trans Q.originalTable
      originalPolicy := (retains Q.original).2.trans Q.originalPolicy
      selectedTable := rfl
      placed := placed
      access := paid }
  exact ⟨M mask,P,⟨keep,retains⟩,fun x y => by rw [reads,Q.selectedTable]⟩


set_option backward.isDefEq.respectTransparency false in
/-- Append the unit-level mask of a normalized same-shore return while
retaining the original language and every companion label. -/
theorem exists_paidFineEquality_of_normalizedReturn
    {B : Type} {tag : Fin 2} {A : Matrix (Fin (l+r)) (Fin (l+r)) F.K}
    (Q : D.PaidNativeSchurBinary tag tag A) (scale : F.Kˣ)
    (fine : Dom tag → B)
    (range : ∀ i j : Dom tag, ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
      F.complexEmbedding (A i.val j.val / (scale : F.K)) = (v : ℂ))
    (top : ∀ i j : Dom tag, A i.val j.val / (scale : F.K) = 1 ↔ fine i = fine j) :
    ∃ E : Matrix (Fin (l+r)) (Fin (l+r)) F.K, ∃ P : D.PaidNativeSchurBinary tag tag E,
      (∃ rename : Fin Q.count → Fin P.count,
        ∀ i, P.tables (rename i) = Q.tables i ∧ P.policy (rename i) = Q.policy i) ∧
      ∀ i j : Dom tag, F.complexEmbedding (E i.val j.val) = if fine i = fine j then 1 else 0 := by
  obtain ⟨E,P,rename,read⟩ := D.exists_paidUnitLevelMask Q scale range
  refine ⟨E,P,rename,fun i j => ?_⟩
  rw [read i j]
  simp only [unitValueMask,top i j]
  split_ifs <;> simp


end SymPlGH.TwoSorted.TwinPhaseCompletionData
