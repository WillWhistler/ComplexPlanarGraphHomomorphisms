module

public import SymPlGH.Problem.RealLanguagePromisedHardness
public import PlanarHom.NonnegativeSupportShapesBasic

/-!
# Basic zero-one components as allowed nonnegative blocks

The three literal zero-one support components in Liu–Meng Proposition 5.1
fit Theorem 1.1's allowed-block interface with an empty Ising tensor and
unit amplitudes. The component hypotheses include nonemptiness, so no
empty colour chart is smuggled into the construction.
-/

@[expose] public section

noncomputable section
open Classical

namespace SymPlGH.GHStatement

open PlanarHom.Structures
open PlanarHom.ZeroOneBasicStructure
open PlanarHom.NonnegativeSupportShapes

private def trivialCubeEquiv {C D : Type}
    (e : C ≃ D) : C ≃ D × PlanarHom.Boolean.Cube 0 where
  toFun x := (e x, fun i => i.elim0)
  invFun p := e.symm p.1
  left_inv x := by simp
  right_inv p := by
    apply Prod.ext
    · exact e.apply_symm_apply p.1
    · exact Subsingleton.elim _ _

/-- Every basic zero-one component is an allowed Theorem 1.1 block.
The two colour shores may have different sizes. -/
theorem allowedBlock_of_basicZeroOne
    {C : Type} [Fintype C] (M : Matrix C C ℝ)
    (h : BasicZeroOneComponent M) : AllowedBlock M := by
  rcases h with ⟨hne, hones⟩ | ⟨side, hsurj, hsides⟩ | ⟨hne, hsub, hzero⟩
  · letI : Nonempty C := hne
    let k := Fintype.card C
    let e : C ≃ Fin k × PlanarHom.Boolean.Cube 0 :=
      trivialCubeEquiv (Fintype.equivFin C)
    refine .positive k 0 Fintype.card_pos
      (fun _ => 1) (fun u => u.elim0)
      (fun _ => by norm_num) (fun u => u.elim0) e ?_
    intro i j
    simp [hones i j, PlanarHom.Boolean.tensor_empty]
  · let P : C → Prop := fun i => side i = false
    let X := {i : C // P i}
    let Y := {i : C // ¬P i}
    have hX : Nonempty X := by
      obtain ⟨i, hi⟩ := hsurj false
      exact ⟨⟨i, hi⟩⟩
    have hY : Nonempty Y := by
      obtain ⟨i, hi⟩ := hsurj true
      exact ⟨⟨i, by simp [P, hi]⟩⟩
    letI : Nonempty X := hX
    letI : Nonempty Y := hY
    let k := Fintype.card X
    let l := Fintype.card Y
    let f : (Fin k ⊕ Fin l) ≃ C :=
      (Equiv.sumCongr (Fintype.equivFin X).symm
        (Fintype.equivFin Y).symm).trans (Equiv.sumCompl P)
    let e : C ≃ (Fin k ⊕ Fin l) × PlanarHom.Boolean.Cube 0 :=
      trivialCubeEquiv f.symm
    have hfL (i : Fin k) : side (f (.inl i)) = false :=
      ((Fintype.equivFin X).symm i).property
    have hfR (j : Fin l) : side (f (.inr j)) = true := by
      have hh : side (f (.inr j)) ≠ false :=
        ((Fintype.equivFin Y).symm j).property
      cases hs : side (f (.inr j)) <;> simp_all
    refine .bipartite k l 0 Fintype.card_pos Fintype.card_pos
      (fun _ => 1) (fun _ => 1) (fun u => u.elim0)
      (fun _ => by norm_num) (fun _ => by norm_num)
      (fun u => u.elim0) e ?_
    intro i j
    have hi : i = f (f.symm i) := (f.apply_symm_apply i).symm
    have hj : j = f (f.symm j) := (f.apply_symm_apply j).symm
    rw [hsides i j]
    conv_lhs => rw [hi, hj]
    simp only [e, trivialCubeEquiv, PlanarHom.Boolean.tensor_empty, mul_one]
    cases hfi : f.symm i with
    | inl a =>
        cases hfj : f.symm j with
        | inl b => simp [hfi, hfj, hfL, bipartiteAmplitude]
        | inr b => simp [hfi, hfj, hfL, hfR, bipartiteAmplitude]
    | inr a =>
        cases hfj : f.symm j with
        | inl b => simp [hfi, hfj, hfL, hfR, bipartiteAmplitude]
        | inr b => simp [hfi, hfj, hfR, bipartiteAmplitude]
  · let e : C ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ => Classical.choice hne
      left_inv := fun i => hsub.allEq _ _
      right_inv := fun u => by cases u; rfl
    }
    exact .zero e (by intro i j; exact congrFun (congrFun hzero i) j)

/-- Literal basic forms on every numerical support component imply the
whole-matrix structural predicate used by Theorem 1.1. -/
theorem nonnegativeClass_of_basicZeroOne_support
    {C : Type} [Fintype C] (M : Matrix C C ℝ)
    (hs : ∀ i j, M i j = M j i)
    (hbasic : ∀ c :
      (PlanarHom.RootedRestriction.colorSupport M hs).ConnectedComponent,
      BasicZeroOneComponent
        (fun i j : c.supp => M i.val j.val)) :
    NonnegativeClass M := by
  apply nonnegativeClass_of_supportBlocks M hs
  intro c
  letI : Fintype c.supp := Fintype.ofFinite _
  exact allowedBlock_of_basicZeroOne _ (hbasic c)

end SymPlGH.GHStatement
