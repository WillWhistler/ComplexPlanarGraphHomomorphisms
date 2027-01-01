module

public import SymPlGH.Problem.RealLanguagePublicSource
public import SymPlGH.Problem.Source.SourceRealSupportBatch
public import PlanarHom.RootedColorRestriction

/-!
# Public presentation of a colour-closed support restriction

A finite colour restriction has its own generated real field. Its
entries embed into the original exact field, and the source's checked
rooted restriction machine makes every planar query to the original
public GH problem. This includes isolated vertices and disconnected
input graphs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open SymPlGH.Reduction.Exact

/-- Generated field inclusion for the actual finite colour restriction. -/
def supportFieldInclusion {q : ℕ}
    (L : RealLanguage q 1 0) (X : Set (Fin q)) [Fintype X] :
    (L.supportFiniteLanguage X).field →ₐ[ℚ] L.field := by
  let e := (Fintype.equivFin X).symm
  exact IntermediateField.inclusion
    ((L.supportFiniteLanguage X).field_le_of_realization L.field
      (fun _ : Fin 1 => fun i j => L.matricesK 0 (e i).val (e j).val)
      (fun u : Fin 0 => u.elim0)
      (fun i => L.weightsK (e i).val)
      (fun _ _ _ => rfl) (fun u => u.elim0) (fun _ => rfl))

/-- The inclusion sends each restricted matrix entry to the
corresponding original entry. -/
theorem supportFieldInclusion_matrix {q : ℕ}
    (L : RealLanguage q 1 0) (X : Set (Fin q)) [Fintype X]
    (i j : Fin (Fintype.card X)) :
    supportFieldInclusion L X
      ((L.supportFiniteLanguage X).matricesK 0 i j) =
      L.matricesK 0 ((Fintype.equivFin X).symm i).val
        ((Fintype.equivFin X).symm j).val := by
  apply Subtype.ext
  rfl

/-- The restricted symmetric matrix has a public GH presentation in
the same fixed output field. -/
def supportPublicPresentation {q : ℕ}
    (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hs : ∀ i j, L.matrices 0 i j = L.matrices 0 j i)
    (X : Set (Fin q)) [Fintype X] :
    Presentation (Fintype.card X) where
  field := P.field
  interaction := {
    table i j := φ (L.matricesK 0
      ((Fintype.equivFin X).symm i).val
      ((Fintype.equivFin X).symm j).val)
    symmetric := by
      intro i j
      apply congrArg φ
      apply Subtype.ext
      exact hs _ _
  }

/-- Public nonhardness passes to any colour-closed support restriction
of a symmetric unit-weight real language. -/
theorem supportPublicPresentation_notTuringHard {q : ℕ}
    (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hw : ∀ i, φ (L.weightsK i) = 1)
    (hunit : ∀ i, L.weights i = 1)
    (hs : ∀ i j, L.matrices 0 i j = L.matrices 0 j i)
    (X : Set (Fin q)) [Fintype X]
    (hX : PlanarHom.RootedRestriction.ColorClosed (L.matrices 0) X)
    (hnot : ¬ IsTuringHard P) :
    ¬ IsTuringHard (supportPublicPresentation P L φ hs X) := by
  let S := L.supportFiniteLanguage X
  let Q := supportPublicPresentation P L φ hs X
  let ψ : S.field →ₐ[ℚ] Q.field.K :=
    φ.comp (supportFieldInclusion L X)
  have hS (i j : Fin (Fintype.card X)) :
      ψ (S.matricesK 0 i j) = Q.interaction.table i j := by
    change φ (supportFieldInclusion L X
      ((L.supportFiniteLanguage X).matricesK 0 i j)) =
      φ (L.matricesK 0 ((Fintype.equivFin X).symm i).val
        ((Fintype.equivFin X).symm j).val)
    rw [supportFieldInclusion_matrix]
  have hSunit : ∀ i, S.weights i = 1 := by
    intro i
    exact hunit _
  have hp : ∀ i, 0 < L.weights i := by
    intro i
    rw [hunit i]
    exact zero_lt_one
  let access := (realLanguageToPublicFiniteQuery P L φ hM hw).comp
    (L.supportFiniteStructuredFiniteQuery hs hp X hX)
  exact notTuringHard_of_publicFiniteQuery Q P
    (realLanguagePublicSourceFiniteQuery Q P S ψ hS hSunit access) hnot

end SymPlGH.GHStatement
