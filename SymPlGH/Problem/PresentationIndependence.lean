module

public import SymPlGH.Problem.CommonPresentationField

/-!
# Complexity branches depend only on the algebraic GH matrix

Two fixed exact fields representing the same matrix in `Qbar` embed into a
common finite exact field. The common-field interactions coincide entrywise,
so the public algorithm and adaptive hardness predicates agree. Thus one
proved presentation per algebraic matrix suffices for the challenge statement.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- Presentations of the same algebraic matrix have identical public
complexity branches, even when neither coefficient field contains the other. -/
theorem sameDenotation_branches_iff {q : ℕ}
    (P Q : Presentation q) (hden : P.denotation = Q.denotation) :
    (IsTuringHard P ↔ IsTuringHard Q) ∧
    (HasPolynomialTimeAlgorithm P ↔
      HasPolynomialTimeAlgorithm Q) := by
  let H := P.field.commonField Q.field
  let φ := P.field.intoCommonLeft Q.field
  let ψ := P.field.intoCommonRight Q.field
  have htable (i j : Fin q) :
      (P.mapField H φ).interaction.table i j =
        (Q.mapField H ψ).interaction.table i j := by
    apply H.intoQbar.injective
    have hentry := congrArg
      (fun M : SymmetricInteraction Qbar q => M.table i j) hden
    change P.field.intoQbar (P.interaction.table i j) =
      Q.field.intoQbar (Q.interaction.table i j) at hentry
    change H.intoQbar (φ (P.interaction.table i j)) =
      H.intoQbar (ψ (Q.interaction.table i j))
    simpa only [H, φ, ψ,
      ExactFieldPresentation.intoCommonLeft_intoQbar,
      ExactFieldPresentation.intoCommonRight_intoQbar] using hentry
  have heq : P.mapField H φ = Q.mapField H ψ := by
    change ({ field := H, interaction := P.interaction.map φ.toRingHom } :
      Presentation q) =
      ({ field := H, interaction := Q.interaction.map ψ.toRingHom } :
        Presentation q)
    apply congrArg (fun interaction : SymmetricInteraction H.K q =>
      ({ field := H, interaction := interaction } : Presentation q))
    apply SymmetricInteraction.ext_table
    exact htable
  have hp := P.mapField_branches_iff H φ
  have hq := Q.mapField_branches_iff H ψ
  constructor
  · constructor
    · intro hard
      have h := hp.1.mpr hard
      rw [heq] at h
      exact hq.1.mp h
    · intro hard
      have h := hq.1.mpr hard
      rw [← heq] at h
      exact hp.1.mp h
  · constructor
    · intro easy
      have h := hp.2.mpr easy
      rw [heq] at h
      exact hq.2.mp h
    · intro easy
      have h := hq.2.mpr easy
      rw [← heq] at h
      exact hp.2.mp h

end SymPlGH.GHStatement
