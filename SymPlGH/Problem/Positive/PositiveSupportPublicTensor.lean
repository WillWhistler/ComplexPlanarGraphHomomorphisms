module

public import SymPlGH.Problem.SupportPublicPresentation
public import SymPlGH.Problem.CostedBiasedTensorHardness
public import SymPlGH.Problem.Balanced.BalancedTensorNormalForm
public import PlanarHom.PositiveDefiniteSupportBlocks

/-!
# Public tensor form on a positive-definite support component

The source-paid colour restriction selects one numerical support
component. Public nonhardness transfers to that restricted exact
presentation. The costed common-cube and biased-factor theorems then
give the standard positive Ising tensor form on the component.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open Classical
open PlanarHom.Complexity
open PlanarHom.RootedRestriction
open PlanarHom.ClosedMatrixFamily
open PlanarHom.LogarithmicSupport
open PlanarHom.Boolean
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage

/-- A connected numerical support block of a positive-definite
nonnegative matrix has the standard Ising tensor form under literal
public GH nonhardness. All field and colour changes are costed. -/
theorem positiveDefinite_supportBlockTensor_of_publicNonhard
    {q : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hw : ∀ i, φ (L.weightsK i) = 1)
    (hunit : ∀ i, L.weights i = 1)
    (hs : ∀ i j, L.matrices 0 i j = L.matrices 0 j i)
    (hpd : (L.matrices 0).PosDef)
    (hnn : ∀ i j, 0 ≤ L.matrices 0 i j)
    (hnot : ¬ IsTuringHard P)
    (c : (colorSupport (L.matrices 0) hs).ConnectedComponent) :
    ∃ d : ℕ, ∃ e : c.supp ≃ Cube d, ∃ γ : ℝ, ∃ ρ : Fin d → ℝ,
      0 < γ ∧ (∀ r, 0 < ρ r ∧ ρ r < 1) ∧
      ∀ i j : c.supp,
        L.matrices 0 i.val j.val = γ * tensor ρ (e i) (e j) := by
  let S := L.supportFiniteLanguage c.supp
  let e := (Fintype.equivFin c.supp).symm
  letI : Nonempty c.supp := c.nonempty_supp.to_subtype
  letI : Nonempty (Fin (Fintype.card c.supp)) := ⟨⟨0, Fintype.card_pos⟩⟩
  have hSunit : ∀ i, S.weights i = 1 := fun i => hunit (e i).val
  have hSpos : (S.matrices 0).PosDef :=
    PlanarHom.posDef_principal (L.matrices 0) hpd
      (fun i => (e i).val) (Subtype.val_injective.comp e.injective)
  let iso : offDiagonalSupport (S.matrices 0) hSpos.1 ≃g c.toSimpleGraph := {
    toEquiv := e
    map_rel_iff' := by
      intro i j
      change ((e i).val ≠ (e j).val ∧
          L.matrices 0 (e i).val (e j).val ≠ 0) ↔
        (i ≠ j ∧ L.matrices 0 (e i).val (e j).val ≠ 0)
      constructor
      · rintro ⟨hne, hm⟩
        exact ⟨fun hij => hne (congrArg (fun i => (e i).val) hij), hm⟩
      · rintro ⟨hne, hm⟩
        exact ⟨fun hij => hne (e.injective (Subtype.ext hij)), hm⟩ }
  have hSconn : (offDiagonalSupport (S.matrices 0) hSpos.1).Connected :=
    c.connected_toSimpleGraph.map iso.symm.toHom iso.symm.surjective
  have hSnn : ∀ i j, 0 ≤ S.matrices 0 i j := fun i j => hnn _ _
  let Q := supportPublicPresentation P L φ hs c.supp
  let ψ : S.field →ₐ[ℚ] Q.field.K :=
    φ.comp (supportFieldInclusion L c.supp)
  have hSmatrix (i j : Fin (Fintype.card c.supp)) :
      ψ (S.matricesK 0 i j) = Q.interaction.table i j := by
    change φ (supportFieldInclusion L c.supp
      ((L.supportFiniteLanguage c.supp).matricesK 0 i j)) =
      φ (L.matricesK 0 (e i).val (e j).val)
    rw [supportFieldInclusion_matrix]
  have hSweight (i : Fin (Fintype.card c.supp)) :
      ψ (S.weightsK i) = 1 := by
    have he : S.weightsK i = 1 := congrFun (S.weightsK_eq_one hSunit) i
    simp only [he, map_one]
  have hnotS : ¬ IsTuringHard Q :=
    supportPublicPresentation_notTuringHard P L φ hM hw hunit hs
      c.supp (component_colorClosed (L.matrices 0) hs c) hnot
  have hmember : S.matrices 0 ∈ S.ordinaryCostedFamily :=
    S.ordinaryCostedFamily_generator hSpos.1
  have hnonempty : ∃ H, Admissible S.ordinaryCostedFamily H :=
    ⟨S.matrices 0, ⟨hmember, hSnn, hSpos, hSconn⟩⟩
  obtain ⟨d, f, γ, F, hγ, _, hF, hsource⟩ :=
    costedConnectedBalancedTensor_of_publicNonhard
      Q S ψ hSmatrix hSweight hSunit hnonempty hnotS
      (S.matrices 0) hmember hSpos hSnn hSconn
  obtain ⟨d', f', γ', ρ, hγ', hρ, he⟩ :=
    balancedTensor_positiveDefiniteTensorForm
      (S.matrices 0) f γ hγ F
      (fun r => (hF r).1)
      (fun r i j => (hF r).2.1 i j)
      (fun r => (hF r).2.2.2)
      hsource
  refine ⟨d', e.symm.trans f', γ', ρ, hγ', hρ, ?_⟩
  intro i j
  have h := congrFun (congrFun he (f' (e.symm i))) (f' (e.symm j))
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Pi.smul_apply,
    smul_eq_mul] at h
  simpa only [S, supportFiniteLanguage, e, Equiv.apply_symm_apply,
    Equiv.trans_apply] using h

end SymPlGH.GHStatement
