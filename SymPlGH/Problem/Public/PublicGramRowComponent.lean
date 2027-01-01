module

public import SymPlGH.Problem.Public.PublicGramCharts
public import SymPlGH.Problem.Public.PublicRowRestriction
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer

@[expose] public section

attribute [local simp] Function.swap

/-!
# Paid row-component restriction for a public block

The normalized row Gram has the same support as the original
Gram. Together with the original symmetric edge label it pays
the corner reduction to a selected row component.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.HomogeneousSourceOrientation PlanarHom.FiniteLanguageAliases
open SymPlGH.TwoSorted.NativeColumnCoupon
open SymPlGH.Reduction.Exact
open scoped Classical Matrix

variable {l r t : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The exact restriction to a Gram component reduces to the
original public symmetric block. Normalization changes no zeros. -/
theorem exists_nonhard_publicGramRowComponent
    {I : Type} [Fintype I] [Nonempty (Fin r)] (P : Presentation l r)
    (live : ∀ i, ∃ j, P.block i j ≠ 0)
    (classOf : Fin l → I) (sector : I) (rows : Fin t ≃ {i // classOf i = sector})
    (support : ∀ i j, (P.complexMatrix * P.complexMatrixᴴ) i j ≠ 0 ↔ classOf i = classOf j)
    (notHard : ¬ IsTuringHard P.symmetricBlockPresentation) :
    ∃ (Q : Presentation t r),
      (∀ i j, Q.complexMatrix i j = P.complexMatrix (rows i).val j) ∧
      ¬ IsTuringHard Q.symmetricBlockPresentation := by
  let D := crossDomains l r
  let e := leftDomainNumbering l r
  let f := rightDomainNumbering l r
  let M : Fin 1 → Matrix (Fin (l + r)) (Fin (l + r)) P.field.K :=
    fun _ => P.symmetricBlockPresentation.interaction.table
  let U : Fin 0 → Fin (l + r) → P.field.K := Fin.elim0
  obtain ⟨G,φ,H,embed,read,⟨available⟩⟩ := exists_paidNormalizedHermitianRowGram P.field
    M U D sidePolicies emptyPolicies 0 0 1 zero_ne_one (crossTypedPublicFieldFiniteQuery P)
  let N := appendOne (fun l i j => φ (M l i j)) H
  let B := appendOne sidePolicies (fun x y => x = (0 : Fin 2) ∧ y = 0)
  let forward := Fin.castAdd 1 (0 : Fin 1)
  let gram := Fin.last 1
  let P' := unmarkedPresentation G (fun i j => φ (P.block i j))
  have placed : B forward 1 0 := by simp only [B,forward,appendOne_old]; exact one_ne_zero
  have sameSide : B gram 0 0 := by simp only [B,gram,appendOne_aux,and_self]
  have entries (i : Fin l) (j : Fin r) :
      N forward (Fin.natAdd l j) (Fin.castAdd r i) = P'.block i j := by
    simp only [N,forward,appendOne_old]
    change φ (symmetricBlock P.block (Fin.natAdd l j) (Fin.castAdd r i)) = φ (P.block i j)
    rw [symmetricBlock_right_left]
  let W : Matrix (D 0) (D 1) ℂ := fun x y => P.field.complexEmbedding (M 0 x.val y.val)
  have cross (i : Fin l) (j : Fin r) : W (e i) (f j) = P.complexMatrix i j :=
    congrArg P.field.complexEmbedding (symmetricBlock_left_right P.block i j)
  have crossRead : W.submatrix e f = P.complexMatrix := Matrix.ext cross
  have gramRead : (W * Wᴴ).submatrix e e = P.complexMatrix * P.complexMatrixᴴ := by
    rw [← Matrix.submatrix_mul_equiv W Wᴴ e f e, ← Matrix.conjTranspose_submatrix,crossRead]
  have liveW (x : D 0) : ∃ y, W x y ≠ 0 := by
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,nz⟩ := live i
    exact ⟨f j,(cross i j).trans_ne ((map_ne_zero P.field.complexEmbedding).mpr nz)⟩
  have gramSupport (i j : Fin l) : N gram (Fin.castAdd r i) (Fin.castAdd r j) ≠ 0 ↔ classOf i = classOf j := by
    rw [show N gram = H from appendOne_aux _ _, ← map_ne_zero G.complexEmbedding,read]
    change unitNormalizedRowGram W (e i) (e j) ≠ 0 ↔ _
    rw [unitNormalizedRowGram_ne_zero_iff W liveW]
    have atIJ := congrFun (congrFun gramRead i) j
    change (W * Wᴴ) (e i) (e j) = (P.complexMatrix * P.complexMatrixᴴ) i j at atIJ
    rw [atIJ]
    exact support i j
  let costed := publicRowRestrictionFiniteQuery P' N B forward gram placed sameSide
    entries classOf sector rows gramSupport
  let Q := (restrictPhysicalColumn P'.transpose classOf sector rows).transpose
  refine ⟨Q,fun i j => ?_,notTuringHard_of_publicFiniteQuery Q.symmetricBlockPresentation
    P.symmetricBlockPresentation (available.comp costed) notHard⟩
  change SymPlGH.Bridge.qbarComplexEmbedding (G.intoQbar (φ (P.block (rows i).val j))) = _
  rw [embed]
  rfl

end SymPlGH.TwoSorted
