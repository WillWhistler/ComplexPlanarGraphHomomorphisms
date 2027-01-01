module

public import SymPlGH.Hardness.Ordinary.ClassLevelAccess
public import SymPlGH.Hardness.Ordinary.ClassDiamond

/-!
# Insertable lists of matrices on indices (Section 31.1)

A finite list of matrices on the colours is insertable if the value of every planar graph over the
list, with the matrix of the problem on its other edges, is computed in polynomial time with an
oracle for the problem; a list of matrices on indices is insertable if the list of their pullbacks
is. A class palette `Pal` of `P` that carries the physical edge is such a list, given with its
reduction (`ClassPalette`), and `PaletteInsertable L Pal M` says that the pullback of `M` is carried by
`Pal` (with the access of such lists, `levelAccess_insertable`, in `ClassLevelAccess`). "If `Y` is insertable, then `Y'` is insertable" is the statement that every such palette
carrying `Y` extends to one carrying `Y'` as well.

* `PaletteInsertable.exists_smul`: a nonzero algebraic multiple of an insertable matrix is insertable
  together with the list.
* `PaletteInsertable.exists_diam`: the diamond of an insertable real symmetric matrix is insertable
  together with the list (a network on indices, Section 31.1).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom PlanarHom.TwoTerminal SymPlGH.TwoSorted
open SymPlGH.Reduction.Exact SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.ProductPullback
open scoped BigOperators Classical ComplexConjugate

variable {q : ℕ} {P : Presentation q}

variable {L : OrdLift P}

theorem PaletteInsertable.mono {Pal Pal' : ClassPalette P} (h : Pal.Extends Pal')
    {M : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : PaletteInsertable L Pal M) : PaletteInsertable L Pal' M := by
  obtain ⟨R, hR, read⟩ := hM
  exact ⟨R, h _ hR, read⟩

theorem classPullback_smul (c : Qbar) (R : Matrix (Fin L.order) (Fin L.order) Qbar) :
    classPullback L (c • R) = c • classPullback L R := by
  ext x y
  rfl

/-- **A multiple of an insertable matrix**: every palette carrying the edge and `M` extends to one
carrying `c M`, for an algebraic `c`. -/
theorem PaletteInsertable.exists_smul {Pal : ClassPalette P} {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hM : PaletteInsertable L Pal M) (γ : Qbar) (c : ℝ)
    (hγ : SymPlGH.Bridge.qbarComplexEmbedding γ = c) :
    ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧ PaletteInsertable L Pal' (fun a b => c * M a b) := by
  obtain ⟨R, hR, read⟩ := hM
  obtain ⟨Pal', ext, hc⟩ := Pal.exists_smul hR γ
  refine ⟨Pal', ext, γ • R, by rw [classPullback_smul]; exact hc, fun a b => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, hγ, read]
  push_cast
  ring

/-- **The diamond of an insertable matrix**: every palette carrying the edge and a real symmetric
`M` extends to one carrying the diamond of `M`. -/
theorem PaletteInsertable.exists_diam {Pal : ClassPalette P} (hedge : Pal.Carries (edgeQbar P))
    {M : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : PaletteInsertable L Pal M)
    (hsym : ∀ a b, M a b = M b a) :
    ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧ PaletteInsertable L Pal' (realDiam L.core M) := by
  obtain ⟨R, hR, read⟩ := hM
  obtain ⟨Pal₁, ext₁, h₁⟩ := Pal.exists_physicalNetwork hedge ![R]
    (fun i => by fin_cases i; exact hR) (N := classPullback L (classDiamond L R)) (by
      rw [classPullback_classDiamond]
      refine ⟨Bool ⊕ Empty, OppositeDiamondEdges L.period PUnit, inferInstance, inferInstance,
        expandedOppositeDiamond L.period TwoTerminal.singleEdge,
        expandedOppositeDiamond_planarEdgeGadget L.period _
          TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget,
        Sum.elim (fun _ => edgeQbar P) (fun _ => classPullback L R), ?_, 1, ?_⟩
      · rintro (e | e)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨0, rfl⟩
      · ext i j
        rw [Units.val_one, one_smul, coloredSignature_expandedOppositeDiamond, coloredSignature_const,
          signature_singleEdge]
        rfl)
  let x₀ := classRep P L ⟨0, L.order_pos⟩
  let A := armQbar L x₀ x₀ x₀ x₀
  have hA : SymPlGH.Bridge.qbarComplexEmbedding A = L.scale ^ (2 * L.period) := by
    rw [armQbar_image]
    have hu := star_mul_self_of_torsion L.period_pos
      (OrdinaryLift.core_torsion' (M := edge P) L (L.rowClass x₀) (L.rowClass x₀))
    simp only [diamW, map_mul, Complex.conj_conj]
    rw [Complex.star_def] at hu
    linear_combination L.scale ^ (2 * L.period) *
      (conj (L.core (L.rowClass x₀) (L.rowClass x₀)) * L.core (L.rowClass x₀) (L.rowClass x₀) + 1)
        * hu
  have hscale : L.scale ^ (2 * L.period) ≠ 0 := pow_ne_zero _ L.scale_ne_zero
  have ht : (L.rowSize : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr L.rowSize_pos.ne'
  obtain ⟨Pal₂, ext₂, h₂⟩ := Pal₁.exists_smul h₁ (A * (L.rowSize : Qbar) ^ 2)⁻¹
  refine ⟨Pal₂, ext₁.trans ext₂, (A * (L.rowSize : Qbar) ^ 2)⁻¹ • classDiamond L R,
    by rw [classPullback_smul]; exact h₂, fun i j => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, classDiamond_image, map_inv₀, map_mul, hA,
    map_pow, map_natCast]
  simp only [read]
  rw [diamond_sum_real M hsym]
  field_simp

end SymPlGH.Hardness.Ordinary
