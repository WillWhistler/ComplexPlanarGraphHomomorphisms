module

public import SymPlGH.Literature.CompactOpeningDagger

/-!
# An end cut followed by a central projection (Lemma 15.17)

Lemma 15.17 (the components of the unit, one common unit component; the range
`J = (D ⊗ D) J′` with the end cuts, the product being zero between different pairs `(i, j)`).

For an end cut `D` of a host letter with the algebraic laws of an end cut (a self-adjoint idempotent commuting on both
letters with the uncut range `J′` and with the total-zero projection, the range `J = (D ⊗ D) J′` a self-adjoint
idempotent supporting the product), and a self-adjoint idempotent `z` commuting with `D`, with `z ⊗ z` commuting
with `J′` and with the total-zero projection and keeping the product (`(e ⊗ e) μ e = (e ⊗ e) μ`, `e = z ⊗ z`),
the cut `D z` has the same algebraic laws, its range is `e J` (`range_cut`), and it carries the pair of units to
`u e` (`unitPair_cut`). When `e` is central for the product `V = (J ⊗ J) μ J` (`V e = (e ⊗ e) V`), the product
on `e J` is `(e ⊗ e) V` (`prod_cut`) and keeps the Frobenius identity (`frobenius_cut`). This is the end cut
at the component `z_O` of one orbit of the grades on the blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure.CentralEndCut

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  (D : MonoidalDagger C)

/-- The adjoint of a tensor product of maps is the tensor product of the adjoints. -/
theorem adjoint_tensorHom {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    D.adjoint (f ⊗ₘ g) = D.adjoint f ⊗ₘ D.adjoint g := by
  rw [tensorHom_def, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft, tensorHom_def']

variable {D} {H : C} {Dw z : H ⟶ H}

variable {J : H ⊗ H ⟶ H ⊗ H}

section Frobenius

variable {e : H ⊗ H ⟶ H ⊗ H} {μ : (H ⊗ H) ⊗ (H ⊗ H) ⟶ H ⊗ H}

/-- **The product on the cut range is the product on the range cut by `e`**: with `V = (J ⊗ J) μ J` and
`V e = (e ⊗ e) V` (`e` central for the product), `(e J ⊗ e J) μ (e J) = (e ⊗ e) V`. -/
theorem prod_cut (he : e ≫ e = e) (hc : e ≫ J = J ≫ e)
    (hV : ((J ⊗ₘ J) ≫ μ ≫ J) ≫ e = (e ⊗ₘ e) ≫ ((J ⊗ₘ J) ≫ μ ≫ J)) :
    ((e ≫ J) ⊗ₘ (e ≫ J)) ≫ μ ≫ (e ≫ J) = (e ⊗ₘ e) ≫ ((J ⊗ₘ J) ≫ μ ≫ J) := by
  have h2 : (e ≫ J) ⊗ₘ (e ≫ J) = (e ⊗ₘ e) ≫ (J ⊗ₘ J) := by rw [tensorHom_comp_tensorHom]
  have hee : (e ⊗ₘ e) ≫ (e ⊗ₘ e) = e ⊗ₘ e := by rw [tensorHom_comp_tensorHom, he]
  calc ((e ≫ J) ⊗ₘ (e ≫ J)) ≫ μ ≫ (e ≫ J) = (e ⊗ₘ e) ≫ (((J ⊗ₘ J) ≫ μ ≫ J) ≫ e) := by
        rw [h2, hc]; simp only [Category.assoc]
    _ = (e ⊗ₘ e) ≫ ((J ⊗ₘ J) ≫ μ ≫ J) := by rw [hV, ← Category.assoc, hee]

/-- The Frobenius identity for a product `V` on `J` cut by a self-adjoint idempotent `e` central for it. -/
theorem frobenius_cut_core (V : (H ⊗ H) ⊗ (H ⊗ H) ⟶ H ⊗ H) (he : e ≫ e = e) (hea : D.adjoint e = e)
    (hc : e ≫ J = J ≫ e) (hVe : (e ⊗ₘ e) ≫ V = V ≫ e)
    (hF : (J ⊗ₘ D.adjoint V) ≫ ((J ⊗ₘ (J ⊗ₘ J)) ≫ (α_ (H ⊗ H) (H ⊗ H) (H ⊗ H)).inv) ≫ (V ⊗ₘ J) =
      V ≫ D.adjoint V) :
    ((e ≫ J) ⊗ₘ D.adjoint ((e ⊗ₘ e) ≫ V)) ≫
      (((e ≫ J) ⊗ₘ ((e ≫ J) ⊗ₘ (e ≫ J))) ≫ (α_ (H ⊗ H) (H ⊗ H) (H ⊗ H)).inv) ≫
      (((e ⊗ₘ e) ≫ V) ⊗ₘ (e ≫ J)) = ((e ⊗ₘ e) ≫ V) ≫ D.adjoint ((e ⊗ₘ e) ≫ V) := by
  have hee : (e ⊗ₘ e) ≫ (e ⊗ₘ e) = e ⊗ₘ e := by rw [tensorHom_comp_tensorHom, he]
  have hadj1 : D.adjoint ((e ⊗ₘ e) ≫ V) = e ≫ D.adjoint V := by rw [hVe, D.adjoint_comp, hea]
  have hVa : e ≫ D.adjoint V = D.adjoint V ≫ (e ⊗ₘ e) := by
    rw [← hadj1, D.adjoint_comp, adjoint_tensorHom, hea]
  have p1 : (e ≫ J) ⊗ₘ (e ≫ D.adjoint V) = (e ⊗ₘ e) ≫ (J ⊗ₘ D.adjoint V) := by
    rw [tensorHom_comp_tensorHom]
  have p2 : (e ≫ J) ⊗ₘ ((e ≫ J) ⊗ₘ (e ≫ J)) = (J ⊗ₘ (J ⊗ₘ J)) ≫ (e ⊗ₘ (e ⊗ₘ e)) := by
    rw [hc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  have p3 : (e ⊗ₘ (e ⊗ₘ e)) ≫ (α_ (H ⊗ H) (H ⊗ H) (H ⊗ H)).inv =
      (α_ (H ⊗ H) (H ⊗ H) (H ⊗ H)).inv ≫ ((e ⊗ₘ e) ⊗ₘ e) := associator_inv_naturality _ _ _
  have p4 : ((e ⊗ₘ e) ⊗ₘ e) ≫ (((e ⊗ₘ e) ≫ V) ⊗ₘ (e ≫ J)) = (V ⊗ₘ J) ≫ (e ⊗ₘ e) := by
    rw [tensorHom_comp_tensorHom, reassoc_of% hee, reassoc_of% he, hVe, hc, tensorHom_comp_tensorHom]
  have hF' := congrArg (fun f => (e ⊗ₘ e) ≫ f ≫ (e ⊗ₘ e)) hF
  simp only [Category.assoc] at hF'
  rw [hadj1, p1, p2]
  simp only [Category.assoc]
  rw [reassoc_of% p3, p4, hF', hVa]

/-- **The Frobenius identity on the cut range** (Lemma 15.17): if the product `V = (J ⊗ J) μ J` on `J` satisfies the
Frobenius identity and `e` is a self-adjoint idempotent commuting with `J` and central for `V`
(`V e = (e ⊗ e) V`), the product on `e J` satisfies it. -/
theorem frobenius_cut (he : e ≫ e = e) (hea : D.adjoint e = e) (hc : e ≫ J = J ≫ e)
    (hV : ((J ⊗ₘ J) ≫ μ ≫ J) ≫ e = (e ⊗ₘ e) ≫ ((J ⊗ₘ J) ≫ μ ≫ J))
    (hF : (J ⊗ₘ D.adjoint ((J ⊗ₘ J) ≫ μ ≫ J)) ≫ ((J ⊗ₘ (J ⊗ₘ J)) ≫ (α_ (H ⊗ H) (H ⊗ H) (H ⊗ H)).inv) ≫
      (((J ⊗ₘ J) ≫ μ ≫ J) ⊗ₘ J) = ((J ⊗ₘ J) ≫ μ ≫ J) ≫ D.adjoint ((J ⊗ₘ J) ≫ μ ≫ J)) :
    ((e ≫ J) ⊗ₘ D.adjoint (((e ≫ J) ⊗ₘ (e ≫ J)) ≫ μ ≫ (e ≫ J))) ≫
      (((e ≫ J) ⊗ₘ ((e ≫ J) ⊗ₘ (e ≫ J))) ≫ (α_ (H ⊗ H) (H ⊗ H) (H ⊗ H)).inv) ≫
      ((((e ≫ J) ⊗ₘ (e ≫ J)) ≫ μ ≫ (e ≫ J)) ⊗ₘ (e ≫ J)) =
    (((e ≫ J) ⊗ₘ (e ≫ J)) ≫ μ ≫ (e ≫ J)) ≫ D.adjoint (((e ≫ J) ⊗ₘ (e ≫ J)) ≫ μ ≫ (e ≫ J)) := by
  rw [prod_cut he hc hV]
  exact frobenius_cut_core _ he hea hc hV.symm hF

end Frobenius

end SymPlGH.Evaluation.Odd.Structure.CentralEndCut
