module

public import SymPlGH.Evaluation.Symmetric.LabelRegularFibre

@[expose] public section

attribute [local simp] Function.swap

/-!
# Labels of a pointed category reindexed along an equivalence

Lemma 17.16: the regular weak fibre is indexed by a set of simple
representatives, and the fermionic fibre writes these representatives as pairs `(b, s)` of a label and an exponent
of the fermion. Reindexing the labels along an equivalence `e : Lab' ≃ Lab` keeps their objects
(`PointedLabels.reindex`), so the regular fibre of a reading over the reindexed labels has the coordinates of the old
fibre at the image labels (`regularFibre_reindex_Idx`, by definition).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  {d : MonoidalDagger Q} {Lab Lab' : Type}

namespace PointedLabels

/-- **The labels reindexed along an equivalence**: the label `a` of the new index set is the object of the old
label `e a`. -/
def reindex (P : PointedLabels d Lab) (e : Lab' ≃ Lab) : PointedLabels d Lab' where
  obj a := P.obj (e a)
  scalar a f := P.scalar (e a) f
  off {a b} h f := P.off (fun h' => h (e.injective h')) f
  id_ne a := P.id_ne (e a)
  resolve X := by
    obtain ⟨n, l, w, iso, total⟩ := P.resolve X
    have h : ∀ i, P.obj (e (e.symm (l i))) = P.obj (l i) := fun i => by rw [e.apply_symm_apply]
    have adj : ∀ {A B : Q} (h : A = B), d.adjoint (eqToHom h) = eqToHom h.symm := by
      intro A B h
      subst h
      simp [d.adjoint_id]
    refine ⟨n, fun i => e.symm (l i), fun i => eqToHom (h i) ≫ w i, fun i => ?_, ?_⟩
    · rw [d.adjoint_comp, adj, Category.assoc, ← Category.assoc (w i), iso i, Category.id_comp, eqToHom_trans,
        eqToHom_refl]
    · rw [← total]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [d.adjoint_comp, adj, Category.assoc, ← Category.assoc (eqToHom (h i).symm), eqToHom_trans, eqToHom_refl,
        Category.id_comp]

end PointedLabels

variable [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] [Fintype Lab]
  [DecidableEq Lab] [Fintype Lab'] [DecidableEq Lab'] {L : Type} {F : Alphabet L}

end SymPlGH.Evaluation.Symmetric
