module

public import SymPlGH.Decision.Spaces.Pair.EnvelopeFunctor
public import SymPlGH.Decision.Spaces.Pair.EnvelopeSums
public import SymPlGH.Decision.Spaces.Pair.RegularBim
public import SymPlGH.Evaluation.Odd.Detectors.AmbientStates

/-!
# Pointed labels of a matrix envelope and the regular realization of an envelope

See Lemma 17.16 (the regular weak fibre over `k^J`) and Sections 43 and 44 (sums and ranges are formal).

The labels of a category with pointed labels are labels of its matrix envelope, as one-summand
objects (`PointedLabels.envelope`): arrows between one-summand objects are the arrows of the category,
and an object of the envelope, a finite formal sum, resolves through the union of the resolutions of
its summands, each placed at its own address. So the regular bimodule realization over `ℂ^Lab` applies
to the envelope with the same labels, and composed with the functor induced on the envelopes by a
strong monoidal functor `Φ : C ⥤ Q` that kills no nonzero arrow, commutes with the daggers and has
unitary comparisons, it realizes the envelope of `C` over `ℂ^Lab`
(`exists_envelope_labelRealization`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open scoped Classical

universe u v u'

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {dQ : MonoidalDagger Q} {Lab : Type}

namespace PointedLabels

variable (P : PointedLabels dQ Lab)

section Resolution

variable {X : Mat_ Q} {n : X.ι → ℕ} (l : ∀ i, Fin (n i) → Lab) (v : ∀ i m, P.obj (l i m) ⟶ X.X i)

/-- The arrow from the label of a resolving summand to a sum, placed at its address. -/
def placed (s : Σ i, Fin (n i)) (j : X.ι) : P.obj (l s.1 s.2) ⟶ X.X j :=
  if h : s.1 = j then v s.1 s.2 ≫ eqToHom (congrArg X.X h) else 0

/-- The placed vector at its own summand `i` and index `m` is `v i m`. -/
theorem placed_self (i : X.ι) (m : Fin (n i)) : placed P l v ⟨i, m⟩ i = v i m := by
  simp [placed]

/-- The placed vector vanishes at other summands. -/
theorem placed_other (s : Σ i, Fin (n i)) (j : X.ι) (h : s.1 ≠ j) : placed P l v s j = 0 := dite_eq_right h

end Resolution

/-- **The labels of a matrix envelope**: the one-summand objects of the labels. -/
def envelope : PointedLabels (Envelope.monoidalDagger dQ) Lab where
  obj a := (Mat_.embedding Q).obj (P.obj a)
  scalar a f := by
    obtain ⟨c, hc⟩ := P.scalar a (f PUnit.unit PUnit.unit)
    refine ⟨c, Mat_.hom_ext _ _ fun i j => ?_⟩
    cases i; cases j
    change f PUnit.unit PUnit.unit = c • (𝟙 ((Mat_.embedding Q).obj (P.obj a)) : Mat_.Hom _ _) PUnit.unit PUnit.unit
    rw [Mat_.id_apply_self]
    exact hc
  off h f := Mat_.hom_ext _ _ fun i j => by
    cases i; cases j
    exact P.off h (f PUnit.unit PUnit.unit)
  id_ne a h := P.id_ne a (by
    have e := congrFun (congrFun h PUnit.unit) PUnit.unit
    change (𝟙 ((Mat_.embedding Q).obj (P.obj a)) : Mat_.Hom _ _) PUnit.unit PUnit.unit = 0 at e
    rwa [Mat_.id_apply_self] at e)
  resolve X := by
    choose n l v iso total using fun i => P.resolve (X.X i)
    let e := Fintype.equivFin (Σ i, Fin (n i))
    refine ⟨Fintype.card (Σ i, Fin (n i)), fun k => l (e.symm k).1 (e.symm k).2,
      fun k => fun _ j => placed P l v (e.symm k) j, fun k => ?_, ?_⟩
    · apply Mat_.hom_ext
      rintro ⟨⟩ ⟨⟩
      rw [Mat_.comp_apply, Mat_.id_apply_self, Finset.sum_eq_single (e.symm k).1]
      · change placed P l v (e.symm k) (e.symm k).1 ≫ dQ.adjoint (placed P l v (e.symm k) (e.symm k).1) = _
        have hs : ∀ s : Σ i, Fin (n i), placed P l v s s.1 ≫ dQ.adjoint (placed P l v s s.1) = 𝟙 _ :=
          fun ⟨i, m⟩ => by rw [placed_self]; exact iso i m
        exact hs (e.symm k)
      · intro j _ hj
        change placed P l v (e.symm k) j ≫ dQ.adjoint (placed P l v (e.symm k) j) = 0
        rw [placed_other P l v _ j (Ne.symm hj), Limits.zero_comp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply Mat_.hom_ext
      intro j j'
      let w : ∀ k, (Mat_.embedding Q).obj (P.obj (l (e.symm k).1 (e.symm k).2)) ⟶ X :=
        fun k => fun _ j => placed P l v (e.symm k) j
      have hsum : (∑ k, (Envelope.monoidalDagger dQ).adjoint (w k) ≫ w k : X ⟶ X) j j' =
          ∑ k, ((Envelope.monoidalDagger dQ).adjoint (w k) ≫ w k) j j' :=
        map_sum (Envelope.envEntryHom j j') (fun k => (Envelope.monoidalDagger dQ).adjoint (w k) ≫ w k)
          Finset.univ
      refine hsum.trans ?_
      change ∑ k, ∑ _u : PUnit, dQ.adjoint (placed P l v (e.symm k) j) ≫ placed P l v (e.symm k) j' = _
      simp only [Fintype.sum_unique]
      rw [e.symm.sum_comp (fun s => dQ.adjoint (placed P l v s j) ≫ placed P l v s j'),
        Fintype.sum_sigma, Finset.sum_eq_single j]
      · by_cases h : j = j'
        · subst h
          simp only [placed_self, Mat_.id_apply_self]
          exact total j
        · rw [Mat_.id_apply_of_ne _ _ _ h]
          exact Finset.sum_eq_zero fun m _ => by rw [placed_other P l v ⟨j, m⟩ j' h, Limits.comp_zero]
      · intro i _ hi
        exact Finset.sum_eq_zero fun m _ => by
          rw [placed_other P l v ⟨i, m⟩ j hi, map_zero, Limits.zero_comp]
      · intro h; exact absurd (Finset.mem_univ _) h

section Realization

variable [Fintype Lab] [DecidableEq Lab] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
variable {C : Type u'} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The Hom spaces of the envelope of a category with finite-dimensional Hom spaces are
finite-dimensional. -/
local instance envelopeLabelsFinite (X Y : Mat_ Q) : FiniteDimensional ℂ (X ⟶ Y) :=
  Envelope.finiteDimensional (fun _ _ => inferInstance) X Y

end Realization

end PointedLabels

end SymPlGH.Evaluation.Symmetric
