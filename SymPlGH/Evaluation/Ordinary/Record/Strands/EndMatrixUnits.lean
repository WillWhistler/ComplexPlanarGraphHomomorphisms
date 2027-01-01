module

public import SymPlGH.Evaluation.Symmetric.ReadingFibreMor
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeData

@[expose] public section

attribute [local simp] Function.swap

/-!
# Matrix units acting on an object and their fibres

See Lemma 17.27.

Let the blocks of the neutral algebra, all of one size `B`, act on an object of a complex dagger category by left and
right matrix units (`EndUnits`): the left units multiply as matrix units and the right ones as matrix units of the
opposite algebra, both reversed by the adjoint, each resolving a fixed endomorphism `π` (the read projection of the
object), the left units commuting with the right ones. A conjugation by a map with a left inverse adjoint to it keeps
these laws (`EndUnits.conj`). On an object of a reading in a pointed category with finite-dimensional morphism spaces,
the fibres of the units at every pair of labels (postcomposition in orthonormal bases, `fibreMor`) are matrix units of
the regular fibre resolving the fibre of `π` (`EndUnits.matrixUnitActsP`), and the identity when `π` is the identity
(`EndUnits.matrix_unit_acts`): the fibre is multiplicative, linear and carries the adjoint to the conjugate transpose.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric
open Matrix
open scoped BigOperators

universe u v

section Units

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

/-- **Matrix units of the blocks acting on an object** (Lemma 17.19): the left units `uL i p q` multiply as matrix
units and the right units `uR i p q` as matrix units of the opposite algebra (written in the order of matrix products:
`uL i' p' q' ≫ uL i p q` is the product `uL i p q · uL i' p' q'`), both reversed by the adjoint, each resolving the
endomorphism `π`, the left units commuting with the right ones. -/
structure EndUnits (d : MonoidalDagger Q) {X : Q} (uL uR : Blk → Fin B → Fin B → (X ⟶ X)) (π : X ⟶ X) : Prop where
  mulL : ∀ i p q i' p' q', uL i' p' q' ≫ uL i p q = if i = i' ∧ q = p' then uL i p q' else 0
  mulR : ∀ i p q i' p' q', uR i' p' q' ≫ uR i p q = if i = i' ∧ q' = p then uR i p' q else 0
  adjL : ∀ i p q, d.adjoint (uL i p q) = uL i q p
  adjR : ∀ i p q, d.adjoint (uR i p q) = uR i q p
  sumL : ∑ i, ∑ p, uL i p p = π
  sumR : ∑ i, ∑ p, uR i p p = π
  commLR : ∀ i p q i' p' q', uR i' p' q' ≫ uL i p q = uL i p q ≫ uR i' p' q'

/-- **Matrix units pass to a conjugate object**: for maps `i : Y ⟶ X` and `j : X ⟶ Y` with `j ≫ i = 𝟙` and `j` the
adjoint of `i`, the units `i ≫ u ≫ j` act on `Y`, resolving `i ≫ π ≫ j`. -/
theorem EndUnits.conj {d : MonoidalDagger Q} {X Y : Q} {uL uR : Blk → Fin B → Fin B → (X ⟶ X)} {π : X ⟶ X}
    (h : EndUnits d uL uR π) (i : Y ⟶ X) (j : X ⟶ Y) (hji : j ≫ i = 𝟙 X) (hadj : d.adjoint i = j) :
    EndUnits d (fun a b c => i ≫ uL a b c ≫ j) (fun a b c => i ≫ uR a b c ≫ j) (i ≫ π ≫ j) where
  mulL a b c a' b' c' := by
    simp only [Category.assoc, reassoc_of% hji]
    rw [reassoc_of% (h.mulL a b c a' b' c')]
    split_ifs <;> simp
  mulR a b c a' b' c' := by
    simp only [Category.assoc, reassoc_of% hji]
    rw [reassoc_of% (h.mulR a b c a' b' c')]
    split_ifs <;> simp
  adjL a b c := by
    have hj : d.adjoint j = i := by rw [← hadj, d.adjoint_adjoint]
    rw [d.adjoint_comp, d.adjoint_comp, hj, hadj, h.adjL, Category.assoc]
  adjR a b c := by
    have hj : d.adjoint j = i := by rw [← hadj, d.adjoint_adjoint]
    rw [d.adjoint_comp, d.adjoint_comp, hj, hadj, h.adjR, Category.assoc]
  sumL := by
    rw [← h.sumL]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp]
  sumR := by
    rw [← h.sumR]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp]
  commLR a b c a' b' c' := by
    simp only [Category.assoc, reassoc_of% hji]
    rw [reassoc_of% (h.commLR a b c a' b' c')]

/-- The resolved endomorphism of matrix units may be replaced by an equal one. -/
theorem EndUnits.of_eq_π {d : MonoidalDagger Q} {X : Q} {uL uR : Blk → Fin B → Fin B → (X ⟶ X)} {π π' : X ⟶ X}
    (h : EndUnits d uL uR π) (e : π = π') : EndUnits d uL uR π' :=
  e ▸ h

end Units

section Fibre

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels d Lab)
  {L : Type} {F : Alphabet L} (R : GeneratedReading d F)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

namespace EndUnits

variable {X : Word L} {uL uR : Blk → Fin B → Fin B → (R.w X ⟶ R.w X)} {π : R.w X ⟶ R.w X}
  (h : EndUnits d uL uR π)
include h

/-- The fibres of the left units multiply as matrix units. -/
theorem fibre_mulL (l m : Lab) (i : Blk) (p q : Fin B) (i' : Blk) (p' q' : Fin B) :
    R.fibreMor Pl (uL i p q) l m * R.fibreMor Pl (uL i' p' q') l m =
      if i = i' ∧ q = p' then R.fibreMor Pl (uL i p q') l m else 0 := by
  rw [← R.fibreMor_comp, h.mulL, apply_ite (fun u => R.fibreMor Pl u l m), R.fibreMor_zero]

/-- The fibres of the right units multiply as matrix units of the opposite algebra. -/
theorem fibre_mulR (l m : Lab) (i : Blk) (p q : Fin B) (i' : Blk) (p' q' : Fin B) :
    R.fibreMor Pl (uR i p q) l m * R.fibreMor Pl (uR i' p' q') l m =
      if i = i' ∧ q' = p then R.fibreMor Pl (uR i p' q) l m else 0 := by
  rw [← R.fibreMor_comp, h.mulR, apply_ite (fun u => R.fibreMor Pl u l m), R.fibreMor_zero]

/-- The adjoint reverses the fibres of the left units. -/
theorem fibre_adjL (l m : Lab) (i : Blk) (p q : Fin B) :
    (R.fibreMor Pl (uL i p q) l m)ᴴ = R.fibreMor Pl (uL i q p) l m := by
  rw [← R.fibreMor_adjoint, h.adjL]

/-- The adjoint reverses the fibres of the right units. -/
theorem fibre_adjR (l m : Lab) (i : Blk) (p q : Fin B) :
    (R.fibreMor Pl (uR i p q) l m)ᴴ = R.fibreMor Pl (uR i q p) l m := by
  rw [← R.fibreMor_adjoint, h.adjR]

/-- The fibres of the left units resolve the fibre of `π`. -/
theorem fibre_sumL (l m : Lab) : ∑ i, ∑ p, R.fibreMor Pl (uL i p p) l m = R.fibreMor Pl π l m :=
  calc ∑ i, ∑ p, R.fibreMor Pl (uL i p p) l m = ∑ i, R.fibreMor Pl (∑ p, uL i p p) l m :=
        Finset.sum_congr rfl fun i _ => (R.fibreMor_sum Pl _ _ l m).symm
    _ = R.fibreMor Pl (∑ i, ∑ p, uL i p p) l m := (R.fibreMor_sum Pl _ _ l m).symm
    _ = R.fibreMor Pl π l m := by rw [h.sumL]

/-- The fibres of the right units resolve the fibre of `π`. -/
theorem fibre_sumR (l m : Lab) : ∑ i, ∑ p, R.fibreMor Pl (uR i p p) l m = R.fibreMor Pl π l m :=
  calc ∑ i, ∑ p, R.fibreMor Pl (uR i p p) l m = ∑ i, R.fibreMor Pl (∑ p, uR i p p) l m :=
        Finset.sum_congr rfl fun i _ => (R.fibreMor_sum Pl _ _ l m).symm
    _ = R.fibreMor Pl (∑ i, ∑ p, uR i p p) l m := (R.fibreMor_sum Pl _ _ l m).symm
    _ = R.fibreMor Pl π l m := by rw [h.sumR]

/-- The fibres of the left units commute with those of the right units. -/
theorem fibre_commLR (l m : Lab) (i : Blk) (p q : Fin B) (i' : Blk) (p' q' : Fin B) :
    R.fibreMor Pl (uL i p q) l m * R.fibreMor Pl (uR i' p' q') l m =
      R.fibreMor Pl (uR i' p' q') l m * R.fibreMor Pl (uL i p q) l m := by
  rw [← R.fibreMor_comp, ← R.fibreMor_comp, h.commLR]

end EndUnits

/-- **Matrix units on an object of a reading give matrix units on its fibres resolving the fibre of
`π`** (Lemma 17.27): at every pair of labels the fibres of the units are matrix units of the regular
fibre, the fibre being
multiplicative, linear and adjoint-preserving. -/
theorem EndUnits.matrixUnitActsP {y : L} {uL uR : Blk → Fin B → Fin B → (R.w (.letter y) ⟶ R.w (.letter y))}
    {π : R.w (.letter y) ⟶ R.w (.letter y)} (h : EndUnits d uL uR π)
    {ML MR : ∀ y : L, Blk → Fin B → Fin B → ∀ l m : Lab,
      Matrix ((R.regularFibre Pl).Idx (.letter y) l m) ((R.regularFibre Pl).Idx (.letter y) l m) ℂ}
    (hL : ∀ i p q l m, ML y i p q l m = R.fibreMor Pl (uL i p q) l m)
    (hR : ∀ i p q l m, MR y i p q l m = R.fibreMor Pl (uR i p q) l m)
    {Pr : ∀ l m : Lab, Matrix ((R.regularFibre Pl).Idx (.letter y) l m) ((R.regularFibre Pl).Idx (.letter y) l m) ℂ}
    (hP : ∀ l m, Pr l m = R.fibreMor Pl π l m) : MatrixUnitActsP ML MR y Pr where
  mulL l m i p q i' p' q' := by
    simp only [hL]
    exact h.fibre_mulL Pl R l m i p q i' p' q'
  mulR l m i p q i' p' q' := by
    simp only [hR]
    exact h.fibre_mulR Pl R l m i p q i' p' q'
  adjL l m i p q := by
    simp only [hL]
    exact h.fibre_adjL Pl R l m i p q
  adjR l m i p q := by
    simp only [hR]
    exact h.fibre_adjR Pl R l m i p q
  sumL l m := by
    simp only [hL, hP]
    exact h.fibre_sumL Pl R l m
  sumR l m := by
    simp only [hR, hP]
    exact h.fibre_sumR Pl R l m
  commLR l m i p q i' p' q' := by
    simp only [hL, hR]
    exact h.fibre_commLR Pl R l m i p q i' p' q'

/-- **Matrix units on an object of a reading resolving its identity give matrix units on its fibres resolving the
identity.** -/
theorem EndUnits.matrix_unit_acts {y : L} {uL uR : Blk → Fin B → Fin B → (R.w (.letter y) ⟶ R.w (.letter y))}
    (h : EndUnits d uL uR (𝟙 _))
    {ML MR : ∀ y : L, Blk → Fin B → Fin B → ∀ l m : Lab,
      Matrix ((R.regularFibre Pl).Idx (.letter y) l m) ((R.regularFibre Pl).Idx (.letter y) l m) ℂ}
    (hL : ∀ i p q l m, ML y i p q l m = R.fibreMor Pl (uL i p q) l m)
    (hR : ∀ i p q l m, MR y i p q l m = R.fibreMor Pl (uR i p q) l m) : MatrixUnitActs ML MR y :=
  have hP := h.matrixUnitActsP Pl R hL hR (Pr := fun _ _ => 1) fun l m => (R.fibreMor_id Pl _ l m).symm
  ⟨hP.mulL, hP.mulR, hP.adjL, hP.adjR, hP.sumL, hP.sumR, hP.commLR⟩

end Fibre

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
