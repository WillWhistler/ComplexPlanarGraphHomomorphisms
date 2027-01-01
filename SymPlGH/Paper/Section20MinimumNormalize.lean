module

public import SymPlGH.Paper.Section20MinimumMultiplicity

/-!
# Comparing the minimum norm and reference norm normalisations

For a shore let `m` be the magnitude of the reference colour in the least-norm
convention. The finite lift's division by the two reference-normalised bases
multiplies the printed entry by `mL * mR`. For an ordinary block both factors
are the same. Multiplication of a table by a positive real constant `c`
multiplies a graph value at power `a` by `c^(a * card E)`, including for
multigraphs with loops.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Magnitudes

open SymPlGH.Structure PlanarCounting.Statement
open scoped BigOperators

/-- From a numbering on copies to the printed numbering, preserving the
original colour. The numbering of the copies within one fibre is unchanged. -/
def printedRenumber {l r : ℕ} {X : Type} (B : Fin l → Fin r → ℂ) (n : ℝ → ℕ)
    {m : Fin l → ℕ} (e : X ≃ Σ x, Fin (m x)) (h : ∀ x, m x = n (magnitude B x)) :
    X ≃ Fin (Fintype.card (Copies B n)) :=
  (e.trans (Equiv.sigmaCongrRight fun x => finCongr (h x))).trans (Fintype.equivFin _)

theorem copyRow_printedRenumber {l r : ℕ} {X : Type} (B : Fin l → Fin r → ℂ) (n : ℝ → ℕ)
    {m : Fin l → ℕ} (e : X ≃ Σ x, Fin (m x)) (h : ∀ x, m x = n (magnitude B x)) (i : X) :
    copyRow B n (printedRenumber B n e h i) = (e i).1 := by
  unfold copyRow printedRenumber
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem ratio_ref {l r : ℕ} {B : Fin l → Fin r → ℂ}
    (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, B x y ≠ 0) (x y : Fin l) :
    Real.sqrt (rowLevel B x) / Real.sqrt (rowLevel B y) = magnitude B x / magnitude B y := by
  unfold magnitude levelMagnitude
  rw [div_div_div_cancel_right₀ (Real.sqrt_pos.mpr (minRowLevel_pos hl hr live)).ne']

private theorem entry_ref (b : ℂ) (l r s t : ℝ) :
    b / (((l / s : ℝ) : ℂ) * ((r / t : ℝ) : ℂ)) =
      ((s * t : ℝ) : ℂ) * (b * (l : ℂ)⁻¹ * (r : ℂ)⁻¹) := by
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_div,
    div_eq_mul_inv, mul_inv, inv_div, inv_div, div_eq_mul_inv, div_eq_mul_inv]
  ring

open scoped Classical in
/-- Reindexing colours and uniform scaling, at any power. -/
theorem graphValue_raised_relabel {X Y V E : Type} [Fintype X] [Fintype Y] [Fintype V]
    [DecidableEq V] [Fintype E] {A : X → X → ℂ} {B : Y → Y → ℂ}
    (e : X ≃ Y) {c : ℝ} (hc : 0 < c)
    (he : ∀ i j, A i j = (c : ℂ) * B (e i) (e j)) (a : ℕ) (G : MultiGraph V E) :
    graphValue (raisedTable a A) G =
      (c : ℂ) ^ (a * Fintype.card E) * graphValue (raisedTable a B) G := by
  unfold graphValue
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) e) _ _ fun σ => ?_
  simp only [raisedTable, he, raise_mul, raise_ofReal a hc, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, pow_mul]
  rfl

open scoped Classical in
/-- Reindexing each shore and uniform scaling, at any power. -/
theorem bipartiteValue_raised_relabel {X Y X' Y' V W E : Type} [Fintype X] [Fintype Y]
    [Fintype X'] [Fintype Y'] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype E]
    {A : X → Y → ℂ} {B : X' → Y' → ℂ}
    (e : X ≃ X') (f : Y ≃ Y') {c : ℝ} (hc : 0 < c)
    (he : ∀ i j, A i j = (c : ℂ) * B (e i) (f j))
    (a : ℕ) (left : E → V) (right : E → W) :
    bipartiteValue (raisedTable a A) left right =
      (c : ℂ) ^ (a * Fintype.card E) * bipartiteValue (raisedTable a B) left right := by
  unfold bipartiteValue
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) e) _ _ fun σ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl W) f) _ _ fun τ => ?_
  simp only [raisedTable, he, raise_mul, raise_ofReal a hc, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, pow_mul]
  rfl

end SymPlGH.Paper.Magnitudes

namespace SymPlGH.Structure.OrdinaryLift.Input

open SymPlGH.Paper.Magnitudes SymPlGH.GHStatement SymPlGH.Assembly PlanarCounting.Statement

variable {q : ℕ} (I : Input q)

/-- Scale of a single edge in the ordinary lift. -/
def referenceScale : ℝ := magnitude I.A I.ostar * magnitude I.A I.ostar

theorem referenceScale_pos : 0 < I.referenceScale := by
  have h := magnitude_pos I.positive I.positive I.zeroFree I.ostar
  exact mul_pos h h

theorem classColour_ratio (x : Fin q) :
    Real.sqrt (rowLevel I.A x) / Real.sqrt (rowLevel I.A (I.classColour x)) =
      magnitude I.A x / magnitude I.A I.ostar := by
  have hr : rowLevel I.A (I.classColour x) = rowLevel I.A I.ostar := by
    rw [I.rowLevel_eq, I.L_classColour, I.rowLevel_eq]
  rw [hr]
  exact ratio_ref I.positive I.positive I.zeroFree x I.ostar

variable {n : ℝ → ℕ} (adm : Admissible I.A n)

/-- The finite lift of the printed multiplicities. -/
abbrev printedLift := I.liftWith (I.printedMultiplicity n) (I.printedMultiplicity_admissible adm)

/-- On numbering the copies in the printed convention, the finite lift
differs from the printed table by a single positive factor at every edge. -/
theorem printedLift_entry :
    ∃ e : Fin (EdgeProblem.ordinary (I.printedLift adm)).rows ≃ Fin (Fintype.card (Copies I.A n)),
      ∀ i j, (EdgeProblem.ordinary (I.printedLift adm)).entry i j =
        (I.referenceScale : ℂ) * symmetricWithoutMagnitudes I.A n (e i) (e j) := by
  let e := I.withColours (I.printedMultiplicity n) (I.printedMultiplicity_admissible adm)
  refine ⟨printedRenumber I.A n e (I.printedMultiplicity_levIdx n), fun i j => ?_⟩
  have he := (I.liftWith_withoutMagnitudes _ (I.printedMultiplicity_admissible adm)).2.2.2 i j
  unfold symmetricWithoutMagnitudes copyTable
  erw [copyRow_printedRenumber I.A n e (I.printedMultiplicity_levIdx n) i,
    copyRow_printedRenumber I.A n e (I.printedMultiplicity_levIdx n) j]
  rw [I.classColour_ratio, I.classColour_ratio] at he
  refine he.trans ?_
  exact entry_ref _ _ _ _ _

theorem printedLift_value {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (a : ℕ) (G : MultiGraph V E) :
    graphValue (raisedTable a (EdgeProblem.ordinary (I.printedLift adm)).entry) G =
      (I.referenceScale : ℂ) ^ (a * Fintype.card E) *
        graphValue (raisedTable a (symmetricWithoutMagnitudes I.A n)) G := by
  obtain ⟨e, he⟩ := I.printedLift_entry adm
  exact graphValue_raised_relabel e I.referenceScale_pos he a G

end SymPlGH.Structure.OrdinaryLift.Input

namespace SymPlGH.Structure.SortedLift

open SymPlGH.Paper.Magnitudes SymPlGH.GHStatement SymPlGH.Assembly PlanarCounting.Statement

variable {l r : ℕ}

theorem Shore.classColour_ratio (S : Shore l r) (x : Fin l) :
    Real.sqrt (rowLevel S.A x) / Real.sqrt (rowLevel S.A (S.classColour x)) =
      magnitude S.A x / magnitude S.A S.ostar := by
  have hr : rowLevel S.A (S.classColour x) = rowLevel S.A S.ostar := by
    rw [S.rowLevel_eq, Shore.classColour, S.atRef_L, S.rowLevel_eq]
  rw [hr]
  exact ratio_ref S.posL S.posR S.zeroFree x S.ostar

namespace Input

variable (I : Input l r)

/-- Product of the scales of the reference colours on the two shores. -/
def referenceScale : ℝ :=
  magnitude I.rows.A I.rows.ostar * magnitude I.cols.A I.cols.ostar

theorem referenceScale_pos : 0 < I.referenceScale :=
  mul_pos (magnitude_pos I.posL I.posR I.rows.zeroFree I.rows.ostar)
    (magnitude_pos I.posR I.posL I.cols.zeroFree I.cols.ostar)

variable (n n' : ℝ → ℕ)

/-- The lift on the two shores with the printed multiplicities. -/
abbrev printedLift := I.liftWith (I.rows.printedMultiplicity n) (I.cols.printedMultiplicity n')

/-- The two numberings of the copies give the same table up to a uniform
edge factor. The reference on a shore is `Shore.ostar`. -/
theorem printedLift_entry :
    ∃ (e : Fin (I.printedLift n n').rows ≃ Fin (Fintype.card (Copies I.rows.A n)))
      (f : Fin (I.printedLift n n').cols ≃ Fin (Fintype.card (Copies I.cols.A n'))),
      ∀ i j, (I.printedLift n n').entry i j =
        (I.referenceScale : ℂ) * withoutMagnitudes I.rows.A n n' (e i) (f j) := by
  let e := I.withColoursL (I.rows.printedMultiplicity n)
  let f := I.withColoursR (I.cols.printedMultiplicity n')
  refine ⟨printedRenumber I.rows.A n e (I.rows.printedMultiplicity_levIdx n),
    printedRenumber I.cols.A n' f (I.cols.printedMultiplicity_levIdx n'), fun i j => ?_⟩
  have he := (I.liftWith_withoutMagnitudes (I.rows.printedMultiplicity n)
    (I.cols.printedMultiplicity n')).2.2.2.2.2.2 i j
  unfold withoutMagnitudes copyTable
  erw [copyRow_printedRenumber I.rows.A n e (I.rows.printedMultiplicity_levIdx n) i,
    copyRow_printedRenumber I.cols.A n' f (I.cols.printedMultiplicity_levIdx n') j]
  rw [I.rows.classColour_ratio, I.cols.classColour_ratio] at he
  refine he.trans ?_
  exact entry_ref _ _ _ _ _

theorem printedLift_value {V W E : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [Fintype E] (a : ℕ) (left : E → V) (right : E → W) :
    bipartiteValue (raisedTable a (I.printedLift n n').entry) left right =
      (I.referenceScale : ℂ) ^ (a * Fintype.card E) *
        bipartiteValue (raisedTable a (withoutMagnitudes I.rows.A n n')) left right := by
  obtain ⟨e, f, he⟩ := I.printedLift_entry n n'
  exact bipartiteValue_raised_relabel e f I.referenceScale_pos he a left right

end Input

end SymPlGH.Structure.SortedLift
