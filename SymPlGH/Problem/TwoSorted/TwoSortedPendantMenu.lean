module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedPendantShift
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugePeriodicWordSelector

/-!
# Periodic menus for actual framed pendants

A degree residue and a literal framed table label determine one
finite entry containing an original word and the number of copies
of the fixed pendant. The menu certifies the degree of the expanded
vertex and the scalar of its effective table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open PlanarHom.Complexity
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical

private theorem exists_periodicPendantMenu
    {A K Mark Label : Type} [Field K]
    (order sigma period : ℕ) (positive : 0 < period)
    (orderDivides : order ∣ period) (sigmaDivides : sigma ∣ period)
    (originalGrade : Mark → ℕ) (framedGrade : Label → ℕ)
    (word : List Mark → A → K) (field : Label → A → K)
    (pendant gauge : A → K) (degree : ℕ) (scale : K)
    (gaugePeriod : ∀ x, gauge x ^ period = 1)
    (realize : ∀ n label, framedGrade label = n % sigma →
      ∃ marks : List Mark, ∃ copies : Fin period,
        (marks.map originalGrade).sum % order = (n + copies.val * degree) % order ∧
        ∀ x, word marks x * pendant x ^ copies.val = scale ^ copies.val * (field label x * gauge x ^ n)) :
    ∃ menu : Fin period → Label → List Mark × Fin period,
      ∀ n label, framedGrade label = n % sigma →
        let entry := menu ⟨n % period,Nat.mod_lt _ positive⟩ label
        (entry.1.map originalGrade).sum % order = (n + entry.2.val * degree) % order ∧
        ∀ x, word entry.1 x * pendant x ^ entry.2.val =
          scale ^ entry.2.val * (field label x * gauge x ^ n) := by
  choose marks copies grades values using fun (i : Fin period) label legal => realize i.val label legal
  let menu (i : Fin period) (label : Label) :=
    if legal : framedGrade label = i.val % sigma then (marks i label legal,copies i label legal)
    else ([],⟨0,positive⟩)
  refine ⟨menu,fun n label legal => ?_⟩
  let i : Fin period := ⟨n % period,Nat.mod_lt _ positive⟩
  have iLegal : framedGrade label = i.val % sigma := by
    change framedGrade label = n % period % sigma
    rwa [Nat.mod_mod_of_dvd n sigmaDivides]
  have clipped : Nat.ModEq order i.val n := Nat.mod_mod_of_dvd n orderDivides
  have samePower (x : A) : gauge x ^ i.val = gauge x ^ n :=
    pow_eq_pow_of_mod_eq (gauge x) period i.val n (gaugePeriod x) (Nat.mod_mod n period)
  change ((menu i label).1.map originalGrade).sum % order = (n + (menu i label).2.val * degree) % order ∧ _
  rw [show menu i label = _ from dite_eq_left iLegal]
  refine ⟨(grades i label iLegal).trans (clipped.add_right _),fun x => ?_⟩
  exact (values i label iLegal x).trans
    (congrArg (fun h => scale ^ (copies i label iLegal).val * (field label x * h)) (samePower x))

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {D : FramedProductData P R}

set_option backward.isDefEq.respectTransparency false in
/-- The left menu supplies an actual placement for each legal pair
of degree and one-table source label. -/
theorem LeftFramedPendantShift.exists_periodicMenu (L : LeftFramedPendantShift D) :
    let rootDegree := boundaryVertexDegree L.pendant.input.graph.val (L.pendant.ports 0)
    ∃ menu : Fin D.leftPeriod → Fin D.presentation.leftFields.length →
        List (Fin P.leftFields.length) × Fin D.leftPeriod,
      ∀ degree label, D.residuePalette.left_grade label = degree % D.leftFramedOrder →
        let site := menu ⟨degree % D.leftPeriod,Nat.mod_lt _ D.leftPeriodPositive⟩ label
        (site.1.map R.left_grade).sum % R.leftOrder = (degree + site.2.val * rootDegree) % R.leftOrder ∧
        ∀ x, gradedProductTable P.leftFields site.1 x * L.pendant.tensor (fun _ => Sum.inl x) ^ site.2.val =
          L.scalar ^ site.2.val * Mul.mul (α := P.field.K)
            (D.presentation.leftFields.get label x) (D.leftGauge x ^ degree) := by
  apply exists_periodicPendantMenu R.leftOrder D.leftFramedOrder D.leftPeriod D.leftPeriodPositive
    D.leftOriginalPeriod (D.leftFramedDivides.trans D.leftOriginalPeriod) R.left_grade D.residuePalette.left_grade
    (gradedProductTable P.leftFields) D.presentation.leftFields.get
    (fun x => L.pendant.tensor (fun _ => Sum.inl x)) D.leftGauge _ L.scalar D.leftGaugeOrder
  intro degree label legal
  have oneGrade : ([label].map D.residuePalette.left_grade).sum % D.leftFramedOrder =
      degree % D.leftFramedOrder := by simp [legal]
  obtain ⟨marks,copies,grade,read⟩ := L.exists_for_framedWord [label] degree oneGrade
  refine ⟨marks,copies,grade,fun x => ?_⟩
  have readAt := read x
  have table : gradedProductTable D.presentation.leftFields [label] x = D.presentation.leftFields.get label x := by
    simp only [gradedProductTable_apply,List.map_singleton,List.prod_singleton]
  rw [table] at readAt
  exact readAt

set_option backward.isDefEq.respectTransparency false in
/-- The right menu has the same placement and scalar rules. -/
theorem RightFramedPendantShift.exists_periodicMenu (T : RightFramedPendantShift D) :
    let rootDegree := boundaryVertexDegree T.pendant.input.graph.val (T.pendant.ports 0)
    ∃ menu : Fin D.rightPeriod → Fin D.presentation.rightFields.length →
        List (Fin P.rightFields.length) × Fin D.rightPeriod,
      ∀ degree label, D.residuePalette.right_grade label = degree % D.rightFramedOrder →
        let site := menu ⟨degree % D.rightPeriod,Nat.mod_lt _ D.rightPeriodPositive⟩ label
        (site.1.map R.right_grade).sum % R.rightOrder = (degree + site.2.val * rootDegree) % R.rightOrder ∧
        ∀ y, gradedProductTable P.rightFields site.1 y * T.pendant.tensor (fun _ => Sum.inr y) ^ site.2.val =
          T.scalar ^ site.2.val * Mul.mul (α := P.field.K)
            (D.presentation.rightFields.get label y) (D.rightGauge y ^ degree) := by
  apply exists_periodicPendantMenu R.rightOrder D.rightFramedOrder D.rightPeriod D.rightPeriodPositive
    D.rightOriginalPeriod (D.rightFramedDivides.trans D.rightOriginalPeriod) R.right_grade D.residuePalette.right_grade
    (gradedProductTable P.rightFields) D.presentation.rightFields.get
    (fun y => T.pendant.tensor (fun _ => Sum.inr y)) D.rightGauge _ T.scalar D.rightGaugeOrder
  intro degree label legal
  have oneGrade : ([label].map D.residuePalette.right_grade).sum % D.rightFramedOrder =
      degree % D.rightFramedOrder := by simp [legal]
  obtain ⟨marks,copies,grade,read⟩ := T.exists_for_framedWord [label] degree oneGrade
  refine ⟨marks,copies,grade,fun y => ?_⟩
  have readAt := read y
  have table : gradedProductTable D.presentation.rightFields [label] y = D.presentation.rightFields.get label y := by
    simp only [gradedProductTable_apply,List.map_singleton,List.prod_singleton]
  rw [table] at readAt
  exact readAt

end SymPlGH.TwoSorted
