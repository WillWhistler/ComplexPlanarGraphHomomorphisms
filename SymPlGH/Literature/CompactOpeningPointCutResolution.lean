module

public import SymPlGH.Literature.CompactOpeningPointCutGroupoid
public import SymPlGH.Literature.CompactOpeningStructuralLabels

/-!
# Finite resolutions through the point-cut groupoid

Compressing a label resolution with each unit point gives a resolution
by actual cut objects. This also resolves arbitrary formal summands of
objects. Replacing each cut with its groupoid representative yields the
finite roster of the pointed presentation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents

namespace UnitPointChart

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {P : Type*} [Fintype P] (chart : UnitPointChart (C := C) P)
variable {I : Type*} {L : I → C}

/-- Point cuts of the labels resolve any idempotent corner of a resolved object. -/
theorem cutObject_resolution (S : Karoubi C) (resolution : FiniteResolution L S.X) :
    FiniteResolution (fun r : I × P => chart.cutObject (L r.1) r.2) S := by
  obtain ⟨n, label, p, e, total⟩ := resolution
  let M := fun r : Fin n × P => chart.cutObject (L (label r.1)) r.2
  let q (r : Fin n × P) : L (label r.1) ⟶ L (label r.1) := chart.cut (L (label r.1)) r.2
  have idem (r : Fin n × P) : q r ≫ q r = q r := chart.cut_idempotent _ _
  have idem_assoc (r : Fin n × P) {Y : C} (f : L (label r.1) ⟶ Y) :
      q r ≫ q r ≫ f = q r ≫ f := by rw [← Category.assoc, idem]
  let out (r : Fin n × P) : S ⟶ M r :=
    ⟨S.p ≫ p r.1 ≫ q r, by
      change S.p ≫ (S.p ≫ p r.1 ≫ q r) ≫ q r = S.p ≫ p r.1 ≫ q r
      simp only [Category.assoc, S.idem_assoc, idem]⟩
  let into (r : Fin n × P) : M r ⟶ S :=
    ⟨q r ≫ e r.1 ≫ S.p, by
      change q r ≫ (q r ≫ e r.1 ≫ S.p) ≫ S.p = q r ≫ e r.1 ≫ S.p
      simp only [Category.assoc, idem_assoc, S.idem]⟩
  refine FiniteResolution.ofFintype (fun r : Fin n × P => (label r.1, r.2)) out into ?_
  apply Karoubi.hom_ext
  rw [Karoubi.sum_hom, Karoubi.id_f, Fintype.sum_prod_type]
  have split (i : Fin n) : ∑ x : P, (out (i, x) ≫ into (i, x)).f = S.p ≫ p i ≫ e i ≫ S.p := by
    calc
      _ = ∑ x : P, S.p ≫ p i ≫ q (i, x) ≫ e i ≫ S.p := by
        apply Finset.sum_congr rfl
        intro x _
        change (S.p ≫ p i ≫ q (i, x)) ≫ (q (i, x) ≫ e i ≫ S.p) =
          S.p ≫ p i ≫ q (i, x) ≫ e i ≫ S.p
        simp only [Category.assoc, idem_assoc]
      _ = _ := by
        simpa only [q, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, Category.id_comp]
          using congrArg (fun f => S.p ≫ p i ≫ f ≫ e i ≫ S.p) (chart.cut_sum (L (label i)))
  simp_rw [split]
  have eq : S.p ≫ (∑ i, p i ≫ e i) ≫ S.p = S.p := by rw [total, Category.id_comp, S.idem]
  simpa only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc] using eq

end UnitPointChart

namespace PointCutLabels

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {A : Type*} [Group A] {P : Type*} [Fintype P]
variable (L : PointCutLabels C A) (chart : UnitPointChart (C := C) P)

/-- Every object of the completed idempotent category resolves through the
selected representatives of the groupoid arrows. -/
theorem roster_resolution (S : Karoubi C) (resolution : FiniteResolution L.obj S.X) :
    FiniteResolution (L.rosterObj chart) S :=
  (chart.cutObject_resolution S resolution).of_label_iso
    (fun r => L.rosterAt chart r.1 r.2) (fun r => L.rosterAtIso chart r.1 r.2)

end PointCutLabels
end SymPlGH.CompactOpening
