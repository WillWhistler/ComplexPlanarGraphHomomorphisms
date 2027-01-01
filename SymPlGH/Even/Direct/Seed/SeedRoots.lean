module

public import SymPlGH.Even.Direct.Seed.SeedDesign
public import SymPlGH.Problem.Cyclic.CyclicFramedPresentation

/-!
# The root order of the fields of an even datum

Lemma 14.13: the fields of the framed palette of a cyclic
presentation take the value `0` or a root of unity of order dividing its tag period
(`FramedCyclicPresentation.leftRoots`, `rightRoots`). Read through the coupon fields of the
entrance, this is the hypothesis `FieldRoots` of the seed program with the root order the tag period
(`fieldRoots_of_cyclic`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')

/-- **The coupon fields are `0` or roots of unity of order dividing the tag period.** -/
theorem fieldRoots_of_cyclic {period : ℕ} (C : FramedCyclicPresentation D period)
    (fieldsOf : Bool → List (ℕ → D.presentation.field.K)) (hq : T.q = q)
    (hL : (fieldsOf false).length = D.presentation.leftFields.length)
    (hR : (fieldsOf true).length = D.presentation.rightFields.length)
    (hleft : ∀ (j : Fin D.presentation.leftFields.length) (c : Fin q),
      (fieldsOf false).getD j.val (fun _ => 0) c.val = D.presentation.leftFields.get j c)
    (hright : ∀ (j : Fin D.presentation.rightFields.length) (c : Fin q),
      (fieldsOf true).getD j.val (fun _ => 0) c.val = D.presentation.rightFields.get j c) :
    FieldRoots T fieldsOf C.tagPeriod := by
  intro s j hj a ha
  rw [hq] at ha
  cases s
  · rw [hL] at hj
    have e := hleft ⟨j,hj⟩ ⟨a,ha⟩
    simp only at e
    rw [e]
    exact C.leftRoots ⟨j,hj⟩ ⟨a,ha⟩
  · rw [hR] at hj
    have e := hright ⟨j,hj⟩ ⟨a,ha⟩
    simp only at e
    rw [e]
    exact C.rightRoots ⟨j,hj⟩ ⟨a,ha⟩

end SymPlGH.Record.Direct
