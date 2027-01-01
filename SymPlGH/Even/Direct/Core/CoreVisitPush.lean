module

public import SymPlGH.Even.Direct.Core.CoreWalkMapSig

/-!
# Relations of the visits of a core read at the mapped visits

Lemma 14.36 (the output classes of the visits of a core), read along a map of coupon signatures.

A relation on the visits of the walk of a core is carried to the visits of the walk with its coupons mapped as the
relation at a preimage (`PushVisit`). Along an injective map it is the relation itself at the map of every visit
(`pushVisit_mapSig`, `pushVisit_comp_mapSig`), so a family of output classes of the visits of the walk is the family
read back from the walk with the coupons mapped.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {H : Type} {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  (Wk : CoreWalk R S H d mv Z) {α β : Type}

/-- **A relation of the visits read at the mapped visits**: at a visit with its coupons mapped, the relation at some
visit mapping to it. -/
def PushVisit (oc : CoreVisit.Of Wk → α → β → Z → Prop) : CoreVisit.Of (Wk.mapSig f) → α → β → Z → Prop :=
  fun w' a b z => ∃ w, CoreVisit.mapSig f Wk w = w' ∧ oc w a b z

/-- **Along an injective map, a relation read at the mapped visits is the relation at every visit.** -/
theorem pushVisit_mapSig (hf : Function.Injective f) (oc : CoreVisit.Of Wk → α → β → Z → Prop)
    (w : CoreVisit.Of Wk) : PushVisit f Wk oc (CoreVisit.mapSig f Wk w) = oc w := by
  funext a b z
  apply propext
  constructor
  · rintro ⟨w₀, h, ho⟩
    rw [← CoreVisit.mapSig_injective Wk hf h]
    exact ho
  · exact fun ho => ⟨w, rfl, ho⟩

/-- **Along an injective map, a relation read at the mapped visits and back is the relation.** -/
theorem pushVisit_comp_mapSig (hf : Function.Injective f) (oc : CoreVisit.Of Wk → α → β → Z → Prop) :
    (fun w => PushVisit f Wk oc (CoreVisit.mapSig f Wk w)) = oc :=
  funext fun w => pushVisit_mapSig f Wk hf oc w

end SymPlGH.Evaluation.Odd.Record
