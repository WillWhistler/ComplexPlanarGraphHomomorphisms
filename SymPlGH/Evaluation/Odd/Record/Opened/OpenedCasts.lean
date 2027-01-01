module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCalculus
public import SymPlGH.Evaluation.Odd.Record.PhaseSetup

/-!
# Transport of opened maps along equalities of words

* `ocast_ocomp`, `ocast_otensor`, `ocast_oadj`, `ocast_ocast`, `ocast_rfl`: transport commutes with the
  operations.
* `oadj_ocomp`, `atUnit_oadj`, `leftLinear_oadj`, `oadj_oadj`: adjoints of composites and of adjoints.
* `cupWord w : [] → w w^v`: the nested cup of a word, innermost cup last.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- Transport along `rfl` is the identity. -/
theorem ocast_rfl {u v : List (Fin R.letters)} (f : R.OMap u v) : ocast R rfl rfl f = f := rfl

/-- Two successive transports compose to the transport along the composite equalities. -/
theorem ocast_ocast {u v u' v' u'' v'' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (hu' : u' = u'')
    (hv' : v' = v'') (f : R.OMap u v) :
    ocast R hu' hv' (ocast R hu hv f) = ocast R (hu.trans hu') (hv.trans hv') f := by
  subst hu hv hu' hv'
  rfl

/-- Transport commutes with composition. -/
theorem ocast_ocomp {u v w u' v' w' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (hw : w = w')
    (g : R.OMap v w) (f : R.OMap u v) :
    ocast R hu hw (ocomp laws g f) = ocomp laws (ocast R hv hw g) (ocast R hu hv f) := by
  subst hu hv hw
  rfl

/-- Transport commutes with tensor products. -/
theorem ocast_otensor {u v u' v' u₂ v₂ u₂' v₂' : List (Fin R.letters)} (hu : u = u₂) (hv : v = v₂)
    (hu' : u' = u₂') (hv' : v' = v₂') (f : R.OMap u v) (f' : R.OMap u' v') :
    ocast R (by rw [hu, hu']) (by rw [hv, hv']) (otensor laws f f') =
      otensor laws (ocast R hu hv f) (ocast R hu' hv' f') := by
  subst hu hv hu' hv'
  rfl

/-- Transport commutes with the adjoint. -/
theorem ocast_oadj {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    ocast R hv hu (oadj laws f) = oadj laws (ocast R hu hv f) := by
  subst hu hv
  rfl

/-- **The adjoint of a composite of left-linear maps.** -/
theorem oadj_ocomp {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v) :
    oadj laws (ocomp laws g f) = ocomp laws (oadj laws f) (oadj laws g) := by
  simp only [oadj, ocomp]
  rw [compNode_leftExtend_leftExtend, atUnit_compNode, R.adj_mul]

/-- The unit reading of the adjoint is the record adjoint of the unit reading. -/
theorem atUnit_oadj {u v : List (Fin R.letters)} (f : R.OMap u v) :
    atUnit (R.regAlgebra laws) (oadj laws f) = R.adj (atUnit (R.regAlgebra laws) f) := by
  rw [oadj, atUnit_leftExtend]

/-- The adjoint is left-linear. -/
theorem leftLinear_oadj {u v : List (Fin R.letters)} (f : R.OMap u v) : R.LeftLinear (oadj laws f) :=
  R.leftLinear_leftExtend laws _

/-- **The adjoint of an adjoint** of a left-linear map. -/
theorem oadj_oadj {u v : List (Fin R.letters)} (f : R.OMap u v) (hf : R.LeftLinear f) :
    oadj laws (oadj laws f) = f := by
  rw [oadj, atUnit_oadj, R.adj_adj laws]
  exact (R.eq_leftExtend_atUnit laws hf).symm

/-- **The nested cup of a word** `[] → w w^v`. -/
def cupWord : ∀ w : List (Fin R.letters), R.OMap [] (w ++ R.revDual w)
  | [] => oid laws []
  | a :: w =>
      ocast R rfl (by simp [revDual_cons])
        (ocomp laws (otensor laws (oid laws [a]) (otensor laws (cupWord w) (oid laws [R.dual a])))
          (ocup laws a))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
