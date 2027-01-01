module

public import SymPlGH.Evaluation.Odd.Record.PinnedPlanar
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjointTensor
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.PassageWord

/-!
# Opened maps physical together with their adjoints

Lemma 15.17 (the verification category: adjoints, tensor products and composites of actual
maps), Lemmas 15.19 and 17.24.

An opened map is physical with its adjoint (`OPinAdj`) when it and its adjoint are physical at fixed leg values. This
is closed under composition, tensor products of bimodule maps, casts, adjoints of left-linear maps, scalar multiples,
and contains the identities, the cups and caps of the letters, the readers and the record terms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape RecordDatum SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ}

variable (CL : RecordCodeLegs R laws q) (X : LegGens R q)

/-- **An opened map physical at fixed leg values with its adjoint.** -/
def OPinAdj {u v : List (Fin R.letters)} (f : R.OMap u v) : Prop :=
  OPinHolds CL X f ∧ OPinHolds CL X (oadj laws f)

namespace OPinAdj

variable {CL X}

/-- Maps physical together with their adjoints are closed under composition. -/
theorem ocomp {u v w : List (Fin R.letters)} {g : R.OMap v w} {f : R.OMap u v} (hg : OPinAdj CL X g)
    (hf : OPinAdj CL X f) : OPinAdj CL X (RecordDatum.ocomp laws g f) := by
  refine ⟨opinHolds_ocomp hg.1 hf.1, ?_⟩
  rw [oadj_ocomp]
  exact opinHolds_ocomp hf.2 hg.2

/-- The tensor product of bimodule maps physical with their adjoints. -/
theorem otensor {u v u' v' : List (Fin R.letters)} {f : R.OMap u v} {g : R.OMap u' v'} (hf : OPinAdj CL X f)
    (hg : OPinAdj CL X g) (hfb : R.OBimod laws f) (hgb : R.OBimod laws g) :
    OPinAdj CL X (RecordDatum.otensor laws f g) := by
  refine ⟨opinHolds_otensor hf.1 hg.1, ?_⟩
  rw [oadj_otensor laws f g hfb.2.2 hgb.2.1]
  exact opinHolds_otensor hf.2 hg.2

/-- Maps physical together with their adjoints are preserved by transport. -/
theorem ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    (hf : OPinAdj CL X f) : OPinAdj CL X (R.ocast hu hv f) := by
  subst hu hv
  exact hf

/-- A left linear map physical together with its adjoint has adjoint with the same property. -/
theorem oadj {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : OPinAdj CL X f) (hl : R.LeftLinear f) :
    OPinAdj CL X (RecordDatum.oadj laws f) := by
  refine ⟨hf.2, ?_⟩
  rw [oadj_oadj laws f hl]
  exact hf.1

/-- Maps physical together with their adjoints are closed under scalar multiplication. -/
theorem smul {u v : List (Fin R.letters)} (c : L.K) {f : R.OMap u v} (hf : OPinAdj CL X f) :
    OPinAdj CL X (c • f) := by
  refine ⟨hf.1.smul c, ?_⟩
  rw [oadj_smul]
  exact hf.2.smul _

/-- A self-adjoint pinned physical map is physical together with its adjoint. -/
theorem of_selfAdj {v : List (Fin R.letters)} {f : R.OMap v v} (hf : OPinHolds CL X f)
    (h : RecordDatum.oadj laws f = f) : OPinAdj CL X f :=
  ⟨hf, by rw [h]; exact hf⟩

/-- The identity is physical together with its adjoint. -/
theorem oid (u : List (Fin R.letters)) : OPinAdj CL X (RecordDatum.oid laws u) :=
  of_selfAdj (opinHolds_oid u) (oadj_oid (laws := laws) u)

variable (CL X) in
/-- The cup of a letter is physical together with its adjoint. -/
theorem ocup (a : Fin R.letters) : OPinAdj CL X (RecordDatum.ocup laws a) :=
  ⟨opinHolds_ocup CL X a, opinHolds_oadj_ocup CL X a⟩

variable (CL X) in
/-- The cap of a letter is physical together with its adjoint. -/
theorem ocap (a : Fin R.letters) : OPinAdj CL X (RecordDatum.ocap laws a) :=
  ⟨opinHolds_ocap CL X a, opinHolds_oadj_ocap CL X a⟩

variable (CL X) in
/-- The opened reader of a slot is physical together with its adjoint. -/
theorem oreader (a : Fin R.letters) (i : Fin (R.readerCount a)) : OPinAdj CL X (RecordDatum.oreader laws a i) :=
  of_selfAdj (opinHolds_oreader CL X a i) (oadj_oreader laws a i)

variable (CL X) in
/-- Every record term is physical together with its adjoint. -/
theorem termOf {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e) :
    OPinAdj CL X (Record.termOf R laws e ℓ) :=
  ⟨opinHolds_termOf CL X e ℓ, opinHolds_oadj_termOf CL X e ℓ⟩

end OPinAdj

end SymPlGH.Evaluation.Odd.Record
