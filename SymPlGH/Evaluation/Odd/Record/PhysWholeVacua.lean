module

public import SymPlGH.Evaluation.Odd.Record.PhysOpened
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsOfVacua

/-!
# The whole lifts of realized vacua realized physically

Section 15 (the whole lifted vacuum, its passages and crossings, lifted to the transported objects),
Lemma 15.17 (the whole algebra of an ordered pair of blocks), Lemmas 15.19 and 17.24.

The maps of the whole lifts of realized vacua (`RecordVacua.wholeLifts`) are composites, tensor products, transports,
nonzero multiples and cuts by the incidences of the record maps of the vacua: their projections, products, units,
passages through the letters and block cuts. So when these maps and their adjoints are realized physically in a frame
with the physical closure of the frame operations, and the cuts of the empty word by the incidences are realized
(`RecordVacua.PhysVacua`), every map of the whole lifts is realized with its adjoint: the range projections, products,
units, passages and crossings of the whole types (`RecordVacua.ophys_proj`, `ophys_mul`, `ophys_unit`, `ophys_pass`,
`ophys_cross`). With the readers of the pieces and the charts with their adjoints realized, the whole lifts are realized
physically (`RecordVacua.physicalWhole`).

The passages and the block cuts of the vacua with their adjoints, as maps with no free legs, are the vacuum leg
generators (`RecordVacua.VacGen`); they are realized physically when the vacua are (`RecordVacua.physicalGens_vacGen`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace RecordVacua

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ} (X : RecordVacua laws)
  (PF : PhysicalFrame R q)

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

/-- **The realized vacua realized physically** (Lemmas 13.28 and 15.16): the projection, product, unit, passages
through the letters and block cuts of every vacuum realized with no free legs together with their adjoints, and the
cuts of the empty word by the incidences realized. -/
structure PhysVacua : Prop where
  e : ∀ v, Phys0 PF (X.e v) ∧ Phys0 PF (oadj laws (X.e v))
  mul : ∀ v, Phys0 PF (X.mul v) ∧ Phys0 PF (oadj laws (X.mul v))
  unit : ∀ v, Phys0 PF (X.unit v) ∧ Phys0 PF (oadj laws (X.unit v))
  pass : ∀ v c, Phys0 PF (X.pass v c) ∧ Phys0 PF (oadj laws (X.pass v c))
  Q : ∀ v i, Phys0 PF (X.Q v i) ∧ Phys0 PF (oadj laws (X.Q v i))
  z : ∀ v d, Phys0 PF (ocut R (X.z v d) (oid laws []))

variable {X PF} {CL : RecordCodeLegs R laws q} (C : PhysicalClosure PF laws CL) (hX : X.PhysVacua PF)

include hX

/-- The idempotent of a vacuum is physical. -/
theorem ophys_e (v : X.V) : OPhys laws PF (X.e v) := ⟨X.obimod_e v, (hX.e v).1, (hX.e v).2⟩

/-- The product of a vacuum is physical. -/
theorem ophys_mulV (v : X.V) : OPhys laws PF (X.mul v) := ⟨X.obimod_mul v, (hX.mul v).1, (hX.mul v).2⟩

/-- The unit of a vacuum is physical. -/
theorem ophys_unitV (v : X.V) : OPhys laws PF (X.unit v) := ⟨X.obimod_unit v, (hX.unit v).1, (hX.unit v).2⟩

/-- The passage of a vacuum through a letter is physical. -/
theorem ophys_passV (v : X.V) (c : Fin R.letters) : OPhys laws PF (X.pass v c) :=
  ⟨X.obimod_pass v c, (hX.pass v c).1, (hX.pass v c).2⟩

/-- Every block projection of a vacuum is physical. -/
theorem ophys_Q (v : X.V) (i : X.ι v) : OPhys laws PF (X.Q v i) := ⟨X.obimod_Q v i, (hX.Q v i).1, (hX.Q v i).2⟩

include C

/-- The cable of the passages of a vacuum through a word. -/
theorem ophys_vcable (v : X.V) (x : List (Fin R.letters)) : OPhys laws PF (X.vcable v x) :=
  OPhys.letterCable C (ophys_e hX v) (ophys_passV hX v) x

/-- The crossing of two vacua. -/
theorem ophys_vcross (v w : X.V) : OPhys laws PF (X.vcross v w) :=
  OPhys.ocomp C (OPhys.otensor C (ophys_e hX w) (ophys_e hX v))
    (OPhys.ocomp C (ophys_vcable C hX v _) (OPhys.otensor C (ophys_e hX v) (ophys_e hX w)))

/-- The right block crossing of a vacuum is physical. -/
theorem ophys_bcrossR (v : X.V) (j i : X.ι v) : OPhys laws PF (X.bcrossR v j i) :=
  OPhys.ocomp C (ophys_vcross C hX v v) (OPhys.otensor C (ophys_Q hX v j) (ophys_Q hX v i))

/-- The right block multiplication operator is physical. -/
theorem ophys_mopR (v : X.V) (i : X.ι v) : OPhys laws PF (X.mopR v i) :=
  OPhys.ocomp C (OPhys.ocomp C (ophys_Q hX v i) (ophys_mulV hX v))
    (OPhys.ocomp C (OPhys.otensor C (ophys_Q hX v i) (ophys_Q hX v i)) (ophys_vcross C hX v v))

/-- The right block product is physical. -/
theorem ophys_mbR (v : X.V) (j : X.ι v) : OPhys laws PF (X.mbR v j) :=
  OPhys.ocomp C (ophys_Q hX v j) (ophys_mulV hX v)

/-- The right middle twist is physical. -/
theorem ophys_twistMidR (v : X.V) (i j : X.ι v) : OPhys laws PF (X.twistMidR v i j) :=
  OPhys.ocomp C (OPhys.ocast _ _ (OPhys.otensor C (OPhys.otensor C (ophys_Q hX v i) (ophys_Q hX v j))
      (ophys_Q hX v j)))
    (OPhys.ocomp C (OPhys.otensor C (ophys_bcrossR C hX v j i) (ophys_Q hX v j))
      (OPhys.ocast _ _ (OPhys.otensor C (ophys_Q hX v j) (OPhys.otensor C (ophys_Q hX v i) (ophys_Q hX v j)))))

/-- The right twist is physical. -/
theorem ophys_twistR (v : X.V) (i j : X.ι v) : OPhys laws PF (X.twistR v i j) :=
  OPhys.ocomp C (OPhys.ocast _ _ (OPhys.otensor C (ophys_Q hX v i) (OPhys.otensor C (ophys_Q hX v i)
      (OPhys.otensor C (ophys_Q hX v j) (ophys_Q hX v j)))))
    (OPhys.ocomp C (OPhys.otensor C (ophys_Q hX v i) (ophys_twistMidR C hX v i j))
      (OPhys.ocast _ _ (OPhys.otensor C (OPhys.otensor C (ophys_Q hX v i) (ophys_Q hX v j))
        (OPhys.otensor C (ophys_Q hX v i) (ophys_Q hX v j)))))

/-- The right whole product is physical. -/
theorem ophys_wmulR (v : X.V) (i j : X.ι v) : OPhys laws PF (X.wmulR v i j) :=
  OPhys.ocomp C (OPhys.otensor C (ophys_mopR C hX v i) (ophys_mbR C hX v j)) (ophys_twistR C hX v i j)

/-- The right whole unit is physical. -/
theorem ophys_wunitR (v : X.V) (i j : X.ι v) : OPhys laws PF (X.wunitR v i j) :=
  OPhys.ocast _ _ (OPhys.otensor C (OPhys.ocomp C (ophys_Q hX v i) (ophys_unitV hX v))
    (OPhys.ocomp C (ophys_Q hX v j) (ophys_unitV hX v)))

/-- The right block passage through a letter is physical. -/
theorem ophys_bpassR (v : X.V) (k : X.ι v) (c : Fin R.letters) : OPhys laws PF (X.bpassR v k c) :=
  OPhys.ocomp C (OPhys.otensor C (OPhys.oid C [c]) (ophys_Q hX v k))
    (OPhys.ocomp C (ophys_passV hX v c) (OPhys.otensor C (ophys_Q hX v k) (OPhys.oid C [c])))

/-- The right whole passage through a letter is physical. -/
theorem ophys_wpassR (v : X.V) (i j : X.ι v) (c : Fin R.letters) : OPhys laws PF (X.wpassR v i j c) :=
  OPhys.ocomp C (OPhys.ocast _ _ (OPhys.otensor C (ophys_bpassR C hX v i c) (OPhys.oid C _)))
    (OPhys.ocomp C (OPhys.ocast _ _ (OPhys.otensor C (OPhys.oid C _) (ophys_bpassR C hX v j c)))
      (OPhys.ocast _ _ (OPhys.oid C _)))

/-- **The range projection of a whole type is realized with its adjoint.** -/
theorem ophys_proj (t : X.WT) : OPhys laws PF (X.projR t) :=
  OPhys.ocut C (X.z_central t.1 t.2.2.2) (X.z_star t.1 t.2.2.2) (hX.z t.1 t.2.2.2)
    (OPhys.otensor C (ophys_Q hX t.1 t.2.1) (ophys_Q hX t.1 t.2.2.1))

/-- **The passage of a whole type through a letter is realized with its adjoint.** -/
theorem ophys_pass (t : X.WT) (c : Fin R.letters) : OPhys laws PF (X.passR t c) :=
  OPhys.ocut C (X.z_central t.1 t.2.2.2) (X.z_star t.1 t.2.2.2) (hX.z t.1 t.2.2.2)
    (ophys_wpassR C hX t.1 t.2.1 t.2.2.1 c)

/-- **The product of a whole type is realized with its adjoint**, the block dimension being nonzero. -/
theorem ophys_mul (hb : ∀ v, X.sqrtb v ≠ 0) (t : X.WT) : OPhys laws PF (X.wholeLifts.mul t) :=
  OPhys.ocut C (X.z_central t.1 t.2.2.2) (X.z_star t.1 t.2.2.2) (hX.z t.1 t.2.2.2)
    (OPhys.smul _ (hb t.1) (ophys_wmulR C hX t.1 t.2.1 t.2.2.1))

/-- **The unit of a whole type is realized with its adjoint**, the block dimension being nonzero. -/
theorem ophys_unit (hb : ∀ v, X.sqrtb v ≠ 0) (t : X.WT) : OPhys laws PF (X.wholeLifts.unit t) :=
  OPhys.ocut C (X.z_central t.1 t.2.2.2) (X.z_star t.1 t.2.2.2) (hX.z t.1 t.2.2.2)
    (OPhys.smul _ (inv_ne_zero (hb t.1)) (ophys_wunitR C hX t.1 t.2.1 t.2.2.1))

/-- **The crossing of two whole types is realized with its adjoint**: the passage of the first through the ambient
word of the second, cut by the two range projections. -/
theorem ophys_cross (t t' : X.WT) : OPhys laws PF (X.wholeLifts.cross t t') :=
  OPhys.ocomp C (OPhys.otensor C (ophys_proj C hX t') (ophys_proj C hX t))
    (OPhys.ocomp C (OPhys.letterCable C (ophys_proj C hX t) (ophys_pass C hX t) _)
      (OPhys.otensor C (ophys_proj C hX t) (ophys_proj C hX t')))

omit hX in
/-- **The whole lifts of realized vacua are realized physically** (Lemmas 15.17 and 17.24): when the vacua are realized
physically with their adjoints, the block dimensions are nonzero, the readers of the pieces are realized and the charts
with their adjoints are realized, every map of the whole lifts is realized in the frame with no free legs. -/
theorem physicalWhole (hX : X.PhysVacua PF) (hb : ∀ v, X.sqrtb v ≠ 0) {p : ℕ} {base : Fin p → Fin R.letters}
    {rd : R.PieceReaders base} (Ch : X.wholeLifts.LocalCharts rd) (hrd : ∀ a, Phys0 PF (rd a))
    (hch : ∀ a, Phys0 PF (Ch.chart a) ∧ Phys0 PF (oadj laws (Ch.chart a))) :
    X.wholeLifts.PhysicalWhole Ch PF where
  proj t := (ophys_proj C hX t).2.1
  mul t := (ophys_mul C hX hb t).2.1
  mul_adj t := (ophys_mul C hX hb t).2.2
  unit t := (ophys_unit C hX hb t).2.1
  unit_adj t := (ophys_unit C hX hb t).2.2
  pass t c := (ophys_pass C hX t c).2.1
  pass_adj t c := (ophys_pass C hX t c).2.2
  cross t t' := (ophys_cross C hX t t').2.1
  cross_adj t t' := (ophys_cross C hX t t').2.2
  reader a := hrd a
  chart a := (hch a).1
  chart_adj a := (hch a).2

/-! ## The vacuum leg generators -/

variable (X q) in
/-- **The vacuum leg generators** (Lemma 15.16: the passages of the vacuum blocks through the letters): the passages
and the block cuts of the vacua with their adjoints, as maps with no free legs. -/
inductive VacGen : ∀ {m : ℕ} {s t : Shape R.letters}, ((Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K) → Prop
  | pass (v : X.V) (c : Fin R.letters) : VacGen (WholeLifts.noLegs q (X.pass v c))
  | passAdj (v : X.V) (c : Fin R.letters) : VacGen (WholeLifts.noLegs q (oadj laws (X.pass v c)))
  | Q (v : X.V) (i : X.ι v) : VacGen (WholeLifts.noLegs q (X.Q v i))
  | QAdj (v : X.V) (i : X.ι v) : VacGen (WholeLifts.noLegs q (oadj laws (X.Q v i)))

omit C in
/-- **The vacuum leg generators are realized physically** when the vacua are. -/
theorem physicalGens_vacGen : PhysicalGens PF (X.VacGen q) := by
  intro m s t T hT
  cases hT with
  | pass v c => exact (hX.pass v c).1
  | passAdj v c => exact (hX.pass v c).2
  | Q v i => exact (hX.Q v i).1
  | QAdj v i => exact (hX.Q v i).2

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
