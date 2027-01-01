module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedPairs
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorPairCutsAt
public import SymPlGH.Evaluation.Odd.Record.Whole.Notation

/-!
# The turned fused pair actions as exterior actions (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

* `RecordVacua.obimod_turnedFusedLact`, `obimod_turnedFusedRact`, `vpasses_turnedFusedLact`, `vpasses_turnedFusedRact`:
  the turned fused pair actions are bimodule maps passed by every vacuum passing the block data;
* `RecordVacua.ExteriorActions.turnedFusedPairs`: the exterior actions of the pieces, each read on its fused pair word,
  with the turned fused pair actions of the host of its type;
* `RecordVacua.ExteriorActions.turnedFused_cut_laws_at`: **the cut exterior actions of the turned fused pieces are
  lawful at a corner below a central idempotent `w`**, from carriers at the positions read by the turned actions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

section TurnedFused

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d} {ξ : L.K} (hB : B.Obimod)
include hB

/-- Every turned fused left action is a bimodule map. -/
theorem obimod_turnedFusedLact (v : X.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ∀ b, R.OBimod laws (X.turnedFusedLact B ξ v i hH b)
  | true => obimod_ocast (List.append_assoc (X.host v) [d] [R.dual d]) rfl
      (obimod_otensor (obimod_turnedSideR hB ξ v i hH) (obimod_oid laws _))
  | false => obimod_passLeft v _ _ (obimod_ocast (List.append_assoc [R.dual d] (X.host v) [d]).symm rfl
      (obimod_otensor (obimod_oid laws _) (obimod_turnedSideR hB ξ v i hH)))

/-- Every turned fused right action is a bimodule map. -/
theorem obimod_turnedFusedRact (v : X.V) (j : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ∀ b, R.OBimod laws (X.turnedFusedRact B ξ v j hH b)
  | true => obimod_otensor (obimod_oid laws _) (obimod_turnedSideL hB ξ v j hH)
  | false => obimod_passRight v _ _ (obimod_otensor (obimod_turnedSideL hB ξ v j hH) (obimod_oid laws _))

variable (hX : X.RecordLaws) (hcc : X.CupCap) {w : X.V} (hp : B.Passes w)
include hX hcc hp

/-- **A vacuum passing the block data passes the turned left action on a fused pair word.** -/
theorem vpasses_turnedFusedLact (v : X.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ∀ b, X.VPasses w (wordRd laws (X.turnedFusedLact B ξ v i hH b))
  | true => vpasses_ocast (List.append_assoc (X.host v) [d] [R.dual d]) rfl
      (vpasses_otensor hX (obimod_turnedSideR hB ξ v i hH) (obimod_oid laws _)
        (vpasses_turnedSideR hX hB hcc hp v i hH) (vpasses_oid w _))
  | false => vpasses_passLeft hX w v _ _
      (obimod_ocast (List.append_assoc [R.dual d] (X.host v) [d]).symm rfl
        (obimod_otensor (obimod_oid laws _) (obimod_turnedSideR hB ξ v i hH)))
      (vpasses_ocast (List.append_assoc [R.dual d] (X.host v) [d]).symm rfl
        (vpasses_otensor hX (obimod_oid laws _) (obimod_turnedSideR hB ξ v i hH)
          (vpasses_oid w _) (vpasses_turnedSideR hX hB hcc hp v i hH)))

/-- **A vacuum passing the block data passes the turned right action on a fused pair word.** -/
theorem vpasses_turnedFusedRact (v : X.V) (j : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ∀ b, X.VPasses w (wordRd laws (X.turnedFusedRact B ξ v j hH b))
  | true => vpasses_otensor hX (obimod_oid laws _) (obimod_turnedSideL hB ξ v j hH) (vpasses_oid w _)
      (vpasses_turnedSideL hX hB hcc hp v j hH)
  | false => vpasses_passRight hX w v _ _ (obimod_otensor (obimod_turnedSideL hB ξ v j hH) (obimod_oid laws _))
      (vpasses_otensor hX (obimod_turnedSideL hB ξ v j hH) (obimod_oid laws _)
        (vpasses_turnedSideL hX hB hcc hp v j hH) (vpasses_oid w _))

end TurnedFused

namespace ExteriorActions

variable (X : RecordVacua laws) {d : Fin R.letters} {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The exterior actions of the turned fused pieces** (Lemma 15.17): each piece of side `s a`,
read on its fused pair word through `φ a`, with the turned fused pair actions of the host of its type. -/
abbrev turnedFusedPairs (B : X.BlockLetterActs d) (ξ : L.K)
    (hH : ∀ v, X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (rd : R.PieceReaders base)
    (ty : Fin p → X.WT) (s : Fin p → Bool) (φ : ∀ a, R.OMap [base a] [fusedX R d (s a), fusedY R d (s a)]) :
    X.ExteriorActions rd :=
  ofPairs X rd ty φ (fun a => X.turnedFusedLact B ξ (ty a).1 (ty a).2.1 (hH _) (s a))
    (fun a => X.turnedFusedRact B ξ (ty a).1 (ty a).2.2.1 (hH _) (s a))

end ExteriorActions

end RecordVacua

namespace RecordVacua

namespace ExteriorActions

variable {X : RecordVacua laws} {p : ℕ} {base : Fin p → Fin R.letters} {d : Fin R.letters}
  {B : X.BlockLetterActs d} {ξ : L.K}
  {hH : ∀ v, X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]}
  {ty : Fin p → X.WT} {s : Fin p → Bool} {φf : ∀ a, R.OMap [base a] [fusedX R d (s a), fusedY R d (s a)]}

open scoped Notation.Pf_Φf Notation.Ho

set_option hygiene false in
local notation "MLf" a:max => wordRd laws (X.turnedFusedLact B ξ (ty a).1 (ty a).2.1 (hH _) (s a))

set_option hygiene false in
local notation "MRf" a:max => wordRd laws (X.turnedFusedRact B ξ (ty a).1 (ty a).2.2.1 (hH _) (s a))

open scoped Notation.κf_whole

/-- **The cut exterior actions of the turned fused pieces are lawful at a corner below `w`** (Lemmas 15.16 and 15.17):
with the positions summing to a central idempotent `w` passing every letter
and lying above the corner, instead of the unit. -/
theorem turnedFused_cut_laws_at (hX : X.RecordLaws) (hcc : X.CupCap) (hB : B.Obimod)
    (hp : ∀ w, B.Passes w) (rd : R.PieceReaders base)
    {c₀ : R.Reg → L.K} (hc : R.IsCentral c₀) (hcV : ∀ v, ocut R c₀ (X.e v) = rcut laws c₀ (X.e v))
    (hc₀ : R.prod c₀ c₀ = c₀) (hrdb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hreaders : X.Readers rd) (hinc : ∀ a, R.prod c₀ (X.wholeLifts.inc (ty a)) = c₀)
    (hφ : ∀ a, R.OBimod laws (φf a)) (hiso : ∀ a, ocomp laws (oadj laws (φf a)) (φf a) = oid laws [base a])
    (hpφ : ∀ a w, X.VPasses w (Φf a))
    {ι : Type} [Fintype ι] {z : ι → R.Reg → L.K}
    (hzl : ∀ c, R.LetterCentral laws (z c)) (hzz : ∀ c, R.prod (z c) (z c) = z c) {w : R.Reg → L.K}
    (hw : R.LetterCentral laws w) (hww : R.prod w w = w) (hsum : ∑ c, z c = w)
    (hzw : ∀ c, R.prod (z c) w = z c) (hcw : R.prod w c₀ = c₀)
    (K : ι → ∀ a, PairCarrier (Pf a)) (ρL : ∀ c a, (Ho a) ⟶ (K c a).BL) (ρR : ∀ c a, (Ho a) ⟶ (K c a).BR)
    (hlive : ∀ a, ocut R c₀ (rd a) ≠ 0 →
      (∀ c, (K c a).LawsAt (κf c)) ∧
      (∀ c, (K c a).Reads (κf c) (MLf a) (MRf a) (ExteriorActions.rMop X (ty a).1 (ty a).2.1)
        (ExteriorActions.rMop X (ty a).1 (ty a).2.2.1) (X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.1)
        (X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.2.1) (X.rQ (ty a).1 (ty a).2.1) (X.rQ (ty a).1 (ty a).2.2.1)
        (ρL c a) (ρR c a)) ∧
      ∀ c, (K c a).ReaderMap (κf c)
        (wordRd laws (oadj laws (φf a)) ≫ wordRd laws (ocut R c₀ (rd a)) ≫ Φf a)) :
    ((turnedFusedPairs X B ξ hH rd ty s φf).cut c₀).Laws := by
  classical
  have hRc := readers_cutReaders hX hc hcV hreaders hrdb
  refine laws_of_single fun a => ?_
  by_cases h : ocut R c₀ (rd a) = 0
  · refine single_cut_laws_of_dead' a h (ocut_ocomp_dead hc (hrdb a) ?_ h) (ocut_ocomp_dead hc (hrdb a) ?_ h)
    · exact obimod_ocomp (obimod_oadj laws (hφ a)) (obimod_ocomp (obimod_turnedFusedLact hB _ _ _ _)
        (obimod_otensor (obimod_oid laws _) (hφ a)))
    · exact obimod_ocomp (obimod_oadj laws (hφ a)) (obimod_ocomp (obimod_turnedFusedRact hB _ _ _ _)
        (obimod_otensor (hφ a) (obimod_oid laws _)))
  · obtain ⟨hK, hread, hpc⟩ := hlive a h
    have hcri : ocomp laws (ocut R c₀ (rd a)) (ocut R c₀ (rd a)) = ocut R c₀ (rd a) := by
      rw [← ocut_ocomp, ocomp_ocut_right laws hc _ _ (hrdb a).1 (hrdb a).2.1, ocut_ocut laws, hc₀, hri a]
    have hcinc : ocut R (X.z (ty a).1 (ty a).2.2.2) (ocut R c₀ (rd a)) = ocut R c₀ (rd a) := by
      rw [ocut_ocut laws, prod_z_of_inc (ty a) (hinc a)]
    have hcw' : ocut R w (ocut R c₀ (rd a)) = ocut R c₀ (rd a) := by rw [ocut_ocut laws, hcw]
    have hP := PairLaws.of_carriers_at (p := 1) (base := fun _ => base a)
      (rd := fun _ => ocut R c₀ (rd a)) (ty := fun _ => ty a)
      (x := fun _ => fusedX R d (s a)) (y := fun _ => fusedY R d (s a)) (φ := fun _ => φf a)
      (μL := fun _ => X.turnedFusedLact B ξ (ty a).1 (ty a).2.1 (hH _) (s a))
      (μR := fun _ => X.turnedFusedRact B ξ (ty a).1 (ty a).2.2.1 (hH _) (s a)) hX hzl hzz hw hww hsum hzw
      (fun _ => obimod_ocut hc (hrdb a)) (fun _ => hcw') (fun _ => hφ a) (fun _ => obimod_turnedFusedLact hB _ _ _ _)
      (fun _ => obimod_turnedFusedRact hB _ _ _ _) (fun _ => hcri)
      ⟨fun v _ => hRc.reader v a, fun v _ => hRc.mate v a⟩ (fun _ => hcinc) (fun _ => hiso a)
      (fun _ => hpφ a) (fun _ v => vpasses_turnedFusedLact hB hX hcc (hp v) _ _ _ _)
      (fun _ v => vpasses_turnedFusedRact hB hX hcc (hp v) _ _ _ _)
      (fun c _ => K c a) (fun c _ => ρL c a) (fun c _ => ρR c a) (fun c _ => hK c) (fun c _ => hread c)
      (fun c _ => hpc c)
    have e := ofPairs_cut_eq (X := X) (p := 1) (base := fun _ => base a) (rd := fun _ => rd a) (ty := fun _ => ty a)
      (x := fun _ => fusedX R d (s a)) (y := fun _ => fusedY R d (s a)) (φ := fun _ => φf a)
      (μL := fun _ => X.turnedFusedLact B ξ (ty a).1 (ty a).2.1 (hH _) (s a))
      (μR := fun _ => X.turnedFusedRact B ξ (ty a).1 (ty a).2.2.1 (hH _) (s a)) c₀
    have e2 := ofPairs_cut_reader_eq (X := X) (p := 1) (base := fun _ => base a) (ty := fun _ => ty a)
      (rd := fun _ => ocut R c₀ (rd a)) (x := fun _ => fusedX R d (s a)) (y := fun _ => fusedY R d (s a))
      (φ := fun _ => φf a) (μL := fun _ => X.turnedFusedLact B ξ (ty a).1 (ty a).2.1 (hH _) (s a))
      (μR := fun _ => X.turnedFusedRact B ξ (ty a).1 (ty a).2.2.1 (hH _) (s a)) hw.1 (fun _ => obimod_ocut hc (hrdb a))
      (fun _ => hcw') (fun _ => hφ a)
    change ((ofPairs X (p := 1) (base := fun _ => base a) (fun _ => rd a) (fun _ => ty a) (fun _ => φf a)
      (fun _ => X.turnedFusedLact B ξ (ty a).1 (ty a).2.1 (hH _) (s a))
      (fun _ => X.turnedFusedRact B ξ (ty a).1 (ty a).2.2.1 (hH _) (s a))).cut c₀).Laws
    rw [e, e2]
    exact ofPairs_laws hP

end ExteriorActions

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

/-! ### Realized physically -/

namespace SymPlGH.Evaluation.Odd.Record

namespace RecordDatum.RecordVacua

/-- **The block data are realized physically with their adjoints**: the cap of `dᵛ`, and for every vacuum and block
the passages and the chart. -/
def BlockLetterActs.Phys {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    {X : RecordVacua laws} {d : Fin R.letters} (B : X.BlockLetterActs d) {q : ℕ} (PF : PhysicalFrame R q) : Prop :=
  OPhys laws PF (RecordDatum.ocap laws (R.dual d)) ∧
    ∀ v b, OPhys laws PF (B.passD v b) ∧ OPhys laws PF (B.passDv v b) ∧ OPhys laws PF (B.chart v b)

end RecordDatum.RecordVacua

namespace OPhys

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ} {PF : PhysicalFrame R q}
  {CL : RecordCodeLegs R laws q} (C : PhysicalClosure PF laws CL)
  {X : RecordDatum.RecordVacua laws} (hPV : X.PhysVacua PF) {d : Fin R.letters} {B : X.BlockLetterActs d}
  (hB : B.Phys PF) {ξ : L.K} (hξ : ξ ≠ 0)
include C hB

/-- **The right action of a block on `d` is realized physically with its adjoint.** -/
theorem actD (v : X.V) (b : Bool) : OPhys laws PF (B.actD v b) :=
  OPhys.ocomp C (OPhys.otensor C (OPhys.capDual B.hdd hB.1) (OPhys.oid C _))
    (OPhys.otensor C (OPhys.oid C _) (hB.2 v b).2.2)

/-- **The left action of a block on `dᵛ` is realized physically with its adjoint.** -/
theorem actDv (v : X.V) (b : Bool) : OPhys laws PF (B.actDv v b) :=
  OPhys.ocomp C (OPhys.otensor C (OPhys.oid C _) (OPhys.capDual B.hdd hB.1))
    (OPhys.otensor C (hB.2 v b).2.2 (OPhys.oid C _))

/-- The turned right side unit is physical. -/
theorem turnedSideRU (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    OPhys laws PF (X.turnedSideRU B v hH) :=
  OPhys.ocast _ _ (OPhys.ocomp C (OPhys.ocomp C (actD C hB v true) (hB.2 v true).1)
    (OPhys.otensor C (OPhys.oid C _) (OPhys.ocomp C (actD C hB v false) (hB.2 v false).1)))

/-- The turned left side unit is physical. -/
theorem turnedSideLU (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    OPhys laws PF (X.turnedSideLU B v hH) :=
  OPhys.ocast _ _ (OPhys.ocomp C (OPhys.ocomp C (actDv C hB v false) (OPhys.oadj (hB.2 v false).2.1))
    (OPhys.otensor C (OPhys.ocomp C (actDv C hB v true) (OPhys.oadj (hB.2 v true).2.1)) (OPhys.oid C _)))

include hPV hξ

/-- **The turned left action on `d` is realized physically with its adjoint.** -/
theorem turnedSideR (v : X.V) (i : X.ι v) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    OPhys laws PF (X.turnedSideR B ξ v i hH) :=
  OPhys.smul ξ hξ <| OPhys.ocomp C (turnedSideRU C hB v hH)
    (OPhys.otensor C (RecordDatum.RecordVacua.ophys_Q hPV v i) (OPhys.oid C _))

/-- **The turned right action on `dᵛ` is realized physically with its adjoint.** -/
theorem turnedSideL (v : X.V) (j : X.ι v) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    OPhys laws PF (X.turnedSideL B ξ v j hH) :=
  OPhys.smul ξ hξ <| OPhys.ocomp C (turnedSideLU C hB v hH)
    (OPhys.otensor C (OPhys.oid C _) (RecordDatum.RecordVacua.ophys_Q hPV v j))

/-- **The turned left action on a fused pair word is realized physically with its adjoint.** -/
theorem turnedFusedLact (v : X.V) (i : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ∀ b, OPhys laws PF (X.turnedFusedLact B ξ v i hH b)
  | true => OPhys.ocast (List.append_assoc (X.host v) [d] [R.dual d]) rfl
      (OPhys.otensor C (turnedSideR C hPV hB hξ v i hH) (OPhys.oid C _))
  | false => OPhys.passLeft C v _ _
      (OPhys.ocast (List.append_assoc [R.dual d] (X.host v) [d]).symm rfl
        (OPhys.otensor C (OPhys.oid C _) (turnedSideR C hPV hB hξ v i hH)))
      (RecordDatum.RecordVacua.ophys_passV hPV v _)

/-- **The turned right action on a fused pair word is realized physically with its adjoint.** -/
theorem turnedFusedRact (v : X.V) (j : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ∀ b, OPhys laws PF (X.turnedFusedRact B ξ v j hH b)
  | true => OPhys.otensor C (OPhys.oid C _) (turnedSideL C hPV hB hξ v j hH)
  | false => OPhys.passRight C v _ _ (OPhys.otensor C (turnedSideL C hPV hB hξ v j hH) (OPhys.oid C _))
      (RecordDatum.RecordVacua.ophys_passV hPV v _)

end OPhys

end SymPlGH.Evaluation.Odd.Record
