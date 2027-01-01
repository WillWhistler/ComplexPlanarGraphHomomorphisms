module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorPairCarrier
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorPairVPass
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorCutPieces
public import SymPlGH.Evaluation.Odd.Record.Whole.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The exterior actions on the fused pieces, their laws at a corner and their physical realization

Lemma 15.17 (the action of a code on the physical pair `V^v ⊗ V`), Lemma 15.17 (its components at
the positions), Lemma 15.7 (the pair words of the fused letters), Lemmas 15.16 and 15.17 (central cuts; a reader dead
at a corner), Lemma 17.24.

On a host of four pairs `[d, dᵛ]` (read `(Sᵛ S)(Sᵛ S)`), the left exterior action on a fused pair word is the left
action of the host on the letter `d` (the letter of `Sᵛ`) by the contraction `sideContractR` (the caps `(h₁, h₂)`,
`(h₅, h₆)` inside `(h₄, h₇)` and `(h₈, d)`), and the right exterior action is the right action on the letter `dᵛ` (the
letter of `S`) by `sideContractL` (the caps `(dᵛ, h₁)`, `(h₃, h₄)` inside `(h₂, h₅)` and `(h₇, h₈)`), both after the
cut of a block of the vacuum, so that each action carries the cut of its block (Lemma 15.17), and at a scale `ξ` of
the field (`RecordVacua.eSideL`, `eSideR`). On `[dᵛ, d]` (side
`false`) the host first passes `dᵛ` by its half-passage, resp. returns over `d` by the adjoint passage; on `[d, dᵛ]`
(side `true`) it acts directly (`RecordVacua.fusedLact`, `fusedRact`). All the caps are those of `d` and `dᵛ`.
Every vacuum passes these actions (`RecordVacua.vpasses_fusedLact`, `vpasses_fusedRact`), and they are realized
physically with their adjoints when the vacua and the caps are and the scale is nonzero (`OPhys.fusedLact`,
`OPhys.fusedRact`).

The exterior actions of the fused pieces (`RecordVacua.ExteriorActions.fusedPairs`) are the pair actions carried by the
readings `φ` of the pieces (`ExteriorActions.ofPairs`). Their laws follow from carriers at the positions read by the
actions (`ExteriorActions.PairLaws.of_carriers_vpasses`: the passages of the vacua through the actions come from
`VPasses`, the block cuts pass the vacua (`RecordVacua.vpasses_rQ`), and the adjoint of a reading passes the
vacua when the reading does). At a corner `c` passing the vacua, the cut actions are lawful
(`ExteriorActions.fused_cut_laws`): a piece live at `c` is lawful before the cut, from its carriers; at a piece dead at
`c` the cut reader vanishes, hence so do the cut actions, which factor through it
(`ExteriorActions.Laws.cut_of_pieces'`).
A type for each piece is chosen at the corner: the given type at the live pieces, a type covering the corner at the dead
ones (`RecordVacua.cornerTy`). The actions are realized physically with their adjoints (`OPhys.ofPairs_lact`,
`OPhys.ofPairs_ract`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The first letter of the fused pair word of a side: `dᵛ` for `false`, `d` for `true`. -/
def fusedX (R : RecordDatum L) (d : Fin R.letters) : Bool → Fin R.letters
  | false => R.dual d
  | true => d

/-- The second letter of the fused pair word of a side: `d` for `false`, `dᵛ` for `true`. -/
def fusedY (R : RecordDatum L) (d : Fin R.letters) : Bool → Fin R.letters
  | false => d
  | true => R.dual d

variable (laws) in
/-- The cap of `d` with `dᵛ`, on the word `[d, dᵛ]`. -/
def capDual (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) : R.OMap [d, R.dual d] [] :=
  ocast R (by rw [hdd]) rfl (ocap laws (R.dual d))

/-- The dual cap is a bimodule map. -/
theorem obimod_capDual (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) : R.OBimod laws (capDual laws d hdd) :=
  obimod_ocast _ _ (obimod_ocap laws _)

set_option hygiene false in
local notation "Wd" => [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]

variable (laws) in
/-- **The right action of a host of four pairs `[d, dᵛ]` on the letter `dᵛ`** (Lemma 15.17): on
`dᵛ h₁ … h₈`, the caps `(dᵛ, h₁)` and `(h₃, h₄)` inside `(h₂, h₅)`, and `(h₇, h₈)`; the leg `h₆` remains. The first
block of four acts on the letter, then the second. -/
def sideContractL (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) : R.OMap ([R.dual d] ++ Wd) [R.dual d] :=
  ocomp laws (otensor laws (ocap laws d) (otensor laws (oid laws [R.dual d]) (capDual laws d hdd)) :
      R.OMap ([R.dual d, d] ++ ([R.dual d] ++ [d, R.dual d])) ([] ++ ([R.dual d] ++ [])))
    (otensor laws (ocap laws d) (otensor laws (oid laws [R.dual d]) (otensor laws (capDual laws d hdd)
      (oid laws [d, R.dual d, d, R.dual d]))) :
      R.OMap ([R.dual d, d] ++ ([R.dual d] ++ ([d, R.dual d] ++ [d, R.dual d, d, R.dual d])))
        ([] ++ ([R.dual d] ++ ([] ++ [d, R.dual d, d, R.dual d]))))

variable (laws) in
/-- **The left action of a host of four pairs `[d, dᵛ]` on the letter `d`** (Lemma 15.17): on
`h₁ … h₈ d`, the caps `(h₁, h₂)`, `(h₅, h₆)` inside `(h₄, h₇)`, and `(h₈, d)`; the leg `h₃` remains. The second block
of four acts on the letter, then the first. -/
def sideContractR (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) : R.OMap (Wd ++ [d]) [d] :=
  ocomp laws (otensor laws (oid laws [d]) (otensor laws (ocap laws d) (ocap laws d)) :
      R.OMap ([d] ++ ([R.dual d, d] ++ [R.dual d, d])) ([d] ++ ([] ++ [])))
    (otensor laws (capDual laws d hdd) (otensor laws (oid laws [d, R.dual d]) (otensor laws (capDual laws d hdd)
      (oid laws [d, R.dual d, d]))) :
      R.OMap ([d, R.dual d] ++ ([d, R.dual d] ++ ([d, R.dual d] ++ [d, R.dual d, d])))
        ([] ++ ([d, R.dual d] ++ ([] ++ [d, R.dual d, d]))))

namespace RecordVacua

variable (X : RecordVacua laws) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) (ξ : L.K)

/-- The contraction `sideContractL` on the host of a vacuum. -/
def hostSideL (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    R.OMap ([R.dual d] ++ X.host v) [R.dual d] :=
  ocast R (congrArg ([R.dual d] ++ ·) hH.symm) rfl (sideContractL laws d hdd)

/-- The contraction `sideContractR` on the host of a vacuum. -/
def hostSideR (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    R.OMap (X.host v ++ [d]) [d] :=
  ocast R (congrArg (· ++ [d]) hH.symm) rfl (sideContractR laws d hdd)

/-- The contraction `hostSideL` after the cut of the block `j` of the vacuum, at the scale `ξ`. -/
def eSideL (v : X.V) (j : X.ι v) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    R.OMap ([R.dual d] ++ X.host v) [R.dual d] :=
  ξ • ocomp laws (X.hostSideL d hdd v hH) (otensor laws (oid laws [R.dual d]) (X.Q v j))

/-- The contraction `hostSideR` after the cut of the block `i` of the vacuum, at the scale `ξ`. -/
def eSideR (v : X.V) (i : X.ι v) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    R.OMap (X.host v ++ [d]) [d] :=
  ξ • ocomp laws (X.hostSideR d hdd v hH) (otensor laws (X.Q v i) (oid laws [d]))

/-- **The left action of a vacuum on a fused pair word** (Lemma 15.17): the left action on the letter
`d` (the letter of `Sᵛ`) by `eSideR`; on `[dᵛ, d]` (side `false`) after the half-passage of the host over `dᵛ`, on
`[d, dᵛ]` (side `true`) directly. -/
def fusedLact (v : X.V) (i : X.ι v) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ∀ b : Bool, R.OMap (X.host v ++ [fusedX R d b, fusedY R d b]) [fusedX R d b, fusedY R d b]
  | false => X.passLeft v (R.dual d) d
      (ocast R (List.append_assoc _ _ _).symm rfl (otensor laws (oid laws [R.dual d]) (X.eSideR d hdd ξ v i hH)))
  | true => ocast R (List.append_assoc _ _ _) rfl (otensor laws (X.eSideR d hdd ξ v i hH) (oid laws [R.dual d]))

/-- **The right action of a vacuum on a fused pair word** (Lemma 15.17): the right action on the
letter `dᵛ` (the letter of `S`) by `eSideL`; on `[dᵛ, d]` (side `false`) after the return of the host over `d`, on
`[d, dᵛ]` (side `true`) directly. -/
def fusedRact (v : X.V) (j : X.ι v) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ∀ b : Bool, R.OMap ([fusedX R d b, fusedY R d b] ++ X.host v) [fusedX R d b, fusedY R d b]
  | false => X.passRight v (R.dual d) d (otensor laws (X.eSideL d hdd ξ v j hH) (oid laws [d]))
  | true => otensor laws (oid laws [d]) (X.eSideL d hdd ξ v j hH)

variable {X d hdd ξ}

variable (hX : X.RecordLaws) (hcc : X.CupCap)
include hX hcc

omit hX hcc in
/-- **A vacuum passing a map passes its multiples.** -/
theorem vpasses_smul {w : X.V} {u u' : List (Fin R.letters)} (c : L.K) {f : R.OMap u u'} (hf : R.OBimod laws f)
    (h : X.VPasses w (wordRd laws f)) : X.VPasses w (wordRd laws (c • f)) := by
  unfold VPasses at *
  rw [wordRd_smul laws c hf (obimod_smul c hf), MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, h]

omit hX in
/-- The word reading of the dual cap passes the vacuum. -/
theorem vpasses_capDual (w : X.V) : X.VPasses w (wordRd laws (capDual laws d hdd)) :=
  vpasses_ocast _ _ (vpasses_ocap hcc w _)

omit hcc in
/-- **A vacuum passes the block cuts of every vacuum.** -/
theorem vpasses_rQ (w v : X.V) (i : X.ι v) : X.VPasses w (X.rQ v i) :=
  vcab_comm_right (vacuaOfLaws_laws hX) w v i

omit hX hcc

/-- **The type of each piece at a corner**: the given type at the pieces live at the corner, a chosen type at the
dead ones. -/
def cornerTy {p : ℕ} {base : Fin p → Fin R.letters} (rd : R.PieceReaders base) (c : R.Reg → L.K)
    (ty : Fin p → X.WT) (t : X.WT) (a : Fin p) : X.WT :=
  open Classical in if ocut R c (rd a) = 0 then t else ty a

/-- At a live position the corner type is the given type. -/
theorem cornerTy_live {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {c : R.Reg → L.K}
    {ty : Fin p → X.WT} {t : X.WT} {a : Fin p} (ha : ocut R c (rd a) ≠ 0) : X.cornerTy rd c ty t a = ty a := by
  unfold cornerTy
  split_ifs with h
  · exact absurd h ha
  · rfl

/-- **The corner lies below the incidence of the chosen type of every piece** when it lies below the incidences of
the given types of the live pieces and of the chosen type `t`. -/
theorem prod_inc_cornerTy {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {c : R.Reg → L.K}
    {ty : Fin p → X.WT} {t : X.WT} (hlive : ∀ a, ocut R c (rd a) ≠ 0 → R.prod c (X.wholeLifts.inc (ty a)) = c)
    (ht : R.prod c (X.wholeLifts.inc t) = c) (a : Fin p) :
    R.prod c (X.wholeLifts.inc (X.cornerTy rd c ty t a)) = c := by
  unfold cornerTy
  split_ifs with h
  · exact ht
  · exact hlive a h

namespace ExteriorActions

/-! ### The laws of the pair actions from carriers and passages -/

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
  {ty : Fin p → X.WT} {x y : Fin p → Fin R.letters} {φ : ∀ a, R.OMap [base a] [x a, y a]}
  {μL : ∀ a, R.OMap (X.host (ty a).1 ++ [x a, y a]) [x a, y a]}
  {μR : ∀ a, R.OMap ([x a, y a] ++ X.host (ty a).1) [x a, y a]}
  {ι : Type} [Fintype ι] {z : ι → R.Reg → L.K}

open scoped Notation.Ho Notation.Po

set_option hygiene false in
local notation "Φ" a:max => (wordRd laws (φ a) : (⟨[base a]⟩ : WordCat laws) ⟶ Po a)

set_option hygiene false in
local notation "Φd" a:max => (wordRd laws (oadj laws (φ a)) : Po a ⟶ (⟨[base a]⟩ : WordCat laws))

open scoped Notation.Θ_ML_etc

set_option hygiene false in
local notation "Pc" a:max => (Φd a ≫ Θ a ≫ Φ a)

open scoped Notation.κf_whole

/-! ### The cut laws with dead pieces -/

/-- **At a piece whose cut actions vanish with its cut reader, the cut actions of the piece are lawful.** -/
theorem single_cut_laws_of_dead' {E : X.ExteriorActions rd} {c : R.Reg → L.K} (a : Fin p)
    (hd : ocut R c (rd a) = 0) (hl : ocut R c (E.lact a) = 0) (hr : ocut R c (E.ract a) = 0) :
    ((E.single a).cut c).Laws := by
  have hL : ∀ b, ((E.single a).cut c).rL b = 0 := fun _ => by
    change wordRd laws (ocut R c (E.lact a)) = 0
    rw [hl, wordRd_zero]
  have hR : ∀ b, ((E.single a).cut c).rR b = 0 := fun _ => by
    change wordRd laws (ocut R c (E.ract a)) = 0
    rw [hr, wordRd_zero]
  have hT : wordRd laws (ocut R c (rd a)) = 0 := by rw [hd, wordRd_zero]
  refine
    { obimod_lact := fun _ => ?_
      obimod_ract := fun _ => ?_
      lact_reader := fun b => ?_
      reader_lact := fun b => ?_
      ract_reader := fun b => ?_
      reader_ract := fun b => ?_
      lact_mul := fun b => ?_
      lact_unit := fun b => ?_
      ract_mul := fun b => ?_
      ract_unit := fun b => ?_
      comm := fun b => ?_
      pass_lact := fun b w => ?_
      pass_ract := fun b w => ?_
      reader_inc := fun _ => by simp only [hd, ocut_zero] }
  · change R.OBimod laws (ocut R c (E.lact a))
    rw [hl]
    exact obimod_zero
  · change R.OBimod laws (ocut R c (E.ract a))
    rw [hr]
    exact obimod_zero
  all_goals simp only [hL, hR, hT, Limits.comp_zero, Limits.zero_comp, MonoidalPreadditive.whiskerLeft_zero,
    MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.tensor_zero, MonoidalPreadditive.zero_tensor]

/-- **A map factoring through a reader dead at a central element is dead there.** -/
theorem ocut_ocomp_dead {c : R.Reg → L.K} (hc : R.IsCentral c) {u v w : List (Fin R.letters)} {g : R.OMap v w}
    {f : R.OMap u v} (hg : R.OBimod laws g) (hf : R.OBimod laws f) (hd : ocut R c g = 0) :
    ocut R c (ocomp laws g f) = 0 := by
  have hb := obimod_ocut hc (obimod_ocomp hg hf)
  refine wordRd_injective laws hb obimod_zero ?_
  rw [wordRd_zero, wordRd_ocut laws hc (obimod_ocomp hg hf), wordRd_ocomp laws hf hg, ← Category.assoc,
    Chains.unitLeft_natural, Category.assoc, ← wordRd_ocut laws hc hg, hd, wordRd_zero, Limits.comp_zero]

/-! ### The fused pieces -/

open scoped Notation.Pf_Φf

set_option hygiene false in
local notation "Pcf" a:max => (wordRd laws (oadj laws (φf a)) ≫ wordRd laws (rd a) ≫ Φf a)

open scoped Notation.MLf_MRf

end ExteriorActions

end RecordVacua

end RecordDatum

/-! ### Realized physically -/

namespace OPhys

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ} {PF : PhysicalFrame R q}
  {CL : RecordCodeLegs R laws q} (C : PhysicalClosure PF laws CL)
include C

omit C in
/-- The dual cap is physical. -/
theorem capDual {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (hd' : OPhys laws PF (RecordDatum.ocap laws (R.dual d))) : OPhys laws PF (RecordDatum.capDual laws d hdd) :=
  OPhys.ocast _ _ hd'

/-- The left side contraction is physical. -/
theorem sideContractL {d : Fin R.letters} (hdd : R.dual (R.dual d) = d) (hd : OPhys laws PF (RecordDatum.ocap laws d))
    (hd' : OPhys laws PF (RecordDatum.ocap laws (R.dual d))) :
    OPhys laws PF (RecordDatum.sideContractL laws d hdd) :=
  OPhys.ocomp C (OPhys.otensor C hd (OPhys.otensor C (OPhys.oid C _) (capDual hdd hd')))
    (OPhys.otensor C hd (OPhys.otensor C (OPhys.oid C _) (OPhys.otensor C (capDual hdd hd') (OPhys.oid C _))))

/-- The right side contraction is physical. -/
theorem sideContractR {d : Fin R.letters} (hdd : R.dual (R.dual d) = d) (hd : OPhys laws PF (RecordDatum.ocap laws d))
    (hd' : OPhys laws PF (RecordDatum.ocap laws (R.dual d))) :
    OPhys laws PF (RecordDatum.sideContractR laws d hdd) :=
  OPhys.ocomp C (OPhys.otensor C (OPhys.oid C _) (OPhys.otensor C hd hd))
    (OPhys.otensor C (capDual hdd hd') (OPhys.otensor C (OPhys.oid C _) (OPhys.otensor C (capDual hdd hd')
      (OPhys.oid C _))))

/-- **The projected contractions on the host are realized physically with their adjoints** when the vacua and the
caps are. -/
theorem eSideL {X : RecordDatum.RecordVacua laws} (hPV : X.PhysVacua PF) {d : Fin R.letters}
    (hdd : R.dual (R.dual d) = d) (hd : OPhys laws PF (RecordDatum.ocap laws d))
    (hd' : OPhys laws PF (RecordDatum.ocap laws (R.dual d))) {ξ : L.K} (hξ : ξ ≠ 0) (v : X.V)
    (j : X.ι v) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    OPhys laws PF (X.eSideL d hdd ξ v j hH) :=
  OPhys.smul ξ hξ <| OPhys.ocomp C (OPhys.ocast _ _ (sideContractL C hdd hd hd'))
    (OPhys.otensor C (OPhys.oid C _) (RecordDatum.RecordVacua.ophys_Q hPV v j))

/-- The right exterior side is physical. -/
theorem eSideR {X : RecordDatum.RecordVacua laws} (hPV : X.PhysVacua PF) {d : Fin R.letters}
    (hdd : R.dual (R.dual d) = d) (hd : OPhys laws PF (RecordDatum.ocap laws d))
    (hd' : OPhys laws PF (RecordDatum.ocap laws (R.dual d))) {ξ : L.K} (hξ : ξ ≠ 0) (v : X.V)
    (i : X.ι v) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    OPhys laws PF (X.eSideR d hdd ξ v i hH) :=
  OPhys.smul ξ hξ <| OPhys.ocomp C (OPhys.ocast _ _ (sideContractR C hdd hd hd'))
    (OPhys.otensor C (RecordDatum.RecordVacua.ophys_Q hPV v i) (OPhys.oid C _))

/-- **The left action of a vacuum on a fused pair word is realized physically with its adjoint** when the vacua and
the caps of `d` and `dᵛ` are. -/
theorem fusedLact {X : RecordDatum.RecordVacua laws} (hPV : X.PhysVacua PF) {d : Fin R.letters}
    (hdd : R.dual (R.dual d) = d) (hd : OPhys laws PF (RecordDatum.ocap laws d))
    (hd' : OPhys laws PF (RecordDatum.ocap laws (R.dual d))) {ξ : L.K} (hξ : ξ ≠ 0) (v : X.V)
    (i : X.ι v) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ∀ b, OPhys laws PF (X.fusedLact d hdd ξ v i hH b)
  | false => OPhys.passLeft C v _ _
      (OPhys.ocast (List.append_assoc [R.dual d] (X.host v) [d]).symm rfl
        (OPhys.otensor C (OPhys.oid C _) (eSideR C hPV hdd hd hd' hξ v i hH)))
      (RecordDatum.RecordVacua.ophys_passV hPV v _)
  | true => OPhys.ocast (List.append_assoc (X.host v) [d] [R.dual d]) rfl
      (OPhys.otensor C (eSideR C hPV hdd hd hd' hξ v i hH) (OPhys.oid C _))

/-- **The right action of a vacuum on a fused pair word is realized physically with its adjoint** when the vacua and
the caps of `d` and `dᵛ` are. -/
theorem fusedRact {X : RecordDatum.RecordVacua laws} (hPV : X.PhysVacua PF) {d : Fin R.letters}
    (hdd : R.dual (R.dual d) = d) (hd : OPhys laws PF (RecordDatum.ocap laws d))
    (hd' : OPhys laws PF (RecordDatum.ocap laws (R.dual d))) {ξ : L.K} (hξ : ξ ≠ 0) (v : X.V)
    (j : X.ι v) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ∀ b, OPhys laws PF (X.fusedRact d hdd ξ v j hH b)
  | false => OPhys.passRight C v _ _ (OPhys.otensor C (eSideL C hPV hdd hd hd' hξ v j hH) (OPhys.oid C _))
      (RecordDatum.RecordVacua.ophys_passV hPV v _)
  | true => OPhys.otensor C (OPhys.oid C _) (eSideL C hPV hdd hd hd' hξ v j hH)


/-- **The left exterior action from pair actions is realized physically with its adjoint** when the reader, the
reading and the pair action are. -/
theorem ofPairs_lact {X : RecordDatum.RecordVacua laws} {p : ℕ} {base : Fin p → Fin R.letters}
    {rd : R.PieceReaders base} {ty : Fin p → X.WT} {x y : Fin p → Fin R.letters}
    {φ : ∀ a, R.OMap [base a] [x a, y a]} {μL : ∀ a, R.OMap (X.host (ty a).1 ++ [x a, y a]) [x a, y a]}
    {μR : ∀ a, R.OMap ([x a, y a] ++ X.host (ty a).1) [x a, y a]} (a : Fin p) (hrd : OPhys laws PF (rd a))
    (hφ : OPhys laws PF (φ a)) (hμ : OPhys laws PF (μL a)) :
    OPhys laws PF ((RecordDatum.RecordVacua.ExteriorActions.ofPairs X rd ty φ μL μR).lact a) :=
  OPhys.ocomp C hrd (OPhys.ocomp C (OPhys.oadj hφ) (OPhys.ocomp C hμ (OPhys.otensor C (OPhys.oid C _) hφ)))

/-- **The right exterior action from pair actions is realized physically with its adjoint** when the reader, the
reading and the pair action are. -/
theorem ofPairs_ract {X : RecordDatum.RecordVacua laws} {p : ℕ} {base : Fin p → Fin R.letters}
    {rd : R.PieceReaders base} {ty : Fin p → X.WT} {x y : Fin p → Fin R.letters}
    {φ : ∀ a, R.OMap [base a] [x a, y a]} {μL : ∀ a, R.OMap (X.host (ty a).1 ++ [x a, y a]) [x a, y a]}
    {μR : ∀ a, R.OMap ([x a, y a] ++ X.host (ty a).1) [x a, y a]} (a : Fin p) (hrd : OPhys laws PF (rd a))
    (hφ : OPhys laws PF (φ a)) (hμ : OPhys laws PF (μR a)) :
    OPhys laws PF ((RecordDatum.RecordVacua.ExteriorActions.ofPairs X rd ty φ μL μR).ract a) :=
  OPhys.ocomp C hrd (OPhys.ocomp C (OPhys.oadj hφ) (OPhys.ocomp C hμ (OPhys.otensor C hφ (OPhys.oid C _))))

end OPhys

end SymPlGH.Evaluation.Odd.Record
