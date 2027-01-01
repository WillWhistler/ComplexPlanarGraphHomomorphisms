module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPushDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPushRDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPositionMapR
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostJIdent
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostJT0
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeMapMul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacPassNat
public import SymPlGH.Evaluation.Odd.Chains.CutLegCentreMul
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# Both position maps on the cut range carry the centre product, and the host product retracts the first
(Lemma 15.17, reading the diagonal)

Lemma 15.17 (the product between the cut ranges; the end cuts select the diagonal part),
Lemma 15.17 (the two position maps of the centre into the comparison code, kept), Lemma 15.17 (`Λ_0 = Z`),
Lemma 15.17 (the sub-code on an isometry), Lemma 15.17 (the vacuum inside the host with the restricted product).

At a cell, write `ι` for the inclusion of the vacuum letters into the host letter, `Z` for the centre projection of
the twisted vacuum, `Π = E Λ` for the vacuum-cut loop projection of the host letter, `J` for the cut range and
`d₁ = ρ⁻¹ (1 ⊗ η)`, `d₂ = λ⁻¹ (η ⊗ 1)` for the two unit legs. The included centre `Z ι` is fixed by `Π`
(`zCentre_fix`) and the host product restricts along it to the product of the code of the centre (`zCentre_mul`).
Given the two unit cuts `d_i J = Π d_i` and the two product squares of `Π d_i` (read from the carriers):

* `jzCutPosHom_mul`, `jzCutPosHomR_mul`: **both position maps carry the unscaled centre product to the unscaled
  product between the cut ranges**, with the same scalar `1`;
* `jzCutPos_codeReadR_mul`, `jzCutPosR_codeReadR_mul`: their compressed readings carry the products of the two codes
  with the same scalar;
* `cellJZCutPushD_mul`, `cellJZCutPushRD_mul`: **on a diagonal sub-code `v` of the whole range, the two inclusions
  `vᴴ F₁`, `vᴴ F₂` take the product of the sub-code to one common product `jzCutCentreMul` of the centre**;
* `jzCutRetract`, `jzCutPos_retract`, `jzCutRetract_codeReadR`: **the host product followed by `ι^* Z` retracts the
  first position map**, `r F₁ = 1`;
* `cellJZCutPushD_transfer`: `(vᴴ F₂ r v) (vᴴ F₁) = vᴴ F₂`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.CoY Notation.LObjY Notation.AlphY Notation.EActY

set_option hygiene false in
local notation "EDagCY" => ReadWords.dagger (ReadWords.extRead (cellOpenedAct Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
  (pairPreCell Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.lastSlotL
    Y.lastSlotR).toShores.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res)))

open scoped Notation.CrossEY Notation.muCY

set_option hygiene false in
local notation "etaCY" => Fine.twistedUnit (ExtCY).Q (ExtCY).P

open scoped Notation.EvY

set_option hygiene false in
local notation "VInY" => cellJVacIncl Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

open scoped Notation.LamY Notation.HostY Notation.VacY Notation.CentreNY Notation.JCRY Notation.RawJY

set_option hygiene false in
local notation "PzY" => ((EvY) ≫ (LamY))

set_option hygiene false in
local notation "d₁Y" => ((ρ_ (CoY)).inv ≫ (𝟙 (CoY) ⊗ₘ (etaCY)))

set_option hygiene false in
local notation "d₂Y" => ((λ_ (CoY)).inv ≫ ((etaCY) ⊗ₘ 𝟙 (CoY)))

set_option hygiene false in
local notation "VIY" => ((VacY true).ι ⊗ₘ (VacY false).ι)


/-! ### The included centre and the restricted host product -/

set_option maxHeartbeats 1000000 in
/-- **The included centre is fixed by the vacuum-cut loop projection** (Lemma 15.17, `Λ_0 = Z`): `(Z ι) (E Λ) = Z ι`. -/
theorem zCentre_fix : ((zWordCode Y).eOf.hom ≫ (VInY)) ≫ (PzY) = (zWordCode Y).eOf.hom ≫ (VInY) := by
  have hE0 := cellJVacIncl_vac Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw
  have hE : (VInY) ≫ (EvY) = (VInY) := by kernel_exact hE0
  have hL : (VInY) ≫ (LamY) = (CentreNY).hom ≫ (VInY) := by
    have k0 := cellLambda_incl Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    kernel_exact k0
  have he : (zWordCode Y).eOf.hom = (CentreNY).hom := by
    have k0 := cellCentreLift_e Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
    kernel_exact congrArg InducedCategory.Hom.hom k0
  have hz : (CentreNY).hom ≫ (CentreNY).hom = (CentreNY).hom := by
    have k0 := cellLastCentreN_idem Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
    kernel_exact congrArg InducedCategory.Hom.hom k0
  have k := centre_incl_fix (zWordCode Y).eOf.hom (CentreNY).hom (VInY) (EvY) (LamY) he hz
    (by kernel_exact hE) (by kernel_exact hL)
  kernel_exact k

set_option maxHeartbeats 1000000 in
/-- **The host product restricts along the included centre to the product of the code of the
centre** (Lemma 15.17): `((Z ι) ⊗ (Z ι)) μ_C (E Λ) = μ_Z (Z ι)`. -/
theorem zCentre_mul : (((zWordCode Y).eOf.hom ≫ (VInY)) ⊗ₘ ((zWordCode Y).eOf.hom ≫ (VInY))) ≫ (muCY) ≫ (PzY) =
    (zWordCode Y).muOf.hom ≫ ((zWordCode Y).eOf.hom ≫ (VInY)) := by
  have hp0 := cellJVacIncl_proj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw
  have hp : (EDagCY).adjoint (VInY) ≫ (VInY) = (EvY) := by kernel_exact hp0
  have hL : (VInY) ≫ (LamY) = (CentreNY).hom ≫ (VInY) := by
    have k0 := cellLambda_incl Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    kernel_exact k0
  have he : (zWordCode Y).eOf.hom = (CentreNY).hom := by
    have k0 := cellCentreLift_e Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
    kernel_exact congrArg InducedCategory.Hom.hom k0
  have hz : (CentreNY).hom ≫ (CentreNY).hom = (CentreNY).hom := by
    have k0 := cellLastCentreN_idem Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
    kernel_exact congrArg InducedCategory.Hom.hom k0
  have hμ : (zWordCode Y).muOf.hom = ((CentreNY).hom ⊗ₘ (CentreNY).hom) ≫
      (((VInY) ⊗ₘ (VInY)) ≫ (muCY) ≫ (EDagCY).adjoint (VInY)) ≫ (CentreNY).hom := by
    have h0 := cellHostMul₀_hom Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    kernel_exact congrArg (fun z => ((CentreNY).hom ⊗ₘ (CentreNY).hom) ≫ z ≫ (CentreNY).hom) h0
  have k := centre_incl_mul (zWordCode Y).eOf.hom (CentreNY).hom (zWordCode Y).muOf.hom (VInY)
    ((EDagCY).adjoint (VInY)) (EvY) (LamY) (muCY) (by kernel_exact he) (by kernel_exact hμ) (by kernel_exact hz)
    (by kernel_exact hp) (by kernel_exact hL)
  kernel_exact k

/-! ### The reading of a retraction -/

section Retract

variable {U U' : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {e' : U' ⟶ U'} {mu' : U' ⊗ U' ⟶ U'} {u' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U'}
  (K' : CellWordCode Y U' e' mu' u')

set_option maxHeartbeats 600000 in
/-- **The compressed reading of a retraction composes to the identity on the range**: for `f` absorbing the two
projections and `g` with `f g = e`, `R(g) R(f) = 1`. -/
theorem codeReadR_retract {f : U ⟶ U'} {g : U' ⟶ U} (hf : f.hom ∈ (EActY).actual) (hg : g.hom ∈ (EActY).actual)
    (hfe : e ≫ f = f) (hef : f ≫ e' = f) (hfg : f ≫ g = e) :
    HMul.hMul (codeReadR Y K' K g) (codeReadR Y K K' f) = 1 := by
  have hab := codeRead_absorb Y K K' hf hfe hef
  have hc := cellLastRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw Y.h_vv hf hg
  have hGF : HMul.hMul (codeRead Y K' K g) (codeRead Y K K' f) = K.code.P := by
    have e1 := hc.symm.trans (congrArg (cellLastRead Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw) hfg)
    kernel_exact e1
  exact compress_retract_one K.rangeIso K'.rangeIso (codeRead Y K' K g) (codeRead Y K K' f) K.code.P
    K.rangeIso_iso K.rangeIso_range hab.2 hGF

end Retract

/-- **The host product followed by `ι^* Z`**, a map of words from the comparison word to the word of the vacuum
letters: the retraction of the first position map. -/
def jzCutRetract : Y.jWord ⟶ (HostY).obj :=
  InducedCategory.homMk ((muCY) ≫ (EDagCY).adjoint (VInY) ≫ (zWordCode Y).eOf.hom)

/-- The retraction is actual. -/
theorem jzCutRetract_actual : (Y.jzCutRetract).hom ∈ (EActY).actual := by
  have hm := cellJHostMul_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hι := Detectors.Alpha.actual_tensorHom (EActY) (VacY true).actual (VacY false).actual
  exact (EActY).comp_mem hm ((EActY).comp_mem ((EActY).adjoint_mem hι) (zWordCode Y).he)

/-- A multiple by `1` of an actual map of words is actual. -/
theorem actual_one_smul {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    ((1 : ℂ) • g).hom ∈ (EActY).actual := by
  rw [one_smul]
  exact hg

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)

/-! ### The two position maps as the inclusion of the centre followed by a unit leg -/

/-- The first position map on the cut range is `(Z ι) d₁ J`. -/
theorem jzCutPosHom_leg :
    Y.jzCutPosHom Dm n h = ((zWordCode Y).eOf.hom ≫ (VInY)) ≫ (d₁Y) ≫ (Y.jCutCode Dm n h).e.hom := by
  have k : Y.jzCutPosHom Dm n h = ((zWordCode Y).eOf.hom ≫ (VIY)) ≫ (d₁Y) ≫ (Y.jCutCode Dm n h).e.hom := by
    unfold jzCutPosHom
    exact posLeg_first _ _ _ _
  kernel_exact k

/-- The second position map on the cut range is `(Z ι) d₂ J`. -/
theorem jzCutPosHomR_leg :
    Y.jzCutPosHomR Dm n h = ((zWordCode Y).eOf.hom ≫ (VInY)) ≫ (d₂Y) ≫ (Y.jCutCode Dm n h).e.hom := by
  have k : Y.jzCutPosHomR Dm n h = ((zWordCode Y).eOf.hom ≫ (VIY)) ≫ (d₂Y) ≫ (Y.jCutCode Dm n h).e.hom := by
    unfold jzCutPosHomR
    exact posLeg_second _ _ _ _
  kernel_exact k

/-- The cut range is idempotent. -/
theorem jCutCodeE_idem : (Y.jCutCode Dm n h).e.hom ≫ (Y.jCutCode Dm n h).e.hom = (Y.jCutCode Dm n h).e.hom :=
  congrArg (fun f => f.hom) (Y.jCutCode Dm n h).e_idem

/-! ### The products -/

set_option maxHeartbeats 1000000 in
/-- **The first position map carries the unscaled centre product to the unscaled product between the cut ranges**
(Lemma 15.17), from the first unit cut `d₁ J = Π d₁` and the product square of `Π d₁`. -/
theorem jzCutPosHom_mul (hu : (d₁Y) ≫ (Y.jCutCode Dm n h).e.hom = (PzY) ≫ (d₁Y))
    (hp : (((PzY) ≫ (d₁Y)) ⊗ₘ ((PzY) ≫ (d₁Y))) ≫ (RawJY Dm) =
      (((PzY) ⊗ₘ (PzY)) ≫ (muCY) ≫ (PzY)) ≫ (PzY) ≫ (d₁Y)) :
    (zWordCode Y).muOf.hom ≫ Y.jzCutPosHom Dm n h =
      (Y.jzCutPosHom Dm n h ⊗ₘ Y.jzCutPosHom Dm n h) ≫ (Y.jCutMul₀ Dm n h).hom := by
  have k := centre_leg_mul_of ((zWordCode Y).eOf.hom ≫ (VInY)) (d₁Y) (PzY) (JCRY Dm) (muCY) (RawJY Dm)
    (by kernel_exact (zWordCode Y).muOf.hom) (by kernel_exact Y.jzCutPosHom Dm n h)
    (by kernel_exact (Y.jCutMul₀ Dm n h).hom) (by kernel_exact Y.jzCutPosHom_leg Dm n h)
    (by kernel_exact Y.jCutMul₀_hom Dm n h) (by kernel_exact hu) (by kernel_exact Y.jCutCodeE_idem Dm n h)
    (by kernel_exact Y.zCentre_fix) (by kernel_exact hp) (by kernel_exact Y.zCentre_mul)
  kernel_exact k

set_option maxHeartbeats 1000000 in
/-- **The second position map carries the unscaled centre product to the unscaled product between the cut ranges**,
with the same scalar `1`, from the second unit cut and the product square of `Π d₂`. -/
theorem jzCutPosHomR_mul (hu : (d₂Y) ≫ (Y.jCutCode Dm n h).e.hom = (PzY) ≫ (d₂Y))
    (hp : (((PzY) ≫ (d₂Y)) ⊗ₘ ((PzY) ≫ (d₂Y))) ≫ (RawJY Dm) =
      (((PzY) ⊗ₘ (PzY)) ≫ (muCY) ≫ (PzY)) ≫ (PzY) ≫ (d₂Y)) :
    (zWordCode Y).muOf.hom ≫ Y.jzCutPosHomR Dm n h =
      (Y.jzCutPosHomR Dm n h ⊗ₘ Y.jzCutPosHomR Dm n h) ≫ (Y.jCutMul₀ Dm n h).hom := by
  have k := centre_leg_mul_of ((zWordCode Y).eOf.hom ≫ (VInY)) (d₂Y) (PzY) (JCRY Dm) (muCY) (RawJY Dm)
    (by kernel_exact (zWordCode Y).muOf.hom) (by kernel_exact Y.jzCutPosHomR Dm n h)
    (by kernel_exact (Y.jCutMul₀ Dm n h).hom) (by kernel_exact Y.jzCutPosHomR_leg Dm n h)
    (by kernel_exact Y.jCutMul₀_hom Dm n h) (by kernel_exact hu) (by kernel_exact Y.jCutCodeE_idem Dm n h)
    (by kernel_exact Y.zCentre_fix) (by kernel_exact hp) (by kernel_exact Y.zCentre_mul)
  kernel_exact k

set_option maxHeartbeats 1000000 in
/-- **The first position map is retracted by the host product followed by `ι^* Z`**: `f r = Z` on the words. -/
theorem jzCutPosHom_retract (hu : (d₁Y) ≫ (Y.jCutCode Dm n h).e.hom = (PzY) ≫ (d₁Y)) :
    Y.jzCutPosHom Dm n h ≫ (Y.jzCutRetract).hom = (zWordCode Y).eOf.hom := by
  have hd : (d₁Y) ≫ (muCY) = 𝟙 (CoY) := by
    have tw := cellLastCross_twist Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    have k := leg_split_first (Fine.twistedUnit (ExtCY).Q (ExtCY).P) (muCY)
      (by kernel_exact Fine.twisted_mul_unit (ExtCY).Q (ExtCY).P (CrossEY) tw.unit_r')
    kernel_exact k
  have hia0 := cellVacIncl_iso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw
  have hia : (VInY) ≫ (EDagCY).adjoint (VInY) = 𝟙 _ := by kernel_exact hia0
  have hee : (zWordCode Y).eOf.hom ≫ (zWordCode Y).eOf.hom = (zWordCode Y).eOf.hom := by
    kernel_exact congrArg InducedCategory.Hom.hom (zWordCode Y).e_idem
  have k := centre_leg_retract_proj_of (zWordCode Y).eOf.hom (VInY) (by kernel_exact (EDagCY).adjoint (VInY))
    (d₁Y) (PzY) (JCRY Dm) (muCY) (by kernel_exact Y.jzCutPosHom Dm n h) (by kernel_exact Y.jzCutPosHom_leg Dm n h)
    (by kernel_exact hu) (by kernel_exact Y.zCentre_fix) (by kernel_exact hd) (by kernel_exact hia)
    (by kernel_exact hee)
  kernel_exact k

/-! ### The words and the readings -/

/-- The first position map carries the centre product as maps of words, with scalar `1`. -/
theorem jzCutPos_mul (hu : (d₁Y) ≫ (Y.jCutCode Dm n h).e.hom = (PzY) ≫ (d₁Y))
    (hp : (((PzY) ≫ (d₁Y)) ⊗ₘ ((PzY) ≫ (d₁Y))) ≫ (RawJY Dm) =
      (((PzY) ⊗ₘ (PzY)) ≫ (muCY) ≫ (PzY)) ≫ (PzY) ≫ (d₁Y)) :
    (zWordCode Y).muOf ≫ Y.jzCutPos Dm n h =
      (1 : ℂ) • ((Y.jzCutPos Dm n h ⊗ₘ Y.jzCutPos Dm n h) ≫ Y.jCutMul₀ Dm n h) :=
  (InducedCategory.hom_ext (by kernel_exact Y.jzCutPosHom_mul Dm n h hu hp)).trans (one_smul ℂ _).symm

/-- The second position map carries the centre product as maps of words, with scalar `1`. -/
theorem jzCutPosR_mul (hu : (d₂Y) ≫ (Y.jCutCode Dm n h).e.hom = (PzY) ≫ (d₂Y))
    (hp : (((PzY) ≫ (d₂Y)) ⊗ₘ ((PzY) ≫ (d₂Y))) ≫ (RawJY Dm) =
      (((PzY) ⊗ₘ (PzY)) ≫ (muCY) ≫ (PzY)) ≫ (PzY) ≫ (d₂Y)) :
    (zWordCode Y).muOf ≫ Y.jzCutPosR Dm n h =
      (1 : ℂ) • ((Y.jzCutPosR Dm n h ⊗ₘ Y.jzCutPosR Dm n h) ≫ Y.jCutMul₀ Dm n h) :=
  (InducedCategory.hom_ext (by kernel_exact Y.jzCutPosHomR_mul Dm n h hu hp)).trans (one_smul ℂ _).symm

/-- The first position map followed by the retraction is the centre projection, as maps of words. -/
theorem jzCutPos_retract (hu : (d₁Y) ≫ (Y.jCutCode Dm n h).e.hom = (PzY) ≫ (d₁Y)) :
    Y.jzCutPos Dm n h ≫ Y.jzCutRetract = (zWordCode Y).eOf :=
  InducedCategory.hom_ext (by kernel_exact Y.jzCutPosHom_retract Dm n h hu)

variable (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)

/-- The scalar of the products of the readings of both position maps: `a_Z / (a_J · 1⁻¹)`. -/
abbrev jzCutMulScale : ℂ := (zWordCode Y).a * ((Y.jCutWordCode Dm n h hs).a * 1⁻¹)⁻¹

/-- The product scale on the cut range is nonzero. -/
theorem jzCutMulScale_ne : Y.jzCutMulScale Dm n h hs ≠ 0 :=
  mul_ne_zero (left_ne_zero_of_mul_eq_one (zWordCode Y).hab)
    (inv_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one (Y.jCutWordCode Dm n h hs).hab) (inv_ne_zero one_ne_zero)))

set_option maxHeartbeats 1000000 in
/-- **The compressed reading of the first position map carries the products of the two codes** (Lemma 15.17),
with the scalar `jzCutMulScale`. -/
theorem jzCutPos_codeReadR_mul (hu : (d₁Y) ≫ (Y.jCutCode Dm n h).e.hom = (PzY) ≫ (d₁Y))
    (hp : (((PzY) ≫ (d₁Y)) ⊗ₘ ((PzY) ≫ (d₁Y))) ≫ (RawJY Dm) =
      (((PzY) ⊗ₘ (PzY)) ≫ (muCY) ≫ (PzY)) ≫ (PzY) ≫ (d₁Y)) :
    HMul.hMul (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h)) (zWordCode Y).codeR.m =
      Y.jzCutMulScale Dm n h hs • HMul.hMul (Y.jCutWordCode Dm n h hs).codeR.m
        (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h) ⊗ₖ
          codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h)) := by
  have k := codeReadR_mul_of_cell Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (f := Y.jzCutPos Dm n h) (c₀ := 1)
    (Y.jzCutPosHom_actual Dm n h) (InducedCategory.hom_ext (Y.jzCutPosHom_absorb_left Dm n h))
    (InducedCategory.hom_ext (Y.jzCutPosHom_absorb_right Dm n h)) one_ne_zero
    (Y.actual_one_smul ((EActY).comp_mem (actual_tensorHom_cell Y (Y.jzCutPosHom_actual Dm n h)
      (Y.jzCutPosHom_actual Dm n h)) (Y.jCutMul₀_actual Dm n h)))
    (Y.jzCutPos_mul Dm n h hu hp)
  exact k

set_option maxHeartbeats 1000000 in
/-- **The compressed reading of the second position map carries the products of the two codes**, with the same
scalar `jzCutMulScale`. -/
theorem jzCutPosR_codeReadR_mul (hu : (d₂Y) ≫ (Y.jCutCode Dm n h).e.hom = (PzY) ≫ (d₂Y))
    (hp : (((PzY) ≫ (d₂Y)) ⊗ₘ ((PzY) ≫ (d₂Y))) ≫ (RawJY Dm) =
      (((PzY) ⊗ₘ (PzY)) ≫ (muCY) ≫ (PzY)) ≫ (PzY) ≫ (d₂Y)) :
    HMul.hMul (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h)) (zWordCode Y).codeR.m =
      Y.jzCutMulScale Dm n h hs • HMul.hMul (Y.jCutWordCode Dm n h hs).codeR.m
        (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h) ⊗ₖ
          codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h)) := by
  have k := codeReadR_mul_of_cell Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (f := Y.jzCutPosR Dm n h) (c₀ := 1)
    (Y.jzCutPosHomR_actual Dm n h) (InducedCategory.hom_ext (Y.jzCutPosHomR_absorb_left Dm n h))
    (InducedCategory.hom_ext (Y.jzCutPosHomR_absorb_right Dm n h)) one_ne_zero
    (Y.actual_one_smul ((EActY).comp_mem (actual_tensorHom_cell Y (Y.jzCutPosHomR_actual Dm n h)
      (Y.jzCutPosHomR_actual Dm n h)) (Y.jCutMul₀_actual Dm n h)))
    (Y.jzCutPosR_mul Dm n h hu hp)
  exact k

set_option maxHeartbeats 1000000 in
/-- **The retraction reads as a left inverse of the first position map on the ranges**: `R(r) R(f₁) = 1`. -/
theorem jzCutRetract_codeReadR (hu : (d₁Y) ≫ (Y.jCutCode Dm n h).e.hom = (PzY) ≫ (d₁Y)) :
    HMul.hMul (codeReadR Y (Y.jCutWordCode Dm n h hs) (zWordCode Y) Y.jzCutRetract)
      (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h)) = 1 :=
  codeReadR_retract Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosHom_actual Dm n h) Y.jzCutRetract_actual
    (InducedCategory.hom_ext (Y.jzCutPosHom_absorb_left Dm n h))
    (InducedCategory.hom_ext (Y.jzCutPosHom_absorb_right Dm n h)) (Y.jzCutPos_retract Dm n h hu)

/-! ### The two inclusions on a diagonal sub-code -/

variable (hE : Y.JCutWireNat Dm) {k : ℕ} (Dd : CellDiagData Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h
  hE) k)

/-- **The common product of the centre for both inclusions on the sub-code**: `κ (a_J / a_Z) m_Z`. -/
def jzCutCentreMul : Matrix (zWordCode Y).codeR.H ((zWordCode Y).codeR.H × (zWordCode Y).codeR.H) ℂ :=
  Dd.κ • ((Y.jzCutMulScale Dm n h hs)⁻¹ • (zWordCode Y).codeR.m)

/-- **The retraction read on the sub-code**: `T₀ = vᴴ F₂ R(r) v`. -/
def jzCutTransfer : Matrix (Fin k) (Fin k) ℂ :=
  HMul.hMul (HMul.hMul (HMul.hMul (show Matrix (Fin k) (Y.jCutWordCode Dm n h hs).codeR.H ℂ from Dd.vᴴ)
    (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h)))
    (codeReadR Y (Y.jCutWordCode Dm n h hs) (zWordCode Y) Y.jzCutRetract))
    (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v)

/-- The adjoint of the push-forward on a diagonal sub-code. -/
theorem cellJZCutPushD_adj : (Y.cellJZCutPushD Dm n h hs hE Dd)ᴴ =
    HMul.hMul (show Matrix (Fin k) (Y.jCutWordCode Dm n h hs).codeR.H ℂ from Dd.vᴴ)
      (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h)) :=
  Matrix.conjTranspose_conjTranspose _

/-- The adjoint of the push-forward along the second position map on a diagonal sub-code. -/
theorem cellJZCutPushRD_adj : (Y.cellJZCutPushRD Dm n h hs hE Dd)ᴴ =
    HMul.hMul (show Matrix (Fin k) (Y.jCutWordCode Dm n h hs).codeR.H ℂ from Dd.vᴴ)
      (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h)) :=
  Matrix.conjTranspose_conjTranspose _

set_option maxHeartbeats 1000000 in
/-- **The first inclusion takes the product of the sub-code to the common product of the centre** (`mf`): `m (f ⊗ f) = f n` for `f = (cellJZCutPushD)ᴴ`, on the sub-code of the whole range. -/
theorem cellJZCutPushD_mul (hk : k = (Y.jCutWordCode Dm n h hs).code.P.rank)
    (hu : (d₁Y) ≫ (Y.jCutCode Dm n h).e.hom = (PzY) ≫ (d₁Y))
    (hp : (((PzY) ≫ (d₁Y)) ⊗ₘ ((PzY) ≫ (d₁Y))) ≫ (RawJY Dm) =
      (((PzY) ⊗ₘ (PzY)) ≫ (muCY) ≫ (PzY)) ≫ (PzY) ≫ (d₁Y)) :
    HMul.hMul (Dd.κ • (Dd.Dmᴴ * (Y.jCutWordCode Dm n h hs).code.m * (Dd.Dm ⊗ₖ Dd.Dm)))
        ((Y.cellJZCutPushD Dm n h hs hE Dd)ᴴ ⊗ₖ (Y.cellJZCutPushD Dm n h hs hE Dd)ᴴ) =
      HMul.hMul (Y.cellJZCutPushD Dm n h hs hE Dd)ᴴ (Y.jzCutCentreMul Dm n h hs hE Dd) := by
  have hR := Y.jzCutPos_codeReadR_mul Dm n h hs hu hp
  have h1 := mul_of_codeRead _ _ _ (Y.jzCutMulScale_ne Dm n h hs) hR
  have hv := Y.jCutDiag_image Dm n h hs hE Dd hk
  have h2 := subCode_mul_push_of (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v) _ _ _ Dd.κ
    (by kernel_exact Dd.κ • (Dd.Dmᴴ * (Y.jCutWordCode Dm n h hs).code.m * (Dd.Dm ⊗ₖ Dd.Dm)))
    (by kernel_exact (Y.cellJZCutPushD Dm n h hs hE Dd)ᴴ)
    (by kernel_exact (congrArg (fun z => Dd.κ • z) Dd.v_mul).symm)
    (by kernel_exact Y.cellJZCutPushD_adj Dm n h hs hE Dd) hv h1
  kernel_exact h2

set_option maxHeartbeats 1000000 in
/-- **The second inclusion takes the product of the sub-code to the same common product** (`mg`):
`m (g ⊗ g) = g n` for `g = (cellJZCutPushRD)ᴴ`. -/
theorem cellJZCutPushRD_mul (hk : k = (Y.jCutWordCode Dm n h hs).code.P.rank)
    (hu : (d₂Y) ≫ (Y.jCutCode Dm n h).e.hom = (PzY) ≫ (d₂Y))
    (hp : (((PzY) ≫ (d₂Y)) ⊗ₘ ((PzY) ≫ (d₂Y))) ≫ (RawJY Dm) =
      (((PzY) ⊗ₘ (PzY)) ≫ (muCY) ≫ (PzY)) ≫ (PzY) ≫ (d₂Y)) :
    HMul.hMul (Dd.κ • (Dd.Dmᴴ * (Y.jCutWordCode Dm n h hs).code.m * (Dd.Dm ⊗ₖ Dd.Dm)))
        ((Y.cellJZCutPushRD Dm n h hs hE Dd)ᴴ ⊗ₖ (Y.cellJZCutPushRD Dm n h hs hE Dd)ᴴ) =
      HMul.hMul (Y.cellJZCutPushRD Dm n h hs hE Dd)ᴴ (Y.jzCutCentreMul Dm n h hs hE Dd) := by
  have hR := Y.jzCutPosR_codeReadR_mul Dm n h hs hu hp
  have h1 := mul_of_codeRead _ _ _ (Y.jzCutMulScale_ne Dm n h hs) hR
  have hv := image_of_coiso (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v)
    (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h)) (Y.jCutDiag_v_coiso Dm n h hs hE Dd hk)
  have h2 := subCode_mul_push_of (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v) _ _ _ Dd.κ
    (by kernel_exact Dd.κ • (Dd.Dmᴴ * (Y.jCutWordCode Dm n h hs).code.m * (Dd.Dm ⊗ₖ Dd.Dm)))
    (by kernel_exact (Y.cellJZCutPushRD Dm n h hs hE Dd)ᴴ)
    (by kernel_exact (congrArg (fun z => Dd.κ • z) Dd.v_mul).symm)
    (by kernel_exact Y.cellJZCutPushRD_adj Dm n h hs hE Dd) hv h1
  kernel_exact h2

set_option maxHeartbeats 1000000 in
/-- **The retraction moves the first inclusion to the second** (`T₀ f = g`):
`jzCutTransfer (cellJZCutPushD)ᴴ = (cellJZCutPushRD)ᴴ`. -/
theorem cellJZCutPushD_transfer (hk : k = (Y.jCutWordCode Dm n h hs).code.P.rank)
    (hu : (d₁Y) ≫ (Y.jCutCode Dm n h).e.hom = (PzY) ≫ (d₁Y)) :
    HMul.hMul (jzCutTransfer Y Dm n h hs hE Dd) (Y.cellJZCutPushD Dm n h hs hE Dd)ᴴ =
      (Y.cellJZCutPushRD Dm n h hs hE Dd)ᴴ := by
  have hv := Y.jCutDiag_image Dm n h hs hE Dd hk
  have h2 := subCode_transfer_of (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v) _
    (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h)) _
    (by kernel_exact jzCutTransfer Y Dm n h hs hE Dd) (by kernel_exact (Y.cellJZCutPushD Dm n h hs hE Dd)ᴴ)
    (by kernel_exact (Y.cellJZCutPushRD Dm n h hs hE Dd)ᴴ) (by kernel_exact (rfl : jzCutTransfer Y Dm n h hs hE Dd = _))
    (by kernel_exact Y.cellJZCutPushD_adj Dm n h hs hE Dd) (by kernel_exact Y.cellJZCutPushRD_adj Dm n h hs hE Dd)
    hv (Y.jzCutRetract_codeReadR Dm n h hs hu)
  kernel_exact h2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
