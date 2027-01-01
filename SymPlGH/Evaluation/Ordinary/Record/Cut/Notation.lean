module

public import Mathlib
public import Mathlib.Basic.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.TypeStar

/-!
# Shared notations of `SymPlGH/Evaluation/Ordinary/Record/Cut`

Notations that several files of `SymPlGH/Evaluation/Ordinary/Record/Cut` declare with the same text. Each one is
declared with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it
replaces. Each notation, or each set of notations that the files always declare together, is scoped in its own
namespace under `SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation`; a file opens with `open scoped` exactly the
ones it uses, at the place where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Pd

set_option hygiene false in
/-- `Pd` abbreviates `physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀`. -/
scoped notation "Pd" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Pd

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Wd

set_option hygiene false in
/-- `Wd` abbreviates `physWords Lf hdiag scale frt hr₀ hrh₀ hW₀`. -/
scoped notation "Wd" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Wd

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Jx

set_option hygiene false in
/-- `Jx` abbreviates `extrasJ G T' hZ`. -/
scoped notation "Jx" => extrasJ G T' hZ

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Jx

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.τx

set_option hygiene false in
/-- `τx` abbreviates `extrasτ G T' hZ`. -/
scoped notation "τx" => extrasτ G T' hZ

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.τx

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.OCx

set_option hygiene false in
/-- `OCx` abbreviates a term built from `orbitCutDagger`. -/
scoped notation "OCx" => orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.OCx

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SRx

set_option hygiene false in
open scoped «Pd» «Wd» in
/-- `SRx` abbreviates a term built from `stateCutReading`. -/
scoped notation "SRx" => stateCutReading Pd Wd Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
  (statePaletteReading_unitDetects Pd Wd Kc hG char D₁)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SRx

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.ιx

set_option hygiene false in
open scoped «Pd» «Wd» in
/-- `ιx` abbreviates a term built from `paletteOrbitCut`. -/
scoped notation "ιx" => (paletteOrbitCut Kf passageUnitary N S).map
  (Palette.stateNeutralSector Pd Wd Kc hG char D₁ G (G.projection_adjoint 1))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.ιx

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.sΓ

set_option hygiene false in
/-- `sΓ` abbreviates `((Real.sqrt ((Fintype.card G.Γ : ℕ) : ℝ) : ℝ) : ℂ)`. -/
scoped notation "sΓ" => ((Real.sqrt ((Fintype.card G.Γ : ℕ) : ℝ) : ℝ) : ℂ)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.sΓ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SRg

set_option hygiene false in
/-- `SRg` abbreviates a term built from `stateCutReading`. -/
scoped notation "SRg" => stateCutReading Pg wg Kf passageUnitary N S (statePaletteReading Pg wg Kc hG char D₁)
  (statePaletteReading_unitDetects Pg wg Kc hG char D₁)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SRg

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.ιg

set_option hygiene false in
/-- `ιg` abbreviates a term built from `paletteOrbitCut`. -/
scoped notation "ιg" => (paletteOrbitCut Kf passageUnitary N S).map
  (Palette.stateNeutralSector Pg wg Kc hG char D₁ G (G.projection_adjoint 1))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.ιg

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PSig

set_option hygiene false in
/-- `PSig` abbreviates `(physTables T R).signature`. -/
scoped notation "PSig" => (physTables T R).signature

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PSig

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PΦ

set_option hygiene false in
/-- `PΦ` abbreviates `(PlainPalette.fibre (Pp.gauge gg))`. -/
scoped notation "PΦ" => (PlainPalette.fibre (Pp.gauge gg))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PΦ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Tu

set_option hygiene false in
/-- `Tu` abbreviates `PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀`. -/
scoped notation "Tu" => PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Tu

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PD_PW

set_option hygiene false in
/-- `PD` abbreviates `physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀`. -/
scoped notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀

set_option hygiene false in
/-- `PW` abbreviates `physWords Lf hdiag scale frt hr₀ hrh₀ hW₀`. -/
scoped notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PD_PW

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RgF

set_option hygiene false in
/-- `RgF` abbreviates `cutFibreF pd R Mv`. -/
scoped notation "RgF" => cutFibreF pd R Mv

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RgF

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CF

set_option hygiene false in
/-- `CF` abbreviates `cutCodeFibreF pd R Mv O`. -/
scoped notation "CF" => cutCodeFibreF pd R Mv O

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CF

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

set_option hygiene false in
/-- `αA` abbreviates `(Word.letter (some CompiledLetter.even : PLetter Lf.period))`. -/
scoped notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RQX

set_option hygiene false in
/-- `RQX[ o ]` abbreviates a term built from `pd.RQ`. -/
scoped notation "RQX[" o "]" =>
  (⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ : (cutPalB pd).homSpan _ _)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RQX

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.kX

set_option hygiene false in
open scoped RQX in
/-- `kX[ o , v ]` abbreviates `(cutReadingB pd R).pinned O RQX[o] v`. -/
scoped notation "kX[" o ", " v "]" => (cutReadingB pd R).pinned O RQX[o] v

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.kX

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.wN

set_option hygiene false in
/-- `wN` abbreviates `(cutReadingB pd R).w (.letter qStrandL)`. -/
scoped notation "wN" => (cutReadingB pd R).w (.letter qStrandL)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.wN

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.wX

set_option hygiene false in
/-- `wX[ o ]` abbreviates `(cutReadingB pd R).w (.letter (cutL (.odd o)))`. -/
scoped notation "wX[" o "]" => (cutReadingB pd R).w (.letter (cutL (.odd o)))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.wX

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.dK

set_option hygiene false in
/-- `dK` abbreviates `DaggerKaroubi.monoidalDagger d`. -/
scoped notation "dK" => DaggerKaroubi.monoidalDagger d

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.dK

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SOg

set_option hygiene false in
/-- `SOg` abbreviates a term built from `stateCutPoints`. -/
scoped notation "SOg" => stateCutPoints Pg wg Kf passageUnitary N S (statePaletteReading Pg wg Kc hG char D₁)
  (statePaletteReading_unitDetects Pg wg Kc hG char D₁) (statePalettePoints Pg wg Kc hG char D₁ hK)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SOg

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PRo

set_option hygiene false in
/-- `PRo` abbreviates `(physRoles T R)`. -/
scoped notation "PRo" => (physRoles T R)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PRo

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PσL

set_option hygiene false in
/-- `PσL` abbreviates `(physLetterT T R)`. -/
scoped notation "PσL" => (physLetterT T R)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PσL

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL

set_option hygiene false in
/-- `PL` abbreviates `(someL (physLetterT T R))`. -/
scoped notation "PL" => (someL (physLetterT T R))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PSig_2

set_option hygiene false in
/-- `PSig` abbreviates `(withReaders (physTables T R).signature)`. -/
scoped notation "PSig" => (withReaders (physTables T R).signature)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PSig_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.HQ

set_option hygiene false in
/-- `HQ` abbreviates `G.gauge.toCutGaugeQ`. -/
scoped notation "HQ" => G.gauge.toCutGaugeQ

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.HQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GG

set_option hygiene false in
/-- `GG` abbreviates `(FibreGauge.ofLetters I.Rg G.V G.gauge.unitary)`. -/
scoped notation "GG" => (FibreGauge.ofLetters I.Rg G.V G.gauge.unitary)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GG

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PΦ_2

set_option hygiene false in
/-- `PΦ` abbreviates a term built from `PlainPalette.fibre`. -/
scoped notation "PΦ" => (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg G.V G.gauge.unitary)))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PΦ_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.HS

set_option hygiene false in
/-- `HS` abbreviates a term built from `compiledLetterIdx`. -/
scoped notation "HS" => ((compiledLetterIdx Lf.period).symm.injective : Function.Injective (physLetterT T R))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.HS

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RdF

set_option hygiene false in
open scoped «GG» in
/-- `RdF` abbreviates a term built from `x`. -/
scoped notation "RdF" => (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
  codeCompOf (CodeFibre.gauge I.Pp GG I.C) ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RdF

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.FamR

set_option hygiene false in
open scoped PΦ_2 «RdF» in
/-- `FamR` abbreviates a term built from `physFam`. -/
scoped notation "FamR" => (physFam T R (cutPalB I.toCutPalData) (gRZ T R I.toCutPalData.Z)
  (gRZ_rRealB I.toCutPalData T R) PΦ RdF)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.FamR

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PKs_PX_etc

set_option hygiene false in
open scoped PSig_2 in
/-- `AB w r` abbreviates a term built from `Fin.castAdd`. -/
scoped notation "AB" w:max r:max =>
  ((Fin.castAdd (physTables T R).letters ((physRoles T R).coupon (.block w)), r) : RefAtom PSig)

set_option hygiene false in
open scoped «PRo» «PσL» in
/-- `FamC` abbreviates `(cutFam PRo PσL G.famA (cutDflt I.toCutRecordCore))`. -/
scoped notation "FamC" => (cutFam PRo PσL G.famA (cutDflt I.toCutRecordCore))

set_option hygiene false in
open scoped «GG» PΦ_2 in
/-- `PKs` abbreviates a term built from `physKindG`. -/
scoped notation "PKs" =>
  (physKindG T R (cutPalB I.toCutPalData) PΦ (CodeFibre.gauge I.Pp GG I.C) (cutOpsB I.toCutPalData)
    I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.toCutPalData.RQl (RQl_rRealB I.toCutPalData)
    (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) I.RQ
    (RQ_rRealB I.toCutPalData) I.hO.gauge)

set_option hygiene false in
open scoped «GG» in
/-- `PX` abbreviates a term built from `physPtX`. -/
scoped notation "PX" => (physPtX T R (cutPalB I.toCutPalData) I.Pp GG I.C I.toCutPalData.RQl
  (RQl_rRealB I.toCutPalData) I.e)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PKs_PX_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CC

set_option hygiene false in
/-- `CC` abbreviates `(CutQSplitData.coords d)`. -/
scoped notation "CC" => (CutQSplitData.coords d)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CC

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QCQ

set_option hygiene false in
open scoped «HQ» «HS» «PRo» «PσL» in
/-- `QCQ` abbreviates `((HQ).qCoordsQ PRo PσL d.hlA2 d.hlX2 HS)`. -/
scoped notation "QCQ" => ((HQ).qCoordsQ PRo PσL d.hlA2 d.hlX2 HS)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QCQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QSQ

set_option hygiene false in
open scoped «HQ» «HS» «PRo» «PσL» in
/-- `QSQ` abbreviates `((HQ).qSecQ PRo PσL d.hlA2 d.hlX2 HS)`. -/
scoped notation "QSQ" => ((HQ).qSecQ PRo PσL d.hlA2 d.hlX2 HS)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QSQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.EC

set_option hygiene false in
/-- `EC` abbreviates a term built from `cutQεC`. -/
scoped notation "EC" => (cutQεC I.toCutRecordCore R (V := G.V) (famA := G.famA) d.tg d.uC)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.EC

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.wA

set_option hygiene false in
/-- `wA` abbreviates `(cutReadingB pd R).w (.letter (cutL CompiledLetter.even))`. -/
scoped notation "wA" => (cutReadingB pd R).w (.letter (cutL CompiledLetter.even))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.wA

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TfF

set_option hygiene false in
/-- `TfF` abbreviates a term built from `y`. -/
scoped notation "TfF" => fun (y : PLetter Lf.period) g =>
  (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl (CutFieldsFP.tA F) y g)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TfF

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Oz

set_option hygiene false in
/-- `Oz` abbreviates `cutStrandZPoints pd R O₀ z zr zo zs`. -/
scoped notation "Oz" => cutStrandZPoints pd R O₀ z zr zo zs

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Oz

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Oz_2

set_option hygiene false in
/-- `Oz` abbreviates `recordZPointsOf pd.Z R O₀ z zr zo zs`. -/
scoped notation "Oz" => recordZPointsOf pd.Z R O₀ z zr zo zs

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Oz_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PEx

set_option hygiene false in
/-- `PEx G` abbreviates a term built from `compiledExprOf`. -/
scoped notation "PEx" G => (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PEx

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFam

set_option hygiene false in
/-- `PFam G t` abbreviates a term built from `physKFam`. -/
scoped notation "PFam" G:max t:max =>
  (physKFam T R F Pp gg (CodeFibre.gauge Pp gg C₀) O hO.gauge RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RQ h_rq e G t)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFam

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFL

set_option hygiene false in
/-- `PFL G t` abbreviates a term built from `liveFam`. -/
scoped notation "PFL" G:max t:max =>
  (liveFam (fullCoords (PlainPalette.fibre (Pp.gauge gg)) (someL (physLetterT T R))) C.live
    (inp := fun a : RefAtom (withReaders (physTables T R).signature) =>
      (withReaders (physTables T R).signature).input a.1)
    (out := fun a => (withReaders (physTables T R).signature).output a.1)
    (physKFam T R F Pp gg (CodeFibre.gauge Pp gg C₀) O hO.gauge RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RQ h_rq e G t))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFL

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.zpS_fdS

set_option hygiene false in
/-- `fdS` abbreviates a term built from `l`. -/
scoped notation "fdS" => fun (l : Fin Zb.r) (p q : Fin B) => coordPt Ue (fun n => s * cu l p q (e (.inl n)))

set_option hygiene false in
/-- `zpS` abbreviates `fun l : Fin Zb.r => centrePt Ue (evenBlockCoord Zb e l) Dk`. -/
scoped notation "zpS" => fun l : Fin Zb.r => centrePt Ue (evenBlockCoord Zb e l) Dk

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.zpS_fdS

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.cbS_cCS_etc

set_option hygiene false in
/-- `cCS` abbreviates `((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star s)⁻¹)`. -/
scoped notation "cCS" => ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star s)⁻¹)

set_option hygiene false in
/-- `cZS` abbreviates `star (star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ)))`. -/
scoped notation "cZS" => star (star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ)))

set_option hygiene false in
/-- `cbS` abbreviates `(s * ((Real.sqrt Dk : ℝ) : ℂ))`. -/
scoped notation "cbS" => (s * ((Real.sqrt Dk : ℝ) : ℂ))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.cbS_cCS_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.pdS

set_option hygiene false in
open scoped cbS_cCS_etc in
/-- `pdS` abbreviates a term built from `cutPd`. -/
scoped notation "pdS" => cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj (cCS * cCS)⁻¹ cCounit
  (Palette.readBNorm cg cbS) (Palette.readXNorm c a cbS) (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.pdS

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SqG

set_option hygiene false in
open scoped «PFL» «PRo» in
/-- `SqG G t` abbreviates a term built from `qSplitAtomsC`. -/
scoped notation "SqG" G:max t:max =>
  (qSplitAtomsC PRo rS C.Cq hμ hA hXo hL (physRoleOf T R) (physRoles_coupon_roleOf T R) sec hsec0 (offK G) Q.εC
    (fun _ => Q.εOf) (fun t => PFL G t) (uEt G) Q.secA (fun _ => Q.hsecA) (Q.hXT G) (hpar G) (Q.hεC G) t)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SqG

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QBfG

set_option hygiene false in
open scoped «PRo» «SqG» in
/-- `QBfG G` abbreviates a term built from `qBfQ`. -/
scoped notation "QBfG" G:max =>
  (qBfQ PRo R.L.complexEmbedding C.spS (C.Q.W₀ C.crd) (fun t => SqG G t))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QBfG

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PGr

set_option hygiene false in
/-- `PGr G` abbreviates a term built from `compiledGroupsOf`. -/
scoped notation "PGr" G => (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode
    G))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PGr

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.DEC

set_option hygiene false in
open scoped «PGr» «PRo» in
/-- `DEC G eb` abbreviates a term built from `decorateL`. -/
scoped notation "DEC" G:max eb:max => (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
  (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.DEC

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SQ

set_option hygiene false in
/-- `SQ` abbreviates a term built from `cutQSplitOfPhaseC`. -/
scoped notation "SQ" => (cutQSplitOfPhaseC T R F Pp gg C₀ O hO RQℓ hRQℓ RQ h_rq gR hgR hzero e tagTr lineR C sec rS hμ hA
  hXo hL hsec0 offK uEt hpar hlive hfib hΨc huc hΨp hup hIK hK Q.εC Q.εOf Q.secA Q.hsecA Q.hXT Q.hεC)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.BPal_QB_etc

set_option hygiene false in
/-- `BPal` abbreviates `(cutPalB I.toCutPalData)`. -/
scoped notation "BPal" => (cutPalB I.toCutPalData)

set_option hygiene false in
/-- `GB` abbreviates `(gRZ_rRealB I.toCutPalData T R)`. -/
scoped notation "GB" => (gRZ_rRealB I.toCutPalData T R)

set_option hygiene false in
/-- `QB` abbreviates `(RQ_rRealB I.toCutPalData)`. -/
scoped notation "QB" => (RQ_rRealB I.toCutPalData)

set_option hygiene false in
/-- `QBl` abbreviates `(RQl_rRealB I.toCutPalData)`. -/
scoped notation "QBl" => (RQl_rRealB I.toCutPalData)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.BPal_QB_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.BOps

set_option hygiene false in
/-- `BOps` abbreviates `(cutOpsB I.toCutPalData)`. -/
scoped notation "BOps" => (cutOpsB I.toCutPalData)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.BOps

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KR

set_option hygiene false in
/-- `KR` abbreviates `(RingHom.fieldRange R.L.complexEmbedding)`. -/
scoped notation "KR" => (RingHom.fieldRange R.L.complexEmbedding)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KR

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PΦ_3

set_option hygiene false in
/-- `PΦ` abbreviates a term built from `PlainPalette.fibre`. -/
scoped notation "PΦ" => (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hQ.unitary)))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PΦ_3

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PpF_parF

set_option hygiene false in
/-- `PpF` abbreviates `cutPlainF pd R Mv`. -/
scoped notation "PpF" => cutPlainF pd R Mv

set_option hygiene false in
/-- `parF` abbreviates `(cutFermionFibre pd R Mv).pairPar`. -/
scoped notation "parF" => (cutFermionFibre pd R Mv).pairPar

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PpF_parF

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Rg_Pp

set_option hygiene false in
/-- `Pp` abbreviates `cutPlain pd R Pl`. -/
scoped notation "Pp" => cutPlain pd R Pl

set_option hygiene false in
/-- `Rg` abbreviates `cutFibre pd R Pl`. -/
scoped notation "Rg" => cutFibre pd R Pl

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Rg_Pp

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.mL_mR

set_option hygiene false in
/-- `mL` abbreviates `cutUnitL pd R Pl f`. -/
scoped notation "mL" => cutUnitL pd R Pl f

set_option hygiene false in
/-- `mR` abbreviates `cutUnitR pd R Pl f`. -/
scoped notation "mR" => cutUnitR pd R Pl f

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.mL_mR

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.BF

set_option hygiene false in
/-- `BF` abbreviates `(cutPalB I.toCutPalData)`. -/
scoped notation "BF" => (cutPalB I.toCutPalData)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.BF

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PEx_2

set_option hygiene false in
/-- `PEx G'` abbreviates a term built from `compiledExprOf`. -/
scoped notation "PEx" G' => (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G'))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PEx_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PGr_2

set_option hygiene false in
/-- `PGr G'` abbreviates a term built from `compiledGroupsOf`. -/
scoped notation "PGr" G' =>
  (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G'))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PGr_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QSA

set_option hygiene false in
open scoped «HQ» «HS» «PRo» «PσL» in
/-- `QSA` abbreviates `((HQ).qSecA PRo PσL d.hlA2 d.hlX2 HS)`. -/
scoped notation "QSA" => ((HQ).qSecA PRo PσL d.hlA2 d.hlX2 HS)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QSA

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QBfG_2

set_option hygiene false in
open scoped «CC» «PRo» in
/-- `QBfG G'` abbreviates a term built from `qBfQ`. -/
scoped notation "QBfG" G':max =>
  (qBfQ PRo R.L.complexEmbedding (CC).spS ((CC).Q.W₀ (CC).crd) ((CutQSplitData.split d).Sq G'))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QBfG_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.IdxC

set_option hygiene false in
open scoped «PRo» in
/-- `IdxC εCup a b x o` abbreviates a term built from `qIdxCode`. -/
scoped notation "IdxC" εCup:max a:max b:max x:max o:max => (qIdxCode I.tagTr I.lineR (E := fun _ => Unit)
  (fun _ _ => ()) (cupSecC PRo εCup) (List.ofFn a, List.ofFn b) x o)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.IdxC

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PC_PKs

set_option hygiene false in
/-- `PC` abbreviates a term built from `CodeFibre.gauge`. -/
scoped notation "PC" => (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg G.V G.gauge.unitary) I.C)

set_option hygiene false in
open scoped PΦ_2 in
/-- `PKs` abbreviates a term built from `physKindG`. -/
scoped notation "PKs" =>
  (physKindG T R (cutPalB I.toCutPalData) PΦ PC (cutOpsB I.toCutPalData) I.toCutPalData.RQl
    (RQl_rRealB I.toCutPalData) I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) (gRZ T R I.toCutPalData.Z)
    (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData) I.hO.gauge)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PC_PKs

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SA_CFz

set_option hygiene false in
open scoped «FamR» «HQ» «PL» «PRo» PSig_2 PΦ_2 «PσL» in
/-- `CFz z` abbreviates a term built from `liveFam`. -/
scoped notation "CFz" z:max => liveFam (fullCoords PΦ PL) ((HQ).LiveKG PRo PσL)
  (inp := fun a : RefAtom PSig => (PSig).input a.1) (out := fun a : RefAtom PSig => (PSig).output a.1)
  (kronFam PΦ PL (inp := fun a : RefAtom PSig => (PSig).input a.1) (out := fun a : RefAtom PSig => (PSig).output a.1)
    (cfgFamily PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL d.Pt z) (ptAt PΦ PL d.Pt z) (FamR z)))

set_option hygiene false in
/-- `SA` abbreviates a term built from `v`. -/
scoped notation "SA" => fun (v : Fin I.D) (l : I.J₀) =>
  gaugeSgA (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) G.V G.famA l
    ((tagSteps I.tagTr v : Equiv.Perm I.J₀) • l) (d.tg v)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SA_CFz

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.HUB_PFLc_etc

set_option hygiene false in
open scoped «PRo» «QCQ» in
/-- `BtC G' t` abbreviates a term built from `atomBtC`. -/
scoped notation "BtC" G':max t:max => atomBtC PRo d.rS (QCQ) (physRoleOf T R) (physRoles_coupon_roleOf T R)
  (physLineOff T R I.lineR d.gl) (cutQεC I.toCutRecordCore R (V := G.V) (famA := G.famA) d.tg d.uC) (d.uEt G') t

set_option hygiene false in
open scoped «PRo» in
/-- `HUB` abbreviates `(atomHub PRo (physRoleOf T R) (physRoles_coupon_roleOf T R))`. -/
scoped notation "HUB" => (atomHub PRo (physRoleOf T R) (physRoles_coupon_roleOf T R))

set_option hygiene false in
open scoped «GG» «HQ» PC_PKs «PL» «PRo» PSig_2 PΦ_2 «PσL» in
/-- `PFLc G' t` abbreviates a term built from `liveFam`. -/
scoped notation "PFLc" G':max t:max => liveFam (fullCoords PΦ PL) ((HQ).LiveKG PRo PσL)
  (inp := fun a : RefAtom PSig => (PSig).input a.1) (out := fun a : RefAtom PSig => (PSig).output a.1)
  (physKFam T R (cutPalB I.toCutPalData) I.Pp GG PC (cutOpsB I.toCutPalData) I.hO.gauge I.toCutPalData.RQl
    (RQl_rRealB I.toCutPalData) I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) (gRZ T R I.toCutPalData.Z)
    (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData) I.e G' t)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.HUB_PFLc_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Ec

set_option hygiene false in
/-- `Ec` abbreviates `SuperPoints.coordEquiv hP eqv s laws hn`. -/
scoped notation "Ec" => SuperPoints.coordEquiv hP eqv s laws hn

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Ec

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.zpS

set_option hygiene false in
open scoped «Ec» in
/-- `zpS` abbreviates `fun l : Fin Zb.r => centrePt Ue (evenBlockCoord Zb Ec l) Dk`. -/
scoped notation "zpS" => fun l : Fin Zb.r => centrePt Ue (evenBlockCoord Zb Ec l) Dk

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.zpS

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.pdS_2

set_option hygiene false in
open scoped cbS_cCS_etc in
/-- `pdS` abbreviates a term built from `cutPd`. -/
scoped notation "pdS" => cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj (cCS * cCS)⁻¹ cCounit
  (Palette.readBNorm cg cbS) (Palette.readXNorm c cg⁻¹ cbS) (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.pdS_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RQX_2

set_option hygiene false in
open scoped pdS_2 in
/-- `RQX[ o ]` abbreviates a term built from `pdS`. -/
scoped notation "RQX[" o "]" =>
  (⟨(pdS (cutScaleOf sT sF)).RQ (compiledLetterIdx Lf.period (.odd o)), (pdS (cutScaleOf sT sF)).RQ_memB _⟩ :
    (cutPalB (pdS (cutScaleOf sT sF))).homSpan _ _)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RQX_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GG_PΦ

set_option hygiene false in
/-- `GG` abbreviates `(FibreGauge.ofLetters I.Rg V hGM.unitary)`. -/
scoped notation "GG" => (FibreGauge.ofLetters I.Rg V hGM.unitary)

set_option hygiene false in
/-- `PΦ` abbreviates a term built from `PlainPalette.fibre`. -/
scoped notation "PΦ" => (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary)))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GG_PΦ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PG_RMat_etc

set_option hygiene false in
/-- `PC` abbreviates a term built from `CodeFibre.gauge`. -/
scoped notation "PC" => (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C)

set_option hygiene false in
/-- `PG` abbreviates a term built from `x`. -/
scoped notation "PG" =>
  (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
    (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map
      ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c)

set_option hygiene false in
open scoped BPal_QB_etc in
/-- `PPt` abbreviates a term built from `gaugePt`. -/
scoped notation "PPt" =>
  (gaugePt (physRoles T R) I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) (physLetterT T R) fam I.tagIx
    (physPtX T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C I.toCutPalData.RQl
      QBl I.e))

set_option hygiene false in
open scoped BPal_QB_etc in
/-- `PtX` abbreviates a term built from `physPtX`. -/
scoped notation "PtX" =>
  (physPtX T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C I.toCutPalData.RQl
    QBl I.e)

set_option hygiene false in
open scoped BPal_QB_etc in
/-- `RMat` abbreviates a term built from `recMat`. -/
scoped notation "RMat" =>
  (recMat (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R)
    (couponGen (F := cutPalB I.toCutPalData) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) (gRZ T R I.Z)
      fun c h => (GB c h).mem)
    (rootScale I.J₀ (physRoles T R)))

set_option hygiene false in
open scoped BPal_QB_etc in
/-- `RdF` abbreviates a term built from `x`. -/
scoped notation "RdF" =>
  (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
    codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c
      (I.e v))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PG_RMat_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.MFr_MTup

set_option hygiene false in
/-- `MFr` abbreviates a term built from `cutFrM`. -/
scoped notation "MFr" =>
  (cutFrM (physRoles T R) I.tagTr I.lineR cutTrXL I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) (physLetterT T R)
    I.Tf I.grOf (· = cutL .even) fam mult I.tagIx enc rowI colI blkXM multXM encA encE encX ιAM H hinjA hinjX)

set_option hygiene false in
/-- `MTup` abbreviates a term built from `cutTupM`. -/
scoped notation "MTup" =>
  (cutTupM (physRoles T R) I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) (physLetterT T R) fam mult enc rowI colI
    blkXM multXM encA encE encX ιAM)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.MFr_MTup

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.LAW_TAB

set_option hygiene false in
open scoped «PRo» in
/-- `LAW G' t a p q` abbreviates a term built from `fibreLawP`. -/
scoped notation "LAW" G':max t:max a:max p:max q:max =>
  (fibreLawP I.lineR (tagSteps I.tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t) a p = some q)

set_option hygiene false in
open scoped «CC» in
/-- `TAB G' t a p q τ` abbreviates a term built from `qM₀TableK`. -/
scoped notation "TAB" G':max t:max a:max p:max q:max τ:max =>
  (qM₀TableK ((CC).Q.W₀ (CC).crd) R.L.complexEmbedding ((CutQSplitData.split d).Sq G' t) a p q τ)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.LAW_TAB

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RgR_PpR

set_option hygiene false in
/-- `PpR` abbreviates `cutPlainR pd R Pl`. -/
scoped notation "PpR" => cutPlainR pd R Pl

set_option hygiene false in
/-- `RgR` abbreviates `cutFibreR pd R Pl`. -/
scoped notation "RgR" => cutFibreR pd R Pl

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RgR_PpR

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CR

set_option hygiene false in
/-- `CR` abbreviates `cutCodeFibreR pd R Pl O`. -/
scoped notation "CR" => cutCodeFibreR pd R Pl O

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CR

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TfE

set_option hygiene false in
/-- `TfE` abbreviates a term built from `y`. -/
scoped notation "TfE" => fun (y : PLetter Lf.period) (g : cutGy F.nT y) =>
  (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TfE

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.mLR_mRR_etc

set_option hygiene false in
/-- `mLF` abbreviates a term built from `y`. -/
scoped notation "mLF" => fun (y : PLetter Lf.period) (i : Blk) (p r : Fin B) =>
  (cutFermionFibre pd R Mv).liftPair (cutUnitL pd R Pl f y i p r)

set_option hygiene false in
/-- `mLR` abbreviates `cutUnitL pd R Pl f`. -/
scoped notation "mLR" => cutUnitL pd R Pl f

set_option hygiene false in
/-- `mRF` abbreviates a term built from `y`. -/
scoped notation "mRF" => fun (y : PLetter Lf.period) (i : Blk) (p r : Fin B) =>
  (cutFermionFibre pd R Mv).liftPair (cutUnitR pd R Pl f y i p r)

set_option hygiene false in
/-- `mRR` abbreviates `cutUnitR pd R Pl f`. -/
scoped notation "mRR" => cutUnitR pd R Pl f

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.mLR_mRR_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.HQ_2

set_option hygiene false in
/-- `HQ` abbreviates `hR.toCutGaugeQ`. -/
scoped notation "HQ" => hR.toCutGaugeQ

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.HQ_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GG_2

set_option hygiene false in
open scoped HQ_2 in
/-- `GG` abbreviates `(FibreGauge.ofLetters I.Rg V (HQ).unitary)`. -/
scoped notation "GG" => (FibreGauge.ofLetters I.Rg V (HQ).unitary)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GG_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PΦ_4

set_option hygiene false in
open scoped HQ_2 in
/-- `PΦ` abbreviates a term built from `PlainPalette.fibre`. -/
scoped notation "PΦ" => (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V (HQ).unitary)))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PΦ_4

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PC_PKs_etc

set_option hygiene false in
open scoped HQ_2 in
/-- `RdF` abbreviates a term built from `x`. -/
scoped notation "RdF" => (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
  codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V (HQ).unitary) C₀) ⟨RQ x, (h_rq x).mem⟩ b c (e v))

set_option hygiene false in
open scoped HQ_2 in
/-- `FamR` abbreviates a term built from `physFam`. -/
scoped notation "FamR" => (physFam T R (cutPalB I.toCutPalData) (gRZ T R I.toCutPalData.Z)
  (gRZ_rRealB I.toCutPalData T R) (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V (HQ).unitary))) RdF)

set_option hygiene false in
open scoped HQ_2 in
/-- `PC` abbreviates a term built from `CodeFibre.gauge`. -/
scoped notation "PC" => (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V (HQ).unitary) C₀)

set_option hygiene false in
open scoped PΦ_4 in
/-- `PKs` abbreviates a term built from `physKindG`. -/
scoped notation "PKs" =>
  (physKindG T R (cutPalB I.toCutPalData) PΦ PC O RQℓ hRQℓ RQℓ hRQℓ (gRZ T R I.toCutPalData.Z)
    (gRZ_rRealB I.toCutPalData T R) hzero RQ h_rq hO.gauge)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PC_PKs_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GGn_PKF_etc

set_option hygiene false in
open scoped «PRo» in
/-- `ATk` abbreviates `(Fin.castAdd _ ((PRo).coupon k), r)`. -/
scoped notation "ATk" => (Fin.castAdd _ ((PRo).coupon k), r)

set_option hygiene false in
open scoped PC_PKs_etc «PRo» in
/-- `FAMk` abbreviates `(FamR (List.ofFn t) (Fin.castAdd _ ((PRo).coupon k), r) b d)`. -/
scoped notation "FAMk" => (FamR (List.ofFn t) (Fin.castAdd _ ((PRo).coupon k), r) b d)

set_option hygiene false in
open scoped HQ_2 «PRo» «PσL» in
/-- `GGn` abbreviates a term built from `HQ`. -/
scoped notation "GGn" => ((HQ).gaugeGens PRo PσL (fun Q y l m => cond Q qR qL y () 0 0 l m))

set_option hygiene false in
open scoped HQ_2 «PRo» «PσL» in
/-- `GTw` abbreviates a term built from `HQ`. -/
scoped notation "GTw" => ((HQ).gaugeGens PRo PσL (fun _ y l m => Ht y () 0 0 l m) false)

set_option hygiene false in
open scoped «PL» PΦ_4 in
/-- `IPj t` abbreviates a term built from `inProj`. -/
scoped notation "IPj" t => (inProj (physRoleOf T R) PΦ PL (ptAt PΦ PL Pt (List.ofFn t)) (ptAt PΦ PL Pt (List.ofFn t)))

set_option hygiene false in
open scoped «PL» «PRo» PSig_2 PΦ_4 in
/-- `KI` abbreviates a term built from `kronAt`. -/
scoped notation "KI" => (kronAt PΦ PL ((PSig).input (Fin.castAdd _ ((PRo).coupon k))) b d)

set_option hygiene false in
open scoped «PL» «PRo» PSig_2 PΦ_4 in
/-- `KO` abbreviates a term built from `kronAt`. -/
scoped notation "KO" => (kronAt PΦ PL ((PSig).output (Fin.castAdd _ ((PRo).coupon k))) b d)

set_option hygiene false in
open scoped «PL» «PRo» PΦ_4 in
/-- `OPj t` abbreviates a term built from `outProj`. -/
scoped notation "OPj" t =>
  (outProj PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL Pt (List.ofFn t)) (ptAt PΦ PL Pt (List.ofFn t)))

set_option hygiene false in
open scoped PC_PKs_etc «PL» PSig_2 PΦ_4 in
/-- `PKF t` abbreviates a term built from `kronFam`. -/
scoped notation "PKF" t => (kronFam PΦ PL (inp := fun a : RefAtom PSig => (PSig).input a.1)
  (out := fun a : RefAtom PSig => (PSig).output a.1)
  (fun a => (PKs a).Ψ (tagPointAt (CompiledLetter Lf.period) e t ((PKs a).idx))))

set_option hygiene false in
open scoped «PRo» PSig_2 in
/-- `WI` abbreviates `((PSig).input (Fin.castAdd _ ((PRo).coupon k)))`. -/
scoped notation "WI" => ((PSig).input (Fin.castAdd _ ((PRo).coupon k)))

set_option hygiene false in
open scoped «PRo» PSig_2 in
/-- `WO` abbreviates `((PSig).output (Fin.castAdd _ ((PRo).coupon k)))`. -/
scoped notation "WO" => ((PSig).output (Fin.castAdd _ ((PRo).coupon k)))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GGn_PKF_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PCoup

set_option hygiene false in
/-- `PCoup k` abbreviates `((physRoles T R).coupon k)`. -/
scoped notation "PCoup" k => ((physRoles T R).coupon k)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PCoup

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PC

set_option hygiene false in
/-- `PC` abbreviates `(CodeFibre.gauge Pp gg C₀)`. -/
scoped notation "PC" => (CodeFibre.gauge Pp gg C₀)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PC

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RdF_2

set_option hygiene false in
/-- `RdF` abbreviates a term built from `x`. -/
scoped notation "RdF" =>
  (fun (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀) =>
    codeCompOf (CodeFibre.gauge Pp gg C₀) ⟨RQ x, (h_rq x).mem⟩ b c (e v))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RdF_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PtX_PPt_etc

set_option hygiene false in
open scoped RdF_2 in
/-- `PFam` abbreviates a term built from `z`. -/
scoped notation "PFam" => (fun z => physFam T R F gR hgR (PlainPalette.fibre (Pp.gauge gg)) RdF z)

set_option hygiene false in
open scoped RdF_2 in
/-- `PK` abbreviates a term built from `TagKeyBlocksP`. -/
scoped notation "PK" =>
  (TagKeyBlocksP (physRoles T R) (physRoleOf T R) tagTr lineR (PlainPalette.fibre (Pp.gauge gg)) (physLetterT T R)
    (gaugePt (physRoles T R) Pp gg (physLetterT T R) fam tagIx (physPtX T R F Pp gg C₀ RQℓ hRQℓ e))
    (gaugePt (physRoles T R) Pp gg (physLetterT T R) fam tagIx (physPtX T R F Pp gg C₀ RQℓ hRQℓ e))
    (fun z => physFam T R F gR hgR (PlainPalette.fibre (Pp.gauge gg)) RdF z) (fun _ => (0, 0)) cutEdgeKeys cutExchKeys
    (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 2))

set_option hygiene false in
/-- `PPt` abbreviates a term built from `gaugePt`. -/
scoped notation "PPt" => (gaugePt (physRoles T R) Pp gg (physLetterT T R) fam tagIx (physPtX T R F Pp gg C₀ RQℓ hRQℓ e))

set_option hygiene false in
/-- `PtX` abbreviates `(physPtX T R F Pp gg C₀ RQℓ hRQℓ e)`. -/
scoped notation "PtX" => (physPtX T R F Pp gg C₀ RQℓ hRQℓ e)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PtX_PPt_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CorrM

set_option hygiene false in
/-- `CorrM` abbreviates a term built from `cutCorr`. -/
scoped notation "CorrM" => cutCorr (physRoles T R) Pp gg (physLetterT T R) fam mult enc rowI colI blkX multX encA encE
  encX ιA parI Γc

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CorrM

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PD

set_option hygiene false in
/-- `PD` abbreviates `I.toCutPalData`. -/
scoped notation "PD" => I.toCutPalData

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PD

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GG_3

set_option hygiene false in
/-- `GG` abbreviates `(FibreGauge.ofLetters I.Rg V hQ.unitary)`. -/
scoped notation "GG" => (FibreGauge.ofLetters I.Rg V hQ.unitary)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GG_3

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PX

set_option hygiene false in
/-- `PX` abbreviates a term built from `physPtX`. -/
scoped notation "PX" => (physPtX T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) I.C
  I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.e)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PX

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QL_QR

set_option hygiene false in
/-- `QL` abbreviates `(cutQL I.toCutRecordCore (I.qU hμ))`. -/
scoped notation "QL" => (cutQL I.toCutRecordCore (I.qU hμ))

set_option hygiene false in
/-- `QR` abbreviates `(cutQR I.toCutRecordCore (I.qU hμ))`. -/
scoped notation "QR" => (cutQR I.toCutRecordCore (I.qU hμ))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QL_QR

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.HQ_PtQ

set_option hygiene false in
/-- `HQ` abbreviates `(cutGaugeTagsQ I R hμ hQ)`. -/
scoped notation "HQ" => (cutGaugeTagsQ I R hμ hQ)

set_option hygiene false in
open scoped GG_3 «PRo» «PσL» in
/-- `PtQ` abbreviates a term built from `gaugePt`. -/
scoped notation "PtQ" => (gaugePt PRo I.Pp GG PσL (cutFam PRo PσL famA (cutDflt I)) I.tagIx
  (physPtX T R (cutPalB I.toCutPalData) I.Pp GG I.C I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.e))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.HQ_PtQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CC_2

set_option hygiene false in
/-- `CC` abbreviates `(cutQCoordsOf I R hQ hlA2 hlX2)`. -/
scoped notation "CC" => (cutQCoordsOf I R hQ hlA2 hlX2)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CC_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFam_2

set_option hygiene false in
/-- `PFam G t` abbreviates a term built from `physKFam`. -/
scoped notation "PFam" G:max t:max =>
  (physKFam T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary)
    (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) C₀) O hO.gauge RQℓ hRQℓ RQℓ hRQℓ
    (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R) hzero RQ h_rq e G t)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFam_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SA_STEP

set_option hygiene false in
/-- `SA` abbreviates a term built from `v`. -/
scoped notation "SA" => fun (v : Fin I.D) (l : I.J₀) =>
  gaugeSgA (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) V famA l ((tagSteps I.tagTr v : Equiv.Perm I.J₀) • l)
    (tg v)

set_option hygiene false in
/-- `STEP` abbreviates a term built from `v`. -/
scoped notation "STEP" => fun (v : Fin I.D) (l : I.J₀) => (tagSteps I.tagTr v : Equiv.Perm I.J₀) • l

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SA_STEP

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.M0C

set_option hygiene false in
open scoped «CC» «IdxC» «PRo» PSig_2 in
/-- `M0C G' a b x` abbreviates a term built from `o`. -/
scoped notation "M0C" G':max a:max b:max x:max => (fun (o : QCode (PSig).coupons (physTables T R).letters
    (1 + 2 * Lf.period)) (τ : Fin 2) =>
  qM₀CE PRo (physRoleOf T R) I.tagTr I.lineR (E := fun _ => Unit) R.σ (sOf PRo)
    (fun t pa => qM₀TableK ((CC).Q.W₀ (CC).crd) R.L.complexEmbedding ((CutQSplitData.split d).Sq G' t) pa.1)
    (fun y l m g τ => qRelM₀ε PRo (sOf_dualL PRo) (CC).crd (K := R.L.K) rdS (CC).εS y l m g τ) a b x
    ⟨o, IdxC εCup a b x o⟩ τ)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.M0C

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SOx

set_option hygiene false in
open scoped «Pd» «Wd» in
/-- `SOx` abbreviates a term built from `stateCutPoints`. -/
scoped notation "SOx" => stateCutPoints Pd Wd Kf passageUnitary N S (statePaletteReading Pd Wd Kc hG char D₁)
  (statePaletteReading_unitDetects Pd Wd Kc hG char D₁) (statePalettePoints Pd Wd Kc hG char D₁ hK)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SOx

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Φ

set_option hygiene false in
/-- `Φ` abbreviates `cutStrandF pd R Pl Mv`. -/
scoped notation "Φ" => cutStrandF pd R Pl Mv

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Φ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.ΓK

set_option hygiene false in
/-- `ΓK` abbreviates a term built from `cutGammaK`. -/
scoped notation "ΓK" => (cutGammaK I R V hGM.unitary famA rowA colA rowX colX blkX multX m₀ τA multPar)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.ΓK

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.MTupK

set_option hygiene false in
/-- `MTupK` abbreviates a term built from `cutTupM`. -/
scoped notation "MTupK" =>
  (cutTupM (physRoles T R) I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) (physLetterT T R) (cutFamK I R famA)
    (cutMultK I R hμ rowA colA) (cutEnc T I R Kx) (cutIdxK I R rowA rowX) (cutIdxK I R colA colX)
    (cutBlkK I R famA blkX) (cutMultXK I R multX m₀) (cutEncA T I R Kx) (cutEncE T I R Kx) (cutEncX T I R Kx)
    (cutIotaK I R))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.MTupK

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PKs

set_option hygiene false in
/-- `PKs` abbreviates a term built from `physKindG`. -/
scoped notation "PKs" => (physKindG T R F Φ C O RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RQ h_rq hO)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PKs

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PKron

set_option hygiene false in
open scoped «PKs» «PL» in
/-- `PKron t` abbreviates a term built from `kronFam`. -/
scoped notation "PKron" t =>
  (kronFam Φ PL (inp := fun a : RefAtom (withReaders (physTables T R).signature) =>
      (withReaders (physTables T R).signature).input a.1)
    (out := fun a => (withReaders (physTables T R).signature).output a.1)
    (fun a => (PKs a).Ψ (tagPointAt (CompiledLetter Lf.period) e t ((PKs a).idx))))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PKron

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Oz_Cf

set_option hygiene false in
/-- `Oz` abbreviates `cutProductPoints pd R O₀ laws hn Zb zr zo zs`. -/
scoped notation "Oz" => cutProductPoints pd R O₀ laws hn Zb zr zo zs

set_option hygiene false in
/-- `Cf` abbreviates `cutCodeFibre pd R Pl Oz`. -/
scoped notation "Cf" => cutCodeFibre pd R Pl Oz

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Oz_Cf

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GQ_GG_etc

set_option hygiene false in
/-- `GG` abbreviates `FibreGauge.ofLetters Rg V hQ.unitary`. -/
scoped notation "GG" => FibreGauge.ofLetters Rg V hQ.unitary

set_option hygiene false in
open scoped «PRo» in
/-- `GQ` abbreviates a term built from `CutGaugeQ`. -/
scoped notation "GQ" => CutGaugeQ PRo Pp (physLetterT T R) LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX
  colX multX liveX πX lA GrA lX rX GrX Mq

set_option hygiene false in
/-- `K₀` abbreviates `fullCoords Pp.fibre (someL (physLetterT T R))`. -/
scoped notation "K₀" => fullCoords Pp.fibre (someL (physLetterT T R))

set_option hygiene false in
/-- `LK` abbreviates `LiveK (P := Pp) (liveX := liveX)`. -/
scoped notation "LK" => LiveK (P := Pp) (liveX := liveX)

set_option hygiene false in
/-- `PFam z` abbreviates a term built from `physFam`. -/
scoped notation "PFam" z => (physFam T R F gR hgR (Pp.gauge (FibreGauge.ofLetters Rg V hQ.unitary)).fibre rdF z)

set_option hygiene false in
/-- `PΦ` abbreviates `(Pp.gauge (FibreGauge.ofLetters Rg V hQ.unitary)).fibre`. -/
scoped notation "PΦ" => (Pp.gauge (FibreGauge.ofLetters Rg V hQ.unitary)).fibre

set_option hygiene false in
open scoped «PCoup» «PSig» in
/-- `WI k` abbreviates `((withReaders PSig).input (Fin.castAdd _ (PCoup k)))`. -/
scoped notation "WI" k => ((withReaders PSig).input (Fin.castAdd _ (PCoup k)))

set_option hygiene false in
open scoped «PCoup» «PSig» in
/-- `WO k` abbreviates `((withReaders PSig).output (Fin.castAdd _ (PCoup k)))`. -/
scoped notation "WO" k => ((withReaders PSig).output (Fin.castAdd _ (PCoup k)))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GQ_GG_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.zpS_2

set_option hygiene false in
/-- `zpS` abbreviates `fun l : Fin Zb.r => centrePt U (evenBlockCoord Zb e l) Dk`. -/
scoped notation "zpS" => fun l : Fin Zb.r => centrePt U (evenBlockCoord Zb e l) Dk

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.zpS_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.fc

set_option hygiene false in
/-- `fc` abbreviates `fun (i : Blk) (p q : Fin B) => coordPt u (cc (i, p, q))`. -/
scoped notation "fc" => fun (i : Blk) (p q : Fin B) => coordPt u (cc (i, p, q))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.fc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RF

set_option hygiene false in
/-- `RF` abbreviates `cutFermionFibre pd Rd Mv`. -/
scoped notation "RF" => cutFermionFibre pd Rd Mv

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RF

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PpR

set_option hygiene false in
/-- `PpR` abbreviates `cutPlainR pd Rd Pl`. -/
scoped notation "PpR" => cutPlainR pd Rd Pl

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PpR

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.mLR_mRR

set_option hygiene false in
/-- `mLR` abbreviates `cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q))`. -/
scoped notation "mLR" => cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q))

set_option hygiene false in
/-- `mRR` abbreviates `cutUnitR pd Rd Pl fun i p q => coordPt u (cc (i, p, q))`. -/
scoped notation "mRR" => cutUnitR pd Rd Pl fun i p q => coordPt u (cc (i, p, q))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.mLR_mRR

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TGS

set_option hygiene false in
open scoped «TfE» in
/-- `TGS` abbreviates `tagGradeSum (R := cutFibreF pd R Mv) TfE (cutGrOfF F.gtag)`. -/
scoped notation "TGS" => tagGradeSum (R := cutFibreF pd R Mv) TfE (cutGrOfF F.gtag)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TGS

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PDt_PWt

set_option hygiene false in
/-- `PDt` abbreviates `physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀`. -/
scoped notation "PDt" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀

set_option hygiene false in
/-- `PWt` abbreviates `physWords Lf hdiag scale frt hr₀ hrh₀ hW₀`. -/
scoped notation "PWt" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PDt_PWt

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TfF_2

set_option hygiene false in
/-- `TfF` abbreviates a term built from `y`. -/
scoped notation "TfF" => fun (y : PLetter Lf.period) (g : Gy y) => (cutFermionFibre pd R Mv).liftPair (Tf y g)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TfF_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RQX_3

set_option hygiene false in
open scoped «pdS» in
/-- `RQX[ o ]` abbreviates a term built from `pdS`. -/
scoped notation "RQX[" o "]" =>
  (⟨(pdS (cutScaleOf sT sF)).RQ (compiledLetterIdx Lf.period (.odd o)), (pdS (cutScaleOf sT sF)).RQ_memB _⟩ :
    (cutPalB (pdS (cutScaleOf sT sF))).homSpan _ _)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RQX_3

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PKG

set_option hygiene false in
/-- `PKG` abbreviates a term built from `physKindG`. -/
scoped notation "PKG" =>
  (physKindG T R F (PlainPalette.fibre (Pp.gauge gg)) C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PKG

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RdF_3

set_option hygiene false in
/-- `RdF` abbreviates a term built from `x`. -/
scoped notation "RdF" => (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
  codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) I.C)
    ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RdF_3

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.OCd

set_option hygiene false in
/-- `OCd` abbreviates a term built from `orbitCutDagger`. -/
scoped notation "OCd" => orbitCutDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
  Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.OCd

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SR

set_option hygiene false in
open scoped «Pd» «Wd» in
/-- `SR` abbreviates `stateCutReading Pd Wd Kf passageUnitary N Sel R hR`. -/
scoped notation "SR" => stateCutReading Pd Wd Kf passageUnitary N Sel R hR

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SR

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SO

set_option hygiene false in
open scoped «Pd» «Wd» in
/-- `SO` abbreviates `stateCutPoints Pd Wd Kf passageUnitary N Sel R hR O`. -/
scoped notation "SO" => stateCutPoints Pd Wd Kf passageUnitary N Sel R hR O

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SO

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.u0

set_option hygiene false in
open scoped «Pd» «Wd» in
/-- `u0` abbreviates a term built from `stateCutNeutralPt`. -/
scoped notation "u0" => stateCutNeutralPt Pd Wd Ssym Kf passageUnitary N Sel R hR ιN b

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.u0

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Plr

set_option hygiene false in
/-- `Plr` abbreviates `orbitRosterPointed Sel squares`. -/
scoped notation "Plr" => orbitRosterPointed Sel squares

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Plr

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.μC_ηC

set_option hygiene false in
/-- `ηC` abbreviates `(cutUnitG I.toCutPalData T R hr hv₀ hv₁)`. -/
scoped notation "ηC" => (cutUnitG I.toCutPalData T R hr hv₀ hv₁)

set_option hygiene false in
/-- `μC` abbreviates `(cutMulG I.toCutPalData T R hc hw₁ hw₂)`. -/
scoped notation "μC" => (cutMulG I.toCutPalData T R hc hw₁ hw₂)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.μC_ηC

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αc_G1

set_option hygiene false in
/-- `G1` abbreviates `strandConj pd R (gradeOf F.gt F.tagTr₀ 1)`. -/
scoped notation "G1" => strandConj pd R (gradeOf F.gt F.tagTr₀ 1)

set_option hygiene false in
/-- `αc` abbreviates `(Word.letter (cutL CompiledLetter.even : PLetter Lf.period))`. -/
scoped notation "αc" => (Word.letter (cutL CompiledLetter.even : PLetter Lf.period))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αc_G1

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Oz_3

set_option hygiene false in
/-- `Oz` abbreviates `cutFermionPoints pd R O₀ zp zr zo zs`. -/
scoped notation "Oz" => cutFermionPoints pd R O₀ zp zr zo zs

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Oz_3

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.DK

set_option hygiene false in
/-- `DK` abbreviates `DaggerKaroubi.monoidalDagger d`. -/
scoped notation "DK" => DaggerKaroubi.monoidalDagger d

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.DK
