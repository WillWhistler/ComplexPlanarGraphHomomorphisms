module

public import Mathlib

/-!
# Shared notations of `SymPlGH/Evaluation/Ordinary/Record`

Notations that several files of `SymPlGH/Evaluation/Ordinary/Record` declare with the same text. Each one is declared
with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Ordinary.TypedRecord.Notation`; a file opens with `open scoped` exactly the ones it uses, at the
place where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.PPt

set_option hygiene false in
/-- `PPt` abbreviates a term built from `gaugePt`. -/
scoped notation "PPt" => (gaugePt (physRoles T R) Pp gg (physLetterT T R) fam tagIx ptX)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.PPt

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.PFam

set_option hygiene false in
/-- `PFam` abbreviates a term built from `z`. -/
scoped notation "PFam" => (fun z => physFam T R F gR hgR (PlainPalette.fibre (Pp.gauge gg)) rdF z)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.PFam

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.MFr_MTup

set_option hygiene false in
/-- `MFr` abbreviates a term built from `cutFrM`. -/
scoped notation "MFr" =>
  (cutFrM (physRoles T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI blkX
    multX encA encE encX ιA H hinjA hinjX)

set_option hygiene false in
/-- `MTup` abbreviates a term built from `cutTupM`. -/
scoped notation "MTup" =>
  (cutTupM (physRoles T R) Pp gg (physLetterT T R) fam mult enc rowI colI blkX multX encA encE encX ιA)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.MFr_MTup

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.CutRowP_CutColP

set_option hygiene false in
/-- `CutColP` abbreviates a term built from `cutCol`. -/
scoped notation "CutColP" =>
  cutCol (physRoles T R) Pp gg (physLetterT T R) fam rowI colI blkX multX liveI hexM hinjA hinjX

set_option hygiene false in
/-- `CutRowP` abbreviates a term built from `cutRow`. -/
scoped notation "CutRowP" =>
  cutRow (physRoles T R) Pp gg (physLetterT T R) fam rowI colI blkX multX liveI hexM hinjA hinjX

end SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.CutRowP_CutColP

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.mL

set_option hygiene false in
/-- `mL` abbreviates `lettersOfL 2 (closedSlots N T) d nJ`. -/
scoped notation "mL" => lettersOfL 2 (closedSlots N T) d nJ

end SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.mL

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.PK

set_option hygiene false in
/-- `PK` abbreviates a term built from `TagKeyBlocksP`. -/
scoped notation "PK" =>
  (TagKeyBlocksP (physRoles T R) (physRoleOf T R) tagTr lineR (PlainPalette.fibre (Pp.gauge gg)) (physLetterT T R)
    (gaugePt (physRoles T R) Pp gg (physLetterT T R) fam tagIx ptX)
    (gaugePt (physRoles T R) Pp gg (physLetterT T R) fam tagIx ptX)
    (fun z => physFam T R F gR hgR (PlainPalette.fibre (Pp.gauge gg)) rdF z) (fun _ => (0, 0)) cutEdgeKeys cutExchKeys
    (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 2))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.PK

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.HKP_HKPB_etc

set_option hygiene false in
/-- `EKP k τ l` abbreviates `(endOf (physRoles T R) tagTr lineR k τ l)`. -/
scoped notation "EKP" k:max τ:max l:max => (endOf (physRoles T R) tagTr lineR k τ l)

set_option hygiene false in
/-- `FCm` abbreviates `physFam_comm_gauge T R F Pp gg gR hgR hzero rdF`. -/
scoped notation "FCm" => physFam_comm_gauge T R F Pp gg gR hgR hzero rdF

set_option hygiene false in
/-- `FIn` abbreviates `physFam_in_gauge T R F Pp gg gR hgR hzero rdF`. -/
scoped notation "FIn" => physFam_in_gauge T R F Pp gg gR hgR hzero rdF

set_option hygiene false in
/-- `FOut` abbreviates `physFam_out_gauge T R F Pp gg gR hgR hzero rdF`. -/
scoped notation "FOut" => physFam_out_gauge T R F Pp gg gR hgR hzero rdF

set_option hygiene false in
/-- `HKP f` abbreviates a term built from `f`. -/
scoped notation "HKP" f:max => f (physRoles T R) (physRoleOf T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf
    tagged
  fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX ML MR
  (fun z => physFam T R F gR hgR (PlainPalette.fibre (Pp.gauge gg)) rdF z) crd hexM hinjA hinjX hL hR hliveA hptXlive
  (physRoles_roleOf_coupon T R) H hptX hptXl hXr hXc (gaugePt (physRoles T R) Pp gg (physLetterT T R) fam tagIx ptX)
  hPgl hPgR hPgC

set_option hygiene false in
/-- `HKPB f` abbreviates a term built from `f`. -/
scoped notation "HKPB" f:max => f (physRoles T R) (physRoleOf T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf
  tagged fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX ML MR
  (fun z => physFam T R F gR hgR (PlainPalette.fibre (Pp.gauge gg)) rdF z) crd hexM hinjA hinjX hL hR hliveA hptXlive
  blkXv hptXblk
  (physRoles_roleOf_coupon T R) H hptX hptXl hXr hXc (gaugePt (physRoles T R) Pp gg (physLetterT T R) fam tagIx ptX)
  hPgl hPgR hPgC

end SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.HKP_HKPB_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.SPal

set_option hygiene false in
/-- `SPal` abbreviates a term built from `Palette.statePalette`. -/
scoped notation "SPal" =>
  Palette.statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.SPal

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.ZPal

set_option hygiene false in
/-- `ZPal` abbreviates a term built from `Palette.recordZPalette`. -/
scoped notation "ZPal" =>
  Palette.recordZPalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) Z

end SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.ZPal

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.QTs

set_option hygiene false in
/-- `QTs` abbreviates a term built from `qTM`. -/
scoped notation "QTs" => qTM adjLetter conjLetter adjTab conjTab idL jL
  (fun c => (progsLc ρ roleOf (d := d) (nJ := nJ) c).map (mapEntry ℓf κf)) (xFlagC ρ roleOf) (sOf ρ) cupFlag

end SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.QTs
