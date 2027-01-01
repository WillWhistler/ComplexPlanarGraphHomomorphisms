module

public import Mathlib

/-!
# Shared notations of `SymPlGH/Evaluation/Ordinary/Record/Q`

Notations that several files of `SymPlGH/Evaluation/Ordinary/Record/Q` declare with the same text. Each one is
declared with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it
replaces. Each notation, or each set of notations that the files always declare together, is scoped in its own
namespace under `SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation`; a file opens with `open scoped` exactly the
ones it uses, at the place where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q

set_option hygiene false in
/-- `PL` abbreviates `someL (physLetterT T R)`. -/
scoped notation "PL" => someL (physLetterT T R)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PΦ_q

set_option hygiene false in
/-- `PΦ` abbreviates `(Pp.gauge gg).fibre`. -/
scoped notation "PΦ" => (Pp.gauge gg).fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PΦ_q

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CupS_CupG_etc

set_option hygiene false in
/-- `CupG g` abbreviates a term built from `x`. -/
scoped notation "CupG" g:max => (fun x l m => qRelCupε ρ hsd μ spS crd (K := K) rdS εS x l m g)

set_option hygiene false in
/-- `CupS` abbreviates `(qRelCupS ρ hsd μ spS crd (K := K) εS)`. -/
scoped notation "CupS" => (qRelCupS ρ hsd μ spS crd (K := K) εS)

set_option hygiene false in
/-- `MS` abbreviates a term built from `qMatU`. -/
scoped notation "MS" => (qMatU ρ roleOf tagTr lineR Bf hsupp σ (qRelCupS ρ hsd μ spS crd (K := K) εS) a b)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CupS_CupG_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QTc

set_option hygiene false in
/-- `QTc` abbreviates a term built from `qTM`. -/
scoped notation "QTc" => qTM adjLetter conjLetter adjTab conjTab idL jL
  (fun c => (progsLc ρ roleOf (d := d) (nJ := nJ) c).map (mapEntry ℓf κf)) (xFlagC ρ roleOf) sw cupFlag

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QTc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QEntry

set_option hygiene false in
/-- `QEntry` abbreviates a term built from `RefEntryL`. -/
scoped notation "QEntry" => RefEntryL m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N) × Bool

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QEntry

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.LA

set_option hygiene false in
/-- `LA` abbreviates `(someL (physLetterT T R) ((physRoles T R).letter .even))`. -/
scoped notation "LA" => (someL (physLetterT T R) ((physRoles T R).letter .even))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.LA

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QT

set_option hygiene false in
/-- `QT` abbreviates a term built from `qTM`. -/
scoped notation "QT" => qTM adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QT

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QEntry_2

set_option hygiene false in
/-- `QEntry` abbreviates a term built from `RefEntryL`. -/
scoped notation "QEntry" => RefEntryL m R ((withReaders Tb.signature).coupons + Tb.letters) (1 + 2 * N) × Bool

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QEntry_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PKs_q

set_option hygiene false in
open scoped «PΦ_q» in
/-- `PKs` abbreviates a term built from `physKindG`. -/
scoped notation "PKs" =>
  (physKindG T R (cutPalB pd) PΦ C O RQℓ hRQℓ RQℓ hRQℓ (gRZ T R pd.Z) (gRZ_rRealB pd T R) hzero RQ h_rq hO)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PKs_q

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PKron_q

set_option hygiene false in
open scoped «PKs_q» «PL_q» «PΦ_q» in
/-- `PKron t` abbreviates a term built from `kronFam`. -/
scoped notation "PKron" t =>
  (kronFam PΦ PL (inp := fun a : RefAtom (withReaders (physTables T R).signature) =>
      (withReaders (physTables T R).signature).input a.1)
    (out := fun a => (withReaders (physTables T R).signature).output a.1)
    (fun a => (PKs a).Ψ (tagPointAt (CompiledLetter Lf.period) e t ((PKs a).idx))))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PKron_q

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TwL

set_option hygiene false in
/-- `TwL τ` abbreviates a term built from `TabLc`. -/
scoped notation "TwL" τ:max => TabLc tagTr lineR trXL eJ crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL)
  frSh plainML σc

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TwL
