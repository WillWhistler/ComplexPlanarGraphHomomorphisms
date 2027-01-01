module

public import Mathlib

/-!
# Shared notations of `SymPlGH/Evaluation/Ordinary/Record/Strands`

Notations that several files of `SymPlGH/Evaluation/Ordinary/Record/Strands` declare with the same text. Each one is
declared with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it
replaces. Each notation, or each set of notations that the files always declare together, is scoped in its own
namespace under `SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation`; a file opens with `open scoped` exactly the
ones it uses, at the place where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.LA_strands

set_option hygiene false in
/-- `LA` abbreviates `(someL σ' (ρ.letter .even))`. -/
scoped notation "LA" => (someL σ' (ρ.letter .even))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.LA_strands

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GG_strands

set_option hygiene false in
/-- `GG` abbreviates `(FibreGauge.ofLetters R V hQ.unitary)`. -/
scoped notation "GG" => (FibreGauge.ofLetters R V hQ.unitary)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GG_strands

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QTup

set_option hygiene false in
/-- `QTup` abbreviates a term built from `cutTupM`. -/
scoped notation "QTup" =>
  (cutTupM ρ P (FibreGauge.ofLetters R V hQ.unitary) σ' (Gy := fun _ => G') (cutFam ρ σ' famA fun _ _ _ _ => g₀)
    (qIdxOf P) (qEncO σ' P G' Blk B K) (mergeAX ρ σ' rowA rowX 0) (mergeAX ρ σ' colA colX 0)
    (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf g₀))
    (multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest)
    (qEncA σ' P G' Blk B K) (qEncE σ' P G' Blk B K) (qEncX σ' P G' Blk B K) (cutIota ρ σ' ιg))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QTup

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.BitY

set_option hygiene false in
/-- `BitY` abbreviates `(bitY σ' (multA := multA) (multX := multX) (Mq := Mq))`. -/
scoped notation "BitY" => (bitY σ' (multA := multA) (multX := multX) (Mq := Mq))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.BitY

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PG

set_option hygiene false in
/-- `PG` abbreviates `(P.gauge (FibreGauge.ofLetters R V hQ.unitary)).fibre`. -/
scoped notation "PG" => (P.gauge (FibreGauge.ofLetters R V hQ.unitary)).fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PG

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QT_strands

set_option hygiene false in
/-- `QT` abbreviates a term built from `hQ.qTuples`. -/
scoped notation "QT" => (hQ.qTuples ρ σ' g₀ m₀ rest gr hlA2 hlX2 hσ hrest hrest_tog hline hgrA hgrX hdet)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QT_strands

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.FamQ

set_option hygiene false in
/-- `FamQ` abbreviates a term built from `mergeAX`. -/
scoped notation "FamQ" => mergeAX ρ σ' (fun l m c => some (famA l m c, multA l m c)) (fun _ _ _ _ => none) none

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.FamQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RowQ

set_option hygiene false in
/-- `RowQ` abbreviates `mergeAX ρ σ' rowA rowX 0`. -/
scoped notation "RowQ" => mergeAX ρ σ' rowA rowX 0

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RowQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.ColQ

set_option hygiene false in
/-- `ColQ` abbreviates `mergeAX ρ σ' colA colX 0`. -/
scoped notation "ColQ" => mergeAX ρ σ' colA colX 0

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.ColQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.BlkQ

set_option hygiene false in
/-- `BlkQ` abbreviates a term built from `mergeAX`. -/
scoped notation "BlkQ" => mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (Classical.arbitrary (Blk × Blk))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.BlkQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.MultQ

set_option hygiene false in
/-- `MultQ` abbreviates a term built from `mergeAX`. -/
scoped notation "MultQ" => mergeAX ρ σ' (fun _ _ _ => Fin.last K) (fun b l m c => (multX b l m c).castSucc) (Fin.last K)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.MultQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.LiveQ

set_option hygiene false in
/-- `LiveQ` abbreviates `mergeAX ρ σ' (fun _ _ _ => true) liveX true`. -/
scoped notation "LiveQ" => mergeAX ρ σ' (fun _ _ _ => true) liveX true

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.LiveQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GG_2_strands

set_option hygiene false in
/-- `GG` abbreviates `FibreGauge.ofLetters R V hQ.unitary`. -/
scoped notation "GG" => FibreGauge.ofLetters R V hQ.unitary

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GG_2_strands

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TupQ

set_option hygiene false in
open scoped «PG» «QTup» in
/-- `TupQ` abbreviates `tupT PG (someL σ') (sOf ρ) QTup`. -/
scoped notation "TupQ" => tupT PG (someL σ') (sOf ρ) QTup

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TupQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CRow

set_option hygiene false in
open scoped «BlkQ» «ColQ» «FamQ» «LiveQ» «MultQ» «RowQ» in
/-- `CRow` abbreviates a term built from `cutRow`. -/
scoped notation "CRow" => cutRow ρ P (FibreGauge.ofLetters R V hQ.unitary) σ' FamQ RowQ ColQ BlkQ MultQ LiveQ
  (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CRow

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CCol

set_option hygiene false in
open scoped «BlkQ» «ColQ» «FamQ» «LiveQ» «MultQ» «RowQ» in
/-- `CCol` abbreviates a term built from `cutCol`. -/
scoped notation "CCol" => cutCol ρ P (FibreGauge.ofLetters R V hQ.unitary) σ' FamQ RowQ ColQ BlkQ MultQ LiveQ
  (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CCol

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CoreOf

set_option hygiene false in
open scoped «BlkQ» «FamQ» «MultQ» in
/-- `CoreOf` abbreviates a term built from `coreT`. -/
scoped notation "CoreOf" => coreT P (FibreGauge.ofLetters R V hQ.unitary) σ' FamQ BlkQ MultQ

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CoreOf

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RowOf

set_option hygiene false in
open scoped «RowQ» in
/-- `RowOf` abbreviates `rowT P (FibreGauge.ofLetters R V hQ.unitary) σ' RowQ`. -/
scoped notation "RowOf" => rowT P (FibreGauge.ofLetters R V hQ.unitary) σ' RowQ

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RowOf

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.ColOf

set_option hygiene false in
open scoped «ColQ» in
/-- `ColOf` abbreviates `colT P (FibreGauge.ofLetters R V hQ.unitary) σ' ColQ`. -/
scoped notation "ColOf" => colT P (FibreGauge.ofLetters R V hQ.unitary) σ' ColQ

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.ColOf

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QC

set_option hygiene false in
/-- `QC` abbreviates `hQ.qCoords hlA2 hlX2 hσ`. -/
scoped notation "QC" => hQ.qCoords hlA2 hlX2 hσ

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QC

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.K₀

set_option hygiene false in
/-- `K₀` abbreviates `fullCoords P.fibre (someL σ')`. -/
scoped notation "K₀" => fullCoords P.fibre (someL σ')

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.K₀

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.LK

set_option hygiene false in
/-- `LK` abbreviates `LiveK (P := P) (liveX := liveX)`. -/
scoped notation "LK" => LiveK (P := P) (liveX := liveX)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.LK

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TupF

set_option hygiene false in
open scoped «QT_strands» in
/-- `TupF` abbreviates `fun x o j => (finProdFinEquiv.symm ((QT).tupF x o j)).1`. -/
scoped notation "TupF" => fun x o j => (finProdFinEquiv.symm ((QT).tupF x o j)).1

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TupF

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CF_strands

set_option hygiene false in
open scoped «K₀» «LK» «PG» in
/-- `CF` abbreviates a term built from `liveFam`. -/
scoped notation "CF" => liveFam K₀ LK
  (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
  (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
  (kronFam PG (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
    (cfgFamily ρ roleOf PG (someL σ') Pr Pg Ψ))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CF_strands

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.BM

set_option hygiene false in
open scoped «CF_strands» «QC» in
/-- `BM` abbreviates a term built from `blindM`. -/
scoped notation "BM" => blindM (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
  (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1) (CF) Bt
  (hubSec (QC) sec hub)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.BM

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QPS

set_option hygiene false in
/-- `QPS` abbreviates `hQ.QPortSet ρ σ' hσ hlA2 hlX2 Pt`. -/
scoped notation "QPS" => hQ.QPortSet ρ σ' hσ hlA2 hlX2 Pt

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QPS

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.STR

set_option hygiene false in
open scoped «QT_strands» in
/-- `STR w` abbreviates a term built from `o`. -/
scoped notation "STR" w:max => fun o => toListS (sOf ρ) w (tupCoordsQ (sOf ρ) (QT).gr₀ (QT).tup₀ crd w o)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.STR

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.AC

set_option hygiene false in
/-- `AC` abbreviates `(Fin.castAdd T.letters (ρ.coupon .copy), rr)`. -/
scoped notation "AC" => (Fin.castAdd T.letters (ρ.coupon .copy), rr)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.AC

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WOC

set_option hygiene false in
/-- `WOC` abbreviates a term built from `withReaders`. -/
scoped notation "WOC" => (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .copy))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WOC

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WIC

set_option hygiene false in
/-- `WIC` abbreviates a term built from `withReaders`. -/
scoped notation "WIC" => (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WIC

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WOK

set_option hygiene false in
/-- `WOK k` abbreviates a term built from `withReaders`. -/
scoped notation "WOK" k:max => (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WOK

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WIK

set_option hygiene false in
/-- `WIK k` abbreviates a term built from `withReaders`. -/
scoped notation "WIK" k:max => (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WIK

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.AK

set_option hygiene false in
/-- `AK k` abbreviates `(Fin.castAdd T.letters (ρ.coupon k), rr)`. -/
scoped notation "AK" k:max => (Fin.castAdd T.letters (ρ.coupon k), rr)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.AK

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.UQ

set_option hygiene false in
open scoped GG_2_strands in
/-- `UQ b i r r'` abbreviates `unitQ (ML := ML) (MR := MR) GG b i r r'`. -/
scoped notation "UQ" b:max i:max r:max r':max => unitQ (ML := ML) (MR := MR) GG b i r r'

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.UQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QCQ_strands

set_option hygiene false in
/-- `QCQ` abbreviates `(hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ)`. -/
scoped notation "QCQ" => (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QCQ_strands

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.LKG

set_option hygiene false in
/-- `LKG` abbreviates `(hQ.LiveKG ρ σ')`. -/
scoped notation "LKG" => (hQ.LiveKG ρ σ')

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.LKG

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TWc

set_option hygiene false in
/-- `TWc` abbreviates `(hubSec (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ) sec hub)`. -/
scoped notation "TWc" => (hubSec (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ) sec hub)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TWc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.STRf

set_option hygiene false in
open scoped «QT_strands» in
/-- `STRf` abbreviates a term built from `w`. -/
scoped notation "STRf" => fun w o => toListS (sOf ρ) w (tupCoordsQ (sOf ρ) (QT).gr₀ (QT).tup₀ crd w o)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.STRf

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.LFt

set_option hygiene false in
open scoped «PG» in
/-- `LFt t` abbreviates a term built from `liveFam`. -/
scoped notation "LFt" t:max => liveFam (fullCoords PG (someL σ')) (hQ.LiveKG ρ σ')
  (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
  (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
  (kronFam PG (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
    (fun a => Ψt a (tagPointAt ι e t (idx a))))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.LFt

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CFt

set_option hygiene false in
open scoped «PG» in
/-- `CFt t` abbreviates a term built from `liveFam`. -/
scoped notation "CFt" t:max => liveFam (fullCoords PG (someL σ')) (hQ.LiveKG ρ σ')
  (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
  (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
  (kronFam PG (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
    (cfgFamily ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (List.ofFn t)) (ptAt PG (someL σ') Pgt (List.ofFn t))
      (Fam (List.ofFn t))))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CFt

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KBc

set_option hygiene false in
open scoped «PG» in
/-- `KBc` abbreviates a term built from `QTagKeyBlocks`. -/
scoped notation "KBc" => QTagKeyBlocks ρ tagTr lineR (qBlindBl ρ roleOf PG σ' Pt Pgt Fam (hQ.LiveKG ρ σ') Btz τz)
  swapU blockU lineIdx kyE kyX kyEv kyO kyL

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KBc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KBcd

set_option hygiene false in
open scoped «PG» in
/-- `KBcd` abbreviates a term built from `QTagKeyBlocks`. -/
scoped notation "KBcd" => QTagKeyBlocks ρ tagTr lineR (qBlindBl ρ roleOf PG σ' Pt Pgt Fam (hQ.LiveKG ρ σ') Btz τz)
  swapU blockU lineIdx

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KBcd

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CFG

set_option hygiene false in
/-- `CFG t refs` abbreviates `refConfig (List.ofFn t, List.ofFn t) refs`. -/
scoped notation "CFG" t:max refs:max => refConfig (List.ofFn t, List.ofFn t) refs

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CFG

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.AT

set_option hygiene false in
/-- `AT k refs` abbreviates `(Fin.castAdd T.letters (ρ.coupon k), refs)`. -/
scoped notation "AT" k:max refs:max => (Fin.castAdd T.letters (ρ.coupon k), refs)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.AT

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.UQc

set_option hygiene false in
open scoped GG_2_strands in
/-- `UQc s i a b` abbreviates `unitQ (ML := ML) (MR := MR) GG s i a b`. -/
scoped notation "UQc" s:max i:max a:max b:max => unitQ (ML := ML) (MR := MR) GG s i a b

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.UQc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.FAt

set_option hygiene false in
open scoped «AT» in
/-- `FAt k` abbreviates `Fam (List.ofFn t) (AT k refs) (p 0) (p (Fin.last _))`. -/
scoped notation "FAt" k:max => Fam (List.ofFn t) (AT k refs) (p 0) (p (Fin.last _))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.FAt

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SHc

set_option hygiene false in
open scoped «PG» in
/-- `SHc u w n` abbreviates `shapeAt PG (someL σ') u w n (p 0) (p (Fin.last _))`. -/
scoped notation "SHc" u:max w:max n:max => shapeAt PG (someL σ') u w n (p 0) (p (Fin.last _))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SHc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SCF

set_option hygiene false in
/-- `SCF` abbreviates a term built from `carSecF`. -/
scoped notation "SCF" => carSecF (d := d) (J₀ := J₀) (qSecCode (σ' := σ') (P := P) (G' := G') (Blk := Blk) (B := B)
  (Mq := Mq))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SCF

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GBc

set_option hygiene false in
open scoped «PG» in
/-- `GBc k t refs p` abbreviates a term built from `guardBlk`. -/
scoped notation "GBc" k:max t:max refs:max p:max =>
  guardBlk ρ roleOf tagTr lineR PG σ' Pt Pgt Fam k (refConfig (List.ofFn t, List.ofFn t) refs) (p 0)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GBc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QTX

set_option hygiene false in
/-- `QTX` abbreviates a term built from `hQ.qTuples`. -/
scoped notation "QTX" => hQ.qTuples ρ σ' g₀ m₀ rest gr hlA2 hlX2 hσ hrest hrest_tog hline hgrA hgrX hdet

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QTX

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.S2

set_option hygiene false in
/-- `S2` abbreviates a term built from `hQ.str_two`. -/
scoped notation "S2" => hQ.str_two ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet crd

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.S2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.C1

set_option hygiene false in
/-- `C1` abbreviates `crd (1, 0)`. -/
scoped notation "C1" => crd (1, 0)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.C1

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QBB_KBE_etc

set_option hygiene false in
open scoped «PG» in
/-- `QBB` abbreviates `qBlindBl ρ roleOf PG σ' Pt Pgt Fam (hQ.LiveKG ρ σ') Btz τz`. -/
scoped notation "QBB" => qBlindBl ρ roleOf PG σ' Pt Pgt Fam (hQ.LiveKG ρ σ') Btz τz

set_option hygiene false in
/-- `KBE` abbreviates a term built from `QTagKeyBlocks`. -/
scoped notation "KBE" => QTagKeyBlocks ρ tagTr lineR QBB swapU blockU lineIdx cutEdgeKeys kyX kyEv kyO kyL

set_option hygiene false in
/-- `KBL` abbreviates a term built from `QTagKeyBlocks`. -/
scoped notation "KBL" => QTagKeyBlocks ρ tagTr lineR QBB swapU blockU lineIdx kyE kyX kyEv kyO CutLeafKeys

set_option hygiene false in
/-- `KBO` abbreviates a term built from `QTagKeyBlocks`. -/
scoped notation "KBO" => QTagKeyBlocks ρ tagTr lineR QBB swapU blockU lineIdx kyE kyX kyEv CutOddKeys kyL

set_option hygiene false in
/-- `KBV` abbreviates a term built from `QTagKeyBlocks`. -/
scoped notation "KBV" => QTagKeyBlocks ρ tagTr lineR QBB swapU blockU lineIdx kyE kyX CutEvenKeys kyO kyL

set_option hygiene false in
/-- `KBX` abbreviates a term built from `QTagKeyBlocks`. -/
scoped notation "KBX" => QTagKeyBlocks ρ tagTr lineR QBB swapU blockU lineIdx kyE cutExchKeys kyEv kyO kyL

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QBB_KBE_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GU

set_option hygiene false in
open scoped GG_2_strands in
/-- `GU M i a b` abbreviates `gUnits GG σ' M i a b`. -/
scoped notation "GU" M:max i:max a:max b:max => gUnits GG σ' M i a b

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GU

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GQ

set_option hygiene false in
/-- `GQ` abbreviates a term built from `CutGaugeQ`. -/
scoped notation "GQ" => CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX
  lA GrA lX rX GrX Mq

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PΦ_strands

set_option hygiene false in
/-- `PΦ` abbreviates `(P.gauge (FibreGauge.ofLetters R V hQ.unitary)).fibre`. -/
scoped notation "PΦ" => (P.gauge (FibreGauge.ofLetters R V hQ.unitary)).fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PΦ_strands

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CoreQ

set_option hygiene false in
open scoped «BlkQ» «FamQ» «MultQ» in
/-- `CoreQ` abbreviates a term built from `coreT`. -/
scoped notation "CoreQ" => coreT P (FibreGauge.ofLetters R V hQ.unitary) σ' FamQ BlkQ MultQ

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CoreQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PΦ_2_strands

set_option hygiene false in
/-- `PΦ` abbreviates `(P.gauge gg).fibre`. -/
scoped notation "PΦ" => (P.gauge gg).fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PΦ_2_strands

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SR_SC_etc

set_option hygiene false in
/-- `KCA h` abbreviates a term built from `hQ.slotKeeps₀_colA`. -/
scoped notation "KCA" h:max => hQ.slotKeeps₀_colA ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet h

set_option hygiene false in
/-- `KCX b h` abbreviates a term built from `hQ.slotKeeps₀_colX`. -/
scoped notation "KCX" b:max h:max => hQ.slotKeeps₀_colX ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX
  hdet b h

set_option hygiene false in
/-- `KRA h` abbreviates a term built from `hQ.slotKeeps₀_rowA`. -/
scoped notation "KRA" h:max => hQ.slotKeeps₀_rowA ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet h

set_option hygiene false in
/-- `KRX b h` abbreviates a term built from `hQ.slotKeeps₀_rowX`. -/
scoped notation "KRX" b:max h:max => hQ.slotKeeps₀_rowX ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX
  hdet b h

set_option hygiene false in
/-- `SC` abbreviates `hQ.slotQ hσ hlA2 hlX2 true`. -/
scoped notation "SC" => hQ.slotQ hσ hlA2 hlX2 true

set_option hygiene false in
/-- `SCA h l v L m` abbreviates a term built from `hQ.idxStrand₀_colA_port`. -/
scoped notation "SCA" h:max l:max v:max L:max m:max => hQ.idxStrand₀_colA_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest
  hrest_tog hline hgrA hgrX hdet Pt h tg hPt l v L m

set_option hygiene false in
/-- `SCX b h l v L m` abbreviates a term built from `hQ.idxStrand₀_colX_port`. -/
scoped notation "SCX" b:max h:max l:max v:max L:max m:max => hQ.idxStrand₀_colX_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr
  hrest hrest_tog hline hgrA hgrX hdet Pt blkXv hblkX b h l v L m

set_option hygiene false in
/-- `SR` abbreviates `hQ.slotQ hσ hlA2 hlX2 false`. -/
scoped notation "SR" => hQ.slotQ hσ hlA2 hlX2 false

set_option hygiene false in
/-- `SRA h l v L m` abbreviates a term built from `hQ.idxStrand₀_rowA_port`. -/
scoped notation "SRA" h:max l:max v:max L:max m:max => hQ.idxStrand₀_rowA_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest
  hrest_tog hline hgrA hgrX hdet Pt h tg hPt l v L m

set_option hygiene false in
/-- `SRX b h l v L m` abbreviates a term built from `hQ.idxStrand₀_rowX_port`. -/
scoped notation "SRX" b:max h:max l:max v:max L:max m:max => hQ.idxStrand₀_rowX_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr
  hrest hrest_tog hline hgrA hgrX hdet Pt blkXv hblkX b h l v L m

set_option hygiene false in
/-- `TIA l v L m` abbreviates a term built from `hQ.tupInj₀_port`. -/
scoped notation "TIA" l:max v:max L:max m:max => hQ.tupInj₀_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline
  hgrA hgrX hdet Pt _ l v L m
  (hQ.grA_port (gr := gr) (hgrA := hgrA) (Pt := Pt) (tg := tg) (hPt := hPt) (len := l) (vs := v) (Ls := L) (m := m))

set_option hygiene false in
/-- `TIX bb l v L m` abbreviates a term built from `hQ.tupInj₀_port`. -/
scoped notation "TIX" bb:max l:max v:max L:max m:max => hQ.tupInj₀_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog
  hline hgrA hgrX hdet Pt _ l v L m
  (hQ.grX_port (gr := gr) (hgrX := hgrX) (Pt := Pt) (b := bb) (len := l) (vs := v) (Ls := L) (m := m))

set_option hygiene false in
/-- `TIZ ℓ l v L m` abbreviates a term built from `hQ.tupInj₀_port`. -/
scoped notation "TIZ" ℓ:max l:max v:max L:max m:max => hQ.tupInj₀_port ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog
  hline hgrA hgrX hdet Pt _ l v L m
  (hQ.grLine_port (gr := gr) (hline := hline) (Pt := Pt) (ℓ := ℓ) (len := l) (vs := v) (Ls := L) (m := m))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SR_SC_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.INDQ

set_option hygiene false in
open scoped «BlkQ» «ColQ» «FamQ» GG_2_strands «LiveQ» «MultQ» «RowQ» in
/-- `INDQ` abbreviates a term built from `y`. -/
scoped notation "INDQ" => fun y h h' => IdxShift.descend_indep (hQ.descends_row hσ hlA2 hlX2 y h)
  (hQ.descends_col hσ hlA2 hlX2 y h') (hQ.bit₀ hσ hlA2 hlX2 y)
  (cut_indep ρ P GG σ' FamQ RowQ ColQ BlkQ MultQ LiveQ (hQ.hex_q hσ) hQ.hinj_aq (hQ.hinj_xq hσ) y h h')

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.INDQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KBc_2

set_option hygiene false in
open scoped «PG» in
/-- `KBc` abbreviates a term built from `QTagKeyBlocks`. -/
scoped notation "KBc" => QTagKeyBlocks ρ tagTr lineR (qBlindBl ρ roleOf PG σ' Pt Pgt Fam (hQ.LiveKG ρ σ') Btz τz)
  swapU blockU lineIdx

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KBc_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PK

set_option hygiene false in
/-- `PK` abbreviates a term built from `TagKeyBlocksP`. -/
scoped notation "PK" => (TagKeyBlocksP ρ roleOf tagTr lineR Φ σ' Pt Pg Fam lix kE kX kEv kOd kLf)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PK

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.K₀_CQ

set_option hygiene false in
/-- `CQ` abbreviates `hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ`. -/
scoped notation "CQ" => hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ

set_option hygiene false in
open scoped «PG» in
/-- `K₀` abbreviates `fullCoords PG (someL σ')`. -/
scoped notation "K₀" => fullCoords PG (someL σ')

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.K₀_CQ

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SA

set_option hygiene false in
/-- `SA` abbreviates a term built from `v`. -/
scoped notation "SA" => fun (v : Fin D) (l : J₀) =>
  gaugeSgA ρ P σ' LB V famA l ((tagSteps tagTr v : Equiv.Perm J₀) • l) (tg v)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SA

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KF

set_option hygiene false in
open scoped «PG» in
/-- `KF z` abbreviates a term built from `kronFam`. -/
scoped notation "KF" z:max => kronFam PG (someL σ')
  (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
  (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
  (cfgFamily ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt z) (ptAt PG (someL σ') Pt z) (Fam z))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KF

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WOR_WIR_etc

set_option hygiene false in
/-- `AR refs` abbreviates `(Fin.natAdd T.signature.coupons (ρ.letter .even), refs)`. -/
scoped notation "AR" refs:max => (Fin.natAdd T.signature.coupons (ρ.letter .even), refs)

set_option hygiene false in
/-- `WIR` abbreviates a term built from `withReaders`. -/
scoped notation "WIR" => (withReaders T.signature).input (Fin.natAdd T.signature.coupons (ρ.letter .even))

set_option hygiene false in
/-- `WOR` abbreviates a term built from `withReaders`. -/
scoped notation "WOR" => (withReaders T.signature).output (Fin.natAdd T.signature.coupons (ρ.letter .even))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WOR_WIR_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CoreT

set_option hygiene false in
/-- `CoreT` abbreviates `coreT P gg σ' fam blkX multX`. -/
scoped notation "CoreT" => coreT P gg σ' fam blkX multX

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CoreT

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.MTup

set_option hygiene false in
/-- `MTup` abbreviates a term built from `cutTupM`. -/
scoped notation "MTup" => (cutTupM ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.MTup

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GPt

set_option hygiene false in
/-- `GPt` abbreviates `gaugePt ρ P gg σ' fam tagIx ptX`. -/
scoped notation "GPt" => gaugePt ρ P gg σ' fam tagIx ptX

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GPt

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GPg

set_option hygiene false in
/-- `GPg` abbreviates `gaugePg ρ tagTr P gg σ' grOf fam`. -/
scoped notation "GPg" => gaugePg ρ tagTr P gg σ' grOf fam

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GPg

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CutRow

set_option hygiene false in
/-- `CutRow` abbreviates a term built from `cutRow`. -/
scoped notation "CutRow" => cutRow ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CutRow

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CutCol

set_option hygiene false in
/-- `CutCol` abbreviates a term built from `cutCol`. -/
scoped notation "CutCol" => cutCol ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CutCol

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.MFr

set_option hygiene false in
/-- `MFr` abbreviates a term built from `cutFrM`. -/
scoped notation "MFr" => cutFrM ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX encA
  encE encX ιA H hinjA hinjX

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.MFr

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WO

set_option hygiene false in
/-- `WO k` abbreviates a term built from `withReaders`. -/
scoped notation "WO" k => ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WO

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WI

set_option hygiene false in
/-- `WI k` abbreviates a term built from `withReaders`. -/
scoped notation "WI" k => ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WI

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.FA

set_option hygiene false in
/-- `FA k` abbreviates a term built from `z`. -/
scoped notation "FA" k => fun (z : List (Fin d)) (r : TagRefs) => Fam z (Fin.castAdd T.letters (ρ.coupon k), r)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.FA

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RowL

set_option hygiene false in
/-- `RowL i r s` abbreviates a term built from `labels_cutRow`. -/
scoped notation "RowL" i:max r:max s:max => labels_cutRow ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX i r
    s

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RowL

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.ColL

set_option hygiene false in
/-- `ColL i r s` abbreviates a term built from `labels_cutCol`. -/
scoped notation "ColL" i:max r:max s:max => labels_cutCol ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX i r
    s

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.ColL

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RowPt

set_option hygiene false in
/-- `RowPt i r s` abbreviates a term built from `cutRow_comm_gaugePt`. -/
scoped notation "RowPt" i:max r:max s:max =>
  cutRow_comm_gaugePt ρ P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX hXr i r s

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RowPt

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.ColPt

set_option hygiene false in
/-- `ColPt i r s` abbreviates a term built from `cutCol_comm_gaugePt`. -/
scoped notation "ColPt" i:max r:max s:max =>
  cutCol_comm_gaugePt ρ P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX hXc i r s

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.ColPt

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PtL

set_option hygiene false in
/-- `PtL` abbreviates `gaugePt_labels ρ P gg σ' fam tagIx ptX hptXl`. -/
scoped notation "PtL" => gaugePt_labels ρ P gg σ' fam tagIx ptX hptXl

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PtL

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SRA

set_option hygiene false in
/-- `SRA` abbreviates a term built from `idxStrand_rowA_port`. -/
scoped notation "SRA" => idxStrand_rowA_port ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA
  ptX hexM hinjA hinjX hliveA

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SRA

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SCA

set_option hygiene false in
/-- `SCA` abbreviates a term built from `idxStrand_colA_port`. -/
scoped notation "SCA" => idxStrand_colA_port ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA
  ptX hexM hinjA hinjX hliveA

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SCA

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SRX

set_option hygiene false in
/-- `SRX` abbreviates a term built from `idxStrand_rowX_port`. -/
scoped notation "SRX" => idxStrand_rowX_port ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA
  ptX hexM hinjA hinjX hptXlive blkXv hptXblk

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SRX

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SCX

set_option hygiene false in
/-- `SCX` abbreviates a term built from `idxStrand_colX_port`. -/
scoped notation "SCX" => idxStrand_colX_port ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA
  ptX hexM hinjA hinjX hptXlive blkXv hptXblk

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SCX

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TIP

set_option hygiene false in
/-- `TIP` abbreviates a term built from `tupInj_port`. -/
scoped notation "TIP" => tupInj_port ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX
  encA encE encX ιA ptX hinjA hinjX H

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TIP

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KRA

set_option hygiene false in
/-- `KRA` abbreviates a term built from `slotKeeps_rowA`. -/
scoped notation "KRA" => slotKeeps_rowA ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM
  hinjA hinjX

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KRA

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KCA

set_option hygiene false in
/-- `KCA` abbreviates a term built from `slotKeeps_colA`. -/
scoped notation "KCA" => slotKeeps_colA ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM
  hinjA hinjX

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KCA

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KRX

set_option hygiene false in
/-- `KRX` abbreviates a term built from `slotKeeps_rowX`. -/
scoped notation "KRX" => slotKeeps_rowX ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM
  hinjA hinjX

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KRX

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KCX

set_option hygiene false in
/-- `KCX` abbreviates a term built from `slotKeeps_colX`. -/
scoped notation "KCX" => slotKeeps_colX ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM
  hinjA hinjX

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KCX

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SHR

set_option hygiene false in
/-- `SHR` abbreviates a term built from `shapeAt_cutRow`. -/
scoped notation "SHR" => shapeAt_cutRow ρ P gg σ' fam rowI colI blkX multX liveI ML hexM hinjA hinjX hL

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SHR

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SHC

set_option hygiene false in
/-- `SHC` abbreviates a term built from `shapeAt_cutCol`. -/
scoped notation "SHC" => shapeAt_cutCol ρ P gg σ' fam rowI colI blkX multX liveI MR hexM hinjA hinjX hR

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SHC

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TCM

set_option hygiene false in
/-- `TCM` abbreviates a term built from `cut_tag_coords_m`. -/
scoped notation "TCM" => cut_tag_coords_m ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX
  encA encE encX ιA ptX H hinjA hinjX hptX

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TCM

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.EKl

set_option hygiene false in
/-- `EKl k τ l` abbreviates `(endOf ρ tagTr lineR k τ l)`. -/
scoped notation "EKl" k:max τ:max l:max => (endOf ρ tagTr lineR k τ l)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.EKl

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.AR

set_option hygiene false in
/-- `AR x r` abbreviates a term built from `Fin.natAdd`. -/
scoped notation "AR" x:max r:max =>
  ((Fin.natAdd T.signature.coupons x, r) : RefAtom (withReaders T.signature))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.AR

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.AR0

set_option hygiene false in
/-- `AR0 x` abbreviates a term built from `Fin.natAdd`. -/
scoped notation "AR0" x:max =>
  ((Fin.natAdd T.signature.coupons x, readerRefs 0) : RefAtom (withReaders T.signature))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.AR0

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WR

set_option hygiene false in
/-- `WR x` abbreviates a term built from `withReaders`. -/
scoped notation "WR" x:max => (withReaders T.signature).output (Fin.natAdd T.signature.coupons x)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WR

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RV

set_option hygiene false in
/-- `RV t r` abbreviates `(refConfig (List.ofFn t, List.ofFn t) r).1`. -/
scoped notation "RV" t:max r:max => (refConfig (List.ofFn t, List.ofFn t) r).1

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RV

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WIR

set_option hygiene false in
/-- `WIR x` abbreviates a term built from `withReaders`. -/
scoped notation "WIR" x:max => (withReaders T.signature).input (Fin.natAdd T.signature.coupons x)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WIR

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.STR_2

set_option hygiene false in
open scoped «QT_strands» in
/-- `STR w o` abbreviates a term built from `toListS`. -/
scoped notation "STR" w:max o:max => toListS (sOf ρ) w (tupCoordsQ (sOf ρ) (QT).gr₀ (QT).tup₀ crd w o)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.STR_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.S1

set_option hygiene false in
/-- `S1` abbreviates a term built from `hQ.str_one`. -/
scoped notation "S1" => hQ.str_one ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet crd

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.S1

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WOB_WIB

set_option hygiene false in
/-- `WIB w` abbreviates a term built from `withReaders`. -/
scoped notation "WIB" w:max => (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))

set_option hygiene false in
/-- `WOB w` abbreviates a term built from `withReaders`. -/
scoped notation "WOB" w:max => (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WOB_WIB

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.LF_WO_etc

set_option hygiene false in
/-- `GB k t refs p` abbreviates a term built from `guardBlk`. -/
scoped notation "GB" k:max t:max refs:max p:max =>
  guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k (refConfig (List.ofFn t, List.ofFn t) refs) (p 0)

set_option hygiene false in
/-- `LF t` abbreviates a term built from `liveFam`. -/
scoped notation "LF" t:max => liveFam (fullCoords Φ (someL σ')) live
  (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
  (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
  (kronFam Φ (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
    (fun a => Ψ a (tagPointAt ι e t (idx a))))

set_option hygiene false in
/-- `WI` abbreviates a term built from `withReaders`. -/
scoped notation "WI" => (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))

set_option hygiene false in
/-- `WO` abbreviates a term built from `withReaders`. -/
scoped notation "WO" => (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.LF_WO_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KB

set_option hygiene false in
/-- `KB` abbreviates a term built from `QTagKeyBlocks`. -/
scoped notation "KB" => QTagKeyBlocks ρ tagTr lineR (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz)
  swapU blockU lineIdx kyE kyX kyEv kyO kyL

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.KB

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.BitK_BitY

set_option hygiene false in
/-- `BitK` abbreviates `bitK (multA := multA) (multX := multX) (Mq := Mq)`. -/
scoped notation "BitK" => bitK (multA := multA) (multX := multX) (Mq := Mq)

set_option hygiene false in
/-- `BitY` abbreviates `bitY σ' (multA := multA) (multX := multX) (Mq := Mq)`. -/
scoped notation "BitY" => bitY σ' (multA := multA) (multX := multX) (Mq := Mq)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.BitK_BitY

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CF_WO_etc

set_option hygiene false in
open scoped «K₀» «LK» «PΦ_strands» in
/-- `CF` abbreviates a term built from `liveFam`. -/
scoped notation "CF" => liveFam K₀ LK
  (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
  (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
  (kronFam PΦ (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
    (cfgFamily ρ roleOf PΦ (someL σ') Pr Pg Ψ))

set_option hygiene false in
/-- `WI` abbreviates `(withReaders T.signature).input a.1`. -/
scoped notation "WI" => (withReaders T.signature).input a.1

set_option hygiene false in
/-- `WO` abbreviates `(withReaders T.signature).output a.1`. -/
scoped notation "WO" => (withReaders T.signature).output a.1

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CF_WO_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.BM_US

set_option hygiene false in
open scoped CF_WO_etc «QC» in
/-- `BM` abbreviates a term built from `blindM`. -/
scoped notation "BM" => blindM (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
  (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1) (CF) Bt
  (hubSec (QC) sec hub)

set_option hygiene false in
/-- `US w m b i r s` abbreviates a term built from `posOp`. -/
scoped notation "US" w:max m:max b:max i:max r:max s:max =>
  posOp w (PosFam.single m (letterOps (ActsT ρ) (hQ.slotQ hσ hlA2 hlX2 b) i r s))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.BM_US

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Wo_Wi

set_option hygiene false in
/-- `Wi` abbreviates `((withReaders T.signature).input a.1)`. -/
scoped notation "Wi" => ((withReaders T.signature).input a.1)

set_option hygiene false in
/-- `Wo` abbreviates `((withReaders T.signature).output a.1)`. -/
scoped notation "Wo" => ((withReaders T.signature).output a.1)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.Wo_Wi

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WoK_WiK_etc

set_option hygiene false in
/-- `EK` abbreviates `(endOf ρ tagTr lineR k τ l)`. -/
scoped notation "EK" => (endOf ρ tagTr lineR k τ l)

set_option hygiene false in
/-- `FK` abbreviates a term built from `Fam`. -/
scoped notation "FK" => (Fam (cfgList τ) (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l))

set_option hygiene false in
/-- `WiK` abbreviates a term built from `withReaders`. -/
scoped notation "WiK" => ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))

set_option hygiene false in
/-- `WoK` abbreviates a term built from `withReaders`. -/
scoped notation "WoK" => ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.WoK_WiK_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PK_2

set_option hygiene false in
/-- `PK` abbreviates a term built from `TagKeyBlocksP`. -/
scoped notation "PK" =>
  (TagKeyBlocksP (physRoles T R) (physRoleOf T R) tagTr lineR (PlainPalette.fibre (Pp.gauge gg)) (physLetterT T R)
    (gaugePt (physRoles T R) Pp gg (physLetterT T R) fam tagIx ptX)
    (gaugePt (physRoles T R) Pp gg (physLetterT T R) fam tagIx ptX)
    (fun z => physFam T R F gR hgR (PlainPalette.fibre (Pp.gauge gg)) rdF z) fun _ => (0, 0))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PK_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RowT_ColT

set_option hygiene false in
/-- `ColT` abbreviates `colT P gg σ' colI`. -/
scoped notation "ColT" => colT P gg σ' colI

set_option hygiene false in
/-- `RowT` abbreviates `rowT P gg σ' rowI`. -/
scoped notation "RowT" => rowT P gg σ' rowI

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RowT_ColT

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.FamM

set_option hygiene false in
/-- `FamM` abbreviates `cutFam ρ σ' famA dflt`. -/
scoped notation "FamM" => cutFam ρ σ' famA dflt

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.FamM

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RowM_ColM_etc

set_option hygiene false in
/-- `BlkM` abbreviates a term built from `mergeAX`. -/
scoped notation "BlkM" => mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf (tagIx (ρ.letter .even) 0))

set_option hygiene false in
/-- `ColM` abbreviates `mergeAX ρ σ' colA colX 0`. -/
scoped notation "ColM" => mergeAX ρ σ' colA colX 0

set_option hygiene false in
/-- `MultXM` abbreviates `mergeAX ρ σ' (fun _ _ _ => m₀) multX m₀`. -/
scoped notation "MultXM" => mergeAX ρ σ' (fun _ _ _ => m₀) multX m₀

set_option hygiene false in
/-- `RowM` abbreviates `mergeAX ρ σ' rowA rowX 0`. -/
scoped notation "RowM" => mergeAX ρ σ' rowA rowX 0

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.RowM_ColM_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GM

set_option hygiene false in
open scoped «LA_strands» in
/-- `GM` abbreviates a term built from `CutGaugeM`. -/
scoped notation "GM" => CutGaugeM ρ P σ' LB ML MR (Tf LA) ιg blkOf PX V famA rowA colA blkX rowX colX multX liveX πX

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GM

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GM_2

set_option hygiene false in
open scoped «LA_strands» in
/-- `GM` abbreviates a term built from `CutGaugeM`. -/
scoped notation "GM" => CutGaugeM ρ P σ' LB ML MR (Tf LA) ιg blkOf PX V famA rowA colA blkX rowX colX multX liveX πX

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.GM_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SO_strands

set_option hygiene false in
/-- `SO w o` abbreviates `toListS (sOf ρ) w (tupCoordsQ (sOf ρ) gr₀ tup₀ crd w o)`. -/
scoped notation "SO" w:max o:max => toListS (sOf ρ) w (tupCoordsQ (sOf ρ) gr₀ tup₀ crd w o)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SO_strands

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CFB

set_option hygiene false in
/-- `CFB t` abbreviates a term built from `blindM`. -/
scoped notation "CFB" t:max =>
  blindM (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
    (liveFam (fullCoords Φ (someL σ')) live
      (kronFam Φ (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
        (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
        (cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)))))

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.CFB

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SO_2

set_option hygiene false in
/-- `SO w o` abbreviates `toListS s w (tupCoordsQ s gr₀ tup₀ crd w o)`. -/
scoped notation "SO" w:max o:max => toListS s w (tupCoordsQ s gr₀ tup₀ crd w o)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SO_2

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SKL_LR_etc

set_option hygiene false in
/-- `KW M` abbreviates `KWL sp hμ M`. -/
scoped notation "KW" M:max => KWL sp hμ M

set_option hygiene false in
/-- `LC` abbreviates `liftShiftsL sp Acts Scol`. -/
scoped notation "LC" => liftShiftsL sp Acts Scol

set_option hygiene false in
/-- `LR` abbreviates `liftShiftsL sp Acts Srow`. -/
scoped notation "LR" => liftShiftsL sp Acts Srow

set_option hygiene false in
/-- `SKL h` abbreviates `slotKeeps_liftQL sp tup₀ _ _ _ h`. -/
scoped notation "SKL" h:max => slotKeeps_liftQL sp tup₀ _ _ _ h

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.SKL_LR_etc

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.IS

set_option hygiene false in
/-- `IS x Q h` abbreviates `fun m => idxStrand_liftQL sp tup₀ hμ x _ _ Q m (h m)`. -/
scoped notation "IS" x:max Q:max h:max => fun m => idxStrand_liftQL sp tup₀ hμ x _ _ Q m (h m)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.IS

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TI

set_option hygiene false in
/-- `TI x Q h` abbreviates `fun m => tupInj_liftQL sp tup₀ hμ x Q m (h m)`. -/
scoped notation "TI" x:max Q:max h:max => fun m => tupInj_liftQL sp tup₀ hμ x Q m (h m)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.TI

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.em

set_option hygiene false in
/-- `em` abbreviates `liveEmb K live`. -/
scoped notation "em" => liveEmb K live

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.em

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.K₀_2

set_option hygiene false in
/-- `K₀` abbreviates `fullCoords Φ (someL σ')`. -/
scoped notation "K₀" => fullCoords Φ (someL σ')

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.K₀_2
