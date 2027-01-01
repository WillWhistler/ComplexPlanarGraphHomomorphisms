module

public import SymPlGH.Problem.Numbered.NumberedBodyTreeProgram
public import SymPlGH.Bridge.Numeric.NumericMapRimSideProgram
public import SymPlGH.Problem.Swept.SweptMeasuredBodyIncidenceRows
public import PlanarHom.SourceListRecode
public import PlanarHom.SourceUnaryRecode
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Read old body incidence from the numbered rim

A site either reads a face-side bit at its named dart or carries a direct
bit. Rim sites have direct bit false. An isolated site uses its recorded
position. Each directed half-edge keeps its literal endpoint numbers.
-/

@[expose] public section

namespace SymPlGH

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.Source SymPlGH.Algorithm.Pfaffian

/-- A rim site address: whether it is on the rim, with an index and a side. -/
abbrev RimSiteAddress := Bool × (ℕ × Bool)

abbrev N_rimBodyScheduleProgram := natBitEncoding
abbrev B_rimBodyScheduleProgram := boolBitEncoding
abbrev U_rimBodyScheduleProgram := unaryNatBitEncoding
abbrev RimBodyScheduleProgram.Ends := prodBitEncoding N_rimBodyScheduleProgram N_rimBodyScheduleProgram
open RimBodyScheduleProgram
abbrev RimBodyScheduleProgram.Mark := prodBitEncoding B_rimBodyScheduleProgram Ends
abbrev RimBodyScheduleProgram.Site := prodBitEncoding B_rimBodyScheduleProgram (prodBitEncoding N_rimBodyScheduleProgram B_rimBodyScheduleProgram)
abbrev RimBodyScheduleProgram.Sites := listBitEncoding Site
abbrev Bits_rimBodyScheduleProgram := listBitEncoding B_rimBodyScheduleProgram
abbrev RimBodyScheduleProgram.Maps := prodBitEncoding (listBitEncoding N_rimBodyScheduleProgram) (listBitEncoding N_rimBodyScheduleProgram)
abbrev Rim_rimBodyScheduleProgram := prodBitEncoding
  (prodBitEncoding Maps Bits_rimBodyScheduleProgram) (listBitEncoding (prodBitEncoding N_rimBodyScheduleProgram B_rimBodyScheduleProgram))

/-- The input of the rim body schedule: the numbered boundary rows and flags, and the site
    addresses. -/
abbrev RimBodyInput := (((List ℕ × List ℕ) × List Bool) × List (ℕ × Bool)) ×
  (List RimSiteAddress × List (ℕ × ℕ))

/-- The bit encoding of `RimBodyInput`. -/
abbrev rimBodyInputEncoding : BitEncoding RimBodyInput :=
  prodBitEncoding Rim_rimBodyScheduleProgram (prodBitEncoding Sites (listBitEncoding Ends))

/-- The side of a rim site: read from the side row for a rim address, and recorded otherwise. -/
def rimSiteSide (sides : List Bool) (ref : RimSiteAddress) : Bool :=
  if ref.1 then sides[ref.2.1]?.getD false else ref.2.2

noncomputable def rimSiteSideProgram :
    Program (List Bool × RimSiteAddress) Bool (prodBitEncoding Bits_rimBodyScheduleProgram Site) B_rimBodyScheduleProgram := by
  let row := projectFirst Bits_rimBodyScheduleProgram Site
  let ref := projectSecond Bits_rimBodyScheduleProgram Site
  let site := (projectSecond B_rimBodyScheduleProgram (prodBitEncoding N_rimBodyScheduleProgram B_rimBodyScheduleProgram)).comp ref
  let dart := (projectFirst N_rimBodyScheduleProgram B_rimBodyScheduleProgram).comp site
  let direct := (projectSecond N_rimBodyScheduleProgram B_rimBodyScheduleProgram).comp site
  let read := (selectFramedListGetD B_rimBodyScheduleProgram false).comp (dart.fanout row)
  exact (selectByBool B_rimBodyScheduleProgram).comp (((projectFirst B_rimBodyScheduleProgram (prodBitEncoding N_rimBodyScheduleProgram B_rimBodyScheduleProgram)).comp ref).fanout (read.fanout direct))

@[simp] theorem rimSiteSideProgram_run (sides : List Bool) (ref : RimSiteAddress) :
    rimSiteSideProgram.run (sides, ref) = rimSiteSide sides ref := by
  simp [rimSiteSideProgram, rimSiteSide]

noncomputable def markBodyHalfEdgeProgram :
    Program (List Bool × (ℕ × ℕ)) (Bool × (ℕ × ℕ)) (prodBitEncoding Bits_rimBodyScheduleProgram Ends) Mark := by
  let bits := projectFirst Bits_rimBodyScheduleProgram Ends
  let ends := projectSecond Bits_rimBodyScheduleProgram Ends
  let left := (selectFramedListGetD B_rimBodyScheduleProgram false).comp (((projectFirst N_rimBodyScheduleProgram N_rimBodyScheduleProgram).comp ends).fanout bits)
  let right := (selectFramedListGetD B_rimBodyScheduleProgram false).comp (((projectSecond N_rimBodyScheduleProgram N_rimBodyScheduleProgram).comp ends).fanout bits)
  exact ((ofFiniteDomain (prodBitEncoding B_rimBodyScheduleProgram B_rimBodyScheduleProgram) B_rimBodyScheduleProgram (fun p => p.1 && p.2)).comp
    (left.fanout right)).fanout ends

@[simp] theorem markBodyHalfEdgeProgram_run (sides : List Bool) (p : ℕ × ℕ) :
    markBodyHalfEdgeProgram.run (sides, p) =
      (sides[p.1]?.getD false && sides[p.2]?.getD false, p) := by
  simp [markBodyHalfEdgeProgram]

/-- Project the same interior dart column to all numbered body sites.
A site on the rim or with no incident dart keeps its direct read. -/
noncomputable def rimSitesFromDartBitsProgram :
    Program (List Bool × List RimSiteAddress) (List Bool) (prodBitEncoding Bits_rimBodyScheduleProgram Sites) Bits_rimBodyScheduleProgram :=
  retainedWordRow rimSiteSideProgram

/-- The rim sites program reads the rim site side of every row from the dart bits. -/
@[simp] theorem rimSitesFromDartBitsProgram_run (bits : List Bool) (rows : List RimSiteAddress) :
    rimSitesFromDartBitsProgram.run (bits,rows) = rows.map (rimSiteSide bits) :=
  retainedWordRow_run rimSiteSideProgram bits rows |>.trans (by simp only [rimSiteSideProgram_run])

/-- The site column shared by the half-edge selector and the census of
components with no lead on the body rim. -/
noncomputable def rimBodySiteSidesProgram : Program RimBodyInput (List Bool) rimBodyInputEncoding Bits_rimBodyScheduleProgram := by
  let rim := projectFirst Rim_rimBodyScheduleProgram (prodBitEncoding Sites (listBitEncoding Ends))
  let body := projectSecond Rim_rimBodyScheduleProgram (prodBitEncoding Sites (listBitEncoding Ends))
  let sites := (projectFirst Sites (listBitEncoding Ends)).comp body
  let sides := numericMapRimSidesProgram.comp rim
  exact rimSitesFromDartBitsProgram.comp (sides.fanout sites)

/-- The rim body site sides are the rim site sides read from the numeric map rim sides. -/
@[simp] theorem rimBodySiteSidesProgram_run (input : RimBodyInput) :
    rimBodySiteSidesProgram.run input = input.2.1.map (rimSiteSide (numericMapRimSidesProgram.run input.1)) := by
  simp [rimBodySiteSidesProgram]

abbrev BitIncidence := prodBitEncoding Bits_rimBodyScheduleProgram (listBitEncoding Ends)

noncomputable def bodyIncidenceFromSiteBitsLocalProgram :
    Program (List Bool × List (ℕ × ℕ)) MarkedBodyIncidence BitIncidence
      (prodBitEncoding U_rimBodyScheduleProgram (listBitEncoding Mark)) := by
  let sites := projectFirst Bits_rimBodyScheduleProgram (listBitEncoding Ends)
  exact ((framedListLengthUnary B_rimBodyScheduleProgram).comp sites).fanout (retainedWordRow markBodyHalfEdgeProgram)

noncomputable def reframePair {A C : Type}
    (first : PlanarHom.Complexity.BitEncoding A) (second : PlanarHom.Complexity.BitEncoding C) :
    Program (A × C) (A × C) (prodBitEncoding first.toFinEncoding second.toFinEncoding)
      (first.prod second).toFinEncoding := by
  let readFirst := PlanarHom.Complexity.FP.ofLocalProgram (projectFirst first.toFinEncoding second.toFinEncoding)
  let readSecond := PlanarHom.Complexity.FP.ofLocalProgram (projectSecond first.toFinEncoding second.toFinEncoding)
  exact Program.ofPolytime _ _ id ((readFirst.pair readSecond).congr (fun _ => rfl))

abbrev RimBodyScheduleProgram.sourceEnds := PlanarHom.Complexity.BitEncoding.nat.prod PlanarHom.Complexity.BitEncoding.nat
abbrev sourceMark := PlanarHom.Complexity.BitEncoding.bool.prod sourceEnds

noncomputable def bodyIncidenceRecode :
    Program MarkedBodyIncidence MarkedBodyIncidence (prodBitEncoding U_rimBodyScheduleProgram (listBitEncoding Mark))
      markedBodyIncidenceCode.toFinEncoding := by
  let sourceBool := PlanarHom.Complexity.BitEncoding.bool
  let sourceNat := PlanarHom.Complexity.BitEncoding.nat
  let recodeEnds := reframePair sourceNat sourceNat
  let recodeBool : Program Bool Bool B_rimBodyScheduleProgram sourceBool.toFinEncoding :=
    Program.ofPolytime _ _ id
      ((PlanarHom.Complexity.FP.ofLocalProgram (Program.identity B_rimBodyScheduleProgram)).transportOutput (fun _ => rfl))
  let recodeMark := (reframePair sourceBool sourceEnds).comp
    (recodeBool.parallel recodeEnds)
  let recodeRows := (PlanarHom.SourceListRecode.program sourceMark).comp (mapFramedList recodeMark)
  let recodeCount := PlanarHom.SourceUnaryRecode.fp_recode.toLocalProgram
    PlanarHom.Complexity.BitEncoding.unaryNat.toFinEncoding (fun _ => rfl)
  exact (reframePair PlanarHom.Complexity.BitEncoding.unaryNat sourceMark.list).comp
    (recodeCount.parallel recodeRows)

@[simp] theorem bodyIncidenceRecode_run (body : MarkedBodyIncidence) :
    bodyIncidenceRecode.run body = body := by
  rcases body with ⟨count, rows⟩
  change (count, rows.map id) = (count, rows)
  simp

/-- Write every original site and directed edge in the component machine's
encoding. The mark at an edge reads its two endpoint bits. -/
noncomputable def markedBodyIncidenceFromSiteBitsProgram :
    Program (List Bool × List (ℕ × ℕ)) MarkedBodyIncidence BitIncidence markedBodyIncidenceCode.toFinEncoding :=
  bodyIncidenceRecode.comp bodyIncidenceFromSiteBitsLocalProgram

/-- Running `markedBodyIncidenceFromSiteBitsProgram` on `(bits,edges)` returns
    `(bits.length,edges.map (fun e => (bits[e.1]?.getD false && bits[e.2]?.getD false,e)))`. -/
@[simp] theorem markedBodyIncidenceFromSiteBitsProgram_run (bits : List Bool) (edges : List (ℕ × ℕ)) :
    markedBodyIncidenceFromSiteBitsProgram.run (bits,edges) =
      (bits.length,edges.map (fun e => (bits[e.1]?.getD false && bits[e.2]?.getD false,e))) := by
  simp [markedBodyIncidenceFromSiteBitsProgram,bodyIncidenceFromSiteBitsLocalProgram]

/-- Write the measured incidence in the encoding of the component machine. -/
noncomputable def rimBodyIncidenceProgram :
    Program RimBodyInput MarkedBodyIncidence rimBodyInputEncoding markedBodyIncidenceCode.toFinEncoding := by
  let body := projectSecond Rim_rimBodyScheduleProgram (prodBitEncoding Sites (listBitEncoding Ends))
  let edges := (projectSecond Sites (listBitEncoding Ends)).comp body
  exact markedBodyIncidenceFromSiteBitsProgram.comp (rimBodySiteSidesProgram.fanout edges)

/-- Compute the original half-edge marks in the forest writer's
encoding from the same site column used by the component schedule. -/
noncomputable def bodyHalfEdgeMarksProgram : Program (List Bool × List (ℕ × ℕ)) (List BodyEdgeMark)
    BitIncidence (listBitEncoding bodyEdgeMarkBits) :=
  retainedWordRow markBodyHalfEdgeProgram

/-- Running `bodyHalfEdgeMarksProgram` on `(bits,ends)` returns
    `(markedBodyIncidenceFromSiteBitsProgram.run (bits,ends)).2`. -/
@[simp] theorem bodyHalfEdgeMarksProgram_run (bits : List Bool) (ends : List (ℕ × ℕ)) :
    bodyHalfEdgeMarksProgram.run (bits,ends) = (markedBodyIncidenceFromSiteBitsProgram.run (bits,ends)).2 := by
  simp [bodyHalfEdgeMarksProgram]

abbrev sourceEdit := PlanarHom.Complexity.BitEncoding.nat.prod
  (PlanarHom.Complexity.BitEncoding.nat.prod PlanarHom.Complexity.BitEncoding.nat.list)

/-- Compute insertions from the marked body and its original inward flags. -/
noncomputable def markedBodyScheduleProgram :
    Program (MarkedBodyIncidence × List (ℕ × ℕ)) (List BodyEdit)
      (prodBitEncoding markedBodyIncidenceCode.toFinEncoding sourceEnds.list.toFinEncoding)
      sourceEdit.list.toFinEncoding := by
  let first := projectFirst markedBodyIncidenceCode.toFinEncoding sourceEnds.list.toFinEncoding
  let second := projectSecond markedBodyIncidenceCode.toFinEncoding sourceEnds.list.toFinEncoding
  have body := (PlanarHom.Complexity.FP.ofLocalProgram first).transportOutput
    (ec := markedBodyIncidenceCode) (fun _ => rfl)
  have flags := (PlanarHom.Complexity.FP.ofLocalProgram second).transportOutput
    (ec := sourceEnds.list) (fun _ => rfl)
  exact ((body.pair flags).comp fp_numberedMarkedBodySchedule).toLocalProgram sourceEdit.list.toFinEncoding
    (fun _ => rfl)

/-- Running `markedBodyScheduleProgram` on `input` returns `numberedMarkedBodySchedule input`. -/
@[simp] theorem markedBodyScheduleProgram_run (input : MarkedBodyIncidence × List (ℕ × ℕ)) :
    markedBodyScheduleProgram.run input = numberedMarkedBodySchedule input := rfl

/-- Compute the component insertions from the rim and the original inward
tail addresses. The component machine uses the same half-edge rows. -/
noncomputable def rimBodyScheduleProgram :
    Program (RimBodyInput × List (ℕ × ℕ)) (List BodyEdit)
      (prodBitEncoding rimBodyInputEncoding sourceEnds.list.toFinEncoding) sourceEdit.list.toFinEncoding := by
  let first := rimBodyIncidenceProgram.comp (projectFirst rimBodyInputEncoding sourceEnds.list.toFinEncoding)
  let second := projectSecond rimBodyInputEncoding sourceEnds.list.toFinEncoding
  exact markedBodyScheduleProgram.comp (first.fanout second)

/-- The schedule program computes the numbered marked body schedule of the rim body. -/
@[simp] theorem rimBodyScheduleProgram_run (input : RimBodyInput) (flags : List (ℕ × ℕ)) :
    rimBodyScheduleProgram.run (input, flags) =
      numberedMarkedBodySchedule (rimBodyIncidenceProgram.run input, flags) := rfl

end SymPlGH
