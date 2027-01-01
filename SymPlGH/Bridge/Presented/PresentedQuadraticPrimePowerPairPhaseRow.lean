module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPairPhaseField
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.IndexRemovalTwo

/-!
# Physical two-generator Schur phase row

This program reads the chosen pair, canonical numeric Gram rows,
normalized generator phases, and field-valued polarization rows. It
constructs the complete five-residue/eight-field packet for each
surviving generator, computes its pair shift in the fixed field, and
erases the two selected generators. The printed tables must still be
connected to the official phase-triple source.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Core
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Encoding.IndexRemoval

abbrev N_presentedQuadraticPrimePowerPairPhaseRow := natBitEncoding
abbrev NL_presentedQuadraticPrimePowerPairPhaseRow := listBitEncoding N_presentedQuadraticPrimePowerPairPhaseRow
abbrev NLL_presentedQuadraticPrimePowerPairPhaseRow := listBitEncoding NL_presentedQuadraticPrimePowerPairPhaseRow
abbrev PairEncoding_presentedQuadraticPrimePowerPairPhaseRow := prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseRow N_presentedQuadraticPrimePowerPairPhaseRow
abbrev PresentedQuadraticPrimePowerPairPhaseRow.GramKeyEncoding :=
  prodBitEncoding
    (prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseRow (prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseRow
      (prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseRow N_presentedQuadraticPrimePowerPairPhaseRow))) N_presentedQuadraticPrimePowerPairPhaseRow
open PresentedQuadraticPrimePowerPairPhaseRow
noncomputable abbrev PresentedQuadraticPrimePowerPairPhaseRow.E {d : ℕ} (P : Presentation d) :=
  P.bitEncoding
noncomputable abbrev PresentedQuadraticPrimePowerPairPhaseRow.EL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev PresentedQuadraticPrimePowerPairPhaseRow.ELL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (EL P)
noncomputable abbrev FieldFour {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (E P)
    (prodBitEncoding (E P)
      (prodBitEncoding (E P) (E P)))
noncomputable abbrev FieldsEncoding {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (FieldFour P) (FieldFour P)
noncomputable abbrev PresentedQuadraticPrimePowerPairPhaseRow.PacketEncoding {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding GramKeyEncoding (FieldsEncoding P)
noncomputable abbrev SourceDataEncoding {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding NLL_presentedQuadraticPrimePowerPairPhaseRow
    (prodBitEncoding (EL P) (ELL P))
noncomputable abbrev PresentedQuadraticPrimePowerPairPhaseRow.SourceEncoding {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding PairEncoding_presentedQuadraticPrimePowerPairPhaseRow (SourceDataEncoding P)
noncomputable abbrev IndexedPhaseEncoding {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseRow (E P)
noncomputable abbrev PacketInputEncoding {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (SourceEncoding P)
    (IndexedPhaseEncoding P)
abbrev NumericPacket :=
  (ℕ × (ℕ × (ℕ × ℕ))) × ℕ
abbrev FieldPacket (K : Type*) :=
  (K × (K × (K × K))) ×
    (K × (K × (K × K)))
abbrev PairPacket (K : Type*) :=
  NumericPacket × FieldPacket K

/-- The exact packet read at one original generator index. -/
def quadraticPairPhysicalPacket
    {K : Type*} [Zero K]
    (first second : ℕ)
    (gram : List (List ℕ))
    (phases : List K) (polar : List (List K))
    (index : ℕ) (qv : K) : PairPacket K := by
  let b := (gram[first]?.getD [])[first]?.getD 0
  let c := (gram[first]?.getD [])[second]?.getD 0
  let d0 := (gram[second]?.getD [])[second]?.getD 0
  let u := (gram[index]?.getD [])[first]?.getD 0
  let v0 := (gram[index]?.getD [])[second]?.getD 0
  let qx := phases[first]?.getD 0
  let qy := phases[second]?.getD 0
  let bxx := (polar[first]?.getD [])[first]?.getD 0
  let byy := (polar[second]?.getD [])[second]?.getD 0
  let bxy := (polar[first]?.getD [])[second]?.getD 0
  let bvx := (polar[index]?.getD [])[first]?.getD 0
  let bvy := (polar[index]?.getD [])[second]?.getD 0
  exact (((b, (c, (d0, u))), v0),
    ((qx, (qy, (qv, bxx))),
      (byy, (bxy, (bvx, bvy)))))

/-- The paid packet reader uses framed selection for every Gram,
phase, and polarization entry. -/
noncomputable def Presentation.quadraticPairPhysicalPacketProgram
    {d : ℕ} (P : Presentation d) :
    Program
      ((((ℕ × ℕ) ×
          (List (List ℕ) ×
            (List P.K × List (List P.K)))) ×
        (ℕ × P.K)))
      (((ℕ × (ℕ × (ℕ × ℕ))) × ℕ) ×
        ((P.K × (P.K × (P.K × P.K))) ×
          (P.K × (P.K × (P.K × P.K)))))
      (PacketInputEncoding P) (PacketEncoding P) := by
  let packetInput := PacketInputEncoding P
  let source : Program _
      ((ℕ × ℕ) × (List (List ℕ) ×
        (List P.K × List (List P.K))))
      packetInput (SourceEncoding P) :=
    projectFirst (SourceEncoding P)
      (IndexedPhaseEncoding P)
  let indices : Program _ (ℕ × ℕ)
      packetInput PairEncoding_presentedQuadraticPrimePowerPairPhaseRow :=
    (projectFirst PairEncoding_presentedQuadraticPrimePowerPairPhaseRow
      (SourceDataEncoding P)).comp source
  let first : Program _ ℕ packetInput N_presentedQuadraticPrimePowerPairPhaseRow :=
    (projectFirst N_presentedQuadraticPrimePowerPairPhaseRow N_presentedQuadraticPrimePowerPairPhaseRow).comp indices
  let second : Program _ ℕ packetInput N_presentedQuadraticPrimePowerPairPhaseRow :=
    (projectSecond N_presentedQuadraticPrimePowerPairPhaseRow N_presentedQuadraticPrimePowerPairPhaseRow).comp indices
  let sourceData : Program _
      (List (List ℕ) ×
        (List P.K × List (List P.K)))
      packetInput (SourceDataEncoding P) :=
    (projectSecond PairEncoding_presentedQuadraticPrimePowerPairPhaseRow
      (SourceDataEncoding P)).comp source
  let gram : Program _ (List (List ℕ))
      packetInput NLL_presentedQuadraticPrimePowerPairPhaseRow :=
    (projectFirst NLL_presentedQuadraticPrimePowerPairPhaseRow
      (prodBitEncoding (EL P) (ELL P))).comp
        sourceData
  let phasePolar : Program _
      (List P.K × List (List P.K))
      packetInput (prodBitEncoding (EL P) (ELL P)) :=
    (projectSecond NLL_presentedQuadraticPrimePowerPairPhaseRow
      (prodBitEncoding (EL P) (ELL P))).comp
        sourceData
  let phases : Program _ (List P.K)
      packetInput (EL P) :=
    (projectFirst (EL P) (ELL P)).comp phasePolar
  let polar : Program _ (List (List P.K))
      packetInput (ELL P) :=
    (projectSecond (EL P) (ELL P)).comp phasePolar
  let indexed : Program _ (ℕ × P.K)
      packetInput (IndexedPhaseEncoding P) :=
    projectSecond (SourceEncoding P)
      (IndexedPhaseEncoding P)
  let index : Program _ ℕ packetInput N_presentedQuadraticPrimePowerPairPhaseRow :=
    (projectFirst N_presentedQuadraticPrimePowerPairPhaseRow (E P)).comp indexed
  let qv : Program _ P.K packetInput (E P) :=
    (projectSecond N_presentedQuadraticPrimePowerPairPhaseRow (E P)).comp indexed
  let firstGramRow : Program _ (List ℕ)
      packetInput NL_presentedQuadraticPrimePowerPairPhaseRow :=
    (selectFramedListGetD NL_presentedQuadraticPrimePowerPairPhaseRow []).comp
      (first.fanout gram)
  let secondGramRow : Program _ (List ℕ)
      packetInput NL_presentedQuadraticPrimePowerPairPhaseRow :=
    (selectFramedListGetD NL_presentedQuadraticPrimePowerPairPhaseRow []).comp
      (second.fanout gram)
  let targetGramRow : Program _ (List ℕ)
      packetInput NL_presentedQuadraticPrimePowerPairPhaseRow :=
    (selectFramedListGetD NL_presentedQuadraticPrimePowerPairPhaseRow []).comp
      (index.fanout gram)
  let b : Program _ ℕ packetInput N_presentedQuadraticPrimePowerPairPhaseRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerPairPhaseRow 0).comp
      (first.fanout firstGramRow)
  let c : Program _ ℕ packetInput N_presentedQuadraticPrimePowerPairPhaseRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerPairPhaseRow 0).comp
      (second.fanout firstGramRow)
  let d0 : Program _ ℕ packetInput N_presentedQuadraticPrimePowerPairPhaseRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerPairPhaseRow 0).comp
      (second.fanout secondGramRow)
  let u : Program _ ℕ packetInput N_presentedQuadraticPrimePowerPairPhaseRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerPairPhaseRow 0).comp
      (first.fanout targetGramRow)
  let v0 : Program _ ℕ packetInput N_presentedQuadraticPrimePowerPairPhaseRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerPairPhaseRow 0).comp
      (second.fanout targetGramRow)
  let qx : Program _ P.K packetInput (E P) :=
    (selectFramedListGetD (E P) 0).comp
      (first.fanout phases)
  let qy : Program _ P.K packetInput (E P) :=
    (selectFramedListGetD (E P) 0).comp
      (second.fanout phases)
  let firstPolarRow : Program _ (List P.K)
      packetInput (EL P) :=
    (selectFramedListGetD (EL P) []).comp
      (first.fanout polar)
  let secondPolarRow : Program _ (List P.K)
      packetInput (EL P) :=
    (selectFramedListGetD (EL P) []).comp
      (second.fanout polar)
  let targetPolarRow : Program _ (List P.K)
      packetInput (EL P) :=
    (selectFramedListGetD (EL P) []).comp
      (index.fanout polar)
  let bxx : Program _ P.K packetInput (E P) :=
    (selectFramedListGetD (E P) 0).comp
      (first.fanout firstPolarRow)
  let byy : Program _ P.K packetInput (E P) :=
    (selectFramedListGetD (E P) 0).comp
      (second.fanout secondPolarRow)
  let bxy : Program _ P.K packetInput (E P) :=
    (selectFramedListGetD (E P) 0).comp
      (second.fanout firstPolarRow)
  let bvx : Program _ P.K packetInput (E P) :=
    (selectFramedListGetD (E P) 0).comp
      (first.fanout targetPolarRow)
  let bvy : Program _ P.K packetInput (E P) :=
    (selectFramedListGetD (E P) 0).comp
      (second.fanout targetPolarRow)
  let numeric : Program _
      ((ℕ × (ℕ × (ℕ × ℕ))) × ℕ)
      packetInput GramKeyEncoding :=
    (b.fanout (c.fanout (d0.fanout u))).fanout v0
  let fields : Program _
      ((P.K × (P.K × (P.K × P.K))) ×
        (P.K × (P.K × (P.K × P.K))))
      packetInput (FieldsEncoding P) :=
    (qx.fanout (qy.fanout (qv.fanout bxx))).fanout
      (byy.fanout (bxy.fanout (bvx.fanout bvy)))
  exact numeric.fanout fields

/-- The pair packet program computes the updated packet after a pair pivot. -/
@[simp] theorem Presentation.quadraticPairPhysicalPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (first second : ℕ)
    (gram : List (List ℕ))
    (phases : List P.K) (polar : List (List P.K))
    (index : ℕ) (qv : P.K) :
    P.quadraticPairPhysicalPacketProgram.run
      (((first, second), (gram, (phases, polar))),
        (index, qv)) =
      quadraticPairPhysicalPacket
        first second gram phases polar index qv := by
  simp [Presentation.quadraticPairPhysicalPacketProgram,
    quadraticPairPhysicalPacket]

/-- All packets read from the physical tables, with the two selected
coordinates deleted before the field-value map. -/
def quadraticPairPhysicalPackets
    {K : Type*} [Zero K]
    (first second : ℕ)
    (gram : List (List ℕ))
    (phases : List K) (polar : List (List K)) :
    List (PairPacket K) :=
  eraseTwo
    (phases.mapIdx fun index qv =>
      quadraticPairPhysicalPacket
        first second gram phases polar index qv)
    first second

/-- A pair pivot removes two packets. -/
theorem quadraticPairPhysicalPackets_length
    {K : Type*} [Zero K]
    (first second : ℕ)
    (gram : List (List ℕ))
    (phases : List K) (polar : List (List K))
    (hfirst : first < phases.length)
    (hsecond : second < phases.length)
    (hdistinct : first ≠ second) :
    (quadraticPairPhysicalPackets
      first second gram phases polar).length =
        phases.length - 2 := by
  unfold quadraticPairPhysicalPackets
  rw [length_eraseTwo]
  · simp
  · simpa using hfirst
  · simpa using hsecond
  · exact hdistinct

/-- The complete paid pair-phase row, with both selected generators
removed in their original order. -/
noncomputable def Presentation.quadraticPairPhysicalPhaseRowProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program
      ((ℕ × ℕ) ×
        (List (List ℕ) ×
          (List P.K × List (List P.K))))
      (List P.K) (SourceEncoding P) (EL P) := by
  let source := SourceEncoding P
  let indices : Program _ (ℕ × ℕ)
      source PairEncoding_presentedQuadraticPrimePowerPairPhaseRow :=
    projectFirst PairEncoding_presentedQuadraticPrimePowerPairPhaseRow (SourceDataEncoding P)
  let sourceData : Program _
      (List (List ℕ) ×
        (List P.K × List (List P.K)))
      source (SourceDataEncoding P) :=
    projectSecond PairEncoding_presentedQuadraticPrimePowerPairPhaseRow (SourceDataEncoding P)
  let phasePolar : Program _
      (List P.K × List (List P.K))
      source (prodBitEncoding (EL P) (ELL P)) :=
    (projectSecond NLL_presentedQuadraticPrimePowerPairPhaseRow
      (prodBitEncoding (EL P) (ELL P))).comp
        sourceData
  let phases : Program _ (List P.K)
      source (EL P) :=
    (projectFirst (EL P) (ELL P)).comp phasePolar
  let indexed : Program _ (List (ℕ × P.K))
      source (listBitEncoding (IndexedPhaseEncoding P)) :=
    (enumerateFramedList (E P)).comp phases
  let packets : Program _
      (List (((ℕ × (ℕ × (ℕ × ℕ))) × ℕ) ×
        ((P.K × (P.K × (P.K × P.K))) ×
          (P.K × (P.K × (P.K × P.K))))))
      source (listBitEncoding (PacketEncoding P)) :=
    (retainedWordRow
      P.quadraticPairPhysicalPacketProgram).comp
        ((Program.identity source).fanout indexed)
  let kept : Program _
      (List (((ℕ × (ℕ × (ℕ × ℕ))) × ℕ) ×
        ((P.K × (P.K × (P.K × P.K))) ×
          (P.K × (P.K × (P.K × P.K))))))
      source (listBitEncoding (PacketEncoding P)) :=
    (eraseTwoFramedList (PacketEncoding P)).comp
      (indices.fanout packets)
  exact (mapFramedList
    (P.quadraticPairSchurPhaseFromGramProgram
      p a hp ha)).comp kept

/-- The pair phase row program computes the phase row. -/
@[simp] theorem Presentation.quadraticPairPhysicalPhaseRowProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (first second : ℕ)
    (gram : List (List ℕ))
    (phases : List P.K) (polar : List (List P.K)) :
    (P.quadraticPairPhysicalPhaseRowProgram
      p a hp ha).run
        ((first, second),
          (gram, (phases, polar))) =
      (quadraticPairPhysicalPackets
        first second gram phases polar).map
          (P.quadraticPairSchurPhaseFromGramProgram
            p a hp ha).run := by
  simp [Presentation.quadraticPairPhysicalPhaseRowProgram,
    quadraticPairPhysicalPackets,
    List.mapIdx_eq_ofFn, List.map_ofFn]
  congr 1

/-- For two distinct pivots in range, the pair phase row has two fewer entries than the phases. -/
theorem Presentation.quadraticPairPhysicalPhaseRowProgram_length
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (first second : ℕ)
    (gram : List (List ℕ))
    (phases : List P.K) (polar : List (List P.K))
    (hfirst : first < phases.length)
    (hsecond : second < phases.length)
    (hdistinct : first ≠ second) :
    ((P.quadraticPairPhysicalPhaseRowProgram
      p a hp ha).run
        ((first, second),
          (gram, (phases, polar)))).length =
      phases.length - 2 := by
  rw [P.quadraticPairPhysicalPhaseRowProgram_run,
    List.length_map]
  exact quadraticPairPhysicalPackets_length
    first second gram phases polar
      hfirst hsecond hdistinct

private theorem map_eraseTwo
    {α β : Type*} (f : α → β)
    (values : List α) (first second : ℕ) :
    (eraseTwo values first second).map f =
      eraseTwo (values.map f) first second := by
  simp [eraseTwo, List.eraseIdx_map]

/-- The printed physical pair row embeds to the exact quadratic
phase of every shifted surviving generator. This theorem isolates the
official source compiler obligation in its three table hypotheses. -/
theorem Presentation.quadraticPairPhysicalPhaseRowProgram_embeds
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    {L : AddSubgroup A} (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (width first second : ℕ)
    (gram : List (List ℕ))
    (phases : List P.K) (polar : List (List P.K))
    (generator : ℕ → L)
    (hgram : PrimePowerSquareGramWord (p ^ a)
      width gram)
    (hphases : phases.length = width)
    (hfirst : first < width) (hsecond : second < width)
    (hphaseRows : ∀ index (hindex : index < width),
      embedding phases[index] = phase (generator index))
    (hpolarRows : ∀ row column,
      row < width → column < width →
      embedding ((polar[row]?.getD [])[column]?.getD 0) =
        groupCopyPolarization L phase
          (generator row) (generator column)) :
    ((P.quadraticPairPhysicalPhaseRowProgram
      p a hp ha).run
        ((first, second),
          (gram, (phases, polar)))).map embedding =
      eraseTwo
        (phases.mapIdx fun index _ =>
          let shifts := primePowerPairSchurShiftValue
            p a hp ha
            ((gram[first]?.getD [])[first]?.getD 0)
            ((gram[first]?.getD [])[second]?.getD 0)
            ((gram[second]?.getD [])[second]?.getD 0)
            ((gram[index]?.getD [])[first]?.getD 0)
            ((gram[index]?.getD [])[second]?.getD 0)
          phase (generator index +
            shifts.1 • generator first +
            shifts.2 • generator second))
        first second := by
  have hgramValue (row column : ℕ)
      (hrow : row < width)
      (hcolumn : column < width) :
      ((gram[row]?.getD [])[column]?.getD 0) <
        p ^ a := by
    have hrowRows : row < gram.length := by
      rw [hgram.1]
      exact hrow
    have hdata := hgram.2 gram[row]
      (List.getElem_mem hrowRows)
    rw [List.getElem?_eq_getElem hrowRows]
    simp only [Option.getD_some]
    rw [List.getElem?_eq_getElem (by omega :
      column < gram[row].length)]
    exact hdata.2 gram[row][column]
      (List.getElem_mem (by omega :
        column < gram[row].length))
  have hphaseValue (index : ℕ)
      (hindex : index < width) :
      embedding (phases[index]?.getD 0) =
        phase (generator index) := by
    have hindexPhases : index < phases.length := by
      rw [hphases]
      exact hindex
    rw [List.getElem?_eq_getElem hindexPhases]
    exact hphaseRows index hindex
  let packetAt (index : ℕ) (qv : P.K) :=
    quadraticPairPhysicalPacket
      first second gram phases polar index qv
  have hpoint (index : ℕ)
      (hindex : index < width) :
      embedding
        ((P.quadraticPairSchurPhaseFromGramProgram
          p a hp ha).run
            (packetAt index phases[index])) =
      let shifts := primePowerPairSchurShiftValue
        p a hp ha
        ((gram[first]?.getD [])[first]?.getD 0)
        ((gram[first]?.getD [])[second]?.getD 0)
        ((gram[second]?.getD [])[second]?.getD 0)
        ((gram[index]?.getD [])[first]?.getD 0)
        ((gram[index]?.getD [])[second]?.getD 0)
      phase (generator index +
        shifts.1 • generator first +
        shifts.2 • generator second) := by
    have hindexPhases : index < phases.length := by
      rw [hphases]
      exact hindex
    have hqv : embedding phases[index] =
        phase (generator index) :=
      hphaseRows index hindex
    simpa [packetAt, quadraticPairPhysicalPacket] using
      P.quadraticPairSchurPhaseFromGramProgram_embeds
        phase hphase embedding p a hp ha
        ((gram[first]?.getD [])[first]?.getD 0)
        ((gram[first]?.getD [])[second]?.getD 0)
        ((gram[second]?.getD [])[second]?.getD 0)
        ((gram[index]?.getD [])[first]?.getD 0)
        ((gram[index]?.getD [])[second]?.getD 0)
        (hgramValue first first hfirst hfirst)
        (hgramValue first second hfirst hsecond)
        (hgramValue second second hsecond hsecond)
        (hgramValue index first hindex hfirst)
        (hgramValue index second hindex hsecond)
        (generator first) (generator second)
        (generator index)
        (phases[first]?.getD 0)
        (phases[second]?.getD 0)
        phases[index]
        ((polar[first]?.getD [])[first]?.getD 0)
        ((polar[second]?.getD [])[second]?.getD 0)
        ((polar[first]?.getD [])[second]?.getD 0)
        ((polar[index]?.getD [])[first]?.getD 0)
        ((polar[index]?.getD [])[second]?.getD 0)
        (hphaseValue first hfirst)
        (hphaseValue second hsecond)
        hqv
        (hpolarRows first first hfirst hfirst)
        (hpolarRows second second hsecond hsecond)
        (hpolarRows first second hfirst hsecond)
        (hpolarRows index first hindex hfirst)
        (hpolarRows index second hindex hsecond)
  calc
    ((P.quadraticPairPhysicalPhaseRowProgram
      p a hp ha).run
        ((first, second),
          (gram, (phases, polar)))).map embedding =
      eraseTwo
        (phases.mapIdx fun index qv =>
          embedding
            ((P.quadraticPairSchurPhaseFromGramProgram
              p a hp ha).run
                (packetAt index qv)))
        first second := by
          rw [P.quadraticPairPhysicalPhaseRowProgram_run,
            List.map_map]
          change List.map
            (fun packet => embedding
              ((P.quadraticPairSchurPhaseFromGramProgram
                p a hp ha).run packet))
            (quadraticPairPhysicalPackets
              first second gram phases polar) = _
          rw [quadraticPairPhysicalPackets,
            map_eraseTwo]
          simp [List.mapIdx_eq_ofFn, List.map_ofFn,
            packetAt, Function.comp_def]
    _ = _ := by
      congr 1
      rw [List.mapIdx_eq_ofFn, List.mapIdx_eq_ofFn]
      apply List.ofFn_inj.mpr
      funext index
      exact hpoint index.val
        (by simpa [hphases] using index.isLt)

end SymPlGH.Statement
