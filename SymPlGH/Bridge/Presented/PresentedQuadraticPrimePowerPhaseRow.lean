module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPhaseUpdate
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.IndexRemovalTwo

/-!
# Source-paid cyclic Schur generator-phase row

This program reads a square numeric Gram word, a list of normalized
generator phases, and a square field-valued polarization word. It
builds the pivot control and one packet per surviving generator,
then applies the exact field phase update. All list selections and
erases use standard-TM2 framed-word programs.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Core
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerPhaseRow := natBitEncoding
abbrev NL_presentedQuadraticPrimePowerPhaseRow := listBitEncoding N_presentedQuadraticPrimePowerPhaseRow
abbrev NLL_presentedQuadraticPrimePowerPhaseRow := listBitEncoding NL_presentedQuadraticPrimePowerPhaseRow
noncomputable abbrev PresentedQuadraticPrimePowerPhaseRow.E {d : ℕ} (P : Presentation d) :=
  P.bitEncoding
open PresentedQuadraticPrimePowerPhaseRow
noncomputable abbrev PresentedQuadraticPrimePowerPhaseRow.EL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev PresentedQuadraticPrimePowerPhaseRow.ELL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerPhaseRow.Packet {d : ℕ} (P : Presentation d) :=
  prodBitEncoding N_presentedQuadraticPrimePowerPhaseRow (prodBitEncoding (E P) (E P))
noncomputable abbrev Packets {d : ℕ} (P : Presentation d) :=
  listBitEncoding (Packet P)
noncomputable abbrev PresentedQuadraticPrimePowerPhaseRow.Context {d : ℕ} (P : Presentation d) :=
  prodBitEncoding N_presentedQuadraticPrimePowerPhaseRow (prodBitEncoding NLL_presentedQuadraticPrimePowerPhaseRow (ELL P))
noncomputable abbrev IndexedPhase {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding N_presentedQuadraticPrimePowerPhaseRow (E P)
noncomputable abbrev IndexedPhases {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (IndexedPhase P)
noncomputable abbrev PresentedQuadraticPrimePowerPhaseRow.PacketInput {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (Context P) (IndexedPhase P)
noncomputable abbrev PresentedQuadraticPrimePowerPhaseRow.SourceEncoding {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding N_presentedQuadraticPrimePowerPhaseRow
    (prodBitEncoding NLL_presentedQuadraticPrimePowerPhaseRow
      (prodBitEncoding (EL P) (ELL P)))
noncomputable abbrev Control_presentedQuadraticPrimePowerPhaseRow {d : ℕ} (P : Presentation d) :=
  prodBitEncoding N_presentedQuadraticPrimePowerPhaseRow (prodBitEncoding (E P) (E P))

/-- Read one surviving generator's cross Gram residue, phase and
cross-polarization directly from its physically enumerated index. -/
noncomputable def Presentation.quadraticSchurPhysicalPacketProgram
    {d : ℕ} (P : Presentation d) :
    Program
      ((ℕ × (List (List ℕ) × List (List P.K))) ×
        (ℕ × P.K))
      (ℕ × (P.K × P.K))
      (PacketInput P) (Packet P) := by
  let context : Program _ (ℕ ×
      (List (List ℕ) × List (List P.K)))
      (PacketInput P) (Context P) :=
    projectFirst (Context P) (IndexedPhase P)
  let pivot : Program _ ℕ (PacketInput P) N_presentedQuadraticPrimePowerPhaseRow :=
    (projectFirst N_presentedQuadraticPrimePowerPhaseRow (prodBitEncoding NLL_presentedQuadraticPrimePowerPhaseRow (ELL P))).comp
      context
  let matrices : Program _
      (List (List ℕ) × List (List P.K))
      (PacketInput P) (prodBitEncoding NLL_presentedQuadraticPrimePowerPhaseRow (ELL P)) :=
    (projectSecond N_presentedQuadraticPrimePowerPhaseRow (prodBitEncoding NLL_presentedQuadraticPrimePowerPhaseRow (ELL P))).comp
      context
  let gram : Program _ (List (List ℕ))
      (PacketInput P) NLL_presentedQuadraticPrimePowerPhaseRow :=
    (projectFirst NLL_presentedQuadraticPrimePowerPhaseRow (ELL P)).comp matrices
  let polar : Program _ (List (List P.K))
      (PacketInput P) (ELL P) :=
    (projectSecond NLL_presentedQuadraticPrimePowerPhaseRow (ELL P)).comp matrices
  let indexed : Program _ (ℕ × P.K)
      (PacketInput P) (IndexedPhase P) :=
    projectSecond (Context P) (IndexedPhase P)
  let index : Program _ ℕ (PacketInput P) N_presentedQuadraticPrimePowerPhaseRow :=
    (projectFirst N_presentedQuadraticPrimePowerPhaseRow (E P)).comp indexed
  let qy : Program _ P.K (PacketInput P) (E P) :=
    (projectSecond N_presentedQuadraticPrimePowerPhaseRow (E P)).comp indexed
  let gramRow : Program _ (List ℕ)
      (PacketInput P) NL_presentedQuadraticPrimePowerPhaseRow :=
    (selectFramedListGetD NL_presentedQuadraticPrimePowerPhaseRow []).comp
      (index.fanout gram)
  let c : Program _ ℕ (PacketInput P) N_presentedQuadraticPrimePowerPhaseRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerPhaseRow 0).comp
      (pivot.fanout gramRow)
  let polarRow : Program _ (List P.K)
      (PacketInput P) (EL P) :=
    (selectFramedListGetD (EL P) []).comp
      (index.fanout polar)
  let byx : Program _ P.K (PacketInput P) (E P) :=
    (selectFramedListGetD (E P) 0).comp
      (pivot.fanout polarRow)
  exact c.fanout (qy.fanout byx)

/-- The Schur packet program computes the updated packet after a pivot. -/
@[simp] theorem Presentation.quadraticSchurPhysicalPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (pivot : ℕ) (gram : List (List ℕ))
    (polar : List (List P.K))
    (index : ℕ) (qy : P.K) :
    P.quadraticSchurPhysicalPacketProgram.run
        ((pivot, (gram, polar)), (index, qy)) =
      (((gram[index]?.getD [])[pivot]?.getD 0),
        (qy, ((polar[index]?.getD [])[pivot]?.getD 0))) := by
  simp [Presentation.quadraticSchurPhysicalPacketProgram]

/-- The mathematical packet list read from the three physical input
tables, omitting the selected generator in its original order. -/
def quadraticSchurPhysicalPackets
    {K : Type*} [Zero K]
    (pivot : ℕ) (gram : List (List ℕ))
    (phases : List K) (polar : List (List K)) :
    List (ℕ × (K × K)) :=
  let packets := phases.mapIdx fun index qy =>
    (((gram[index]?.getD [])[pivot]?.getD 0),
      (qy, ((polar[index]?.getD [])[pivot]?.getD 0)))
  packets.eraseIdx pivot

/-- A pivot removes one packet. -/
theorem quadraticSchurPhysicalPackets_length
    {K : Type*} [Zero K]
    (pivot : ℕ) (gram : List (List ℕ))
    (phases : List K) (polar : List (List K))
    (hpivot : pivot < phases.length) :
    (quadraticSchurPhysicalPackets
      pivot gram phases polar).length =
        phases.length - 1 := by
  simp [quadraticSchurPhysicalPackets,
    List.length_eraseIdx_of_lt, hpivot]

/-- Complete paid phase-row update from physically framed source
tables. The selected pivot is removed from the output. -/
noncomputable def Presentation.quadraticSchurPhysicalPhaseRowProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program
      (ℕ × (List (List ℕ) ×
        (List P.K × List (List P.K))))
      (List P.K) (SourceEncoding P) (EL P) := by
  let source := SourceEncoding P
  let pivot : Program _ ℕ source N_presentedQuadraticPrimePowerPhaseRow :=
    projectFirst N_presentedQuadraticPrimePowerPhaseRow
      (prodBitEncoding NLL_presentedQuadraticPrimePowerPhaseRow
        (prodBitEncoding (EL P) (ELL P)))
  let data : Program _
      (List (List ℕ) × (List P.K × List (List P.K)))
      source (prodBitEncoding NLL_presentedQuadraticPrimePowerPhaseRow
        (prodBitEncoding (EL P) (ELL P))) :=
    projectSecond N_presentedQuadraticPrimePowerPhaseRow
      (prodBitEncoding NLL_presentedQuadraticPrimePowerPhaseRow
        (prodBitEncoding (EL P) (ELL P)))
  let gram : Program _ (List (List ℕ)) source NLL_presentedQuadraticPrimePowerPhaseRow :=
    (projectFirst NLL_presentedQuadraticPrimePowerPhaseRow
      (prodBitEncoding (EL P) (ELL P))).comp data
  let phasesAndPolar : Program _
      (List P.K × List (List P.K))
      source (prodBitEncoding (EL P) (ELL P)) :=
    (projectSecond NLL_presentedQuadraticPrimePowerPhaseRow
      (prodBitEncoding (EL P) (ELL P))).comp data
  let phases : Program _ (List P.K) source (EL P) :=
    (projectFirst (EL P) (ELL P)).comp phasesAndPolar
  let polar : Program _ (List (List P.K))
      source (ELL P) :=
    (projectSecond (EL P) (ELL P)).comp phasesAndPolar
  let pivotGramRow : Program _ (List ℕ) source NL_presentedQuadraticPrimePowerPhaseRow :=
    (selectFramedListGetD NL_presentedQuadraticPrimePowerPhaseRow []).comp
      (pivot.fanout gram)
  let b : Program _ ℕ source N_presentedQuadraticPrimePowerPhaseRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerPhaseRow 0).comp
      (pivot.fanout pivotGramRow)
  let qx : Program _ P.K source (E P) :=
    (selectFramedListGetD (E P) 0).comp
      (pivot.fanout phases)
  let pivotPolarRow : Program _ (List P.K)
      source (EL P) :=
    (selectFramedListGetD (EL P) []).comp
      (pivot.fanout polar)
  let bxx : Program _ P.K source (E P) :=
    (selectFramedListGetD (E P) 0).comp
      (pivot.fanout pivotPolarRow)
  let indexed : Program _ (List (ℕ × P.K))
      source (IndexedPhases P) :=
    (enumerateFramedList (E P)).comp phases
  let context : Program _
      (ℕ × (List (List ℕ) × List (List P.K)))
      source (Context P) :=
    pivot.fanout (gram.fanout polar)
  let allPackets : Program _
      (List (ℕ × (P.K × P.K)))
      source (Packets P) :=
    (retainedWordRow
      P.quadraticSchurPhysicalPacketProgram).comp
        (context.fanout indexed)
  let packets : Program _
      (List (ℕ × (P.K × P.K)))
      source (Packets P) :=
    (eraseFramedList (Packet P)).comp
      (pivot.fanout allPackets)
  let control : Program _ (ℕ × (P.K × P.K))
      source (Control_presentedQuadraticPrimePowerPhaseRow P) :=
    b.fanout (qx.fanout bxx)
  exact (P.quadraticSchurPhaseRowProgram p a hp ha).comp
    (control.fanout packets)

/-- The Schur phase row program computes the phase row. -/
@[simp] theorem Presentation.quadraticSchurPhysicalPhaseRowProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (pivot : ℕ) (gram : List (List ℕ))
    (phases : List P.K) (polar : List (List P.K)) :
    (P.quadraticSchurPhysicalPhaseRowProgram p a hp ha).run
        (pivot, (gram, (phases, polar))) =
      (P.quadraticSchurPhaseRowProgram p a hp ha).run
        ((((gram[pivot]?.getD [])[pivot]?.getD 0),
          (phases[pivot]?.getD 0,
            ((polar[pivot]?.getD [])[pivot]?.getD 0))),
          quadraticSchurPhysicalPackets pivot gram phases polar) := by
  have hclient :
      P.quadraticSchurPhysicalPacketProgram.run =
        fun input =>
          (((input.1.2.1[input.2.1]?.getD [])[input.1.1]?.getD 0),
            (input.2.2,
              ((input.1.2.2[input.2.1]?.getD [])[input.1.1]?.getD 0))) := by
    funext input
    rcases input with ⟨⟨pivot, gram, polar⟩, ⟨index, qy⟩⟩
    exact P.quadraticSchurPhysicalPacketProgram_run
      pivot gram polar index qy
  simp [Presentation.quadraticSchurPhysicalPhaseRowProgram,
    quadraticSchurPhysicalPackets, hclient]
  have hindexed :
      (phases.mapIdx fun index qy => (index, qy)).map
          (fun entry =>
            (((gram[entry.1]?.getD [])[pivot]?.getD 0),
              (entry.2,
                ((polar[entry.1]?.getD [])[pivot]?.getD 0)))) =
        phases.mapIdx fun index qy =>
          (((gram[index]?.getD [])[pivot]?.getD 0),
            (qy, ((polar[index]?.getD [])[pivot]?.getD 0))) := by
    simp [List.mapIdx_eq_ofFn, List.map_ofFn]
    funext index
    rfl
  rw [hindexed]

/-- For a pivot in range, the Schur phase row has one fewer entry than the phases. -/
theorem Presentation.quadraticSchurPhysicalPhaseRowProgram_length
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (pivot : ℕ) (gram : List (List ℕ))
    (phases : List P.K) (polar : List (List P.K))
    (hpivot : pivot < phases.length) :
    ((P.quadraticSchurPhysicalPhaseRowProgram p a hp ha).run
        (pivot, (gram, (phases, polar)))).length =
      phases.length - 1 := by
  rw [P.quadraticSchurPhysicalPhaseRowProgram_run,
    P.quadraticSchurPhaseRowProgram_run, List.length_map]
  exact quadraticSchurPhysicalPackets_length
    pivot gram phases polar hpivot

/-- The physical phase-row program embeds to the exact phase of each
shifted surviving generator. The assumptions identify the printed
phase and polarization tables with the semantic generator family. -/
theorem Presentation.quadraticSchurPhysicalPhaseRowProgram_embeds
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    {L : AddSubgroup A} (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (pivot : ℕ) (gram : List (List ℕ))
    (phases : List P.K) (polar : List (List P.K))
    (generator : ℕ → L)
    (hb : ((gram[pivot]?.getD [])[pivot]?.getD 0) < p ^ a)
    (hc : ∀ index, index < phases.length →
      ((gram[index]?.getD [])[pivot]?.getD 0) < p ^ a)
    (hqx : embedding (phases[pivot]?.getD 0) =
      phase (generator pivot))
    (hbxx : embedding
      ((polar[pivot]?.getD [])[pivot]?.getD 0) =
        groupCopyPolarization L phase
          (generator pivot) (generator pivot))
    (hphaseRows : ∀ index (hindex : index < phases.length),
      embedding phases[index] = phase (generator index))
    (hpolarRows : ∀ index, index < phases.length →
      embedding ((polar[index]?.getD [])[pivot]?.getD 0) =
        groupCopyPolarization L phase
          (generator index) (generator pivot)) :
    ((P.quadraticSchurPhysicalPhaseRowProgram p a hp ha).run
        (pivot, (gram, (phases, polar)))).map embedding =
      (phases.mapIdx fun index _ =>
        phase (generator index +
          primePowerSchurShiftValue p a hp ha
            ((gram[pivot]?.getD [])[pivot]?.getD 0)
            ((gram[index]?.getD [])[pivot]?.getD 0) •
              generator pivot)).eraseIdx pivot := by
  let b := ((gram[pivot]?.getD [])[pivot]?.getD 0)
  let qx := phases[pivot]?.getD 0
  let bxx := ((polar[pivot]?.getD [])[pivot]?.getD 0)
  let packetAt (index : ℕ) (qy : P.K) :=
    (((gram[index]?.getD [])[pivot]?.getD 0),
      (qy, ((polar[index]?.getD [])[pivot]?.getD 0)))
  have hpoint (index : ℕ) (hindex : index < phases.length) :
      embedding ((P.quadraticSchurPhasePacketProgram p a hp ha).run
        ((b, (qx, bxx)), packetAt index phases[index])) =
      phase (generator index +
        primePowerSchurShiftValue p a hp ha b
          ((gram[index]?.getD [])[pivot]?.getD 0) •
            generator pivot) := by
    rw [P.quadraticSchurPhasePacketProgram_run]
    exact P.quadraticSchurPhaseFromGramProgram_embeds
      phase hphase embedding p a hp ha b
        ((gram[index]?.getD [])[pivot]?.getD 0)
        hb (hc index hindex)
        (generator pivot) (generator index)
        qx phases[index] bxx
        ((polar[index]?.getD [])[pivot]?.getD 0)
        hqx (hphaseRows index hindex) hbxx
        (hpolarRows index hindex)
  have hmap :
      (phases.mapIdx packetAt).map
          (fun packet => embedding
            ((P.quadraticSchurPhasePacketProgram p a hp ha).run
              ((b, (qx, bxx)), packet))) =
        phases.mapIdx fun index qy =>
          embedding
            ((P.quadraticSchurPhasePacketProgram p a hp ha).run
              ((b, (qx, bxx)), packetAt index qy)) := by
    simp [List.mapIdx_eq_ofFn, List.map_ofFn]
    funext index
    rfl
  calc
    ((P.quadraticSchurPhysicalPhaseRowProgram p a hp ha).run
        (pivot, (gram, (phases, polar)))).map embedding =
      (phases.mapIdx fun index qy =>
        embedding
          ((P.quadraticSchurPhasePacketProgram p a hp ha).run
            ((b, (qx, bxx)), packetAt index qy))).eraseIdx
              pivot := by
                rw [P.quadraticSchurPhysicalPhaseRowProgram_run,
                  P.quadraticSchurPhaseRowProgram_run]
                simp only [List.map_map]
                change (List.map
                  (fun packet => embedding
                    ((P.quadraticSchurPhasePacketProgram
                      p a hp ha).run ((b, (qx, bxx)), packet)))
                  ((phases.mapIdx packetAt).eraseIdx pivot)) = _
                rw [← List.eraseIdx_map, hmap]
    _ = (phases.mapIdx fun index _ =>
        phase (generator index +
          primePowerSchurShiftValue p a hp ha b
            ((gram[index]?.getD [])[pivot]?.getD 0) •
              generator pivot)).eraseIdx pivot := by
      congr 1
      rw [List.mapIdx_eq_ofFn, List.mapIdx_eq_ofFn]
      apply List.ofFn_inj.mpr
      funext index
      exact hpoint index.val index.isLt

end SymPlGH.Statement
