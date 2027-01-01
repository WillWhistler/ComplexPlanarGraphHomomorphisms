module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicSourcePacket
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimarySourceStateSeed
public import SymPlGH.Bridge.Presented.PresentedGroupCopyPrimarySourcePacket
public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithDescendedPrimaryData
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimaryScalarFieldRows
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Paid primary projection of a generic fixed-cyclic source

The physical Smith field table is projected to one construction-time
prime-power factor by the same scalar projection as the group-copy
evaluator. A root lookup guards every projected Gram entry. The
semantic theorem below connects an accepted physical packet to a
`PrimePowerSourceState` on the radical-quotient primary component,
given an explicit quadratic source interpretation of the table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith

abbrev NLL_presentedQuadraticFixedCyclicPrimarySource := listBitEncoding
  (listBitEncoding natBitEncoding)
noncomputable abbrev FieldRow_presentedQuadraticFixedCyclicPrimarySource {d : ℕ}
    (P : Presentation d) := listBitEncoding P.bitEncoding
noncomputable abbrev FieldRows_presentedQuadraticFixedCyclicPrimarySource {d : ℕ}
    (P : Presentation d) := listBitEncoding (FieldRow_presentedQuadraticFixedCyclicPrimarySource P)
noncomputable abbrev PresentedQuadraticFixedCyclicPrimarySource.PhaseTable {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (FieldRows_presentedQuadraticFixedCyclicPrimarySource P) (FieldRow_presentedQuadraticFixedCyclicPrimarySource P)
open PresentedQuadraticFixedCyclicPrimarySource
noncomputable abbrev PresentedQuadraticFixedCyclicPrimarySource.PrimaryPacket {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (FieldRow_presentedQuadraticFixedCyclicPrimarySource P) (optionBitEncoding NLL_presentedQuadraticFixedCyclicPrimarySource)

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K]
  (modulus : ℕ) (hpositive : 0 < modulus)
  (p : modulus.primeFactors) (root : P.K)

/-- One paid primary packet from the generic source field table.
The outer option is Smith infeasibility; the inner option is a failed
root lookup on the projected Gram. -/
noncomputable def fixedCyclicQuadraticPrimaryNumericPacketProgram :
    Program (FixedCyclicQuadraticNetworkWord P)
      (Option (CosetWord ×
        (List P.K × Option (List (List ℕ)))))
      (fixedCyclicQuadraticNetworkEncoding P)
      (optionBitEncoding
        (prodBitEncoding cosetEncoding (PrimaryPacket P))) := by
  let scalar :=
    fixedExponentPrimaryProjectionScalar
      modulus hpositive p
  let primaryModulus :=
    p.val ^ modulus.factorization p.val
  let primaryRoot := root ^ (modulus / primaryModulus)
  let project : Program
      (List (List P.K) × List P.K)
      (List P.K × Option (List (List ℕ)))
      (PhaseTable P) (PrimaryPacket P) :=
    (P.primaryScalarNumericTableProgram scalar
      primaryModulus primaryRoot).comp
        (swapProduct (FieldRows_presentedQuadraticFixedCyclicPrimarySource P) (FieldRow_presentedQuadraticFixedCyclicPrimarySource P))
  let I := prodBitEncoding cosetEncoding (PhaseTable P)
  let coset : Program _ CosetWord I cosetEncoding :=
    projectFirst cosetEncoding (PhaseTable P)
  let table : Program _ (List (List P.K) × List P.K)
      I (PhaseTable P) :=
    projectSecond cosetEncoding (PhaseTable P)
  let client : Program _
      (CosetWord × (List P.K × Option (List (List ℕ))))
      I (prodBitEncoding cosetEncoding (PrimaryPacket P)) :=
    coset.fanout (project.comp table)
  exact (mapOptionProgram client
    ((0, ([], [])), ([], []))).comp
      (fixedCyclicQuadraticSmithFieldTableProgram P modulus
        hpositive)

/-- The primary numeric packet program runs the Smith field table program and, when it succeeds,
    replaces the scalar table by the primary scalar table for the `p`-primary part of the modulus. -/
@[simp] theorem fixedCyclicQuadraticPrimaryNumericPacketProgram_run
    (input : FixedCyclicQuadraticNetworkWord P) :
    (fixedCyclicQuadraticPrimaryNumericPacketProgram
      P modulus hpositive p root).run input =
      ((fixedCyclicQuadraticSmithFieldTableProgram P modulus
        hpositive).run input).map fun packet =>
          (packet.1,
            (P.primaryScalarNumericTableProgram
              (fixedExponentPrimaryProjectionScalar
                modulus hpositive p)
              (p.val ^ modulus.factorization p.val)
              (root ^ (modulus /
                (p.val ^ modulus.factorization p.val)))).run
                (packet.2.2, packet.2.1)) := by
  change
    (mapOptionProgram
      ((projectFirst cosetEncoding (PhaseTable P)).fanout
        (((P.primaryScalarNumericTableProgram
            (fixedExponentPrimaryProjectionScalar
              modulus hpositive p)
            (p.val ^ modulus.factorization p.val)
            (root ^ (modulus /
              (p.val ^ modulus.factorization p.val)))).comp
              (swapProduct (FieldRows_presentedQuadraticFixedCyclicPrimarySource P) (FieldRow_presentedQuadraticFixedCyclicPrimarySource P))).comp
                (projectSecond cosetEncoding (PhaseTable P))))
      ((0, ([], [])), ([], []))).run
        ((fixedCyclicQuadraticSmithFieldTableProgram P modulus
          hpositive).run input) = _
  rw [mapOptionProgram_run]
  cases (fixedCyclicQuadraticSmithFieldTableProgram
    P modulus hpositive).run input with
  | none => rfl
  | some packet =>
      rcases packet with ⟨coset, ⟨rows, phases⟩⟩
      rfl

/-- A generic source whose printed Smith table is the normalized
phase and polarization table of a surjective quotient word has one
physical, nondegenerate primary source state. The paid packet uses
the same numeric and phase rows, without replacing redundant Smith
generators or postulating a block decomposition. -/
theorem fixedCyclicQuadraticPrimaryNumericPacket_sourceState
    {X : Type*} [AddCommGroup X]
    (L : AddSubgroup X)
    (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (qbar : L ⧸ hphase.radical → Circle)
    (hbarzero : qbar 0 = 1)
    (hbarleft : ∀ x y z,
      groupPolar qbar (x + y) z =
        groupPolar qbar x z * groupPolar qbar y z)
    (hbarright : ∀ x y z,
      groupPolar qbar x (y + z) =
        groupPolar qbar x y * groupPolar qbar x z)
    (hdesc : ∀ x : L,
      qbar ((QuotientAddGroup.mk' hphase.radical) x) =
        groupCopyCirclePhase hphase.norm_one x)
    (embedding : P.K →+* ℂ)
    (hroot : IsPrimitiveRoot root modulus)
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord)
    (polar : List (List P.K)) (phases : List P.K)
    (hfield :
      (fixedCyclicQuadraticSmithFieldTableProgram P modulus
        hpositive).run input =
          some (coset, (polar, phases)))
    (word : (Fin coset.2.2.length → ZMod modulus) →+ L)
    (hsurj : Function.Surjective word)
    (hdetect : ∀ v :
      AddCommGroup.primaryComponent
        (L ⧸ hphase.radical) p.val,
        (∀ w : AddCommGroup.primaryComponent
          (L ⧸ hphase.radical) p.val,
          groupPolar qbar v.val w.val = 1) → v = 0)
    (q : Fin coset.2.2.length → P.K)
    (b : Fin coset.2.2.length →
      Fin coset.2.2.length → P.K)
    (hphases : phases = List.ofFn q)
    (hpolar : polar = List.ofFn fun i => List.ofFn (b i))
    (hq : ∀ i,
      embedding (q i) =
        phase (word
          (groupCopyCyclicUnit modulus coset.2.2.length i)))
    (hb : ∀ i j,
      embedding (b i j) =
        groupCopyPolarization L phase
          (word (groupCopyCyclicUnit
            modulus coset.2.2.length i))
          (word (groupCopyCyclicUnit
            modulus coset.2.2.length j))) :
    let B := AddCommGroup.primaryComponent
      (L ⧸ hphase.radical) p.val
    let phasePrimary : B → ℂ := fun x => (qbar x.val : ℂ)
    ∃ numeric : List (List ℕ),
      ∃ state : PrimePowerSourceState P embedding p.val
          (modulus.factorization p.val)
          coset.2.2.length phasePrimary,
        (fixedCyclicQuadraticPrimaryNumericPacketProgram
          P modulus hpositive p root).run input =
          some (coset, (state.phases, some state.rows)) ∧
        state.rows = numeric ∧
        state.root =
          root ^ (modulus /
            (p.val ^ modulus.factorization p.val)) := by
  obtain ⟨numeric, state, hnumeric,
      hrows, hstatePhases, hstateRoot⟩ :=
    Presentation.exists_primary_source_state_of_subgroup_table
      P L phase hphase qbar hbarzero hbarleft hbarright
      hdesc embedding modulus hpositive root hroot
      coset.2.2.length word hsurj p hdetect
      q b hq hb
  refine ⟨numeric, state, ?_, hrows, hstateRoot⟩
  rw [fixedCyclicQuadraticPrimaryNumericPacketProgram_run,
    hfield]
  simp only [Option.map_some]
  rw [hphases, hpolar, hnumeric,
    ← hrows, ← hstatePhases]

/-- Total primary-state printer. It keeps the projected physical
rows and phase list on acceptance, and emits empty lists if either
the affine Smith solve or a root lookup is rejected. -/
noncomputable def fixedCyclicQuadraticPrimaryStateProgram :
    Program (FixedCyclicQuadraticNetworkWord P)
      (List (List ℕ) × List P.K)
      (fixedCyclicQuadraticNetworkEncoding P)
      (prodBitEncoding NLL_presentedQuadraticFixedCyclicPrimarySource (FieldRow_presentedQuadraticFixedCyclicPrimarySource P)) := by
  let packetEncoding :=
    prodBitEncoding cosetEncoding (PrimaryPacket P)
  let present : Program _ (List P.K × Option (List (List ℕ)))
      packetEncoding (PrimaryPacket P) :=
    projectSecond cosetEncoding (PrimaryPacket P)
  let phases : Program _ (List P.K)
      (PrimaryPacket P) (FieldRow_presentedQuadraticFixedCyclicPrimarySource P) :=
    projectFirst (FieldRow_presentedQuadraticFixedCyclicPrimarySource P) (optionBitEncoding NLL_presentedQuadraticFixedCyclicPrimarySource)
  let rows : Program _ (List (List ℕ))
      (PrimaryPacket P) NLL_presentedQuadraticFixedCyclicPrimarySource :=
    (optionGetD NLL_presentedQuadraticFixedCyclicPrimarySource []).comp
      (projectSecond (FieldRow_presentedQuadraticFixedCyclicPrimarySource P) (optionBitEncoding NLL_presentedQuadraticFixedCyclicPrimarySource))
  let client : Program _ (List (List ℕ) × List P.K)
      packetEncoding (prodBitEncoding NLL_presentedQuadraticFixedCyclicPrimarySource (FieldRow_presentedQuadraticFixedCyclicPrimarySource P)) :=
    (rows.fanout phases).comp present
  exact (optionGetD
    (prodBitEncoding NLL_presentedQuadraticFixedCyclicPrimarySource (FieldRow_presentedQuadraticFixedCyclicPrimarySource P)) ([], [])).comp
      ((mapOptionProgram client
        ((0, ([], [])), ([], none))).comp
          (fixedCyclicQuadraticPrimaryNumericPacketProgram
            P modulus hpositive p root))

/-- The primary state program computes the primary state. -/
@[simp] theorem fixedCyclicQuadraticPrimaryStateProgram_run
    (input : FixedCyclicQuadraticNetworkWord P) :
    (fixedCyclicQuadraticPrimaryStateProgram P modulus
      hpositive p root).run input =
      (((fixedCyclicQuadraticPrimaryNumericPacketProgram
        P modulus hpositive p root).run input).map
          fun packet =>
            (packet.2.2.getD [], packet.2.1)).getD ([], []) := by
  change
    (optionGetD (prodBitEncoding NLL_presentedQuadraticFixedCyclicPrimarySource (FieldRow_presentedQuadraticFixedCyclicPrimarySource P))
      ([], [])).run
      ((mapOptionProgram
        (((((optionGetD NLL_presentedQuadraticFixedCyclicPrimarySource []).comp
            (projectSecond (FieldRow_presentedQuadraticFixedCyclicPrimarySource P)
              (optionBitEncoding NLL_presentedQuadraticFixedCyclicPrimarySource))).fanout
              (projectFirst (FieldRow_presentedQuadraticFixedCyclicPrimarySource P)
                (optionBitEncoding NLL_presentedQuadraticFixedCyclicPrimarySource))).comp
                  (projectSecond cosetEncoding
                    (PrimaryPacket P))))
        ((0, ([], [])), ([], none))).run
          ((fixedCyclicQuadraticPrimaryNumericPacketProgram
            P modulus hpositive p root).run input)) = _
  rw [optionGetD_run, mapOptionProgram_run]
  cases (fixedCyclicQuadraticPrimaryNumericPacketProgram
    P modulus hpositive p root).run input with
  | none => rfl
  | some packet =>
      rcases packet with ⟨coset, ⟨phases, rows⟩⟩
      rfl

/-- Every field of this generic packet is a source-paid program.
Its semantic correctness requires the phase-table,
radical-quotient and global factorization hypotheses. -/
noncomputable def fixedCyclicQuadraticSourcePacket :
    FixedGroupQuadraticPacket P
      (FixedCyclicQuadraticNetworkWord P)
      (fixedCyclicQuadraticNetworkEncoding P) modulus :=
  fixedCyclicQuadraticPartialPacket P modulus hpositive root
    (fun p => fixedCyclicQuadraticPrimaryStateProgram
      P modulus hpositive p root)

/-- If the primary packet program returns a coset with phases and accepted rows, the primary state
    of the source packet at that prime is the pair of those rows and phases. -/
theorem fixedCyclicQuadraticSourcePacket_primaryAccepted
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord) (phases : List P.K)
    (rows : List (List ℕ))
    (hpacket :
      (fixedCyclicQuadraticPrimaryNumericPacketProgram
        P modulus hpositive p root).run input =
          some (coset, (phases, some rows))) :
    ((fixedCyclicQuadraticSourcePacket P modulus hpositive
      root).primaryState p).run input = (rows, phases) := by
  change (fixedCyclicQuadraticPrimaryStateProgram P modulus
    hpositive p root).run input = (rows, phases)
  rw [fixedCyclicQuadraticPrimaryStateProgram_run, hpacket]
  rfl

end SymPlGH.Bridge
