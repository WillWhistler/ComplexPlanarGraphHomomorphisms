module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotTraceFoldProgram

/-!
# Canonical size bounds for printed Smith controls

Fixed-modulus clearing scalars are canonical residues. A successful
pivot prints at most one shear per suffix column and one swap.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDensePivotTraceSize := natBitEncoding
abbrev FiniteNetworkCyclicSmithDensePivotTraceSize.ControlEncoding :=
  prodBitEncoding (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotTraceSize N_finiteNetworkCyclicSmithDensePivotTraceSize) N_finiteNetworkCyclicSmithDensePivotTraceSize
open FiniteNetworkCyclicSmithDensePivotTraceSize
abbrev FiniteNetworkCyclicSmithDensePivotTraceSize.EntryEncoding :=
  prodBitEncoding boolBitEncoding ControlEncoding
abbrev FiniteNetworkCyclicSmithDensePivotTraceSize.TranscriptEncoding := listBitEncoding EntryEncoding
abbrev NL_finiteNetworkCyclicSmithDensePivotTraceSize := listBitEncoding N_finiteNetworkCyclicSmithDensePivotTraceSize
abbrev Row_finiteNetworkCyclicSmithDensePivotTraceSize := prodBitEncoding NL_finiteNetworkCyclicSmithDensePivotTraceSize N_finiteNetworkCyclicSmithDensePivotTraceSize
abbrev Rows_finiteNetworkCyclicSmithDensePivotTraceSize := listBitEncoding Row_finiteNetworkCyclicSmithDensePivotTraceSize
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotTraceSize.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotTraceSize
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotTraceSize.PairEncoding :=
  prodBitEncoding DenseEncoding cosetEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotTraceSize.StateEncoding :=
  prodBitEncoding N_finiteNetworkCyclicSmithDensePivotTraceSize PairEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotTraceSize.TraceEncoding :=
  prodBitEncoding StateEncoding TranscriptEncoding

private theorem stateAfter_cons'
    {State Entry : Type} (step : State × Entry → State)
    (initial : State) (entry : Entry) (remaining : List Entry) :
    TM2ThreadedListFold.stateAfter step initial
        (entry :: remaining) =
      TM2ThreadedListFold.stateAfter step
        (step (initial, entry)) remaining := rfl

def traceStepBudget (modulus width : ℕ) : ℕ :=
  2 * ((width + 1) *
    (8 * (N_finiteNetworkCyclicSmithDensePivotTraceSize.size modulus + N_finiteNetworkCyclicSmithDensePivotTraceSize.size width + 2) + 1) + 1)

private theorem naturalBitSize_le_succ (value : ℕ) :
    N_finiteNetworkCyclicSmithDensePivotTraceSize.size value ≤ value + 1 := by
  rw [natBitEncoding_size_eq_natSize]
  apply Nat.size_le.mpr
  calc
    value < 2 ^ value := Nat.lt_two_pow_self
    _ < 2 ^ (value + 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)

private theorem traceStepBudget_le
    (modulus width K S : ℕ)
    (hK : K = N_finiteNetworkCyclicSmithDensePivotTraceSize.size modulus + 2)
    (hwidth : width + 1 ≤ S)
    (hbits : N_finiteNetworkCyclicSmithDensePivotTraceSize.size width ≤ S)
    (hS : 1 ≤ S) :
    traceStepBudget modulus width ≤ 256 * K * S ^ 2 := by
  have hKpos : 1 ≤ K := by omega
  have hKS : K ≤ K * S := by
    simpa using Nat.mul_le_mul_left K hS
  have hSK : S ≤ K * S := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right S hKpos
  have hsum : N_finiteNetworkCyclicSmithDensePivotTraceSize.size modulus + N_finiteNetworkCyclicSmithDensePivotTraceSize.size width + 2 ≤
      4 * K * S := by
    nlinarith
  have hwidthS : width + 1 ≤ S := hwidth
  have hS2 : S ≤ S ^ 2 := by nlinarith
  have hKS2 : K * S ≤ K * S ^ 2 :=
    Nat.mul_le_mul_left K hS2
  dsimp only [traceStepBudget]
  nlinarith [Nat.mul_le_mul hwidthS
    (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hsum) 1),
    hKS2]

/-- The fixed-ring lookup scalar is always a canonical residue. -/
theorem primePowerClearScalar_lt
    (p exponent pivot entry : ℕ)
    (hpositive : 0 < p ^ exponent) :
    primePowerClearScalar p exponent pivot entry <
      p ^ exponent := by
  letI : NeZero (p ^ exponent) :=
    ⟨Nat.ne_of_gt hpositive⟩
  exact (-( ((entry / p ^ truncatedPVal p exponent pivot : ℕ) :
      ZMod (p ^ exponent)) *
      ((Nat.divMaxPow pivot p : ℕ) :
        ZMod (p ^ exponent))⁻¹)).val_lt

/-- The scalar of a column clearing step is a reduced residue. -/
theorem denseClearColumnAt_scalar_lt
    (p exponent source target : ℕ)
    (system : DenseSystemWord)
    (hpositive : 0 < p ^ exponent) :
    (denseClearColumnAt p exponent source target system).1 <
      p ^ exponent := by
  unfold denseClearColumnAt
  exact primePowerClearScalar_lt p exponent _ _ hpositive

/-- A printed successful sweep uses only canonical fixed-ring
scalars; the relocation swap records scalar zero. -/
theorem densePivotStepReplayProgram_scalar_lt
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hpositive : 0 < p ^ exponent) :
    ∀ entry ∈ (densePivotStepReplayProgram p exponent).run
      (start, system), entry.2.1.1 < p ^ exponent := by
  let relocated := (densePivotRelocateProgram p exponent).run
    (start, system)
  have hselection : relocated.1 =
      (densePivotSelectProgram p exponent).run
        (start, system) := by
    change ((densePivotRelocateProgram p exponent).run
      (start, system)).1 = _
    rw [densePivotRelocateProgram_run]
    rfl
  rw [densePivotStepReplayProgram_run]
  by_cases hfound : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent
  · rw [hselection, ite_eq_left hfound]
    have hshape := densePivotRelocateProgram_success_shape
      p exponent start system hfound
    dsimp only at hshape
    have hrelocatedValid := densePivotRelocateProgram_valid
      p exponent start system hvalid hfound
    obtain ⟨row, hrow, column, hcolumn, hentry,
        hrowActive, hcolumnActive, _, _, _⟩ :=
      densePivotSelectProgram_minimal p exponent start
        system hvalid hfound
    have hrowWidth := (hvalid.2 system.2[row]
      (List.getElem_mem hrow)).1
    have hcolumnWidth : column < system.1 := by
      rw [← hrowWidth]
      exact hcolumn
    have hstartWidth : start < system.1 :=
      lt_of_le_of_lt hcolumnActive hcolumnWidth
    have hstartRow : start < relocated.2.2.length := by
      rw [hshape.2]
      exact lt_of_le_of_lt hrowActive hrow
    have hstartColumn : start < relocated.2.1 := by
      rw [hshape.1]
      exact hstartWidth
    rw [densePivotColumnReplayProgram_run p exponent start
      relocated.2 hrelocatedValid hstartRow hstartColumn]
    intro control hcontrol
    rcases List.mem_append.mp hcontrol with hshear | hswap
    · simp only [List.mem_reverse] at hshear
      obtain ⟨target, _, rfl⟩ := List.mem_map.mp hshear
      exact denseClearColumnAt_scalar_lt p exponent start target
        relocated.2 hpositive
    · have heq := List.mem_singleton.mp hswap
      subst control
      exact hpositive
  · rw [hselection, ite_eq_right hfound]
    intro control hcontrol
    cases hcontrol

/-- The number of one-pivot controls is bounded by the physical
unary width, including the selected swap. -/
theorem densePivotColumnReplayProgram_length
    (p exponent start : ℕ) (system : DenseSystemWord) :
    ((densePivotColumnReplayProgram p exponent).run
      (start, system)).length =
      (denseSuffixColumnTargetsProgram.run
        (start, system.1)).length := by
  simp [densePivotColumnReplayProgram,
    retainedWordRow_run, reverseFramedList_run]

/-- The replay of one pivot step has at most one more entry than the system has columns. -/
theorem densePivotStepReplayProgram_length_le
    (p exponent start : ℕ)
    (system : DenseSystemWord) :
    ((densePivotStepReplayProgram p exponent).run
      (start, system)).length ≤ system.1 + 1 := by
  rw [densePivotStepReplayProgram_run]
  by_cases hfound :
      ((densePivotRelocateProgram p exponent).run
        (start, system)).1.1 < exponent
  · rw [ite_eq_left hfound, List.length_append]
    have hlen : ((densePivotColumnReplayProgram p exponent).run
        (start,
          ((densePivotRelocateProgram p exponent).run
            (start, system)).2)).length ≤
        ((densePivotRelocateProgram p exponent).run
          (start, system)).2.1 := by
      rw [densePivotColumnReplayProgram_length,
        denseSuffixColumnTargetsProgram_run]
      simp only [List.length_drop, List.length_range]
      omega
    have hselection : ((densePivotSelectProgram p exponent).run
        (start, system)).1 < exponent := by
      simpa only [densePivotRelocateProgram_run,
        densePivotRelocate] using hfound
    have hshape := densePivotRelocateProgram_success_shape
      p exponent start system hselection
    dsimp only at hshape
    rw [hshape.1] at hlen
    simpa using hlen
  · rw [ite_eq_right hfound]
    simp

/-- Every canonical replay control has an explicit bit bound from
the fixed modulus and the physical matrix width. -/
theorem canonicalDensePivotReplayEntry_size_le
    (modulus width : ℕ) (entry : DensePivotReplayEntry)
    (hscalar : entry.2.1.1 < modulus)
    (hsource : entry.2.1.2 < width)
    (htarget : entry.2.2 < width) :
    EntryEncoding.size entry ≤
      8 * (N_finiteNetworkCyclicSmithDensePivotTraceSize.size modulus + N_finiteNetworkCyclicSmithDensePivotTraceSize.size width + 2) := by
  have hs : N_finiteNetworkCyclicSmithDensePivotTraceSize.size entry.2.1.1 ≤ N_finiteNetworkCyclicSmithDensePivotTraceSize.size modulus :=
    natBitEncoding_size_mono (Nat.le_of_lt hscalar)
  have hf : N_finiteNetworkCyclicSmithDensePivotTraceSize.size entry.2.1.2 ≤ N_finiteNetworkCyclicSmithDensePivotTraceSize.size width :=
    natBitEncoding_size_mono (Nat.le_of_lt hsource)
  have ht : N_finiteNetworkCyclicSmithDensePivotTraceSize.size entry.2.2 ≤ N_finiteNetworkCyclicSmithDensePivotTraceSize.size width :=
    natBitEncoding_size_mono (Nat.le_of_lt htarget)
  simp only [EntryEncoding, ControlEncoding,
    prodBitEncoding_size, boolBitEncoding_size]
  omega

/-- One selected pivot's complete framed inverse list is
polynomially bounded by the source-paid unary width. -/
theorem densePivotStepReplayProgram_size_le
    (p exponent start : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hpositive : 0 < p ^ exponent) :
    TranscriptEncoding.size
      ((densePivotStepReplayProgram p exponent).run
        (start, system)) ≤
      2 * ((system.1 + 1) *
        (8 * (N_finiteNetworkCyclicSmithDensePivotTraceSize.size (p ^ exponent) +
          N_finiteNetworkCyclicSmithDensePivotTraceSize.size system.1 + 2) + 1) + 1) := by
  let entries := (densePivotStepReplayProgram p exponent).run
    (start, system)
  have hscalar := densePivotStepReplayProgram_scalar_lt
    p exponent start system hvalid hpositive
  have hcontrol := densePivotStepReplayProgram_entries_valid
    p exponent start system hvalid
  have hentry : ∀ entry ∈ entries,
      EntryEncoding.size entry ≤
        8 * (N_finiteNetworkCyclicSmithDensePivotTraceSize.size (p ^ exponent) +
          N_finiteNetworkCyclicSmithDensePivotTraceSize.size system.1 + 2) := by
    intro entry hmem
    exact canonicalDensePivotReplayEntry_size_le
      (p ^ exponent) system.1 entry (hscalar entry hmem)
        (hcontrol entry hmem).1
        (hcontrol entry hmem).2.1
  have hlist := listBitEncoding_size_le EntryEncoding entries
    (8 * (N_finiteNetworkCyclicSmithDensePivotTraceSize.size (p ^ exponent) +
      N_finiteNetworkCyclicSmithDensePivotTraceSize.size system.1 + 2)) hentry
  have hlength := densePivotStepReplayProgram_length_le
    p exponent start system
  dsimp only [entries] at hlist hlength ⊢
  exact hlist.trans (Nat.mul_le_mul_left 2
    (Nat.add_le_add_right
      (Nat.mul_le_mul_right
        (8 * (N_finiteNetworkCyclicSmithDensePivotTraceSize.size (p ^ exponent) +
          N_finiteNetworkCyclicSmithDensePivotTraceSize.size system.1 + 2) + 1) hlength) 1))

/-- The complete framed transcript grows by at most one uniform
width-dependent amount per scheduled pivot. -/
theorem densePivotTraceClient_transcript_size_le
    (p exponent : ℕ)
    (state : ℕ × (DenseSystemWord × CosetWord))
    (transcript : List DensePivotReplayEntry)
    (schedule : List ℕ)
    (hpositive : 0 < p ^ exponent)
    (hvalid : ∀ consumed remaining,
      schedule = consumed ++ remaining →
      DenseSystemValid (p ^ exponent)
        (TM2ThreadedListFold.stateAfter
          (densePivotFoldClientProgram p exponent).run
          state consumed).2.1)
    (hshape : ∀ consumed remaining,
      schedule = consumed ++ remaining →
      (TM2ThreadedListFold.stateAfter
        (densePivotFoldClientProgram p exponent).run
        state consumed).2.1.1 = state.2.1.1) :
    TranscriptEncoding.size
      (TM2ThreadedListFold.stateAfter
        (densePivotTraceClientProgram p exponent).run
        (state, transcript) schedule).2 ≤
      TranscriptEncoding.size transcript +
        schedule.length *
          traceStepBudget (p ^ exponent) state.2.1.1 := by
  induction schedule generalizing state transcript with
  | nil => simp [TM2ThreadedListFold.stateAfter]
  | cons index remaining ih =>
      let next := (densePivotFoldClientProgram p exponent).run
        (state, index)
      let entries := (densePivotStepReplayProgram p exponent).run
        (state.1, state.2.1)
      have hcurrentValid : DenseSystemValid (p ^ exponent)
          state.2.1 := by
        simpa only [TM2ThreadedListFold.stateAfter_nil]
          using hvalid [] (index :: remaining) (by rfl)
      have hnextShape : next.2.1.1 = state.2.1.1 := by
        simpa only [next, stateAfter_cons',
          TM2ThreadedListFold.stateAfter_nil]
          using hshape [index] remaining (by rfl)
      have hstep : TranscriptEncoding.size entries ≤
          traceStepBudget (p ^ exponent) state.2.1.1 :=
        densePivotStepReplayProgram_size_le p exponent state.1
          state.2.1 hcurrentValid hpositive
      have happend : TranscriptEncoding.size
          (entries ++ transcript) ≤
          TranscriptEncoding.size entries +
            TranscriptEncoding.size transcript := by
        have h := listBitEncoding_size_append EntryEncoding
          entries transcript
        change TranscriptEncoding.size (entries ++ transcript) + 2 =
          TranscriptEncoding.size entries +
            TranscriptEncoding.size transcript at h
        omega
      have htailValid : ∀ consumed rest,
          remaining = consumed ++ rest →
          DenseSystemValid (p ^ exponent)
            (TM2ThreadedListFold.stateAfter
              (densePivotFoldClientProgram p exponent).run
              next consumed).2.1 := by
        intro consumed rest hsplit
        have h := hvalid (index :: consumed) rest
          (by simp [hsplit])
        simpa only [stateAfter_cons'] using h
      have htailShape : ∀ consumed rest,
          remaining = consumed ++ rest →
          (TM2ThreadedListFold.stateAfter
            (densePivotFoldClientProgram p exponent).run
            next consumed).2.1.1 = next.2.1.1 := by
        intro consumed rest hsplit
        have h := hshape (index :: consumed) rest
          (by simp [hsplit])
        simpa only [stateAfter_cons', hnextShape] using h
      have hrec := ih next (entries ++ transcript)
        htailValid htailShape
      rw [hnextShape] at hrec
      have hrun : (densePivotTraceClientProgram p exponent).run
          ((state, transcript), index) =
          (next, entries ++ transcript) := by
        cases state with
        | mk start pair =>
          cases pair with
          | mk system coset =>
            exact densePivotTraceClientProgram_run p exponent
              start index system coset transcript
      rw [stateAfter_cons', hrun]
      dsimp only [List.length_cons]
      have hbudget : (remaining.length + 1) *
          traceStepBudget (p ^ exponent) state.2.1.1 =
          remaining.length *
            traceStepBudget (p ^ exponent) state.2.1.1 +
          traceStepBudget (p ^ exponent) state.2.1.1 := by
        ring
      rw [hbudget]
      omega

/-- A physical prefix of the generated rectangular schedule has
the checked canonical matrix width and row validity. -/
theorem densePivotFold_schedule_prefix_shape
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (consumed remaining : List ℕ)
    (hsplit : densePivotScheduleProgram.run system =
      consumed ++ remaining) :
    DenseSystemValid (p ^ exponent)
      (TM2ThreadedListFold.stateAfter
        (densePivotFoldClientProgram p exponent).run
        (0, (system, coset)) consumed).2.1 ∧
      (TM2ThreadedListFold.stateAfter
        (densePivotFoldClientProgram p exponent).run
        (0, (system, coset)) consumed).2.1.1 = system.1 := by
  have hrange : List.range (min system.1 system.2.length) =
      consumed ++ remaining := by
    simpa only [densePivotScheduleProgram_run] using hsplit
  have hlength : consumed.length ≤
      min system.1 system.2.length := by
    have h := congrArg List.length hrange
    simp only [List.length_range, List.length_append] at h
    omega
  have hconsumed : consumed = List.range consumed.length := by
    have htake := congrArg
      (fun entries : List ℕ => entries.take consumed.length) hrange
    simpa [List.take_range, hlength] using htake.symm
  have hstate := densePivotFoldState_invariants p exponent
    consumed.length system coset hp hexponent hvalid hcoset
      hwidth hlength
  dsimp only at hstate
  rw [hconsumed]
  exact ⟨hstate.2.1, hstate.2.2.2.1⟩

/-- All canonical trace prefixes have a bounded framed transcript;
the bound depends on the fixed modulus and original unary width. -/
theorem densePivotTrace_schedule_prefix_size
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (consumed remaining : List ℕ)
    (hsplit : densePivotScheduleProgram.run system =
      consumed ++ remaining) :
    TranscriptEncoding.size
      (TM2ThreadedListFold.stateAfter
        (densePivotTraceClientProgram p exponent).run
        ((0, (system, coset)), []) consumed).2 ≤
      2 + consumed.length *
        traceStepBudget (p ^ exponent) system.1 := by
  have hpositive : 0 < p ^ exponent :=
    pow_pos hp.pos _
  have hsize := densePivotTraceClient_transcript_size_le
    p exponent (0, (system, coset)) [] consumed hpositive
    (fun prior rest hprior =>
      (densePivotFold_schedule_prefix_shape p exponent
        system coset hp hexponent hvalid hcoset hwidth
        prior (rest ++ remaining) (by
          rw [hprior, List.append_assoc] at hsplit
          exact hsplit)).1)
    (fun prior rest hprior =>
      (densePivotFold_schedule_prefix_shape p exponent
        system coset hp hexponent hvalid hcoset hwidth
        prior (rest ++ remaining) (by
          rw [hprior, List.append_assoc] at hsplit
          exact hsplit)).2)
  simpa [listBitEncoding_size, listEncodingTokenCount] using hsize

/-- The source-generated polynomial cap covers every canonical
prefix, including the physically printed inverse transcript. -/
theorem densePivotTrace_prefix_sourceCap
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (consumed remaining : List ℕ)
    (hsplit : densePivotScheduleProgram.run system =
      consumed ++ remaining) :
    TraceEncoding.size
      (TM2ThreadedListFold.stateAfter
        (densePivotTraceClientProgram p exponent).run
        ((0, (system, coset)), []) consumed) ≤
      (densePivotTraceSourceCapProgram p exponent).run
        (system, coset) := by
  let S := PairEncoding.size (system, coset) + 1
  let K := N_finiteNetworkCyclicSmithDensePivotTraceSize.size (p ^ exponent) + 2
  let traced := TM2ThreadedListFold.stateAfter
    (densePivotTraceClientProgram p exponent).run
      ((0, (system, coset)), []) consumed
  have hS : 1 ≤ S := by dsimp only [S]; omega
  have hK : 1 ≤ K := by dsimp only [K]; omega
  have hwidthPaid : system.1 + 1 ≤ S := by
    have hunary := value_le_unaryNatBitEncoding_size system.1
    dsimp only [S, PairEncoding, DenseEncoding]
    simp only [prodBitEncoding_size,
      unaryNatBitEncoding_size] at *
    omega
  have hbits : N_finiteNetworkCyclicSmithDensePivotTraceSize.size system.1 ≤ S :=
    (naturalBitSize_le_succ system.1).trans hwidthPaid
  have hcount : consumed.length ≤ system.1 := by
    have hrange : List.range (min system.1 system.2.length) =
        consumed ++ remaining := by
      simpa only [densePivotScheduleProgram_run] using hsplit
    have h := congrArg List.length hrange
    simp only [List.length_range, List.length_append] at h
    omega
  have hbudget : traceStepBudget (p ^ exponent) system.1 ≤
      256 * K * S ^ 2 :=
    traceStepBudget_le (p ^ exponent) system.1 K S rfl
      hwidthPaid hbits hS
  have htrans := densePivotTrace_schedule_prefix_size
    p exponent system coset hp hexponent hvalid hcoset
      hwidth consumed remaining hsplit
  have htransbound : TranscriptEncoding.size traced.2 ≤
      2 + 256 * K * S ^ 3 := by
    have hmul := Nat.mul_le_mul hcount hbudget
    have hwidthle : system.1 ≤ S := by omega
    have hmul' := Nat.mul_le_mul_right
      (256 * K * S ^ 2) hwidthle
    dsimp only [traced] at htrans ⊢
    have hproduct : S * (256 * K * S ^ 2) =
        256 * K * S ^ 3 := by ring
    have hchain := hmul.trans hmul'
    rw [hproduct] at hchain
    exact htrans.trans (Nat.add_le_add_left hchain 2)
  have hproject := densePivotTraceClient_projection p exponent
    (0, (system, coset)) [] consumed
  have hold := densePivotFold_prefix_sourceCap
    p exponent system coset hp hexponent hvalid hcoset
      hwidth consumed remaining hsplit
  rw [densePivotFoldSourceCapProgram_run] at hold
  rw [← hproject] at hold
  have hinitial : StateEncoding.size
      (0, (system, coset)) + 1 ≤ 2 * S := by
    rw [prodBitEncoding_size]
    have hzero : N_finiteNetworkCyclicSmithDensePivotTraceSize.size 0 = 0 := rfl
    rw [hzero]
    dsimp only [S]
    omega
  have hstatebound : StateEncoding.size traced.1 ≤
      65536 * K * S ^ 3 := by
    have hpow := Nat.pow_le_pow_left hinitial 3
    have hmult := Nat.mul_le_mul_left (8192 * K) hpow
    have hfactor : 8192 * K * (2 * S) ^ 3 =
        65536 * K * S ^ 3 := by ring
    rw [hfactor] at hmult
    exact hold.trans hmult
  have hS3 : S ^ 3 ≤ S ^ 6 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpositiveProduct : 1 ≤ K * S ^ 3 := by
    nlinarith
  have hfinal : 2 * (65536 * K * S ^ 3) + 1 +
      (2 + 256 * K * S ^ 3) ≤
        1048576 * K * S ^ 6 := by
    have hpow := Nat.mul_le_mul_left (1048576 * K) hS3
    nlinarith
  have hcanonical : TraceEncoding.size traced ≤
      1048576 * K * S ^ 6 := by
    rw [prodBitEncoding_size]
    omega
  calc
    TraceEncoding.size traced ≤ 1048576 * K * S ^ 6 :=
      hcanonical
    _ = (densePivotTraceSourceCapProgram p exponent).run
        (system, coset) := by
      rw [densePivotTraceSourceCapProgram_run]

/-- The source-paid program runs the full trace fold on every
canonical prime-power matrix and same-width valid coset. -/
theorem densePivotTraceFoldProgram_run
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1) :
    (densePivotTraceFoldProgram p exponent).run
      (system, coset) =
    TM2ThreadedListFold.stateAfter
      (densePivotTraceClientProgram p exponent).run
      ((0, (system, coset)), [])
        (List.range (min system.1 system.2.length)) := by
  apply densePivotTraceFoldProgram_exact
  intro consumed remaining hsplit
  exact densePivotTrace_prefix_sourceCap p exponent system
    coset hp hexponent hvalid hcoset hwidth
      consumed remaining hsplit

/-- The physical trace output has exactly the matrix/coset result
of the costed rectangular Smith fold. -/
theorem densePivotTraceFoldProgram_matrix_eq
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1) :
    ((densePivotTraceFoldProgram p exponent).run
      (system, coset)).1 =
        (densePivotFoldProgram p exponent).run
          (system, coset) := by
  rw [densePivotTraceFoldProgram_run p exponent system coset
    hp hexponent hvalid hcoset hwidth]
  rw [densePivotFoldProgram_run p exponent system coset
    hp hexponent hvalid hcoset hwidth]
  exact densePivotTraceClient_projection p exponent
    (0, (system, coset)) []
      (List.range (min system.1 system.2.length))

/-- Every emitted inverse replay entry uses valid physical columns
of the original declared width. -/
theorem densePivotTraceFoldProgram_entries_valid
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1) :
    ∀ entry ∈ ((densePivotTraceFoldProgram p exponent).run
      (system, coset)).2,
      InverseColumnReplayEntryValid system.1 entry := by
  rw [densePivotTraceFoldProgram_run p exponent system coset
    hp hexponent hvalid hcoset hwidth]
  rw [← densePivotScheduleProgram_run system]
  apply densePivotTraceClient_entries_valid p exponent
    (0, (system, coset)) []
      (densePivotScheduleProgram.run system)
  · intro entry hmem
    cases hmem
  · intro consumed remaining hsplit
    exact (densePivotFold_schedule_prefix_shape p exponent
      system coset hp hexponent hvalid hcoset hwidth
      consumed remaining hsplit).1
  · intro consumed remaining hsplit
    exact (densePivotFold_schedule_prefix_shape p exponent
      system coset hp hexponent hvalid hcoset hwidth
      consumed remaining hsplit).2

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
