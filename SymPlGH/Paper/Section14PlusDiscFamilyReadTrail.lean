module

public import SymPlGH.Paper.Section14PlusDiscFamilyTrailDef

/-! Compute both child indices at each split, including the final residual readout. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run leP leP_run)

/-- The ordinary chain and the trail test exactly the same splits. -/
theorem readTrail_success (ws : WordProgram) (d p : ℕ) :
    readTrail ws d p ≠ none ↔ readoutChain ws d p ≠ none := by
  induction d generalizing p with
  | zero => simp [readTrail, readoutChain]
  | succ d ih =>
    rw [readTrail, readoutChain]
    cases h : readoutSplit ws p with
    | none => simp
    | some xz => simpa using ih xz.2

abbrev TrailState := Option (ℕ × List (ℕ × ℕ))
abbrev trailStateBits : BitEncoding TrailState := optionBitEncoding (prodBitEncoding NB trailBits)

def trailStep (st : TrailState) (ws : WordProgram) : TrailState :=
  st.bind fun pxs => (readoutSplit ws pxs.1).map fun xz => (xz.2, pxs.2 ++ [xz])

private theorem foldl_trailStep_none (ws : WordProgram) : ∀ d : ℕ,
    (List.replicate d ws).foldl trailStep none = none
  | 0 => rfl
  | d + 1 => by rw [List.replicate_succ, List.foldl_cons]; exact foldl_trailStep_none ws d

theorem foldl_trailStep (ws : WordProgram) : ∀ (d p : ℕ) (xs : List (ℕ × ℕ)),
    (List.replicate d ws).foldl trailStep (some (p, xs)) =
      (readTrail ws d p).map fun y => (y.1, xs ++ y.2)
  | 0, p, xs => by simp [readTrail]
  | d + 1, p, xs => by
    rw [List.replicate_succ, List.foldl_cons, readTrail]
    cases h : readoutSplit ws p with
    | none => simp [trailStep, h, foldl_trailStep_none]
    | some xz =>
      simp only [trailStep, Option.bind_some, h, Option.map_some]
      rw [foldl_trailStep ws d xz.2 (xs ++ [xz])]
      simp [Option.map_map, Function.comp_def]

/-- Each successful split advances to the second child and saves the whole pair. -/
def trailStepProgram : Program (TrailState × WordProgram) TrailState
    (prodBitEncoding trailStateBits programBits) trailStateBits :=
  obindProgram (projectFirst trailStateBits programBits) (0, [])
    (obindProgram (splitRP (inProgram (projectSecond trailStateBits programBits))
      ((projectFirst NB trailBits).comp (entProgram _))) (0, 0)
      ((optionSome _).comp (((projectSecond NB NB).comp (entProgram _)).fanout
        (appP ((projectSecond NB trailBits).comp (inProgram (entProgram _)))
          (singleProgram (entProgram (prodBitEncoding NB NB)))))))

theorem trailStepProgram_run (st : TrailState) (w : WordProgram) :
    trailStepProgram.run (st, w) = trailStep st w := by
  cases st <;> simp [trailStepProgram, trailStep]
  cases readoutSplit w _ <;> rfl

theorem trailStep_size (st : TrailState) (w : WordProgram) :
    trailStateBits.size (trailStep st w) ≤
      trailStateBits.size st + 8 * programBits.size w + (8 * wordNodeBits.size .empty + 8) := by
  cases st with
  | none => simp [trailStep]; omega
  | some pxs =>
    obtain ⟨p, xs⟩ := pxs
    simp only [trailStep, Option.bind_some]
    rw [readoutSplit_eq]
    split
    · have e1 := lsize_getD_elem_le wordNodeBits w p .empty
      have e2 := lsize_getD_elem_le wordNodeBits w
        (SymPlGH.Record.Direct.wordNodeCode (w.getD p .empty)).2.1 .empty
      rw [wordNodeBits_size] at e1 e2
      simp only [trailStateBits, trailBits, Option.map_some, optionBitEncoding_size_some, prodBitEncoding_size,
        lsize_snoc, sz_prog]
      omega
    · simp; omega

variable {I : Type} {eI : BitEncoding I} (ws : Program I WordProgram eI programBits) (d p : Program I ℕ eI NB)

/-- Bounded iteration along a chain of readouts. On a backward program
any successful chain has at most as many steps as the program has nodes. -/
def readTrailP : Program I (Option (ℕ × List (ℕ × ℕ))) eI (optionBitEncoding (prodBitEncoding NB trailBits)) :=
  ifProgram (leP d (lengthProgram ws))
    ((linFold trailStateBits programBits trailStepProgram 8 (8 * wordNodeBits.size .empty + 8)
      (fun st w => by rw [trailStepProgram_run]; exact trailStep_size st w)).comp
      (((optionSome _).comp (p.fanout (constant eI trailBits []))).fanout
        (mapWithProgram ((framedPrefixRange wordNodeBits).comp (d.fanout ws)) (inProgram ws))))
    (constant eI _ none)

theorem readTrailP_run (x : I) (hb : Backward (ws.run x)) :
    (readTrailP ws d p).run x = readTrail (ws.run x) (d.run x) (p.run x) := by
  have hrun : (fun s y => trailStepProgram.run (s, y)) = trailStep :=
    funext fun s => funext fun y => trailStepProgram_run s y
  rw [readTrailP, ifProgram_run, leP_run, lengthProgram_run]
  split
  next hd =>
    have hd : d.run x ≤ (ws.run x).length := of_decide_eq_true hd
    simp only [Program.comp_run, Program.fanout_run, optionSome_run, constant_run, linFold_run, hrun,
      mapWithProgram_run, framedPrefixRange_run, inProgram_run, Nat.min_eq_left hd, List.map_const',
      List.length_range]
    rw [foldl_trailStep]
    simp
  next hd =>
    have hd : ¬d.run x ≤ (ws.run x).length := fun h => hd (decide_eq_true h)
    rw [constant_run]
    by_contra hne
    have hs := (readTrail_success _ _ _).mp (Ne.symm hne)
    obtain ⟨h1, h2⟩ := readoutChain_le (ws.run x) hb (d.run x) (p.run x) hs
    have := h2 (by omega)
    omega


end SymPlGH.Paper.Section14Record
