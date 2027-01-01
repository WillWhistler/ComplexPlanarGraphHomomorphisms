module

public import SymPlGH.Problem.VerifierPairCodecMachine
public import SymPlGH.Complexity.TM2.Run

/-!
# Exact run of the verifier-pair codec

The first input frame is decoded while copying its payload bits. The
second word is copied until end of input. A reverse output stack keeps
the public pair delimiters in their correct order.
-/

@[expose] public section

namespace PlanarCounting.Statement.VerifierPairCodec

open Turing
open SymPlGH.Complexity.TM2Run

def VerifierPairCodecRun.runTrans
    {start middle : machine.Cfg}
    {finish : Option machine.Cfg}
    {firstTime secondTime : ℕ}
    (first : StateTransition.EvalsToInTime
      machine.step start (some middle) firstTime)
    (second : StateTransition.EvalsToInTime
      machine.step middle finish secondTime) :
    StateTransition.EvalsToInTime
      machine.step start finish (firstTime + secondTime) := by
  simpa only [Nat.add_comm] using
    StateTransition.EvalsToInTime.trans
      machine.step firstTime secondTime
      start middle finish first second
open VerifierPairCodecRun

def firstRun
    (first : List Bool) (tail : List Bool)
    (state : State) (reverse output : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (cfg .firstMarker state
        (PlanarHom.Complexity.BitEncoding.frame first ++ tail)
        reverse output)
      (some (cfg .secondBits (some (.bit false)) tail
        (.comma :: (first.map Computability.Γ'.bit).reverse ++ reverse)
        output))
      (2 * first.length + 1) := by
  induction first generalizing state reverse with
  | nil =>
      simpa [PlanarHom.Complexity.BitEncoding.frame] using
        evalsToInTimeOne machine.step
          (step_firstMarker_false state tail reverse output)
  | cons bit rest ih =>
      have start := evalsToInTimeOne machine.step
        (step_firstMarker_true state
          (bit :: PlanarHom.Complexity.BitEncoding.frame rest ++ tail)
          reverse output)
      have copy := evalsToInTimeOne machine.step
        (step_firstBit (some (.bit true)) bit
          (PlanarHom.Complexity.BitEncoding.frame rest ++ tail)
          reverse output)
      have later := ih (some (.bit bit))
        (.bit bit :: reverse)
      have run := runTrans start (runTrans copy later)
      have bounded := EvalsToInTime.mono run
        (show 1 + (1 + (2 * rest.length + 1)) ≤
          2 * (rest.length + 1) + 1 by omega)
      simpa [PlanarHom.Complexity.BitEncoding.frame,
        List.map_cons, List.reverse_cons,
        List.append_assoc] using bounded

def secondRun
    (second : List Bool) (state : State)
    (reverse output : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (cfg .secondBits state second reverse output)
      (some (cfg .emit none []
        (.ket :: (second.map Computability.Γ'.bit).reverse ++ reverse)
        output))
      (second.length + 1) := by
  induction second generalizing state reverse with
  | nil =>
      simpa using evalsToInTimeOne machine.step
        (step_secondBits_nil state reverse output)
  | cons bit rest ih =>
      have start := evalsToInTimeOne machine.step
        (step_secondBits_cons state bit rest reverse output)
      have later := ih (some (.bit bit)) (.bit bit :: reverse)
      have run := runTrans start later
      simpa [List.map_cons, List.reverse_cons,
        List.append_assoc, Nat.add_assoc, Nat.add_comm] using run

def VerifierPairCodecRun.emitRun
    (reverse output : List Alphabet) (state : State) :
    StateTransition.EvalsToInTime machine.step
      (cfg .emit state [] reverse output)
      (some (Turing.haltList machine (reverse.reverse ++ output)))
      (reverse.length + 1) := by
  induction reverse generalizing output state with
  | nil =>
      simpa using evalsToInTimeOne machine.step
        (step_emit_nil state output)
  | cons symbol rest ih =>
      have start := evalsToInTimeOne machine.step
        (step_emit_cons state symbol rest output)
      have later := ih (symbol :: output) (some symbol)
      have run := runTrans start later
      simpa [List.reverse_cons, List.append_assoc,
        Nat.add_assoc, Nat.add_comm] using run

/-- The initial configuration is the start state with the input. -/
theorem initList_eq_cfg_start (input : List Bool) :
    Turing.initList machine input =
      cfg .start none input [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-- The run of the pair writer on an encoded pair, within its time bound. -/
def writeRun (first second : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine
        ((PlanarHom.Complexity.BitEncoding.bits.prod
          PlanarHom.Complexity.BitEncoding.bits).encode
            (first, second)))
      (some (Turing.haltList machine
        (encodeBitPair (first, second))))
      (3 * first.length + 2 * second.length + 7) := by
  let raw :=
    (PlanarHom.Complexity.BitEncoding.bits.prod
      PlanarHom.Complexity.BitEncoding.bits).encode
      (first, second)
  have hraw : raw =
      PlanarHom.Complexity.BitEncoding.frame first ++ second := rfl
  have start := evalsToInTimeOne machine.step
    (step_start none raw [] [])
  have firstPhase := firstRun first second none [.bra] []
  have secondPhase := secondRun second (some (.bit false))
    (.comma :: (first.map Computability.Γ'.bit).reverse ++ [.bra]) []
  have emitPhase := emitRun
    (.ket :: (second.map Computability.Γ'.bit).reverse ++
      (.comma :: (first.map Computability.Γ'.bit).reverse ++ [.bra]))
    [] none
  have run := runTrans start
    (runTrans firstPhase (runTrans secondPhase emitPhase))
  have htime :
      1 + ((2 * first.length + 1) +
        ((second.length + 1) +
          ((Computability.Γ'.ket ::
            (second.map Computability.Γ'.bit).reverse ++
            (Computability.Γ'.comma ::
              (first.map Computability.Γ'.bit).reverse ++
              [Computability.Γ'.bra])).length + 1))) ≤
        3 * first.length + 2 * second.length + 7 := by
    simp only [List.length_cons, List.length_append,
      List.length_reverse, List.length_map,
      List.length_nil]
    omega
  have bounded := EvalsToInTime.mono run htime
  rw [initList_eq_cfg_start]
  simpa [raw, hraw, encodeBitPair, encodePair, encodeBits,
    List.reverse_cons, List.reverse_append,
    List.map_reverse, List.append_assoc,
    List.length_append] using bounded

end PlanarCounting.Statement.VerifierPairCodec
