module

public import SymPlGH.Problem.Binary.BinaryCSPWordMachine

/-!
# Exact runs of the GH-to-binary-CSP word machine

Each transition below exposes the consumed source token and the resulting
reverse-output prefix. The longer run lemmas compose these transitions
over endpoint words, edge occurrences and the graph header.
-/

@[expose] public section

namespace SymPlGH.GHStatement.GHBinaryCSPWordMachine

open Turing
open PlanarCounting.Statement
open SymPlGH.Complexity.TM2Run

/-- Replacing the input stack of a configuration gives the configuration with the new input. -/
@[simp] theorem wordStacks_update_input
    (input replacement reverse output : List Alphabet) :
    Function.update (wordStacks input reverse output)
      .input replacement =
        wordStacks replacement reverse output := by
  funext stack
  cases stack <;> simp [wordStacks]

/-- Updating the reverse stack of the word stacks replaces the reverse word. -/
@[simp] theorem wordStacks_update_reverse
    (input reverse replacement output : List Alphabet) :
    Function.update (wordStacks input reverse output)
      .reverse replacement =
        wordStacks input replacement output := by
  funext stack
  cases stack <;> simp [wordStacks]

/-- Replacing the output stack of a configuration gives the configuration with the new output. -/
@[simp] theorem wordStacks_update_output
    (input reverse output replacement : List Alphabet) :
    Function.update (wordStacks input reverse output)
      .output replacement =
        wordStacks input reverse replacement := by
  funext stack
  cases stack <;> simp [wordStacks]

/-- The machine starts at the top opening bracket with the word on the input stack. -/
theorem initList_eq_cfg (word : List Alphabet) :
    Turing.initList machine word =
      cfg .topBra none word [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-- The word machine reads the outer opening bracket and moves to the header state. -/
theorem step_topBra
    (state : State) (remaining reverse output : List Alphabet) :
    machine.step (cfg .topBra state
      (Computability.Γ'.bra :: remaining) reverse output) =
      some (cfg .header (some .bra)
        remaining (.bra :: reverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- In the header state the word machine copies a bit. -/
theorem step_header_bit
    (state : State) (bit : Bool)
    (remaining reverse output : List Alphabet) :
    machine.step (cfg .header state
      (.bit bit :: remaining) reverse output) =
      some (cfg .header (some (.bit bit))
        remaining (.bit bit :: reverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- In the header state a comma moves the word machine to the edge list. -/
theorem step_header_comma
    (state : State) (remaining reverse output : List Alphabet) :
    machine.step (cfg .header state
      (.comma :: remaining) reverse output) =
      some (cfg .listBra (some .comma)
        remaining (.comma :: reverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- The opening bracket of the edge list moves the word machine to read an edge or the end. -/
theorem step_listBra
    (state : State) (remaining reverse output : List Alphabet) :
    machine.step (cfg .listBra state
      (.bra :: remaining) reverse output) =
      some (cfg .edgeOrEnd (some .bra)
        remaining (.bra :: reverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- A comma before an edge moves the word machine to read the edge bracket. -/
theorem step_edge_comma
    (state : State) (remaining reverse output : List Alphabet) :
    machine.step (cfg .edgeOrEnd state
      (.comma :: remaining) reverse output) =
      some (cfg .edgeBra (some .comma)
        remaining (.comma :: reverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- A closing bracket ends the edge list and moves the word machine to the outer closing bracket. -/
theorem step_edge_end
    (state : State) (remaining reverse output : List Alphabet) :
    machine.step (cfg .edgeOrEnd state
      (.ket :: remaining) reverse output) =
      some (cfg .outerKet (some .ket)
        remaining (.ket :: reverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- The opening bracket of an edge writes the CSP occurrence prefix and moves the word machine to
    the first endpoint. -/
theorem step_edgeBra
    (state : State) (remaining reverse output : List Alphabet) :
    machine.step (cfg .edgeBra state
      (.bra :: remaining) reverse output) =
      some (cfg .firstBits (some .bra)
        remaining
        (.comma :: .bra :: .comma :: .bra :: reverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- While reading the first endpoint the word machine copies a bit. -/
theorem step_first_bit
    (state : State) (bit : Bool)
    (remaining reverse output : List Alphabet) :
    machine.step (cfg .firstBits state
      (.bit bit :: remaining) reverse output) =
      some (cfg .firstBits (some (.bit bit))
        remaining (.bit bit :: reverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- On the first comma, the word machine moves to reading the second endpoint and pushes the
    separator symbols onto the reverse stack. -/
theorem step_first_comma
    (state : State) (remaining reverse output : List Alphabet) :
    machine.step (cfg .firstBits state
      (.comma :: remaining) reverse output) =
      some (cfg .secondBits (some .comma)
        remaining (.comma :: .ket :: reverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- While reading the second endpoint the word machine copies a bit. -/
theorem step_second_bit
    (state : State) (bit : Bool)
    (remaining reverse output : List Alphabet) :
    machine.step (cfg .secondBits state
      (.bit bit :: remaining) reverse output) =
      some (cfg .secondBits (some (.bit bit))
        remaining (.bit bit :: reverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- The closing bracket of an edge writes the CSP occurrence suffix and returns to the edge list. -/
theorem step_second_ket
    (state : State) (remaining reverse output : List Alphabet) :
    machine.step (cfg .secondBits state
      (.ket :: remaining) reverse output) =
      some (cfg .edgeOrEnd (some .ket)
        remaining (.ket :: .ket :: .ket :: reverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- The outer closing bracket moves the word machine to the emit state. -/
theorem step_outerKet
    (state : State) (remaining reverse output : List Alphabet) :
    machine.step (cfg .outerKet state
      (.ket :: remaining) reverse output) =
      some (cfg .emit (some .ket)
        remaining (.ket :: reverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- In the emit phase, the machine moves the top symbol of the reversal stack to the output. -/
theorem step_emit_cons
    (state : State) (symbol : Alphabet)
    (remaining output : List Alphabet) :
    machine.step (cfg .emit state
      [] (symbol :: remaining) output) =
      some (cfg .emit (some symbol)
        [] remaining (symbol :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- When the reversal stack is empty, the machine halts with its output. -/
theorem step_emit_nil
    (state : State) (output : List Alphabet) :
    machine.step (cfg .emit state [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList,
    machine, cfg, wordStacks]
  congr 2
  funext stack
  cases stack <;> rfl

def BinaryCSPWordMachineRun.runTrans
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
open BinaryCSPWordMachineRun

/-- Copy a run of bit symbols in any phase whose bit transition loops in
place. The final state is irrelevant to the next delimiter transition. -/
def copyBitsRun
    (label : Label)
    (stepBit : ∀ (state : State) (bit : Bool)
      (remaining reverse output : List Alphabet),
      machine.step (cfg label state
        (.bit bit :: remaining) reverse output) =
        some (cfg label (some (.bit bit))
          remaining (.bit bit :: reverse) output))
    (bits : List Bool)
    (state : State)
    (tail reverse output : List Alphabet) :
    Σ finalState : State,
      StateTransition.EvalsToInTime machine.step
        (cfg label state
          ((bits.map Computability.Γ'.bit) ++ tail)
          reverse output)
        (some (cfg label finalState tail
          ((bits.map Computability.Γ'.bit).reverse ++ reverse)
          output)) bits.length := by
  induction bits generalizing state reverse with
  | nil =>
      exact ⟨state, by
        simpa using StateTransition.EvalsToInTime.refl
          machine.step (cfg label state tail reverse output)⟩
  | cons bit bits ih =>
      have first := evalsToInTimeOne machine.step
        (stepBit state bit
          ((bits.map Computability.Γ'.bit) ++ tail)
          reverse output)
      obtain ⟨finalState, rest⟩ :=
        ih (some (.bit bit)) (.bit bit :: reverse)
      refine ⟨finalState, ?_⟩
      have combined := runTrans first rest
      convert combined using 1 <;>
        simp [List.reverse_cons, List.append_assoc, Nat.add_comm]

/-- The public little-endian natural-number word is copied verbatim in
the selected endpoint phase. -/
def copyNatRun
    (label : Label)
    (stepBit : ∀ (state : State) (bit : Bool)
      (remaining reverse output : List Alphabet),
      machine.step (cfg label state
        (.bit bit :: remaining) reverse output) =
        some (cfg label (some (.bit bit))
          remaining (.bit bit :: reverse) output))
    (n : ℕ) (state : State)
    (tail reverse output : List Alphabet) :
    Σ finalState : State,
      StateTransition.EvalsToInTime machine.step
        (cfg label state (encodeNat n ++ tail) reverse output)
        (some (cfg label finalState tail
          ((encodeNat n).reverse ++ reverse) output))
        (encodeNat n).length := by
  simpa only [encodeNat, List.length_map] using
    copyBitsRun label stepBit (Computability.encodeNat n)
      state tail reverse output

/-- One encoded edge becomes one encoded binary-constraint occurrence.
Both endpoint number words are copied without arithmetic. -/
def edgeRun
    (u v : ℕ) (state : State)
    (tail reverse output : List Alphabet) :
    Σ finalState : State,
      StateTransition.EvalsToInTime machine.step
        (cfg .edgeOrEnd state
          ((Computability.Γ'.comma ::
            encodePair encodeNat encodeNat (u, v)) ++ tail)
          reverse output)
        (some (cfg .edgeOrEnd finalState tail
          ((Computability.Γ'.comma ::
            encodeEdgeAsBinaryConstraint (u, v)).reverse ++ reverse)
          output))
        (Computability.Γ'.comma ::
          encodePair encodeNat encodeNat (u, v)).length := by
  let afterFirst :=
    Computability.Γ'.comma :: encodeNat v ++
      Computability.Γ'.ket :: tail
  let afterSecond :=
    Computability.Γ'.ket :: tail
  let reversePrefix :=
    Computability.Γ'.comma :: Computability.Γ'.bra ::
      Computability.Γ'.comma :: Computability.Γ'.bra ::
        Computability.Γ'.comma :: reverse
  have commaStep := evalsToInTimeOne machine.step
    (step_edge_comma state
      (Computability.Γ'.bra :: encodeNat u ++ afterFirst)
      reverse output)
  have bra_step := evalsToInTimeOne machine.step
    (step_edgeBra (some Computability.Γ'.comma)
      (encodeNat u ++ afterFirst)
      (Computability.Γ'.comma :: reverse) output)
  obtain ⟨firstState, firstRun⟩ := copyNatRun
    .firstBits step_first_bit u
    (some Computability.Γ'.bra) afterFirst reversePrefix output
  have middleStep := evalsToInTimeOne machine.step
    (step_first_comma firstState
      (encodeNat v ++ afterSecond)
      ((encodeNat u).reverse ++ reversePrefix) output)
  obtain ⟨secondState, secondRun⟩ := copyNatRun
    .secondBits step_second_bit v
    (some Computability.Γ'.comma) afterSecond
    (Computability.Γ'.comma :: Computability.Γ'.ket ::
      (encodeNat u).reverse ++ reversePrefix) output
  have ketStep := evalsToInTimeOne machine.step
    (step_second_ket secondState tail
      ((encodeNat v).reverse ++
        (Computability.Γ'.comma :: Computability.Γ'.ket ::
          (encodeNat u).reverse ++ reversePrefix)) output)
  refine ⟨some Computability.Γ'.ket, ?_⟩
  have run := runTrans
    (runTrans
      (runTrans
        (runTrans
          (runTrans commaStep bra_step)
          firstRun)
        middleStep)
      secondRun)
    ketStep
  convert run using 1 <;>
    simp [afterFirst, reversePrefix,
      encodePair, encodeEdgeAsBinaryConstraint_eq,
      List.reverse_append, List.append_assoc,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm];
    omega

/-- Scan an arbitrary finite edge list in its public order. The reverse
stack contains the transformed edge-list body backwards. -/
def edgesRun
    (edges : List (ℕ × ℕ)) (state : State)
    (tail reverse output : List Alphabet) :
    Σ finalState : State,
      StateTransition.EvalsToInTime machine.step
        (cfg .edgeOrEnd state
          ((edges.flatMap fun edge =>
            Computability.Γ'.comma ::
              encodePair encodeNat encodeNat edge) ++ tail)
          reverse output)
        (some (cfg .edgeOrEnd finalState tail
          ((edges.flatMap fun edge =>
            Computability.Γ'.comma ::
              encodeEdgeAsBinaryConstraint edge).reverse ++ reverse)
          output))
        (edges.flatMap fun edge =>
          Computability.Γ'.comma ::
            encodePair encodeNat encodeNat edge).length := by
  induction edges generalizing state reverse with
  | nil =>
      exact ⟨state, by
        simpa using StateTransition.EvalsToInTime.refl
          machine.step (cfg .edgeOrEnd state tail reverse output)⟩
  | cons edge edges ih =>
      rcases edge with ⟨u, v⟩
      let restInput := edges.flatMap fun edge =>
        Computability.Γ'.comma ::
          encodePair encodeNat encodeNat edge
      obtain ⟨firstState, firstRun⟩ := edgeRun u v state
        (restInput ++ tail) reverse output
      obtain ⟨finalState, restRun⟩ := ih firstState
        ((Computability.Γ'.comma ::
          encodeEdgeAsBinaryConstraint (u, v)).reverse ++ reverse)
      refine ⟨finalState, ?_⟩
      have combined := runTrans firstRun restRun
      convert combined using 1 <;>
        simp [restInput,
          List.flatMap_cons, List.reverse_append,
          List.append_assoc, List.length_append,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The unary vertex-count header is copied one symbol at a time. -/
def headerRun
    (n : ℕ) (state : State)
    (tail reverse output : List Alphabet) :
    Σ finalState : State,
      StateTransition.EvalsToInTime machine.step
        (cfg .header state (encodeUnaryNat n ++ tail)
          reverse output)
        (some (cfg .header finalState tail
          ((encodeUnaryNat n).reverse ++ reverse) output))
        (encodeUnaryNat n).length := by
  simpa [encodeUnaryNat] using
    copyBitsRun .header step_header_bit
      (List.replicate n true) state tail reverse output

/-- Reverse the completed private output stack onto the public stack. -/
def emitRun
    (state : State) (remaining output : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (cfg .emit state [] remaining output)
      (some (Turing.haltList machine
        (remaining.reverse ++ output)))
      (remaining.length + 1) := by
  induction remaining generalizing state output with
  | nil =>
      simpa using evalsToInTimeOne machine.step
        (step_emit_nil state output)
  | cons symbol remaining ih =>
      have first := evalsToInTimeOne machine.step
        (step_emit_cons state symbol remaining output)
      have rest := ih (some symbol) (symbol :: output)
      have combined := runTrans first rest
      convert combined using 1 <;>
        simp [List.reverse_cons, List.append_assoc,
          Nat.add_comm, Nat.add_left_comm]

/-- The entire encoded graph is scanned once. At the end of this phase,
the private stack is the reverse of the exact public binary-CSP query. -/
def parseRun (g : GraphCode) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine (encodeGraphCode g))
      (some (cfg .emit (some Computability.Γ'.ket) []
        (encodePair encodeUnaryNat
          (encodeList encodeEdgeAsBinaryConstraint)
          (g.vertices, g.edges)).reverse []))
      (encodeGraphCode g).length := by
  let edgeInputBody := g.edges.flatMap fun edge =>
    Computability.Γ'.comma ::
      encodePair encodeNat encodeNat edge
  let edgeOutputBody := g.edges.flatMap fun edge =>
    Computability.Γ'.comma ::
      encodeEdgeAsBinaryConstraint edge
  let afterListBra := edgeInputBody ++
    [Computability.Γ'.ket, Computability.Γ'.ket]
  let afterHeader :=
    Computability.Γ'.comma :: Computability.Γ'.bra ::
      afterListBra
  let reverseHeader :=
    (encodeUnaryNat g.vertices).reverse ++
      [Computability.Γ'.bra]
  let reversePrefix :=
    Computability.Γ'.bra :: Computability.Γ'.comma ::
      reverseHeader
  have topStep := evalsToInTimeOne machine.step
    (step_topBra none
      (encodeUnaryNat g.vertices ++ afterHeader) [] [])
  obtain ⟨headerState, headerCopy⟩ := headerRun
    g.vertices (some Computability.Γ'.bra)
    afterHeader [Computability.Γ'.bra] []
  have commaStep := evalsToInTimeOne machine.step
    (step_header_comma headerState
      (Computability.Γ'.bra :: afterListBra)
      reverseHeader [])
  have listBraStep := evalsToInTimeOne machine.step
    (step_listBra (some Computability.Γ'.comma)
      afterListBra
      (Computability.Γ'.comma :: reverseHeader) [])
  obtain ⟨edgeState, edgeCopy⟩ := edgesRun
    g.edges (some Computability.Γ'.bra)
    [Computability.Γ'.ket, Computability.Γ'.ket]
    reversePrefix []
  have listEndStep := evalsToInTimeOne machine.step
    (step_edge_end edgeState
      [Computability.Γ'.ket]
      (edgeOutputBody.reverse ++ reversePrefix) [])
  have outerEndStep := evalsToInTimeOne machine.step
    (step_outerKet (some Computability.Γ'.ket) []
      (Computability.Γ'.ket ::
        edgeOutputBody.reverse ++ reversePrefix) [])
  have run := runTrans
    (runTrans
      (runTrans
        (runTrans
          (runTrans
            (runTrans topStep headerCopy)
            commaStep)
          listBraStep)
        edgeCopy)
      listEndStep)
    outerEndStep
  rw [initList_eq_cfg]
  convert run using 1 <;>
    simp [edgeInputBody, edgeOutputBody,
      afterListBra, afterHeader, reverseHeader,
      reversePrefix, encodeGraphCode,
      encodePair, encodeList,
      List.reverse_append, List.append_assoc,
      List.length_append,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm];
    omega

/-- Exact complete run of the finite writer on every graph code. It does
not inspect the graph-validity or plane-drawing proofs. -/
def writeRun (g : GraphCode) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine (encodeGraphCode g))
      (some (Turing.haltList machine
        (encodePair encodeUnaryNat
          (encodeList encodeEdgeAsBinaryConstraint)
          (g.vertices, g.edges))))
      ((encodeGraphCode g).length +
        (encodePair encodeUnaryNat
          (encodeList encodeEdgeAsBinaryConstraint)
          (g.vertices, g.edges)).length + 1) := by
  have first := parseRun g
  have second := emitRun (some Computability.Γ'.ket)
    (encodePair encodeUnaryNat
      (encodeList encodeEdgeAsBinaryConstraint)
      (g.vertices, g.edges)).reverse []
  have combined := runTrans first second
  simpa [List.reverse_reverse, Nat.add_assoc] using combined

end SymPlGH.GHStatement.GHBinaryCSPWordMachine
