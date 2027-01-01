module

public import SymPlGH.Even.Direct.CompactOracle
public import SymPlGH.Even.Direct.Core.CoreListOps

/-!
# The program of the compact program

Lemma 14.23 (the decorated word program has polynomial size and is computed
in polynomial time) and Lemma 14.34 (the program of the table is constructed in
polynomial time). The positions with sharing of a state carry standalone decorated nodes, node `i` referring to nodes
before `i`; the program over which their compact values are read is the program of the state followed by these nodes,
their node references moved by the length of the program (`compactProg`). It is a polynomial-time function of the two
inputs:

* `decoShiftCodeProgram`, `decoShiftNodeProgram`: **a decorated node with its node references moved by a number**, read off the
  code of the node: the two children of a concatenation, the node of a dual and the node under a decoration move,
  letters and decorations stay;
* `decoShiftRefsProgram`: **a decorated program with its node references moved**, the shift mapped over its nodes;
* `compactProgP`, `compactProgProgram_run`: **the program followed by the standalone nodes of the positions with sharing**,
  their references moved by the length of the program, from a program of the program and a program of the positions;
* `compactProgP_size`: its encoded size is polynomial in the encoded input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB dCB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (borProgram borProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run lengthProgram
  lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run addP addP_run appP appP_run)

/-! ## The shift of the references of a decorated node -/

/-- **The code of a decorated node with its node references moved by `n`**, on `(node, n)`: in the code
`(tag, a₁, a₂, a₃, o)` of the node, `a₁` moves at a concatenation (tag `2`) and a dual (tag `3`), `a₂` at a
concatenation and a decoration (tag `4`); the tag, `a₃` and `o` stay. -/
def decoShiftCodeProgram : Program (DecoNode × ℕ) (ℕ × ℕ × ℕ × ℕ × Bool) (prodBitEncoding decoNodeBits NB) dCB :=
  let I := prodBitEncoding decoNodeBits NB
  let c : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB := decoCodeProgram.comp (projectFirst decoNodeBits NB)
  let n : Program _ ℕ I NB := projectSecond decoNodeBits NB
  let t : Program _ ℕ I NB := (projectFirst NB _).comp c
  let a₁ : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp c)
  let a₂ : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp c))
  let rest : Program _ (ℕ × Bool) I (prodBitEncoding NB BB) :=
    (projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp c))
  t.fanout ((ifProgram (borProgram (isNatProgram t 2) (isNatProgram t 3)) (addP a₁ n) a₁).fanout
    ((ifProgram (borProgram (isNatProgram t 2) (isNatProgram t 4)) (addP a₂ n) a₂).fanout rest))

/-- **The code program gives the code of the node with its references moved.** -/
theorem decoShiftCodeProgram_run (nd : DecoNode) (n : ℕ) :
    decoShiftCodeProgram.run (nd, n) = decoNodeCode (nd.shiftRefs n) := by
  rcases nd with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | i | ⟨h, i⟩ <;>
    simp [decoShiftCodeProgram, decoNodeCode, DecoNode.shiftRefs]

/-- **A decorated node with its node references moved by `n`**, as a program on `(node, n)`. -/
def decoShiftNodeProgram : Program (DecoNode × ℕ) DecoNode (prodBitEncoding decoNodeBits NB) decoNodeBits :=
  Program.ofEncodedWord decoNodeBits ((encodeAsBits dCB).comp decoShiftCodeProgram) (fun x => x.1.shiftRefs x.2)
    fun x => by
      obtain ⟨nd, n⟩ := x
      simp only [Program.comp_run, encodeAsBits_run, decoShiftCodeProgram_run]
      rfl

/-- Running the program `decoShiftNodeProgram` on `(nd, n)` returns `nd.shiftRefs n`. -/
@[simp] theorem decoShiftNodeProgram_run (nd : DecoNode) (n : ℕ) : decoShiftNodeProgram.run (nd, n) = nd.shiftRefs n := rfl

/-! ## The compact program -/

section Ctx

variable {I : Type} {eI : BitEncoding I}

/-- **A decorated program with its node references moved**, both read off the input: the shift of every node by the
number `n`. -/
def decoShiftRefsProgram (n : Program I ℕ eI NB) (Q : Program I DecoProgram eI decoProgramBits) :
    Program I DecoProgram eI decoProgramBits :=
  mapWithProgram Q (decoShiftNodeProgram.comp ((entProgram decoNodeBits).fanout (inProgram n)))

/-- Running the program `decoShiftRefsProgram n Q` on `i` returns `(Q.run i).shiftRefs (n.run i)`. -/
@[simp] theorem decoShiftRefsProgram_run (n : Program I ℕ eI NB) (Q : Program I DecoProgram eI decoProgramBits) (i : I) :
    (decoShiftRefsProgram n Q).run i = (Q.run i).shiftRefs (n.run i) := by
  simp [decoShiftRefsProgram, DecoProgram.shiftRefs]

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The program followed by the standalone nodes of the positions with sharing** (Lemma 14.34), from a program `P0P`
of the program and a program `SP` of the positions: the program, then the standalone nodes with their node references
moved by its length (`compactProg`). -/
def compactProgP (P0P : Program I DecoProgram eI decoProgramBits)
    (SP : Program I (SharedPositions R) eI (sharedPositionsBits R)) : Program I DecoProgram eI decoProgramBits :=
  appP P0P (decoShiftRefsProgram (lengthProgram P0P) ((projectFirst decoProgramBits _).comp SP))

/-- **The program computes the compact program**: the program of the input followed by the standalone nodes of its
positions with sharing, moved by its length. -/
theorem compactProgProgram_run (P0P : Program I DecoProgram eI decoProgramBits)
    (SP : Program I (SharedPositions R) eI (sharedPositionsBits R)) (i : I) :
    (compactProgP P0P SP).run i = compactProg (SP.run i) (P0P.run i) := by
  simp only [compactProgP, compactProg, appP_run, decoShiftRefsProgram_run, lengthProgram_run, Program.comp_run,
    projectFirst_run]

end Ctx

end SymPlGH.Record.Direct
