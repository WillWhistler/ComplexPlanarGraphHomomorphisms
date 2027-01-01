module

public import SymPlGH.Even.Direct.Replay.ReplayOracleStrip
public import SymPlGH.Even.Direct.Compile.CompileProgramDeco
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryInstance
public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoBits

/-!
# The positions with sharing: one finite output

Lemma 14.34 (a decorated word program of polynomial size, computed in polynomial time, whose
words are references to earlier words) and Lemma 14.37 (every group word is evaluated once).

The compressed positions of a terminal state are one finite output (`SharedPositions`): standalone decorated nodes
(node `i` refers to nodes before `i`; a decoration refers to an address of the group words), the shared group words
(address `0` the unit), the compact oracle values of the turn slots and of the inputs (members as addresses of group
words, references to the standalone nodes), and the carried positions with their members as addresses of group words.

* `DecoProgram.shiftRefs`, `DecoSel.shiftRefs`: a standalone program placed after `n` nodes, a term moved with it;
  `DecoProgram.word_append_shiftRefs`, `DecoSel.den_append_shiftRefs`: placed after `P`, the standalone nodes read their
  own words (the new nodes appended after the program of the state, their indices moved by a constant offset).
* `DecoSel.RefsBelow`: every node a term refers to lies below a bound.
* `eraseSummed sm`: a selected word with its summed letters erased. The physical rails are summed letters: they are
  never selected (Section 14), have no starts of their own (Section 14), create no reader variables
  (Lemma 14.24), and the
  replay gives the empty word to fresh physical legs (Section 14). The compact values are therefore compared off the
  summed letters; a reader of them puts the summed letters back from the letters of its own word by retained index.
* `SameLetters rail sm P S τ σ`: the compact value `τ` over the standalone nodes reads the selected letters of the value
  `σ` over `P` off the summed letters `sm`, at every reading whose decorations are the values of the shared group words
  and which reads the letters `rail` as summed letters; `SameLetters.den_append` places it after `P`.
* `carriedOff rail P`: the carried positions whose decorated letter of `P` is not a letter of `rail`.
* `PositionsSharedAt rail sm P W isStrip inp S`: the output holds the compact form of the instrumented elimination `W`
  over `P`: a compact value at every key of its oracle, the pair of the two runs of one node at its strips, its carried
  positions off the rails with their members as group words, and one reference at every key of the input values `inp`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

/-! ## Standalone programs placed after a program -/

/-- **A decorated node with its node references moved by `n`**; decorations and letters stay. -/
def DecoNode.shiftRefs (n : ℕ) : DecoNode → DecoNode
  | .empty => .empty
  | .letter p => .letter p
  | .cat l r => .cat (l + n) (r + n)
  | .dual i => .dual (i + n)
  | .deco h i => .deco h (i + n)

/-- A node with moved references reads the words at the moved addresses. -/
theorem DecoNode.read_shiftRefs (n : ℕ) (nd : DecoNode) {w w' : ℕ → DecoWord} (h : ∀ l, w' (l + n) = w l) :
    (nd.shiftRefs n).read w' = nd.read w := by
  cases nd <;> simp [shiftRefs, DecoNode.read, h]

/-- **A standalone decorated program placed after `n` nodes.** -/
def DecoProgram.shiftRefs (n : ℕ) (Q : DecoProgram) : DecoProgram := Q.map (DecoNode.shiftRefs n)

/-- Shifting references keeps the length of a program. -/
@[simp] theorem DecoProgram.length_shiftRefs (n : ℕ) (Q : DecoProgram) : (Q.shiftRefs n).length = Q.length := by
  simp [DecoProgram.shiftRefs]

/-- The node of a shifted appended program after the prefix is the shifted node. -/
theorem DecoProgram.node_append_shiftRefs (P Q : DecoProgram) (j : ℕ) :
    (P ++ Q.shiftRefs P.length).node (P.length + j) = (Q.node j).shiftRefs P.length := by
  unfold DecoProgram.node DecoProgram.shiftRefs
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_map]
  cases Q[j]? <;> rfl

/-- **A standalone program placed after `P` reads its own words.** -/
theorem DecoProgram.word_append_shiftRefs (P Q : DecoProgram) (j : ℕ) :
    (P ++ Q.shiftRefs P.length).word (P.length + j) = Q.word j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
      rw [DecoProgram.word_eq_node, DecoProgram.word_eq_node Q j, DecoProgram.node_append_shiftRefs]
      refine DecoNode.read_shiftRefs _ _ fun l => ?_
      by_cases hl : l < j
      · simp only [show l + P.length < P.length + j by omega, hl, ↓reduceIte]
        rw [show l + P.length = P.length + l by omega, ih l hl]
      · simp only [show ¬ l + P.length < P.length + j by omega, hl, ↓reduceIte]

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram DecoNode)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The decorated word of a shifted appended program after the prefix is that of the original. -/
theorem decoWordAt_append_shiftRefs (P Q : DecoProgram) (i : ℕ) (b : Bool) :
    decoWordAt (P ++ Q.shiftRefs P.length) (i + P.length) b = decoWordAt Q i b := by
  unfold decoWordAt
  rw [show i + P.length = P.length + i by omega, DecoProgram.word_append_shiftRefs]

namespace DecoSel

variable {G G' : Type}

/-- **A term with its node references moved by `n`.** -/
def shiftRefs (n : ℕ) : DecoSel R G → DecoSel R G
  | .lit s => .lit s
  | .ref i g b => .ref (i + n) g b
  | .cat x y => .cat (shiftRefs n x) (shiftRefs n y)
  | .dupRef s i g b => .dupRef s (i + n) g b

/-- **Every node a term refers to lies below `n`.** -/
def RefsBelow (n : ℕ) : DecoSel R G → Prop
  | .lit _ => True
  | .ref i _ _ => i < n
  | .cat x y => RefsBelow n x ∧ RefsBelow n y
  | .dupRef _ i _ _ => i < n

/-- Shifting references commutes with mapping. -/
theorem map_shiftRefs (f : G → G') (n : ℕ) : ∀ σ : DecoSel R G, (σ.shiftRefs n).map f = (σ.map f).shiftRefs n
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .cat x y => by simp only [shiftRefs, map, map_shiftRefs f n x, map_shiftRefs f n y]
  | .dupRef _ _ _ _ => rfl

/-- References below `n` are below any larger bound. -/
theorem RefsBelow.mono {n m : ℕ} (h : n ≤ m) : ∀ {σ : DecoSel R G}, RefsBelow n σ → RefsBelow m σ
  | .lit _, _ => trivial
  | .ref _ _ _, hσ => lt_of_lt_of_le hσ h
  | .cat _ _, hσ => ⟨RefsBelow.mono h hσ.1, RefsBelow.mono h hσ.2⟩
  | .dupRef _ _ _ _, hσ => lt_of_lt_of_le hσ h

/-- Shifting references keeps the size. -/
@[simp] theorem size_shiftRefs (n : ℕ) : ∀ σ : DecoSel R G, (σ.shiftRefs n).size = σ.size
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .cat x y => by simp only [shiftRefs, size, size_shiftRefs n x, size_shiftRefs n y]
  | .dupRef _ _ _ _ => rfl

end DecoSel

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The output -/

variable {L : ExactFieldPresentation}

/-- **The positions with sharing** (Lemma 14.34): the standalone decorated nodes, the shared group words, the compact
oracle values of the turn slots and of the inputs, and the carried positions (address of the group word of the member,
start, piece). -/
abbrev SharedPositions (R : RecordDatum L) :=
  DecoProgram × List GroupWordNode × List (ℕ × DecoSel R ℕ) × List (ℕ × DecoSel R ℕ) ×
    List (ℕ × (ℕ × ℕ × Bool) × ℕ)

namespace SharedPositions

variable {R : RecordDatum L} (S : SharedPositions R)

/-- The standalone decorated nodes. -/
abbrev extra : DecoProgram := S.1
/-- The shared group words. -/
abbrev words : List GroupWordNode := S.2.1
/-- The compact oracle values of the turn slots. -/
abbrev turns : List (ℕ × DecoSel R ℕ) := S.2.2.1
/-- The compact oracle values of the inputs. -/
abbrev inputs : List (ℕ × DecoSel R ℕ) := S.2.2.2.1
/-- The carried positions with their members as addresses of group words. -/
abbrev carried : List (ℕ × (ℕ × ℕ × Bool) × ℕ) := S.2.2.2.2

/-- **The size of the output**: nodes, instructions, the sizes of the values, carried positions. -/
def size : ℕ :=
  S.extra.length + S.words.length + (S.turns.map fun t => t.2.size + 1).sum +
    (S.inputs.map fun t => t.2.size + 1).sum + S.carried.length

end SharedPositions

/-- **The encoding of the output.** -/
abbrev sharedPositionsBits (R : RecordDatum L) : BitEncoding (SharedPositions R) :=
  prodBitEncoding decoProgramBits (prodBitEncoding (listBitEncoding gwBits)
    (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding (decoSelBits natBitEncoding)))
      (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding (decoSelBits natBitEncoding)))
        (listBitEncoding (prodBitEncoding natBitEncoding
          (prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding))
            natBitEncoding))))))

/-! ## Compact values -/

variable {R : RecordDatum L}

/-- **A selected word with the summed letters erased** (Lemmas 14.36 and 14.37: the physical rails are summed,
never selected):
its selected letters whose letter is not summed, in order. -/
def eraseSummed (sm : Fin R.letters → Bool) (w : SelWord R) : SelWord R := w.filter fun s => !sm s.1

/-- **A compact value reads the selected letters of a value off the summed letters**
(Lemmas 14.34 and 14.37): the compact value
`τ` refers only to the standalone nodes, and at every reading whose decorations are the values of the shared group words
and which reads the letters `rail` as summed letters, `τ` over the standalone nodes, its members the values of their
group words, reads the selected letters of `σ` over `P`, its members the values of their terms, both with the summed
letters erased. -/
def SameLetters (rail : Letter → Bool) (sm : Fin R.letters → Bool) (P : DecoProgram) (S : SharedPositions R)
    (τ : DecoSel R ℕ) (σ : DecoSel R AccTerm) : Prop :=
  DecoSel.RefsBelow S.extra.length τ ∧ ∀ (leaf : ℕ → R.Perms) (D : DecoReading R),
    (∀ h, D.decoVal h = groupWordValue S.words leaf h) → (∀ a, rail a = true → sm (D.lo a) = true) →
      eraseSummed sm (DecoSel.den S.extra D (τ.map (groupWordValue S.words leaf))) =
        eraseSummed sm (DecoSel.den P D (σ.map (AccTerm.eval leaf (fun _ => 1))))

/-- **The carried positions off the rails**: those whose decorated letter of the program is not a letter of `rail`. -/
def carriedOff (rail : Letter → Bool) (P : DecoProgram) (cs : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) :
    List (AccTerm × (ℕ × ℕ × Bool) × ℕ) :=
  cs.filter fun c => ((decoWordAt P c.2.1.1 c.2.1.2.2)[c.2.1.2.1]?).all fun t => !rail t.1

/-- **The output holds the compact form of an instrumented elimination** `W` over the program `P`
(Lemmas 14.34 and 14.37), off
the summed letters `sm` and the rails `rail`: the unit at address `0` of the group words; the keys of the oracle of `W`,
each with a compact value reading its selected letters off the summed letters; at every island strip of the expression
of `W` (`isStrip`) the pair `.cat (.ref j 0 b) (.ref j 0 !b)` of the two runs of one standalone node under the unit; the
carried positions of `W` off the rails in order, each member a group word with the value of its term; at every key of
the input values `inp` (the transport nodes) one reference reading its selected letters off the summed letters. -/
def PositionsSharedAt (rail : Letter → Bool) (sm : Fin R.letters → Bool) (P : DecoProgram) (W : NodeW R)
    (isStrip : ℕ → Bool) (inp : List (ℕ × DecoSel R AccTerm)) (S : SharedPositions R) : Prop :=
  S.words[0]? = some .one ∧
  S.turns.map Prod.fst = W.2.2.1.map Prod.fst ∧
  (∀ off σ, W.2.2.1.lookup off = some σ → ∃ τ, S.turns.lookup off = some τ ∧ SameLetters rail sm P S τ σ) ∧
  (∀ off l s t, StripAt isStrip W.1 off l s t →
    ∃ j b, j < S.extra.length ∧ S.turns.lookup off = some (.cat (.ref j 0 b) (.ref j 0 (!b)))) ∧
  S.carried.map (fun c => c.2) = (carriedOff rail P W.2.2.2).map (fun c => c.2) ∧
  (∀ leaf : ℕ → R.Perms, S.carried.map (fun c => groupWordValue S.words leaf c.1) =
    (carriedOff rail P W.2.2.2).map (fun c => c.1.eval leaf (fun _ => 1))) ∧
  S.inputs.map Prod.fst = inp.map Prod.fst ∧
  (∀ off σ, inp.lookup off = some σ → ∃ j g b, S.inputs.lookup off = some (.ref j g b) ∧
    SameLetters rail sm P S (.ref j g b) σ)

end SymPlGH.Record.Direct
