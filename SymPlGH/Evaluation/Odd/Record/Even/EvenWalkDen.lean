module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkOps
public import SymPlGH.Complexity.Structured.FramedListPrefixRange

/-!
# The selected word of a prefix of a term

See Section 14. Where the evaluator reads the letters of a term
(at a leaf of the expression, at a table entry of bounded size, at the letter carried by a transport, at the slots of
an oracle value), it reads a prefix of known length. The `i`-th letter of a term is the selected word of the prefix of
one letter of its suffix after `i` letters; such a term has references to nodes of at most one letter only, read in
the slot data. So the prefix of `n` letters of the selected word is read by `n` cuts (`denPrefix_tokens`,
`denPrefixProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The letters of a word one by one, up to `n`. -/
theorem flatten_take_one {α : Type} (w : List α) :
    ∀ n : ℕ, ((List.range n).map fun i => (w.drop i).take 1).flatten = w.take n
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.flatten_append, flatten_take_one w n, List.take_add]
      simp

/-- **The selected word of the prefix of `n` letters of a term from its tokens**, one letter at a time. -/
def denPrefix (C : DCtx R) (sl : List (NodeSlots R)) (ts : List (Tok R)) (rng : List ℕ) : SelWord R :=
  (rng.map fun i => denToks sl ((termTakeProgram R).run (C, ((termDropProgram R).run (C, (ts, i)), 1)))).flatten

variable (P : DecoProgram) (D : DecoReading R)

/-- **The prefix of `n` letters of the selected word of a term**, read by single-letter cuts. -/
theorem denPrefix_tokens {K : ℕ} (hK : 1 ≤ K) (lens : List ℕ) (vals : List R.Perms)
    (hC : DCtx.Fits (P, lens, vals) D) (sl : List (NodeSlots R))
    (hsl : ∀ j, sl.getD j emptySlots = wordSlots K D (P.word j)) (σ : DecoSel R R.Perms) (hσ : NoDupRef σ) (n : ℕ) :
    denPrefix (P, lens, vals) sl σ.tokens (List.range n) = (DecoSel.den P D σ).take n := by
  rw [denPrefix, ← flatten_take_one]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  have hd : NoDupRef (DecoSel.drop P D i σ) := noDupRef_drop P D i σ hσ
  have ht : NoDupRef (DecoSel.take P D 1 (DecoSel.drop P D i σ)) := noDupRef_take P D 1 _ hd
  have hl : DecoSel.len P (DecoSel.take P D 1 (DecoSel.drop P D i σ)) ≤ K := by
    rw [DecoSel.len_eq P D, DecoSel.den_take, List.length_take]
    omega
  rw [termDropProgram_run D (P, lens, vals) hC σ hσ i, termTakeProgram_run D (P, lens, vals) hC _ hd 1,
    denToks_tokens K P D sl hsl _ (shortRefs_of_len P K _ ht hl), DecoSel.den_take, DecoSel.den_drop]

/-! ## The program -/

/-- The single-letter cut at a position, as a program. -/
def denAtProgram : Program (ℕ × ((DCtx R × List (NodeSlots R)) × List (Tok R))) (SelWord R)
    (prodBitEncoding NB (prodBitEncoding (prodBitEncoding (dctxBits R) (listBitEncoding nodeSlotsBits)) (termBits R)))
    swBits :=
  let X := prodBitEncoding NB (prodBitEncoding (prodBitEncoding (dctxBits R) (listBitEncoding (nodeSlotsBits (R := R))))
    (termBits R))
  let i : Program _ ℕ X NB := projectFirst _ _
  let C : Program _ (DCtx R) X (dctxBits R) := (projectFirst _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
  let sl : Program _ (List (NodeSlots R)) X (listBitEncoding nodeSlotsBits) :=
    (projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
  let ts : Program _ (List (Tok R)) X (termBits R) := (projectSecond _ _).comp (projectSecond _ _)
  let dr : Program _ (List (Tok R)) X (termBits R) := (termDropProgram R).comp (C.fanout (ts.fanout i))
  let tk : Program _ (List (Tok R)) X (termBits R) := (termTakeProgram R).comp (C.fanout (dr.fanout (constant _ NB 1)))
  (denToksProgram (R := R)).comp (tk.fanout sl)

/-- The program of the selected word at a position returns the denotation of the one-letter prefix of the suffix of
the term after that position. -/
@[simp] theorem denAtProgram_run (i : ℕ) (C : DCtx R) (sl : List (NodeSlots R)) (ts : List (Tok R)) :
    (denAtProgram (R := R)).run (i, ((C, sl), ts)) =
      denToks sl ((termTakeProgram R).run (C, ((termDropProgram R).run (C, (ts, i)), 1))) := by
  simp [denAtProgram]

/-- **The selected word of a prefix of a term, as a program**, on the list of the positions read. -/
def denPrefixProgram : Program (((DCtx R × List (NodeSlots R)) × List (Tok R)) × List ℕ) (SelWord R)
    (prodBitEncoding (prodBitEncoding (prodBitEncoding (dctxBits R) (listBitEncoding nodeSlotsBits)) (termBits R))
      (listBitEncoding NB)) swBits :=
  (flattenFramedList slotBits).comp ((mapFramedList (denAtProgram (R := R))).comp
    ((attachRetainedToFramedList NB _).comp ((projectSecond _ _).fanout (projectFirst _ _))))

/-- The program of the selected words of a prefix returns `denPrefix`. -/
@[simp] theorem denPrefixProgram_run (C : DCtx R) (sl : List (NodeSlots R)) (ts : List (Tok R)) (rng : List ℕ) :
    (denPrefixProgram (R := R)).run (((C, sl), ts), rng) = denPrefix C sl ts rng := by
  simp [denPrefixProgram, denPrefix, Function.comp_def]

end SymPlGH.Evaluation.Odd.Record.EvenProg
