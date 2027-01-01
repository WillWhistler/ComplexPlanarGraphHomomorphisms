module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripTurns
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# The labels of the readings of the word subdivisions at the word offsets

Lemma 14.36 (the readings of the far and the dual letters of a word
subdivision), with the quotient lemma of Lemma 12.4.

A word node has at most `B - 1` turn slots. A reading of a far or a dual letter of a word subdivision reads the turn
`k < B` of the oracle value at the word offset `o` of the table of the subdivision; its place is `B * o + k`. Its label
is the code `enc` of the turn there, or of its absence (`stripOffLab`), read from the turns at the word offset computed
from the codes (`turnOffP`) by a query program (`stripOffQ`). With these labels the descriptors of the cores followed
by the readings of the word subdivisions, read at the codes of the tuples, give every reading the code of the turn at
its place (`withStrips_comap_labR_stripOff`).

The turn tuple of a node is the concatenation of the slots of the oracle values at its word nodes
(`oracleTurns_eq_flatMap`); where the oracle fits, the value at the word node `i` has as many slots as the node has
turn slots (`OracleFits.den_length`, `wordTurnLens`). So a turn at a word offset of a node is an entry of the turn
tuple at a place independent of the fitting oracle, and an absent turn is the entry past the end of the turn tuple
(`oracleTurns_entry_of_offset`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Record.Direct.CompileProg (NB)

/-! ## The turns at the word offsets -/

section Offsets

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) {n : ℕ}
  {S : CouponSignature n} (wp : CExpr S → List ℕ) (A : SelAlg R)

/-- **The numbers of the turn slots of the word nodes of a node**, in the order of the word nodes. -/
def wordTurnLens : CExpr S → List ℕ
  | .comp f g => wordTurnLens f ++ wordTurnLens g
  | .tensor f g => wordTurnLens f ++ wordTurnLens g
  | .table l s t => [(wp (.table l s t)).length]
  | .identity q => [(wp (.identity q)).length]
  | .cup q => [(wp (.cup q)).length]
  | .cap q => [(wp (.cap q)).length]
  | _ => []

/-- There is one word turn length per word node. -/
theorem length_wordTurnLens : ∀ c : CExpr S, (wordTurnLens wp c).length = nWord c
  | .comp f g => by simp only [wordTurnLens, nWord, List.length_append, length_wordTurnLens f, length_wordTurnLens g]
  | .tensor f g => by
      simp only [wordTurnLens, nWord, List.length_append, length_wordTurnLens f, length_wordTurnLens g]
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl

/-- **The turn tuple read from an oracle is the concatenation of the slots of its values at the word nodes.** -/
theorem oracleTurns_eq_flatMap (O : ℕ → A.Sel) : ∀ (c : CExpr S) (off : ℕ),
    oracleTurns hr A O c off = (List.range (nWord c)).flatMap fun i => selTurns hr (A.den (O (off + i)))
  | .comp f g, off => by
      rw [oracleTurns, oracleTurns_eq_flatMap O f off, oracleTurns_eq_flatMap O g (off + nWord f), nWord,
        List.range_add, List.flatMap_append, List.flatMap_map]
      simp only [Nat.add_assoc]
  | .tensor f g, off => by
      rw [oracleTurns, oracleTurns_eq_flatMap O f off, oracleTurns_eq_flatMap O g (off + nWord f), nWord,
        List.range_add, List.flatMap_append, List.flatMap_map]
      simp only [Nat.add_assoc]
  | .table _ _ _, off => by simp [oracleTurns, nWord]
  | .identity _, off => by simp [oracleTurns, nWord]
  | .cup _, off => by simp [oracleTurns, nWord]
  | .cap _, off => by simp [oracleTurns, nWord]
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl

variable {wp A}

/-- **Where the oracle fits a node, its value at the word node `i` has as many letters as that node has turn
slots.** -/
theorem OracleFits.den_length {O : ℕ → A.Sel} {Q : CExpr S → A.Sel → Prop} :
    ∀ {c : CExpr S} {off : ℕ}, OracleFits wp A O Q c off → ∀ i < nWord c,
      (A.den (O (off + i))).length = (wordTurnLens wp c).getD i 0
  | .comp f g, off, h, i, hi => by
      by_cases hf : i < nWord f
      · rw [wordTurnLens, List.getD_append _ _ _ _ (by rw [length_wordTurnLens]; exact hf)]
        exact OracleFits.den_length h.1 i hf
      · have hg := OracleFits.den_length h.2 (i - nWord f) (by simp only [nWord] at hi; omega)
        rw [wordTurnLens, List.getD_append_right _ _ _ _ (by rw [length_wordTurnLens]; omega),
          length_wordTurnLens, ← hg]
        congr 3
        omega
  | .tensor f g, off, h, i, hi => by
      by_cases hf : i < nWord f
      · rw [wordTurnLens, List.getD_append _ _ _ _ (by rw [length_wordTurnLens]; exact hf)]
        exact OracleFits.den_length h.1 i hf
      · have hg := OracleFits.den_length h.2 (i - nWord f) (by simp only [nWord] at hi; omega)
        rw [wordTurnLens, List.getD_append_right _ _ _ _ (by rw [length_wordTurnLens]; omega),
          length_wordTurnLens, ← hg]
        congr 3
        omega
  | .table _ _ _, off, h, i, hi => by
      obtain rfl : i = 0 := by simp only [nWord] at hi; omega
      simpa [wordTurnLens] using h.1
  | .identity _, off, h, i, hi => by
      obtain rfl : i = 0 := by simp only [nWord] at hi; omega
      simpa [wordTurnLens] using h.1
  | .cup _, off, h, i, hi => by
      obtain rfl : i = 0 := by simp only [nWord] at hi; omega
      simpa [wordTurnLens] using h.1
  | .cap _, off, h, i, hi => by
      obtain rfl : i = 0 := by simp only [nWord] at hi; omega
      simpa [wordTurnLens] using h.1
  | .occ _, _, _, i, hi => absurd hi (by simp [nWord])
  | .read _, _, _, i, hi => absurd hi (by simp [nWord])
  | .select _, _, _, i, hi => absurd hi (by simp [nWord])

/-- An entry of a concatenation of lists at the lengths of the lists before it moved by a position in its list. -/
theorem getElem?_flatMap_range {α : Type} (F : ℕ → List α) :
    ∀ (m i k : ℕ), i < m → k < (F i).length →
      ((List.range m).flatMap F)[((List.range i).map fun i' => (F i').length).sum + k]? = (F i)[k]?
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | m + 1, i, k, hi, hk => by
      have hlen : ∀ j, ((List.range j).flatMap F).length = ((List.range j).map fun i' => (F i').length).sum := by
        intro j
        rw [List.length_flatMap]
      rw [List.range_succ, List.flatMap_append]
      by_cases him : i < m
      · have hsub : ((List.range i).map fun i' => (F i').length).sum + k < ((List.range m).flatMap F).length := by
          have := hlen m
          rw [this]
          obtain ⟨t, rfl⟩ : ∃ t, m = i + 1 + t := ⟨m - (i + 1), by omega⟩
          rw [List.range_add, List.map_append, List.sum_append, List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          omega
        rw [List.getElem?_append_left hsub]
        exact getElem?_flatMap_range F m i k him hk
      · obtain rfl : i = m := by omega
        rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
        simp

variable {hr}

/-- **A turn at a word offset of a node is an entry of its turn tuple** (Lemma 14.36): at a family of oracles
fitting the node on a domain, the turn `k < B` of the first `B` slots of the value at the word offset `o` (none past
the word nodes) is the entry of the turn tuple at one place for the whole domain; an absent turn is the entry past
the end. -/
theorem oracleTurns_entry_of_offset {Q : CExpr S → A.Sel → Prop} {ι : Type} (D : ι → Prop) (Oa : ι → ℕ → A.Sel)
    (c : CExpr S) (off : ℕ) (hfit : ∀ a, D a → OracleFits wp A (Oa a) Q c off) (B : ℕ) (T : ι → List (Fin d))
    (o k : ℕ) (hk : k < B)
    (hT : ∀ a, D a → T a = if o < nWord c then (selTurns hr (A.den (Oa a (off + o)))).take B else []) :
    ∃ j : ℕ, ∀ a, D a → (T a)[k]? = (oracleTurns hr A (Oa a) c off)[j]? := by
  have hend : ∀ a, D a → (oracleTurns hr A (Oa a) c off)[turnLen wp c]? = none := fun a ha =>
    List.getElem?_eq_none (by rw [length_oracleTurns hr c off (hfit a ha)])
  by_cases ho : o < nWord c
  · by_cases hl : k < (wordTurnLens wp c).getD o 0
    · refine ⟨((List.range o).map fun i' => (wordTurnLens wp c).getD i' 0).sum + k, fun a ha => ?_⟩
      have hF : ∀ i < nWord c, (selTurns hr (A.den (Oa a (off + i)))).length = (wordTurnLens wp c).getD i 0 :=
        fun i hi => by rw [length_selTurns, (hfit a ha).den_length i hi]
      rw [hT a ha]
      simp only [ho, ↓reduceIte]
      rw [List.getElem?_take_of_lt hk, oracleTurns_eq_flatMap]
      have hsum : ((List.range o).map fun i' => (wordTurnLens wp c).getD i' 0) =
          (List.range o).map fun i' => (selTurns hr (A.den (Oa a (off + i')))).length :=
        List.map_congr_left fun i hi => (hF i (by rw [List.mem_range] at hi; omega)).symm
      rw [hsum, getElem?_flatMap_range (fun i => selTurns hr (A.den (Oa a (off + i)))) (nWord c) o k ho
        (by rw [hF o ho]; exact hl)]
    · refine ⟨turnLen wp c, fun a ha => ?_⟩
      rw [hend a ha, hT a ha]
      simp only [ho, ↓reduceIte]
      refine List.getElem?_eq_none ?_
      rw [List.length_take, length_selTurns, (hfit a ha).den_length o ho]
      omega
  · refine ⟨turnLen wp c, fun a ha => ?_⟩
    rw [hend a ha, hT a ha]
    simp [ho]

end Offsets

/-! ## The labels of the readings at the word offsets -/

section Labels

variable {Context : Type} {bits : BitEncoding Context} {d r : ℕ}
  (turnOffP : Program ((Context × List (Fin d)) × ℕ) (List (Fin d))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding d))) NB)
    (listBitEncoding (finBitEncoding d))) (B : ℕ) (enc : Option (Fin d) → Fin r)

/-- **The query of the label of a reading of a word subdivision at the word offsets**: at the place `p`, the code of
the turn `p % B` of the turns at the word offset `p / B` computed from the codes. -/
def stripOffQ : Program ((Context × ℕ) × List (Fin d)) (Fin r) (labelQueryBits bits d) (finBitEncoding r) :=
  let pP : Program ((Context × ℕ) × List (Fin d)) ℕ (labelQueryBits bits d) NB :=
    (projectSecond _ _).comp (projectFirst _ _)
  let dm : Program ((Context × ℕ) × List (Fin d)) (ℕ × ℕ) (labelQueryBits bits d)
      (prodBitEncoding natBitEncoding natBitEncoding) :=
    naturalDivMod.comp (pP.fanout (constant _ NB B))
  (ofFiniteDomain (optionBitEncoding (finBitEncoding d)) (finBitEncoding r) enc).comp
    (EvenProg.getDP ((projectSecond _ _).comp dm)
      ((mapFramedList (optionSome (finBitEncoding d))).comp
        (turnOffP.comp ((((projectFirst _ _).comp (projectFirst _ _)).fanout (projectSecond _ _)).fanout
          ((projectFirst _ _).comp dm)))) none)

/-- The strip offset query program computes the query. -/
theorem stripOffQ_run (x : Context) (p : ℕ) (zl : List (Fin d)) :
    (stripOffQ turnOffP B enc).run ((x, p), zl) = enc ((turnOffP.run ((x, zl), p / B))[p % B]?) := by
  simp only [stripOffQ, Program.comp_run, EvenProg.getDP_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, mapFramedList_run, ofFiniteDomain_run, constant_run, naturalDivMod_run]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (turnOffP.run ((x, zl), p / B))[p % B]? <;> rfl

/-- **The label of a reading of a word subdivision at the place `p`**: the code of the turn `p % B` at the word offset
`p / B`. -/
def stripOffLab (arity : Context → ℕ) (x : Context) (p : ℕ) (z : Fin (arity x) → Fin d) : Fin r :=
  enc ((turnOffP.run ((x, List.ofFn z), p / B))[p % B]?)

/-- The strip offset program at a context, position and tuple returns the strip offset label. -/
theorem strip_off_read (arity : Context → ℕ) (x : Context) (p : ℕ) (z : Fin (arity x) → Fin d) :
    (stripOffQ turnOffP B enc).run ((x, p), List.ofFn z) = stripOffLab turnOffP B enc arity x p z :=
  stripOffQ_run turnOffP B enc x p (List.ofFn z)

variable {arity₀ : Context → ℕ} {Ξ Θ : Type} {eΞ : BitEncoding Ξ} {eΘ : BitEncoding Θ}
  (Lb : DescLabels bits d r arity₀ (readDescBits eΞ) eΘ)
  (sP : Program Context (List (ℕ × ℕ × (Ξ × Option ℕ))) bits (listBitEncoding (stripDescBits eΞ)))
  (valsS : List (Fin r)) {q : ℕ} (arity : Context → ℕ)
  (codesP : Program (Context × List (Fin q)) (List (Fin d)) (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    (listBitEncoding (finBitEncoding d)))

/-- **The label of a reading of a word subdivision at the codes of a tuple is the code of the turn at its place**: the
turn `p % B` of the turns at the word offset `p / B` computed from the codes read off the tuple. -/
theorem withStrips_comap_labR_stripOff (x : Context) (dsc : ℕ × ℕ × (Ξ × Option ℕ)) (p : ℕ)
    (hp : dsc.2.2.2 = some p) (a : Fin (arity x) → Fin q) :
    ((withStrips Lb sP valsS (stripOffLab turnOffP B enc arity₀) (stripOffQ turnOffP B enc)
        (strip_off_read turnOffP B enc arity₀)).comap arity codesP).labR x dsc a =
      enc ((turnOffP.run ((x, codesP.run (x, List.ofFn a)), p / B))[p % B]?) := by
  rw [DescLabels.comap_labR]
  rcases dsc with ⟨tc, t, ξ, o⟩
  simp only at hp
  subst hp
  simp only [withStrips, SymPlGH.Record.Direct.CompileProg.ifProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run]
  simp [stripOffQ_run]

end Labels

end SymPlGH.Evaluation.Odd.Record
