module

public import SymPlGH.Even.Direct.TD.TDKappaP
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold
public import SymPlGH.Evaluation.Odd.Record.LegRoot
public import SymPlGH.Evaluation.Odd.Record.KindTokens
public import SymPlGH.Evaluation.Summation.TupleRecoding
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# The codes and the leaves of a tuple of code legs as programs

Lemma 14.36 with Theorem 12.10 (the block record: a tuple of code legs stands for the codes
of the variables when every block of legs is the block of a code of the kind of its variable) and
Lemmas 14.34 and 14.37 (the
leaves of the variables at the lifts).

* `blockDecodeProgram`: **the code of a block of legs as a program**, one pass over the legs keeping the codes of the kind
  whose block agrees with the legs read so far (`blockDecodeProgram_run`);
* `routeCodesProgram`: **the codes of a tuple of code legs**, every block of the legs decoded with the kind of its variable
  (`routeCodesP_run`: the codes of which the tuple is the blocks);
* `routeLeavesProgram`: **the leaves of the variables at the lifts at a tuple of code legs** (`routeLeavesP_run`:
  `liftLeaf` at the codes of the tuple).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation (Decodes blocksOf blockStart finSigmaFinEquiv_val)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run enumProgram enumProgram_run takeP takeP_run
  dropP dropP_run)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The decoder of a block -/

section Decoder

variable {K : Type} [Fintype K] {d q : ℕ} (β : K → Fin d → Option (List (Fin q))) (W : ℕ)

/-- The state of the decoder of a block: the kind, the codes whose block agrees with the legs read so far, and the
number of the legs read. -/
abbrev DecodeState (K : Type) (d W : ℕ) : Type := K × Finset (Fin d) × Fin (W + 2)

/-- The first state of the decoder at a kind: the codes of the kind. -/
def decodeInit (κ : K) : DecodeState K d W :=
  (κ, Finset.univ.filter fun c => (β κ c).isSome, 0)

/-- One leg read by the decoder: the codes whose block has the leg at the place. -/
def decodeStep (x : DecodeState K d W × Fin q) : DecodeState K d W :=
  (x.1.1, x.1.2.1.filter (fun c => ((β x.1.1 c).getD [])[x.1.2.2.val]? = some x.2),
    ⟨min (x.1.2.2.val + 1) (W + 1), by omega⟩)

/-- The code at the end of the decoder: the first code kept whose block has the number of the legs read. -/
def decodeFinish (dflt : Fin d) (x : DecodeState K d W) : Fin d :=
  ((List.finRange d).find? fun c => decide (c ∈ x.2.1 ∧ (β x.1 c).map List.length = some x.2.2.val)).getD dflt

omit [Fintype K] in
/-- **The decoder after a list of legs** keeps the codes whose block agrees with the legs. -/
theorem foldl_decodeStep (κ : K) : ∀ l : List (Fin q), (hl : l.length ≤ W + 1) →
    l.foldl (fun s b => decodeStep β W (s, b)) (decodeInit β W κ) =
      (κ, Finset.univ.filter (fun c => (β κ c).isSome ∧ ∀ i < l.length, ((β κ c).getD [])[i]? = l[i]?),
        ⟨l.length, by omega⟩) := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
      intro _
      simp only [List.foldl_nil, decodeInit, List.length_nil, Nat.not_lt_zero, false_imp_iff, implies_true,
        and_true]
      rfl
  | append_singleton l b ih =>
      intro hl
      rw [List.length_append, List.length_singleton] at hl
      rw [List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      simp only [decodeStep, List.length_append, List.length_singleton]
      refine Prod.ext rfl (Prod.ext ?_ (Fin.ext ?_))
      · ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hs, hpre⟩, hlast⟩
          refine ⟨hs, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · rw [List.getElem?_append_left hi]
            exact hpre i hi
          · rw [List.getElem?_concat_length]
            exact hlast
        · rintro ⟨hs, hall⟩
          refine ⟨⟨hs, fun i hi => ?_⟩, ?_⟩
          · rw [hall i (by omega), List.getElem?_append_left hi]
          · rw [hall l.length (by omega), List.getElem?_concat_length]
      · simp only
        omega

omit [Fintype K] in
/-- **The decoder ends at the code of the legs** when the legs are the block of a code of the kind and no other
code of the kind has that block. -/
theorem decodeFinish_foldl (dflt : Fin d) {κ : K} {c : Fin d} {l : List (Fin q)} (hc : β κ c = some l)
    (hinj : ∀ c', β κ c' = some l → c' = c) (hl : l.length ≤ W + 1) :
    decodeFinish β W dflt (l.foldl (fun s b => decodeStep β W (s, b)) (decodeInit β W κ)) = c := by
  rw [foldl_decodeStep β W κ l hl]
  have key : ∀ c', (c' ∈ Finset.univ.filter (fun c => (β κ c).isSome ∧
      ∀ i < l.length, ((β κ c).getD [])[i]? = l[i]?) ∧ (β κ c').map List.length = some l.length) ↔ c' = c := by
    intro c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, hpre⟩, hlen⟩
      obtain ⟨l', hl', hlen'⟩ := Option.map_eq_some_iff.mp hlen
      rw [hl'] at hpre
      simp only [Option.getD_some] at hpre
      refine hinj c' (hl'.trans (congrArg some (List.ext_getElem? fun i => ?_)))
      by_cases hi : i < l.length
      · exact hpre i hi
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rintro rfl
      refine ⟨⟨by rw [hc]; rfl, fun i _ => by rw [hc]; rfl⟩, by rw [hc]; rfl⟩
  unfold decodeFinish
  have hex : ((List.finRange d).find? fun c' => decide (c' ∈ Finset.univ.filter (fun c => (β κ c).isSome ∧
      ∀ i < l.length, ((β κ c).getD [])[i]? = l[i]?) ∧ (β κ c').map List.length = some l.length)).isSome := by
    rw [List.find?_isSome]
    exact ⟨c, List.mem_finRange c, decide_eq_true ((key c).mpr rfl)⟩
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hex
  have hp := List.find?_some hc'
  rw [decide_eq_true_iff, key] at hp
  simp only [hc', hp, Option.getD_some]

variable [Inhabited K] (eK : BitEncoding K)

/-- The largest size of the code of a state of the decoder. -/
def decodeStateCap : ℕ :=
  (Finset.univ : Finset (DecodeState K d W)).sup (finTypeBits (DecodeState K d W)).size

/-- **The code of a block of legs as a program**: one pass over the legs from the codes of the kind, keeping the
codes whose block agrees with the legs read so far; at the end the code whose block has the number of the legs read. -/
def blockDecodeProgram (dflt : Fin d) : Program (K × List (Fin q)) (Fin d)
    (prodBitEncoding eK (listBitEncoding (finBitEncoding q))) (finBitEncoding d) :=
  let SE := finTypeBits (DecodeState K d W)
  let stepP : Program (DecodeState K d W × Fin q) (DecodeState K d W) (prodBitEncoding SE (finBitEncoding q)) SE :=
    ofFiniteDomain _ _ (decodeStep β W)
  let foldP : Program (DecodeState K d W × List (Fin q)) (DecodeState K d W)
      (prodBitEncoding SE (listBitEncoding (finBitEncoding q))) SE :=
    EvenProg.boundedFold SE (finBitEncoding q) stepP (decodeInit β W default) (decodeStateCap (K := K) (d := d) W) 0
  (ofFiniteDomain SE (finBitEncoding d) (decodeFinish β W dflt)).comp
    (foldP.comp (((ofFiniteDomain eK SE (decodeInit β W)).comp (projectFirst _ _)).fanout (projectSecond _ _)))

/-- Running the block decoding program is the finished fold of the decoding step. -/
theorem blockDecodeProgram_run_foldl (dflt : Fin d) (κ : K) (l : List (Fin q)) :
    (blockDecodeProgram β W eK dflt).run (κ, l) =
      decodeFinish β W dflt (l.foldl (fun s b => decodeStep β W (s, b)) (decodeInit β W κ)) := by
  simp only [blockDecodeProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run]
  rw [EvenProg.boundedFold_run _ _ _ _ _ 0 (decodeInit β W κ) l (fun _ _ _ => by
    simp only [pow_zero, mul_one]
    exact Finset.le_sup (f := (finTypeBits (DecodeState K d W)).size) (Finset.mem_univ _))]
  simp only [ofFiniteDomain_run]

/-- **The program decodes the block of a code** of a kind, when no other code of the kind has that block. -/
theorem blockDecodeProgram_run (dflt : Fin d) {κ : K} {c : Fin d} {l : List (Fin q)} (hc : β κ c = some l)
    (hinj : ∀ c', β κ c' = some l → c' = c) (hl : l.length ≤ W + 1) :
    (blockDecodeProgram β W eK dflt).run (κ, l) = c := by
  rw [blockDecodeProgram_run_foldl]
  exact decodeFinish_foldl β W dflt hc hinj hl

end Decoder

/-! ## The blocks of a tuple of code legs -/

section Blocks

/-- The total size of the blocks before a block, as the sum of the first sizes. -/
theorem blockStart_eq_sum_take {m : ℕ} (s : Fin m → ℕ) (j : Fin m) : blockStart s j = ((List.ofFn s).take j).sum := by
  unfold blockStart
  suffices h : ∀ n ≤ m, (∑ x ∈ Finset.range n, if h : x < m then s ⟨x, h⟩ else 0) = ((List.ofFn s).take n).sum from
    h j j.isLt.le
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega), List.take_add_one, List.sum_append, List.getElem?_ofFn]
      simp [show n < m by omega]

/-- **The legs of a block of a tuple** are the legs after the earlier blocks. -/
theorem take_drop_ofFn {m : ℕ} (s : Fin m → ℕ) {D : ℕ} (t : Fin (∑ j, s j) → Fin D) (j : Fin m) :
    ((List.ofFn t).drop (blockStart s j)).take (s j) = List.ofFn (blocksOf s t j) := by
  have hle : blockStart s j + s j ≤ ∑ j, s j := by
    have h1 := List.sum_take_add_sum_drop (List.ofFn s) (j + 1)
    rw [List.take_add_one, List.sum_append, List.getElem?_ofFn, List.sum_ofFn] at h1
    simp only [j.isLt, ↓reduceDIte, Option.toList_some, List.sum_singleton, Fin.eta] at h1
    rw [blockStart_eq_sum_take]
    omega
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, blocksOf]
    congr 1
    apply Fin.ext
    rw [finSigmaFinEquiv_val]

end Blocks

/-! ## The codes of a tuple of code legs -/

section Codes

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q d : ℕ}
  (CL : RecordCodeLegs R laws q) (code : R.Perms ↪ Fin d)

/-- The block of a code of a kind, as a list of legs. -/
def kindBlockList (κ : Fin (R.letters + 1)) (c : Fin d) : Option (List (Fin q)) :=
  (CL.kindBlocks code κ c).map List.ofFn

/-- The largest width of a kind. -/
def kindWidthMax : ℕ := (Finset.univ : Finset (Fin (R.letters + 1))).sup CL.kindWidth

/-- The kind width of a kind is at most the maximal kind width. -/
theorem kindWidth_le_max (κ : Fin (R.letters + 1)) : CL.kindWidth κ ≤ kindWidthMax CL :=
  Finset.le_sup (f := CL.kindWidth) (Finset.mem_univ κ)

/-- Two codes of a kind with one block are equal. -/
theorem kindBlockList_inj {κ : Fin (R.letters + 1)} {c c' : Fin d} {l : List (Fin q)}
    (h : kindBlockList CL code κ c = some l) (h' : kindBlockList CL code κ c' = some l) : c' = c := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨x', hx', e⟩ := Option.map_eq_some_iff.mp h'
  obtain rfl : x' = x := List.ofFn_injective e
  exact CL.atomBlock_injective code _ c' c x' hx' hx

variable {C : Type} {bits : BitEncoding C} (KDP : Program C (List (Fin (R.letters + 1))) bits (kindListBits R.letters))

/-- **The codes of a tuple of code legs as a program**: for every variable, in the order of the kinds of `KDP`, the
legs after the blocks of the earlier variables, as many as the width of its kind, decoded with its kind. -/
def routeCodesProgram : Program (C × List (Fin q)) (List (Fin d)) (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    (listBitEncoding (finBitEncoding d)) :=
  let kindsProgram : Program (C × List (Fin q)) (List (Fin (R.letters + 1)))
      (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) (kindListBits R.letters) :=
    KDP.comp (projectFirst _ _)
  let tP : Program (C × List (Fin q)) (List (Fin q)) (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
      (listBitEncoding (finBitEncoding q)) :=
    projectSecond _ _
  let widthP : Program (Fin (R.letters + 1)) ℕ (kindBits R.letters) NB := ofFiniteDomain _ NB CL.kindWidth
  let jProgram : Program ((ℕ × Fin (R.letters + 1)) × (C × List (Fin q))) ℕ
      (prodBitEncoding (prodBitEncoding NB (kindBits R.letters))
        (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))) NB :=
    (projectFirst _ _).comp (entProgram _)
  let κP : Program ((ℕ × Fin (R.letters + 1)) × (C × List (Fin q))) (Fin (R.letters + 1))
      (prodBitEncoding (prodBitEncoding NB (kindBits R.letters))
        (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))) (kindBits R.letters) :=
    (projectSecond _ _).comp (entProgram _)
  let startP := naturalListSum.comp (mapWithProgram (takeP jProgram (inProgram kindsProgram)) (widthP.comp (entProgram _)))
  let blockP := takeP (widthP.comp κP) (dropP startP (inProgram tP))
  mapWithProgram (enumProgram kindsProgram)
    ((blockDecodeProgram (kindBlockList CL code) (kindWidthMax CL) (kindBits R.letters) (code 1)).comp (κP.fanout blockP))

end Codes

/-! ## The leaves of a tuple of code legs -/

section Leaves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) {q d : ℕ} (CL : RecordCodeLegs RT laws q) (code : RT.Perms ↪ Fin d)
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {C : Type} {bits : BitEncoding C}
  (TWP : Program C (List CToken × WordProgram) bits
    (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)))
  (KDP : Program C (List (Fin (RT.letters + 1))) bits (kindListBits RT.letters))

/-- **The leaves of the variables at the lifts at a tuple of code legs as a program** (`leafList`): the occurrences of
the variables with their right lifts, from the tokens and the words of the context, each with the code of its variable
decoded from the tuple. -/
def routeLeavesProgram : Program (C × List (Fin q)) (List (RT.Perms × H))
    (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) (listBitEncoding (tdPairBits RT H)) :=
  (leafListProgram T code X letterP letter_run).comp
    ((TWP.comp (projectFirst _ _)).fanout (routeCodesProgram CL code KDP))

end Leaves

end SymPlGH.Record.Direct
