module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberTablesCore
public import SymPlGH.Evaluation.Odd.Record.LetterSpan
public import SymPlGH.Evaluation.Odd.Record.CombStaticBounds

/-!
# The tables of the cut members for every list of coloured generators

See Section 15.

A generator of the empty word has a state from the empty word to itself, a multiple `c_g` of the unit of the empty
word (`unit_scalar`, the scalars of the empty word; `genScalar`). Its copies join nothing to the exponent word and
multiply the exponent product by `c_g`: the exponent product of an exponent list is `∏_g c_g^{k_g}` times the exponent
product of the generators of nonempty words with their exponents (`expState_heq_wordGens`), the exponent words and
their classes agree (`expWord_wordGens`, `expColours_wordGens`), and so the cut member of the canonical placement is the
same multiple of the cut member for the generators of nonempty words (`cutMember_wordGens`). The entry of the member is
the entry for the generators of nonempty words (`memberF_spec`) with its first table multiplied by the scalar
(`scaleEntry_semTab`).

The program `MemberProg.tablesWP` (`tablesWP_run`) computes, from the input of the tree format, the two lists of basis
indices and the labels, the word of pieces and its colour codes (`colourPairsProgram`, `colourCodesProgram`), the value
of the root of the comb of the word and the vector tables of its combs with one label each, and then the entry of every
member of the canonical family in the order of `familyIndex` (`MemberProg.memberWP`: the exponents of the generators of
nonempty words, the scalar of the exponent list, the entry `MemberProg.memberP` and the scaled first table). At the empty
word the entries are constants (`entries_nil`). Hence `MemberTablesPer` and `CutMemberTables` hold for every list of
coloured generators (`memberTablesPer_all`, `cutMemberTables_all`), with the letter elements `letterEl`, the unit
expansions, exchange tables and generator expansions over them (`exists_unitCoeffs`, `exists_exchTables`,
`exists_genCoeffs`), and the cap of the fold of the combs (`exists_combFoldP_run_of_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinProg KeyProg CombProg CheckProgram

/-- **A flat map ignores the entries with empty images.** -/
theorem flatMap_filter_of_nil {α β : Type} (p : α → Bool) (f : α → List β) (hf : ∀ a, p a = false → f a = []) :
    ∀ l : List α, l.flatMap f = (l.filter p).flatMap f
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.filter_cons]
    by_cases ha : p a = true
    · simp only [ha, ↓reduceIte, List.flatMap_cons, flatMap_filter_of_nil p f hf l]
    · have ha' : p a = false := by simpa using ha
      simp only [ha', Bool.false_eq_true, ↓reduceIte, hf a ha', List.nil_append, flatMap_filter_of_nil p f hf l]

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : VerificationData R laws)
  {C : Type} {letterOf : C → Fin W.pieces}

/-! ## The generators of nonempty words -/

/-- The generators of nonempty words. -/
abbrev wordGens (gens : List (W.ColouredGen C letterOf)) : List (W.ColouredGen C letterOf) :=
  gens.filter fun g => !g.word.isEmpty

/-- The flags of the generators of nonempty words. -/
abbrev wordFlags (gens : List (W.ColouredGen C letterOf)) : List Bool :=
  gens.map fun g => !g.word.isEmpty

/-- **The exponents of the generators of nonempty words.** -/
def wordExps (gens : List (W.ColouredGen C letterOf)) (ks : List ℕ) : List ℕ :=
  (((W.wordFlags gens).zip ks).filter fun p => p.1).map Prod.snd

/-- The exponents of the non-empty generators: a generator with empty word drops its exponent,
otherwise the exponent is kept. -/
theorem wordExps_cons (g : W.ColouredGen C letterOf) (gs : List (W.ColouredGen C letterOf)) (k : ℕ) (ks : List ℕ) :
    W.wordExps (g :: gs) (k :: ks) = if g.word.isEmpty then W.wordExps gs ks else k :: W.wordExps gs ks := by
  by_cases h : g.word.isEmpty <;> simp [wordExps, h]

/-- With no exponents, the list of word exponents is empty. -/
theorem wordExps_nil_right (gens : List (W.ColouredGen C letterOf)) : W.wordExps gens [] = [] := by
  simp [wordExps]

/-- The generators with non-empty words: a generator with empty word is dropped, otherwise kept. -/
theorem wordGens_cons (g : W.ColouredGen C letterOf) (gs : List (W.ColouredGen C letterOf)) :
    W.wordGens (g :: gs) = if g.word.isEmpty then W.wordGens gs else g :: W.wordGens gs := by
  by_cases h : g.word.isEmpty <;> simp [wordGens, h]

/-- For exponents matching the generators in length, the word exponents and the word generators have
the same length. -/
theorem length_wordExps : ∀ (gens : List (W.ColouredGen C letterOf)) (ks : List ℕ), ks.length = gens.length →
    (W.wordExps gens ks).length = (W.wordGens gens).length
  | [], [], _ => by simp [wordExps]
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | g :: gs, k :: ks, h => by
    have ih := length_wordExps gs ks (by simpa using h)
    rw [wordExps_cons, wordGens_cons]
    by_cases hg : g.word.isEmpty <;> simp [hg, ih]

/-- Copying generators with no exponents gives the empty list. -/
theorem copyList_nil_right : ∀ gs : List (W.ColouredGen C letterOf), copyList gs [] = []
  | [] => rfl
  | _ :: _ => rfl

/-- **The copies of the generators of nonempty words** are the copies of nonempty words. -/
theorem copyList_wordGens : ∀ (gens : List (W.ColouredGen C letterOf)) (ks : List ℕ),
    (copyList gens ks).filter (fun g => !g.word.isEmpty) = copyList (W.wordGens gens) (W.wordExps gens ks)
  | [], _ => by simp [copyList, repSeq]
  | _ :: _, [] => by rw [copyList_nil_right, wordExps_nil_right, copyList_nil_right]; rfl
  | g :: gs, k :: ks => by
    show (List.replicate k g ++ copyList gs ks).filter _ = _
    rw [List.filter_append, List.filter_replicate, copyList_wordGens gs ks, wordExps_cons, wordGens_cons]
    by_cases hg : g.word.isEmpty
    · simp [hg]
    · simp only [hg, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      rfl

/-- The concatenated words of a list of generators equal the concatenated words of its generators
with non-empty words. -/
theorem flatMap_word_filter (cs : List (W.ColouredGen C letterOf)) :
    (cs.flatMap fun g => g.word) = ((cs.filter fun g => !g.word.isEmpty).flatMap fun g => g.word) :=
  flatMap_filter_of_nil _ _ (fun g hg => by simpa using hg) cs

/-- **The exponent word of the generators of nonempty words** is the exponent word. -/
theorem expWord_wordGens (gens : List (W.ColouredGen C letterOf)) (ks : List ℕ) :
    expWord gens ks = expWord (W.wordGens gens) (W.wordExps gens ks) := by
  rw [expWord_eq_flatMap, expWord_eq_flatMap, W.flatMap_word_filter (copyList gens ks), copyList_wordGens]

/-- **The classes of the exponent word of the generators of nonempty words** are the classes of the exponent word. -/
theorem expColours_wordGens (gens : List (W.ColouredGen C letterOf)) (ks : List ℕ) :
    expColours gens ks = expColours (W.wordGens gens) (W.wordExps gens ks) := by
  rw [_root_.SymPlGH.Evaluation.Odd.Record.expColours_eq, _root_.SymPlGH.Evaluation.Odd.Record.expColours_eq,
    ← copyList_eq_repSeq, ← copyList_eq_repSeq,
    flatMap_filter_of_nil (fun g => !g.word.isEmpty) (fun g => List.ofFn g.colour) (fun g hg => by
      have hw : g.word = [] := by simpa using hg
      exact List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn, hw]; rfl)) (copyList gens ks),
    copyList_wordGens]

/-! ## The scalars of the generators of the empty word -/

/-- **A state of the empty word is a multiple of its unit** (the scalars of the empty word, `unit_scalar`). -/
theorem exists_nil_scalar {w : List (Fin W.pieces)} (hw : w = []) (f : W.NMor [] w) :
    ∃ c : L.K, HEq f.1 (c • (NMor.id W []).1) := by
  subst hw
  obtain ⟨c, hc⟩ := W.unit_scalar f.1 f.2
  exact ⟨c, heq_of_eq hc⟩

/-- **The scalar of a generator**: its state as a multiple of the unit of the empty word when its word is empty, and
`1` otherwise. -/
def genScalar (g : W.ColouredGen C letterOf) : L.K :=
  if h : g.word = [] then Classical.choose (W.exists_nil_scalar h g.state) else 1

/-- A generator with empty word has as state the multiple `genScalar g` of the identity of the empty
word. -/
theorem genScalar_spec (g : W.ColouredGen C letterOf) (h : g.word = []) :
    HEq g.state.1 (W.genScalar g • (NMor.id W []).1) := by
  rw [genScalar, dite_eq_left h]
  exact Classical.choose_spec (W.exists_nil_scalar h g.state)

/-- A generator with non-empty word has scalar `1`. -/
theorem genScalar_of_ne (g : W.ColouredGen C letterOf) (h : g.word ≠ []) : W.genScalar g = 1 := by
  rw [genScalar, dite_eq_right h]

/-- **The scalar of an exponent list**: the product of the powers of the scalars of the generators. -/
def expScalar (gens : List (W.ColouredGen C letterOf)) (ks : List ℕ) : L.K :=
  (((gens.map W.genScalar).zip ks).map fun p => p.1 ^ p.2).prod

/-- The product of the scalars of the copied generators is the exponentiated scalar `expScalar` of
the generators and exponents. -/
theorem prod_copyList_genScalar : ∀ (gens : List (W.ColouredGen C letterOf)) (ks : List ℕ),
    ((copyList gens ks).map W.genScalar).prod = W.expScalar gens ks
  | [], _ => by simp [copyList, repSeq, expScalar]
  | _ :: _, [] => by simp [copyList_nil_right, expScalar]
  | g :: gs, k :: ks => by
    show ((List.replicate k g ++ copyList gs ks).map W.genScalar).prod = _
    rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, prod_copyList_genScalar gs ks]
    simp [expScalar]

/-! ## The exponent product -/

/-- Scalar multiplication respects heterogeneous equality of states along an equality of piece
words. -/
theorem heq_smul {K K' : List (Fin W.pieces)} (h : K = K') (c : L.K) {x : W.St laws K} {y : W.St laws K'}
    (hxy : HEq x y) : HEq (c • x) (c • y) := by
  subst h
  cases hxy
  rfl

/-- **The product of the states of a list of copies** is the product of the scalars of the copies of the empty word
times the product of the states of the copies of nonempty words. -/
theorem rfoldN_heq_filter : ∀ cs : List (W.ColouredGen C letterOf),
    HEq (W.rfoldN cs).1 ((cs.map W.genScalar).prod • (W.rfoldN (cs.filter fun g => !g.word.isEmpty)).1)
  | [] => by
    show HEq (NMor.id W []).1 ((1 : L.K) • (NMor.id W []).1)
    rw [one_smul]
  | g :: cs => by
    show HEq (W.sTen g.state.1 (W.rfoldN cs).1) _
    rw [List.map_cons, List.prod_cons]
    by_cases hg : g.word = []
    · have hf : (g :: cs).filter (fun g => !g.word.isEmpty) = cs.filter fun g => !g.word.isEmpty := by
        simp [hg]
      rw [hf, mul_smul]
      refine (heq_sTen W hg rfl (W.genScalar_spec g hg) HEq.rfl).trans (HEq.trans (heq_of_eq ?_)
        (W.heq_smul (W.flatMap_word_filter cs) (W.genScalar g) (rfoldN_heq_filter cs)))
      exact (W.sTen_smul_left (W.genScalar g) (NMor.id W []).1 (W.rfoldN cs).1).trans
        (congrArg (W.genScalar g • ·) (sTen_idNil_left_nmor W (W.rfoldN cs)))
    · have hf : (g :: cs).filter (fun g => !g.word.isEmpty) = g :: cs.filter fun g => !g.word.isEmpty := by
        simp [hg]
      rw [hf, W.genScalar_of_ne g hg, one_mul]
      show HEq _ ((cs.map W.genScalar).prod •
        W.sTen g.state.1 (W.rfoldN (cs.filter fun g => !g.word.isEmpty)).1)
      exact (heq_sTen W rfl (W.flatMap_word_filter cs) HEq.rfl (rfoldN_heq_filter cs)).trans
        (heq_of_eq (W.sTen_smul_right _ _ _))

/-- **The exponent product** is the scalar of the exponent list times the exponent product of the generators of
nonempty words. -/
theorem expState_heq_wordGens (gens : List (W.ColouredGen C letterOf)) (ks : List ℕ) :
    HEq (W.expState gens ks).1 (W.expScalar gens ks • (W.expState (W.wordGens gens) (W.wordExps gens ks)).1) := by
  refine (expState_heq_rfoldN gens ks).trans ((W.rfoldN_heq_filter (copyList gens ks)).trans ?_)
  rw [prod_copyList_genScalar]
  refine W.heq_smul ?_ _ ?_
  · rw [copyList_wordGens, ← expWord_eq_flatMap]
  · rw [copyList_wordGens]
    exact (expState_heq_rfoldN _ _).symm

/-! ## The cut members -/

/-- **A placed state that is a multiple of another** gives the same multiple of the cut member, for equal words. -/
theorem placement_smul {w w' : List (Fin W.pieces)} (hw : w = w') (U : List (Fin W.pieces)) (ord : List ℕ)
    (x : W.NMor [] w) (x' : W.NMor [] w') (c : L.K) (hx : HEq x.1 (c • x'.1)) (D : W.NMor [] U) :
    (((W.routeMor w U ord).map fun φ => φ.comp x).map fun m => (W.cornerCut D m).1).getD 0 =
      c • (((W.routeMor w' U ord).map fun φ => φ.comp x').map fun m => (W.cornerCut D m).1).getD 0 := by
  subst hw
  obtain ⟨xv, hxv⟩ := x
  obtain rfl : xv = c • x'.1 := eq_of_heq hx
  cases W.routeMor w U ord with
  | none => exact (smul_zero c).symm
  | some φ =>
    show (W.cornerCut D (φ.comp ⟨c • x'.1, hxv⟩)).1 = c • (W.cornerCut D (φ.comp x')).1
    refine (cornerCut_val W D _).trans (Eq.trans ?_ (congrArg (c • ·) (cornerCut_val W D _).symm))
    exact (congrArg (fun X => ocut R W.comp (W.sMul U (W.sMul U D.1 X) D.1)) (ocomp_smul_right c φ.1 x'.1)).trans
      ((congrArg (fun X => ocut R W.comp (W.sMul U X D.1)) (W.sMul_smul_right U c D.1 _)).trans
        ((congrArg (ocut R W.comp) (W.sMul_smul_left U c _ D.1)).trans (ocut_smul W.comp c _)))

/-- **The cut member of a member with generators of the empty word** (Section 15): the scalar of its
exponent list times the cut member of the generators of nonempty words with their exponents. -/
theorem cutMember_wordGens [Fintype C] [DecidableEq C] (U : List (Fin W.pieces)) (cls : Fin U.length → C)
    (gens : List (W.ColouredGen C letterOf)) (D : W.NMor [] U) (n : Fin gens.length → ℕ) (b : C → Bool)
    (n' : Fin (W.wordGens gens).length → ℕ) (hn' : List.ofFn n' = W.wordExps gens (List.ofFn n)) :
    ((W.canonicalPlacement U cls gens (n, b)).map fun m => (W.cornerCut D m).1).getD 0 =
      W.expScalar gens (List.ofFn n) •
        ((W.canonicalPlacement U cls (W.wordGens gens) (n', b)).map fun m => (W.cornerCut D m).1).getD 0 := by
  simp only [canonicalPlacement]
  rw [hn', ← W.expColours_wordGens gens (List.ofFn n)]
  split_ifs with h
  · exact W.placement_smul (W.expWord_wordGens gens (List.ofFn n)) U _ _ _ _
      (W.expState_heq_wordGens gens (List.ofFn n)) D
  · exact (smul_zero _).symm

/-! ## The scaled tables -/

/-- **A block table multiplied by a scalar.** -/
def smulBlk {K : Type} [Mul K] (c : K) (B : Blk K) : Blk K :=
  B.map fun r => r.map fun s => s.map fun t => t.map (c * ·)

/-- **An entry with its first table multiplied by a scalar.** -/
def scaleEntry {K : Type} [Mul K] (c : K) (e : CapRead.ReadIn K) : CapRead.ReadIn K :=
  ((smulBlk c (e.1.1.getD 0 []) :: e.1.1.drop 1, e.1.2), e.2)

/-- Encoding blocks scaled entrywise by `c` gives the scaled encoding of the blocks. -/
theorem encBlk_mul {K : Type} [Mul K] {a n : ℕ} (c : K) (B : JoinCore.Blocks K a n) :
    encBlk (fun j j' t t' => c * B j j' t t') = smulBlk c (encBlk B) := by
  simp only [encBlk, smulBlk, List.map_ofFn, Function.comp_def]

/-- **The entry of a multiple of an action**: the first table scales. -/
theorem scaleEntry_semTab {m : Type} [Fintype m] [DecidableEq m] {n : ℕ}
    (f : Fin n → Matrix m (R.Reg × Unit) L.K) (c : L.K) (X : Matrix m m L.K) (k : ℕ) (vt : VTab L.K) :
    scaleEntry c ((semTab R f [X, 1], k), vt) = ((semTab R f [c • X, 1], k), vt) := by
  simp only [scaleEntry, semTab, List.map_cons, List.map_nil, List.getD_cons_zero, List.drop_one, List.tail_cons]
  congr 3
  rw [← encBlk_mul]
  congr 1
  funext j j' t t'
  simp only [blocksOf, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

/-- The unit reading of the action on a scalar multiple is the scalar multiple of the unit reading.
-/
theorem atUnit_act_smul (U : List (Fin W.pieces)) (c : L.K) (y : R.OMap (R.jflat W.base []) (R.jflat W.base U)) :
    atUnit (R.regAlgebra laws) (act laws W.pass U (c • y)) = c • atUnit (R.regAlgebra laws) (act laws W.pass U y) := by
  exact (congrArg (atUnit (R.regAlgebra laws)) (act_smul W U c y)).trans (atUnit_smul _ c _)

end VerificationData

/-! ## The entries as programs -/

namespace MemberProg

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws) {d : ℕ}
  (xs : (b : Fin V.pieces) → ℕ → V.St laws [b]) (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (i₀ : Fam.ι) (K : ℕ)

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "KB" => Presentation.bitEncoding (recPres L)
local notation "K1" => listBitEncoding (Presentation.bitEncoding (recPres L))
local notation "K2" => listBitEncoding (listBitEncoding (Presentation.bitEncoding (recPres L)))
local notation "K3" => listBitEncoding (listBitEncoding (listBitEncoding (Presentation.bitEncoding (recPres L))))
local notation "K4" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
  (Presentation.bitEncoding (recPres L)))))
local notation "K5" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
  (Presentation.bitEncoding (recPres L))))))
local notation "OB" => CapRead.readInBits (recPres L)

/-- A program applied to every entry of a list, with a retained first input. -/
def liftL {X A B : Type} {EX : BitEncoding X} {EA : BitEncoding A} {EB : BitEncoding B}
    (f : Program (X × A) B (prodBitEncoding EX EA) EB) :
    Program (X × List A) (List B) (prodBitEncoding EX (listBitEncoding EA)) (listBitEncoding EB) :=
  (mapFramedList (f.comp (swapProduct EA EX))).comp
    ((attachRetainedToFramedList EA EX).comp (swapProduct EX (listBitEncoding EA)))

/-- Running the lifted program on `(x, l)` maps the program `f` at `x` over the list `l`. -/
theorem liftL_run {X A B : Type} {EX : BitEncoding X} {EA : BitEncoding A} {EB : BitEncoding B}
    (f : Program (X × A) B (prodBitEncoding EX EA) EB) (x : X) (l : List A) :
    (liftL f).run (x, l) = l.map fun a => f.run (x, a) := by
  simp only [liftL, Program.comp_run, swapProduct_run, attachRetainedToFramedList_run, mapFramedList_run,
    List.map_map, Function.comp_def]

/-- A block table multiplied by a scalar, as a program. -/
def smulBlkProgram : Program (L.K × Blk L.K) (Blk L.K) (prodBitEncoding KB K4) K4 :=
  liftL (liftL (liftL (liftL (recPres L).multiplicationProgram)))

/-- Running `smulBlkProgram` multiplies a block by a scalar. -/
theorem smulBlkProgram_run (c : L.K) (B : Blk L.K) : (smulBlkProgram (L := L)).run (c, B) = VerificationData.smulBlk c B := by
  simp only [smulBlkProgram, liftL_run, VerificationData.smulBlk]
  rfl

/-- An entry with its first table multiplied by a scalar, as a program. -/
def scaleEntryProgram : Program (L.K × CapRead.ReadIn L.K) (CapRead.ReadIn L.K) (prodBitEncoding KB OB) OB :=
  let c : Program _ L.K (prodBitEncoding KB OB) KB := projectFirst KB OB
  let e : Program _ (CapRead.ReadIn L.K) (prodBitEncoding KB OB) OB := projectSecond KB OB
  let tab := (projectFirst K5 NB).comp ((projectFirst (prodBitEncoding K5 NB) K4).comp e)
  let k := (projectSecond K5 NB).comp ((projectFirst (prodBitEncoding K5 NB) K4).comp e)
  let vt := (projectSecond (prodBitEncoding K5 NB) K4).comp e
  let hd := (getAt K4 []).comp ((constant (prodBitEncoding KB OB) NB 0).fanout tab)
  let tl := (dropFirstFramedList K4).comp tab
  (((consFramedList K4).comp ((smulBlkProgram.comp (c.fanout hd)).fanout tl)).fanout k).fanout vt

/-- Running `scaleEntryProgram` scales a read entry by a scalar. -/
theorem scaleEntryProgram_run (c : L.K) (e : CapRead.ReadIn L.K) :
    (scaleEntryProgram (L := L)).run (c, e) = VerificationData.scaleEntry c e := by
  obtain ⟨⟨T, k⟩, vt⟩ := e
  simp only [scaleEntryProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    selectFramedListGetD_run, dropFirstFramedList_run, consFramedList_run, smulBlkProgram_run, VerificationData.scaleEntry,
    List.getD_eq_getElem?_getD]

/-- The exponents of the generators of nonempty words, as a program on the flags of the generators. -/
def wordExpsProgram (flags : List Bool) : Program (List ℕ) (List ℕ) NL NL :=
  (mapFramedList (projectSecond BB NB)).comp ((filterFramedList (projectFirst BB NB)).comp
    ((zipFramedListsWithDefault BB NB 0).comp ((constant NL (listBitEncoding BB) flags).fanout (Program.identity NL))))

/-- Running `wordExpsProgram flags` on exponents keeps those whose flag is set. -/
theorem wordExpsProgram_run (flags : List Bool) (ks : List ℕ) (h : flags.length = ks.length) :
    (wordExpsProgram flags).run ks = ((flags.zip ks).filter fun p => p.1).map Prod.snd := by
  simp only [wordExpsProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    filterFramedList_run, mapFramedList_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ h]
  have h1 : (flags.zip ks).filter (projectFirst BB NB).run = (flags.zip ks).filter fun p => p.1 :=
    List.filter_congr fun p _ => projectFirst_run BB NB p
  rw [h1]
  exact List.map_congr_left fun p _ => projectSecond_run BB NB p

/-- **The power `c^k` of a scalar**, the exponent bounded by the length of a list, as a program. -/
def powBoundProgram : Program ((L.K × ℕ) × List ℕ) L.K (prodBitEncoding (prodBitEncoding KB NB) NL) KB :=
  let E := prodBitEncoding (prodBitEncoding KB NB) NL
  let c : Program _ L.K E KB := (projectFirst KB NB).comp (projectFirst (prodBitEncoding KB NB) NL)
  let k : Program _ ℕ E NB := (projectSecond KB NB).comp (projectFirst (prodBitEncoding KB NB) NL)
  let u : Program _ (List ℕ) E NL := projectSecond (prodBitEncoding KB NB) NL
  let markers := (mapFramedList (constant NB unitBitEncoding ())).comp ((framedPrefixRange NB).comp (k.fanout u))
  (recPres L).fieldPowerMarkersProgram.comp (c.fanout markers)

/-- Running `powBoundProgram` on `(c, k)` with `k` bounded by the length of the unary witness computes `c
^ k`. -/
theorem powBoundProgram_run (c : L.K) (k : ℕ) (u : List ℕ) (hk : k ≤ u.length) :
    (powBoundProgram (L := L)).run ((c, k), u) = c ^ k := by
  simp only [powBoundProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    framedPrefixRange_run, mapFramedList_run, min_eq_left hk]
  exact (Presentation.fieldPowerMarkersProgram_run (recPres L) c _).trans
    (congrArg (c ^ ·) (by rw [List.length_map, List.length_range]))

/-- **The scalar of an exponent list** from the scalars of the generators, as a program on the exponent list and a
list bounding the exponents. -/
def expScalarProgram (cs : List L.K) : Program (List ℕ × List ℕ) L.K (prodBitEncoding NL NL) KB :=
  let ks : Program _ (List ℕ) (prodBitEncoding NL NL) NL := projectFirst NL NL
  let u : Program _ (List ℕ) (prodBitEncoding NL NL) NL := projectSecond NL NL
  let terms := (zipFramedListsWithDefault KB NB 0).comp ((constant (prodBitEncoding NL NL) K1 cs).fanout ks)
  (recPres L).fieldListProduct.comp ((mapFramedList powBoundProgram).comp
    ((attachRetainedToFramedList (prodBitEncoding KB NB) NL).comp (terms.fanout u)))

/-- Running `expScalarProgram cs` on exponents bounded by the unary witness computes `∏ c_i ^ k_i`. -/
theorem expScalarProgram_run (cs : List L.K) (ks u : List ℕ) (h : cs.length = ks.length) (hk : ∀ k ∈ ks, k ≤ u.length) :
    (expScalarProgram cs).run (ks, u) = ((cs.zip ks).map fun p => p.1 ^ p.2).prod := by
  simp only [expScalarProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    attachRetainedToFramedList_run, mapFramedList_run, Presentation.fieldListProduct_run, List.map_map]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ h]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  exact powBoundProgram_run p.1 p.2 u (hk p.2 (List.of_mem_zip hp).2)

variable {K' : Type} (flags : List Bool) (cs : List L.K) (T : CheckTables K') (sw : List ℕ)
  (copyTab : List (List ℕ × List L.K)) (ueTab : List (List L.K)) (etTab : List (List L.K))

/-- **The entry of a member with generators of the empty word**: the entry of the member of the generators of nonempty
words with their exponents, its first table multiplied by the scalar of the exponent list. -/
def memberWF (ks : List ℕ) (ctx : Ctx L) : CapRead.ReadIn L.K :=
  VerificationData.scaleEntry (((cs.zip ks).map fun p => p.1 ^ p.2).prod)
    (memberF V xs Fam eι i₀ (d := d) K T sw copyTab ueTab etTab (((flags.zip ks).filter fun p => p.1).map Prod.snd)
      ctx)

/-- The entry of a member with generators of the empty word, as a program. -/
def memberWP : Program (List ℕ × Ctx L) (CapRead.ReadIn L.K) (inBits L) OB :=
  let ks : Program _ (List ℕ) (inBits L) NL := projectFirst NL (ctxBits L)
  let ctx : Program _ (Ctx L) (inBits L) (ctxBits L) := projectSecond NL (ctxBits L)
  let u : Program _ (List ℕ) (inBits L) NL := (projectFirst NL _).comp ctx
  let c := (expScalarProgram cs).comp (ks.fanout u)
  let e := (memberP V xs Fam eι i₀ (d := d) K T sw copyTab ueTab etTab).comp (((wordExpsProgram flags).comp ks).fanout ctx)
  scaleEntryProgram.comp (c.fanout e)

/-- Running the member program on exponents whose flagged entries match the generator word computes
the member's table entries for the list of coloured generators. -/
theorem memberWP_run (hd : 0 < d) (ks : List ℕ) (ctx : Ctx L) (hf : flags.length = ks.length)
    (hc : cs.length = ks.length) (hks : (((flags.zip ks).filter fun p => p.1).map Prod.snd).length = T.gWord.length)
    (hk : ∀ k ∈ ks, k ≤ ctx.1.length) (hgl : ∀ i, (T.gWord.getD i []).length ≤ (T.gCol.getD i []).length) :
    (memberWP V xs Fam eι i₀ (d := d) K flags cs T sw copyTab ueTab etTab).run (ks, ctx) =
      memberWF V xs Fam eι i₀ (d := d) K flags cs T sw copyTab ueTab etTab ks ctx := by
  simp only [memberWP, memberWF, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    scaleEntryProgram_run, expScalarProgram_run cs ks ctx.1 hc hk, wordExpsProgram_run flags ks hf]
  rw [memberP_run V xs Fam eι i₀ K T sw copyTab ueTab etTab hd _ ctx hks (fun k hk' => hk k (by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk'
    exact (List.of_mem_zip (List.mem_filter.1 hp).1).2)) hgl]

variable (N : ℕ) (sws : List (List ℕ)) (emp : List (Tab L.K × ℕ)) (vb₀ : List (List (List L.K)))

local notation "PL" => listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)

/-- **The tables of the members at a word with generators of the empty word**, from the codes of its pieces, its two
lists of basis indices and the labels: the entries `memberWF` of the members of the canonical family, enumerated as
in `familyIndex`, and the constant entries `emp` at the empty word. -/
def tablesWU (u sxs sys : List ℕ) (labs : List (List (ℕ × ℕ))) : List (CapRead.ReadIn L.K) :=
  let prs := colourPairsProgram.run (u, (sxs, sys))
  let ctx : Ctx L := (u, (colourCodesProgram.run (u, (sxs, sys)), (rootF V xs Fam eι i₀ (d := d) K prs [],
    (labs.map fun ℓ => (rootF V xs Fam eι i₀ (d := d) K prs [ℓ]).1.2.1).flatten)))
  if 0 < u.length then ((expVectors u.length N).map List.ofFn).flatMap fun ks =>
      sws.map fun sw => memberWF V xs Fam eι i₀ (d := d) K flags cs T sw copyTab ueTab etTab ks ctx
  else emp.map fun e => (e, labs.map fun _ => vb₀)

variable (P : PhaseRecipe R laws) {dc : ℕ} (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)

/-- **The tables of the members with generators of the empty word as a program.** -/
def tablesWP : Program (TabIn P pc hpc) (List (CapRead.ReadIn L.K)) (tabInBits P pc hpc) (listBitEncoding OB) :=
  let XB := tabInBits P pc hpc
  let RB := rawBits P pc hpc
  let inp := projectFirst (prodBitEncoding RB (prodBitEncoding NL NL)) labelsBits
  let labsP := projectSecond (prodBitEncoding RB (prodBitEncoding NL NL)) labelsBits
  let pcs := (R.rawPiecesInputProgram laws P pc hpc R.slotAct V.pieceAt).comp
    ((projectFirst RB (prodBitEncoding NL NL)).comp inp)
  let idx := (projectSecond RB (prodBitEncoding NL NL)).comp inp
  let prs := colourPairsProgram.comp (pcs.fanout idx)
  let cl := colourCodesProgram.comp (pcs.fanout idx)
  let vU := (rootP V xs Fam eι i₀ (d := d) K).comp (prs.fanout (constant XB labelsBits []))
  let vtabs := (flattenFramedList K3).comp ((mapFramedList (vtabOneProgram V xs Fam eι i₀ (d := d) K)).comp
    ((attachRetainedToFramedList PL PL).comp (labsP.fanout prs)))
  let ctx : Program (TabIn P pc hpc) (Ctx L) XB (ctxBits L) := pcs.fanout (cl.fanout (vU.fanout vtabs))
  let members := (flattenFramedList OB).comp ((mapFramedList (listFixedPrograms (inBits L) OB
      (sws.map fun sw => memberWP V xs Fam eι i₀ (d := d) K flags cs T sw copyTab ueTab etTab))).comp
    ((attachRetainedToFramedList NL (ctxBits L)).comp (((expListsProgram N).comp pcs).fanout ctx)))
  let empty := listFixedPrograms XB OB (emp.map fun e =>
    (constant XB _ e).fanout ((mapFramedList (constant PL K3 vb₀)).comp labsP))
  kIf (listBitEncoding OB) (kLt (kConst 0) ((lengthFramedList NB).comp pcs)) members empty

/-- **The program prints the tables of the members with generators of the empty word**, for flags and scalars of
`N` generators, generator tables of the generators of nonempty words with class codes for every letter, and
`0 < d`. -/
theorem tablesWP_run (hd : 0 < d) (hf : flags.length = N) (hc : cs.length = N)
    (hT : ∀ ks : List ℕ, ks.length = N → (((flags.zip ks).filter fun p => p.1).map Prod.snd).length = T.gWord.length)
    (hgl : ∀ i, (T.gWord.getD i []).length ≤ (T.gCol.getD i []).length) (raw : RawIn P pc hpc)
    (sxs sys : List ℕ) (labs : List (List (ℕ × ℕ))) :
    (tablesWP V xs Fam eι i₀ (d := d) K flags cs T copyTab ueTab etTab N sws emp vb₀ P pc hpc).run
        ((raw, (sxs, sys)), labs) =
      tablesWU V xs Fam eι i₀ (d := d) K flags cs T copyTab ueTab etTab N sws emp vb₀
        (R.rawPieces (R.physCodes pc hpc) V.pieceAt raw.2.1) sxs sys labs := by
  simp only [tablesWP, tablesWU, kIf_run, kLt_run, kConst, constant_run, Program.comp_run, Program.fanout_run,
    lengthFramedList_run, rawPiecesInputProgram_run, projectFirst_run, projectSecond_run, Nat.blt_eq,
    flattenFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, rootP_run, List.map_map,
    Function.comp_def, vtabOneProgram_run]
  split_ifs with h
  · simp only [expListsProgram_run, List.map_map, List.flatMap_def, Function.comp_def]
    congr 1
    refine List.map_congr_left fun n hn => ?_
    simp only [listFixedPrograms_run, List.map_map, Function.comp_def]
    refine List.map_congr_left fun sw _ => ?_
    have hlen : (List.ofFn n).length = N := List.length_ofFn
    exact memberWP_run V xs Fam eι i₀ K flags cs T sw copyTab ueTab etTab hd _ _ (by rw [hf, hlen])
      (by rw [hc, hlen]) (hT _ hlen) (fun k hk => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hk
        exact CheckProgram.mem_expVectors hn j) hgl
  · simp only [listFixedPrograms_run, List.map_map, Function.comp_def]
    rfl

end MemberProg

namespace VerificationData
open VerShared (classAverageOp opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The tables of the members with generators of the empty word -/

section Final

variable {V : VerificationData R laws} {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → V.St laws [b])
  (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M) (i₀ : Fam.ι)

open CombExt (pfx)

/-- The list of the first `n` entries of a list of length `n` is the list itself. -/
theorem ofFn_getD_eq {l : List ℕ} {n : ℕ} (h : l.length = n) : (List.ofFn fun j : Fin n => l.getD j 0) = l := by
  subst h
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h₂]

end Final

/-! ## The tables of the cut members for every list of generators -/

section All

variable (V : VerificationData R laws)

end All

end VerificationData

end SymPlGH.Evaluation.Odd.Record
