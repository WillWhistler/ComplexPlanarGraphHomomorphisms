module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintRaw
public import SymPlGH.Evaluation.Odd.Record.PostfixLabelsProgram
public import SymPlGH.Evaluation.Odd.Record.KindTokens
public import SymPlGH.Complexity.Structured.FramedListDropLast

/-!
# The printing program of the two trees of a record entry

Lemma 15.24 (the entry from the two trees of a shaped input: test the
labels, test the gate, print `u` and `v′`), Theorem 12.10.

From the token word of a closed expression and a word of label symbols, `printProgram` tests that
the label word is the code of labels (`checkKProgram` on the label positions of `kindTokensProgram`),
reads the labels token by token (`postLabelsProgram`), runs the printing fold and the vertex fold on
all tokens but the last, tests the gate at the root, prints the node numbers of the two trees
(`rawPrintProgram`) as symbols of the tree alphabet, and appends the output of a given program for the
product pair. On a tree state without grows followed by a cap system its output is the printed pair
of trees at the labels read back from the word when these pass the gate, and `none` otherwise
(`printProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace TreePrint

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured TreeFold
open SymPlGH.Evaluation.Odd.Phase (PTree)

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "AB" => prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TLB" => prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
  (listBitEncoding natBitEncoding)
local notation "PE" => prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding natBitEncoding
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
    (prodBitEncoding (optionBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding))) (optionBitEncoding (prodBitEncoding
        (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))))))
local notation "XB" => prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
  (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding)))
local notation "DB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "XEnB" => prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding
  (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
  (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding)))))
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))

variable {d : ℕ} (n : ℕ) (T : PTables) {M₀ B M tb : ℕ} (hT : PTBound T M₀ B)
  (hX : TableBound T.toFoldTables M tb) (valid : List ℕ) (N : ℕ) (hN : 0 < N)
  {Out : Type} {OE : BitEncoding Out}
  (ov : Program (List ExprToken × List (Fin d)) Out
    (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) OE)

/-- The token word read as a list of tokens. -/
def tokensAsList : Program (List ExprToken) (List ExprToken) tokensBits (listBitEncoding TKB) :=
  Program.identity tokensBits

/-- Running `tokensAsList` is the identity. -/
@[simp] theorem tokensAsList_run (x : List ExprToken) : tokensAsList.run x = x := rfl

/-- A state and a list read as the input of a threaded fold. -/
def asFoldInput {S E : Type} (SE : BitEncoding S) (EE : BitEncoding E) :
    Program (S × List E) (S × List E) (prodBitEncoding SE (listBitEncoding EE))
      (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding SE EE) :=
  Program.identity (prodBitEncoding SE (listBitEncoding EE))

/-- Running `asFoldInput` is the identity. -/
@[simp] theorem asFoldInput_run {S E : Type} (SE : BitEncoding S) (EE : BitEncoding E) (x : S × List E) :
    (asFoldInput SE EE).run x = x := rfl

/-- **The printing program** of the two trees of a record entry. -/
def printProgram : Program (List ExprToken × List (Fin d)) (Option (List (Fin N) × List (Fin N) × Out))
    (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
    (optionBitEncoding (prodBitEncoding (listBitEncoding (finBitEncoding N))
      (prodBitEncoding (listBitEncoding (finBitEncoding N)) OE))) := by
  let I := prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))
  let toks : Program (List ExprToken × List (Fin d)) (List ExprToken) I tokensBits := projectFirst _ _
  let zs : Program (List ExprToken × List (Fin d)) (List (Fin d)) I (listBitEncoding (finBitEncoding d)) :=
    projectSecond _ _
  let zsN := (mapFramedList (finToNatProgram d)).comp zs
  let K := (mapFramedList (finToNatProgram (n + 1))).comp ((kindTokensProgram n).comp toks)
  let ok := (checkKProgram valid T.rcTable).comp (K.fanout zsN)
  let toksT := tokensAsList.comp toks
  let PL := PostfixProgram.postLabelsProgram.comp (toksT.fanout zsN)
  let items := (dropLastFramedList TLB).comp ((zipFramedListsWithDefault TKB NL []).comp (toksT.fanout PL))
  let st := (printFoldProgram hT).comp ((asFoldInput (listBitEncoding PE) TLB).comp
    ((constant I (listBitEncoding PE) []).fanout items))
  let et := (selectFramedListGetD PE pdflt).comp ((constant I NB 1).fanout st)
  let ec := (selectFramedListGetD PE pdflt).comp ((constant I NB 0).fanout st)
  let xst := (foldProgram (X := T.toXTables) hX).comp ((asFoldInput (listBitEncoding XEnB) TLB).comp
    ((constant I (listBitEncoding XEnB) []).fanout items))
  let xt := (selectFramedListGetD XEnB (0, ([], (0, [])))).comp ((constant I NB 1).fanout xst)
  let vsc := (projectFirst (listBitEncoding XB) DB).comp ((projectSecond NB (prodBitEncoding (listBitEncoding XB) DB)).comp xt)
  let root := (selectFramedListGetD NB 0).comp ((constant I NB 0).fanout zsN)
  let gate := andB (isNat T.one root) (isNat T.one ((mulProgram T).comp ((eTop ec).fanout (eTop et))))
  let raw := (rawPrintProgram T hT).comp ((vsc.fanout (eWord et)).fanout ((eTree et).fanout (eCup ec)))
  let fins := mapFramedList (toFinProgram N hN)
  let out := (optionSome _).comp (((fins.comp ((projectFirst NL NL).comp raw))).fanout
    ((fins.comp ((projectSecond NL NL).comp raw)).fanout ov))
  exact (selectByBool _).comp ((andB ok gate).fanout (out.fanout (constant I _ none)))

end TreePrint

namespace RecordDatum

open TreePrint TreeFold SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Phase (PTree)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The two printed trees** of a tree state and a cap system at labels (the trees `u` and `v′`). -/
def printedTrees (act : R.Perms → Fin R.letters → ℕ → ℕ) {w : List (Fin R.letters)}
    (t : Expr R.signature [] w) (c : Expr R.signature w []) (ℓt : Expr.Labels R.Perms R.readerCount t)
    (ℓc : Expr.Labels R.Perms R.readerCount c) : PTree (PNode R) × PTree (PNode R) :=
  match R.treeOf laws t ℓt, R.cupTreeOf laws c ℓc with
  | some A, some B =>
      let B' := R.vPrimeTree laws (w := w) (treeVertices act t ℓt) (List.finRange w.length) B
      (R.physRootOf false A.1 A.2, R.physRootOf true B'.1 B'.2)
  | _, _ => (R.zeroRoot false w, R.zeroRoot true w)

variable {d : ℕ} (code : R.Perms ↪ Fin d) {T : PTables}

/-- The coded pair of the printed trees is the flat tree and the flat cup tree. -/
theorem pcodePair_printedTrees (hS : R.PSpec code T) {w : List (Fin R.letters)}
    {t : Expr R.signature [] w} {c : Expr R.signature w []} (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c)
    (ℓt : Expr.Labels R.Perms R.readerCount t) (ℓc : Expr.Labels R.Perms R.readerCount c)
    (act : R.Perms → Fin R.letters → ℕ → ℕ) :
    R.pcodePair code (R.printedTrees laws act t c ℓt ℓc) =
      rawPrintN T ((treeVertices act t ℓt).map (codeX code)) (w.map Fin.val)
        (R.treeFlat T code t ℓt) (R.cupTreeFlat T code c ℓc) := by
  have h := R.printTrees_eq laws code hS code.injective ht hc ℓt ℓc act
  unfold printedTrees
  cases hA : R.treeOf laws t ℓt <;> cases hB : R.cupTreeOf laws c ℓc <;> simp only [hA, hB] at h ⊢ <;> exact h

/-- Dropping the last pair of a zip of two concatenations zips the first parts and the remaining
second parts. -/
theorem zip_dropLast_comp {α β : Type} (a₁ a₂ : List α) (b₁ b₂ : List β) (x : α) (y : β)
    (h₁ : a₁.length = b₁.length) (h₂ : a₂.length = b₂.length) :
    ((a₁ ++ a₂ ++ [x]).zip (b₁ ++ b₂ ++ [y])).dropLast = a₁.zip b₁ ++ a₂.zip b₂ := by
  rw [List.zip_append (by simp [h₁, h₂]), List.zip_append h₁]
  simp

/-- Decoding the coded physical node gives its encoding. -/
theorem toFinVal_pcode (hpc : Function.Injective code) (hN : 0 < (R.physCodes code hpc).nodes) (p : PNode R) :
    toFinVal (R.physCodes code hpc).nodes hN (R.pcode code p) = (R.physCodes code hpc).enc p := by
  unfold toFinVal
  split
  · rfl
  · rename_i h
    exact absurd (R.pcode_lt code p) h

variable {M₀ B M tb : ℕ} (hT : PTBound T M₀ B) (hX : TableBound T.toFoldTables M tb) (valid : List ℕ)
  {Out : Type} {OE : BitEncoding Out}
  (ov : Program (List ExprToken × List (Fin d)) Out
    (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) OE)

/-- **The printing program on a tree state without grows followed by a cap system**: `none` unless
the label word is the code of labels passing the gate, and otherwise the two printed trees at these
labels with the output of `ov`. -/
theorem printProgram_run (hr : ∀ a, R.readerCount a ≤ d) (hS : R.PSpec code T)
    (hact : ∀ (g : R.Perms) (a : Fin R.letters) (i : ℕ), T.actNat (code g).val a.val i = R.slotAct g a i)
    (hin : ∀ k : Fin R.signature.coupons, k.val ∈ T.emptyIn ↔ R.signature.input k = [])
    (hvalid : ∀ c : ℕ, c ∈ valid ↔ ∃ g : R.Perms, (code g).val = c)
    (hN : 0 < (R.physCodes code code.injective).nodes)
    {w : List (Fin R.letters)} {t : Expr R.signature [] w} {c : Expr R.signature w []}
    (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c) (z : List (Fin d)) :
    (printProgram R.letters T hT hX valid (R.physCodes code code.injective).nodes hN ov).run
        ((Expr.comp t c).tokens, z) =
      match Expr.decode code (Expr.comp t c) z with
      | some (ℓ, []) =>
          if ℓ.1 = 1 ∧ R.topLabel c ℓ.2.2 * R.topLabel t ℓ.2.1 = 1 then
            some ((R.printedTrees laws R.slotAct t c ℓ.2.1 ℓ.2.2).1.preorder.map (R.physCodes code code.injective).enc,
              (R.printedTrees laws R.slotAct t c ℓ.2.1 ℓ.2.2).2.preorder.map (R.physCodes code code.injective).enc,
              ov.run ((Expr.comp t c).tokens, z))
          else none
      | _ => none := by
  have hrc : ∀ a : Fin R.letters, (fun i => T.rcTable.getD i 0) a.val = R.readerCount a := fun a => hS.rc a
  have hkinds := kindTokensProgram_tokens (Expr.comp t c)
  have hfin : ∀ m, (finToNatProgram m).run = (Fin.val : Fin m → ℕ) := fun m => funext (finToNatProgram_run m)
  by_cases hck : checkK valid (fun i => T.rcTable.getD i 0) ((Expr.kindIdx (Expr.comp t c)).map Fin.val)
      (z.map Fin.val) = true
  · obtain ⟨ℓ, rfl⟩ := eq_encode_of_checkK code hr valid _ hvalid hrc (Expr.comp t c) z hck
    obtain ⟨k, ℓt, ℓc⟩ := ℓ
    have hdec : Expr.decode code (Expr.comp t c) (Expr.encode code hr (Expr.comp t c) (k, ℓt, ℓc)) =
        some ((k, ℓt, ℓc), []) := by simpa using Expr.decode_encode code hr (Expr.comp t c) (k, ℓt, ℓc) []
    rw [hdec]
    dsimp only
    -- the labels token by token
    have hz : (Expr.encode code hr (Expr.comp t c) (k, ℓt, ℓc)).map Fin.val =
        (code k).val :: ((Expr.encode code hr t ℓt).map Fin.val ++ (Expr.encode code hr c ℓc).map Fin.val) := by
      simp [Expr.encode]
    have hft := (Expr.prefix_align code hr t ℓt 0).2.2.1
    have hfc := (Expr.prefix_align code hr c ℓc 0).2.2.1
    have hfe := (Expr.prefix_align code hr (Expr.comp t c) (k, ℓt, ℓc) 0).2.2.1
    have hitems : ((zipFramedListsWithDefault (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
        (listBitEncoding natBitEncoding) []).run ((Expr.comp t c).tokens,
          Expr.postLabels code hr (Expr.comp t c) (k, ℓt, ℓc))).dropLast =
        t.tokens.zip (Expr.postLabels code hr t ℓt) ++ c.tokens.zip (Expr.postLabels code hr c ℓc) := by
      rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ hfe.symm]
      exact zip_dropLast_comp _ _ _ _ _ _ hft.symm hfc.symm
    have hfold : (t.tokens.zip (Expr.postLabels code hr t ℓt) ++ c.tokens.zip (Expr.postLabels code hr c ℓc)).foldl
        (printStep T) [] = [R.pentryOf T code c ℓc, R.pentryOf T code t ℓt] := by
      rw [List.foldl_append, foldl_printStep code hS.out hr t ℓt [], foldl_printStep code hS.out hr c ℓc]
    have hxfold : (t.tokens.zip (Expr.postLabels code hr t ℓt) ++ c.tokens.zip (Expr.postLabels code hr c ℓc)).foldl
        (foldStep T.toXTables) [] = [entryOf code hr R.slotAct c ℓc, entryOf code hr R.slotAct t ℓt] := by
      rw [List.foldl_append, foldl_foldStep code hr T.toXTables hS.out hact hin t ℓt [],
        foldl_foldStep code hr T.toXTables hS.out hact hin c ℓc]
    have hck' := hck
    simp only [List.getD_eq_getElem?_getD] at hck'
    have hp0 := pcodePair_printedTrees laws code hS ht hc ℓt ℓc R.slotAct
    simp only [printProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      mapFramedList_run, hkinds, hfin, checkKProgram_run, andB_run, selectByBool_run, constant_run,
      PostfixProgram.postLabelsProgram_run code hr, dropLastFramedList_run, hitems, printFoldProgram_run,
      foldProgram_run, hfold, hxfold, selectFramedListGetD_run, eTop_run, eWord_run, eTree_run, eCup_run,
      isNat_run, mulProgram_run, rawPrintProgram_run, optionSome_run, tokensAsList_run, asFoldInput_run]
    have hc1 : (code k).val = T.one ↔ k = 1 := hS.one_iff code.injective k
    have hc2 : T.mulNat (R.topP code c ℓc) (R.topP code t ℓt) = T.one ↔
        R.topLabel c ℓc * R.topLabel t ℓt = 1 := by
      unfold topP
      rw [hS.mul]
      exact hS.one_iff code.injective _
    have hck2 : checkK valid (fun a => T.rcTable.getD a 0) (List.map Fin.val (Expr.comp t c).kindIdx)
        ((code k).val :: ((Expr.encode code hr t ℓt).map Fin.val ++ (Expr.encode code hr c ℓc).map Fin.val)) =
        true := by rw [← hz]; exact hck
    have hfins : ∀ P : PTree (PNode R), (P.preorder.map (R.pcode code)).map
        (toFinProgram (R.physCodes code code.injective).nodes hN).run =
        P.preorder.map (R.physCodes code code.injective).enc := by
      intro P
      rw [List.map_map]
      exact List.map_congr_left fun p _ => R.toFinVal_pcode code code.injective hN p
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hz]
    simp only [pentryOf, entryOf]
    rw [← hp0]
    by_cases hg : k = 1 ∧ R.topLabel c ℓc * R.topLabel t ℓt = 1
    · have e1 : decide ((code k).val = T.one) = true := decide_eq_true (hc1.mpr hg.1)
      rw [hck2, e1]
      simp only [hc2, hg.2, hg.1, decide_true, Bool.and_self, ↓reduceIte, and_self, pcodePair, hfins]
    · rw [hck2]
      simp only [Bool.true_and, hc1, hc2, Bool.and_eq_true, decide_eq_true_eq]
      rw [ite_eq_right hg, ite_eq_right hg]
  · have hnd : ∀ ℓ, Expr.decode code (Expr.comp t c) z ≠ some (ℓ, []) := fun ℓ h =>
      hck ((decode_iff_checkK code hr valid _ hvalid hrc (Expr.comp t c) z).mp ⟨ℓ, h⟩)
    split
    · rename_i ℓ heq
      exact absurd heq (hnd ℓ)
    simp only [printProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      mapFramedList_run, hkinds, hfin, checkKProgram_run, andB_run, selectByBool_run, constant_run]
    have hck' := hck
    simp only [List.getD_eq_getElem?_getD] at hck'
    simp [hck']

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
