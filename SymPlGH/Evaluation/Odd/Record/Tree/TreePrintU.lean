module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintAssembly

/-!
# The printed tree `u` of the tree state of a record entry

Theorem 15.20 (the trees are printed in polynomial time), Theorem 15.20.

From the token word of a closed expression and a word of label symbols, `uFlatProgram` reads the labels token by token,
runs the printing fold on all tokens but the last and returns the coded tree of the tree state; on the codes of labels
it is the coded tree of the tree state at its labels (`uFlatProgram_run`), whatever the cap system and the gate.
`uPreProgram` prints the nodes of the physical tree `u` in preorder as symbols of the physical alphabet
(`uPreProgram_run`), and `uSomeProgram` tests whether the tree state has a tree (`uSomeProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace TreePrint

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured TreeFold

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "AB" => prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)
local notation "OA" => optionBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding natBitEncoding))
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TLB" => prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
  (listBitEncoding natBitEncoding)
local notation "PE" => prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding natBitEncoding
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
    (prodBitEncoding (optionBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding))) (optionBitEncoding (prodBitEncoding
        (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))))))

variable {d : ℕ} (T : PTables) {M₀ B : ℕ} (hT : PTBound T M₀ B)

/-- **The coded tree `u` of the tree state of a record entry**, without the gate and the cap system. -/
def uFlatProgram : Program (List ExprToken × List (Fin d)) (Option (List ℕ × List ℕ))
    (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) OA := by
  let I := prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))
  let toks : Program (List ExprToken × List (Fin d)) (List ExprToken) I tokensBits := projectFirst _ _
  let zs : Program (List ExprToken × List (Fin d)) (List (Fin d)) I (listBitEncoding (finBitEncoding d)) :=
    projectSecond _ _
  let zsN := (mapFramedList (finToNatProgram d)).comp zs
  let toksT := tokensAsList.comp toks
  let PL := PostfixProgram.postLabelsProgram.comp (toksT.fanout zsN)
  let items := (dropLastFramedList TLB).comp ((zipFramedListsWithDefault TKB NL []).comp (toksT.fanout PL))
  let st := (printFoldProgram hT).comp ((asFoldInput (listBitEncoding PE) TLB).comp
    ((constant I (listBitEncoding PE) []).fanout items))
  exact eTree ((selectFramedListGetD PE pdflt).comp ((constant I NB 1).fanout st))

/-- **The nodes of the tree `u` in preorder** as symbols of `Fin N`: the root of the physical tree, then the physical
nodes of the coded tree. -/
def uPreProgram (N : ℕ) (hN : 0 < N) : Program (List ExprToken × List (Fin d)) (List (Fin N))
    (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) (listBitEncoding (finBitEncoding N)) :=
  (mapFramedList (toFinProgram N hN)).comp ((consFramedList NB).comp
    ((constant (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) NB 0).fanout
      ((mapFramedList (physNProgram 0)).comp ((projectFirst NL NL).comp
        ((optionGetD AB ([], [])).comp (uFlatProgram T hT))))))

/-- Whether the tree state of a record entry has a tree. -/
def uSomeProgram : Program (List ExprToken × List (Fin d)) Bool
    (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) BB :=
  isSomeA.comp (uFlatProgram T hT)

end TreePrint

namespace RecordDatum

open TreePrint TreeFold SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Phase (PTree)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
variable {d : ℕ} (code : R.Perms ↪ Fin d) {T : PTables} {M₀ B : ℕ} (hT : PTBound T M₀ B)

/-- **The coded tree `u` printed from the codes of labels** is the coded tree of the tree state at its labels. -/
theorem uFlatProgram_run (hr : ∀ a, R.readerCount a ≤ d) (hS : R.PSpec code T) {w : List (Fin R.letters)}
    (t : Expr R.signature [] w) (c : Expr R.signature w []) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp t c)) :
    (uFlatProgram T hT).run ((Expr.comp t c).tokens, Expr.encode code hr (Expr.comp t c) ℓ) =
      R.treeFlat T code t ℓ.2.1 := by
  obtain ⟨k, ℓt, ℓc⟩ := ℓ
  have hfin : ∀ m, (finToNatProgram m).run = (Fin.val : Fin m → ℕ) := fun m => funext (finToNatProgram_run m)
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
  simp only [uFlatProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, hfin, constant_run, PostfixProgram.postLabelsProgram_run code hr, dropLastFramedList_run,
    hitems, printFoldProgram_run, hfold, selectFramedListGetD_run, eTree_run, tokensAsList_run, asFoldInput_run]
  simp [pentryOf]

/-- **The nodes of the tree `u` printed from the codes of labels** are the nodes of the physical tree of the tree
state in preorder, in the symbols of the physical alphabet of the code. -/
theorem uPreProgram_run (hr : ∀ a, R.readerCount a ≤ d) (hS : R.PSpec code T)
    (hN : 0 < (R.physCodes code code.injective).nodes) {w : List (Fin R.letters)} {t : Expr R.signature [] w}
    (c : Expr R.signature w []) (ht : Bend.IsFlatTreeState t) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp t c))
    (A : DTree (DNode R) × List (Option (Fin R.letters))) (hA : R.treeOf laws t ℓ.2.1 = some A) :
    (uPreProgram T hT (R.physCodes code code.injective).nodes hN).run
        ((Expr.comp t c).tokens, Expr.encode code hr (Expr.comp t c) ℓ) =
      (R.physRootOf false A.1 A.2).preorder.map (R.physCodes code code.injective).enc := by
  have hp0 : (physNProgram 0).run = physN 0 := funext (physNProgram_run 0)
  simp only [uPreProgram, Program.comp_run, Program.fanout_run, constant_run, projectFirst_run, optionGetD_run,
    consFramedList_run, mapFramedList_run, hp0, uFlatProgram_run code hT hr hS t c ℓ,
    R.treeFlat_eq laws hS code.injective ht, hA, Option.map_some, Option.getD_some]
  have h := R.preorder_physRootOf code false A
  simp only [Bool.toNat_false, Nat.mul_zero] at h
  rw [← h, List.map_map]
  exact List.map_congr_left fun p _ => R.toFinVal_pcode code code.injective hN p

/-- **Whether the tree state has a tree**, printed from the codes of labels. -/
theorem uSomeProgram_run (hr : ∀ a, R.readerCount a ≤ d) (hS : R.PSpec code T) {w : List (Fin R.letters)}
    {t : Expr R.signature [] w} (c : Expr R.signature w []) (ht : Bend.IsFlatTreeState t)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp t c)) :
    (uSomeProgram T hT).run ((Expr.comp t c).tokens, Expr.encode code hr (Expr.comp t c) ℓ) =
      (R.treeOf laws t ℓ.2.1).isSome := by
  simp only [uSomeProgram, Program.comp_run, isSomeA_run, uFlatProgram_run code hT hr hS t c ℓ,
    R.treeFlat_eq laws hS code.injective ht, Option.isSome_map]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
