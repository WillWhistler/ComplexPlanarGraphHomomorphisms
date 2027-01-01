module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermTokens
public import SymPlGH.Evaluation.Odd.Record.OverlapTokensProgram
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestPrograms
public import SymPlGH.Evaluation.Odd.Record.BlockTablesExist
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintRaw

/-!
# The printers of the left words and of the windows

Theorem 15.20 and Lemma 15.24 (the pieces before the window of a cap and at its window), Lemma 15.17 (the transport
along the pieces before the window), Lemma 15.24.

Before the `n`-th cap of `m ; c`, the left word of a selection of pieces on `m` is the selected word up to the first
input of the cap (`capLeftOf`, `leftOfSel`), and the window is the selected word at the inputs of the cap
(`capWinOf`). The positions of the window are read off the caps of the cap part (`capPosProgram`), the word of pieces
of a tree state without grows off its vertices (`selRProgram`). At the datum `R⁺ = R.adjoinWire W` with the selection
`wembSel` on the images of the shaped inputs of `R` (`WembDom`), the token word of the preimage is read back
(`wembTokensInvProgram`), and the two printers are programs on the cap index, the token word and the codes of the
labels (`exists_leftPrinter_wemb`, `exists_windowPrinter_wemb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open Bend (castExpr IsFlatTreeState readAll)

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "TLP" => prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding natBitEncoding))) (listBitEncoding natBitEncoding)
local notation "VB" => prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))
local notation "OL" => listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding natBitEncoding)))

/-! ### The left words and the windows -/

/-- **The pieces of a word before the window of the `n`-th cap**: the pieces at the positions before its first
input. -/
def capLeftOf {L : ExactFieldPresentation} {R : RecordDatum L} {p : ℕ} (U : List (Fin p))
    (e : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount e) (n : ℕ) : List (Fin p) :=
  U.take ((capWindowPos e ℓ n).headD 0)

/-- **The left words of a selection**: before the `n`-th cap of `m ; c`, the pieces that the selection reads on `m`
before the first input of the cap. -/
def leftOfSel {L : ExactFieldPresentation} {R : RecordDatum L} {p : ℕ}
    (sel : ∀ {w : List (Fin R.letters)} (m : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount m → List (Fin p)) :
    (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ → List (Fin p)
  | .comp m c, ℓ, n => capLeftOf (sel m ℓ.2.1) (.comp m c) ℓ n
  | _, _, _ => []

/-- **The pieces of a word at the window of the `n`-th cap.** -/
def capWinOf {L : ExactFieldPresentation} {R : RecordDatum L} {p : ℕ} (U : List (Fin p))
    (e : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount e) (n : ℕ) : List (Fin p) :=
  (capWindowPos e ℓ n).filterMap fun q => U[q]?

/-- The pieces that a selection reads on the tree part `m` of `m ; c`. -/
def treePartSel {L : ExactFieldPresentation} {R : RecordDatum L} {p : ℕ}
    (sel : ∀ {w : List (Fin R.letters)} (m : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount m → List (Fin p)) :
    (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → List (Fin p)
  | .comp m _, ℓ => sel m ℓ.2.1
  | _, _ => []

/-- Reading the first entry with default zero is the head with default zero. -/
theorem getElem?_zero_getD (l : List ℕ) : l[0]?.getD 0 = l.headD 0 := by
  cases l <;> rfl

/-! ### The positions of the window and the word of pieces as programs -/

/-- **The positions of the window of the `j`-th cap** from `j`, the token word of `m ; c` and its label word. -/
def capPosProgram (T : CapFold.CapTables) {M tb : ℕ} (hT : TreeFold.TableBound (CapFold.asFold T) M tb) :
    Program (ℕ × (List ExprToken × List ℕ)) (List ℕ) (prodBitEncoding NB TLP) NL :=
  let jProgram : Program (ℕ × (List ExprToken × List ℕ)) ℕ (prodBitEncoding NB TLP) NB := projectFirst NB TLP
  let capP := (CapFold.capVerticesProgram T hT).comp ((projectSecond TLP TLP).comp
    (TreeFold.splitProgram.comp (projectSecond NB TLP)))
  let vP := (selectFramedListGetD VB (0, ([], []))).comp (jProgram.fanout capP)
  (mapFramedList ((projectFirst NB NL).comp (optionGetD (prodBitEncoding NB NL) (0, [])))).comp
    ((projectSecond NL OL).comp ((projectSecond NB (prodBitEncoding NL OL)).comp vP))

/-- Running the cap position program computes the cap window positions. -/
theorem capPosProgram_run (T : CapFold.CapTables) {M tb : ℕ} (hT : TreeFold.TableBound (CapFold.asFold T) M tb)
    {L : ExactFieldPresentation} {R' : RecordDatum L} {d : ℕ} (code : R'.Perms ↪ Fin d) (hr : ∀ a, R'.readerCount a ≤ d)
    (hin : ∀ k : Fin R'.signature.coupons, T.inLetters k.val = (R'.signature.input k).map Fin.val)
    {w : List (Fin R'.letters)} (m : Expr R'.signature [] w) {c : Expr R'.signature w []} (hc : IsCapSystem c)
    (ℓ : Expr.Labels R'.Perms R'.readerCount (Expr.comp m c)) (j : ℕ) :
    (capPosProgram T hT).run (j, ((Expr.comp m c).tokens, (Expr.encode code hr (Expr.comp m c) ℓ).map Fin.val)) =
      capWindowPos (Expr.comp m c) ℓ j := by
  simp only [capPosProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    TreeFold.splitProgram_run, TreeFold.splitTokens_comp code hr m c ℓ, selectFramedListGetD_run, mapFramedList_run]
  rw [CapFold.capVerticesProgram_run T hT code hr hin hc ℓ.2.2]
  simp only [capWindowPos, List.getElem?_map]
  cases (capVertices c ℓ.2.2 (List.range w.length))[j]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.getD_some, Option.elim_some, Function.comp_apply, CapFold.toV,
      CapFold.codeC, List.map_map]
    conv_rhs => rw [← List.map_id x.positions]
    exact List.map_congr_left fun i _ => rfl

/-- **The word of pieces of the tree part** of a token word with its labels: the vertices of the tree part, their
word and the table of the pieces. -/
def selRProgram (X : TreeFold.XTables) {M tb : ℕ} (hT : TreeFold.TableBound X.toFoldTables M tb)
    (pk : List (ℕ × ℕ)) (pv : ℕ × ℕ → ℕ) : Program (List ExprToken × List ℕ) (List ℕ) TLP NL :=
  let vs := (TreeFold.treeVerticesProgram hT).comp ((projectFirst TLP TLP).comp TreeFold.splitProgram)
  (TreeFold.selProgram pk pv).comp (((TreeFold.wordProgram X.toFoldTables).comp vs).fanout vs)

/-- Running the selection program computes the tree selection. -/
theorem selRProgram_run (X : TreeFold.XTables) {M tb : ℕ} (hT : TreeFold.TableBound X.toFoldTables M tb)
    (pk : List (ℕ × ℕ)) (pv : ℕ × ℕ → ℕ) {n p : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}
    {d : ℕ} (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) {act : G → Fin n → ℕ → ℕ}
    (hout : ∀ k : Fin S.coupons, X.outLetters k.val = (S.output k).map Fin.val)
    (hact : ∀ (g : G) (a : Fin n) (i : ℕ), X.actNat (code g).val a.val i = act g a i)
    (hin : ∀ k : Fin S.coupons, k.val ∈ X.emptyIn ↔ S.input k = [])
    (pieceOf : Fin n → List ℕ → Fin p) (hp : TreeFold.PieceTable pieceOf pk pv)
    {w : List (Fin n)} {t : Expr S [] w} (ht : IsFlatTreeState t) (c : Expr S w [])
    (ℓ : Expr.Labels G readers (Expr.comp t c)) :
    (selRProgram X hT pk pv).run ((Expr.comp t c).tokens, (Expr.encode code hr (Expr.comp t c) ℓ).map Fin.val) =
      (treeSel act pieceOf t ℓ.2.1).map Fin.val := by
  simp only [selRProgram, Program.comp_run, Program.fanout_run, projectFirst_run, TreeFold.splitProgram_run,
    TreeFold.splitTokens_comp code hr t c ℓ]
  rw [TreeFold.treeVerticesProgram_run hT code hr hout hact hin t ℓ.2.1, TreeFold.wordProgram_run,
    TreeFold.wordOfC_treeVertices X.toFoldTables code hout ht ℓ.2.1, TreeFold.selProgram_run,
    TreeFold.selNat_treeVertices code act pieceOf pk pv hp t ℓ.2.1]

/-- Decoding the value of an element of `Fin p` recovers it. -/
theorem toFinVal_val {p : ℕ} (hp : 0 < p) (x : Fin p) : TreePrint.toFinVal p hp x.val = x := by
  simp [TreePrint.toFinVal]

/-- Decoding the values of a list of `Fin p` recovers it. -/
theorem map_toFinVal_val {p : ℕ} (hp : 0 < p) (U : List (Fin p)) :
    (U.map Fin.val).map (TreePrint.toFinVal p hp) = U := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id U]
  exact List.map_congr_left fun x _ => toFinVal_val hp x

/-- Every list over `Fin 0` is empty. -/
theorem list_fin_zero (U : List (Fin 0)) : U = [] := by
  cases U with
  | nil => rfl
  | cons x _ => exact x.elim0

/-- Running the decoding program is decoding. -/
theorem toFinProgram_run_eq {p : ℕ} (hp : 0 < p) : (TreePrint.toFinProgram p hp).run = TreePrint.toFinVal p hp :=
  rfl

/-- The left selection of a composite reads the cap window positions. -/
theorem leftOfSel_comp {L : ExactFieldPresentation} {R : RecordDatum L} {p : ℕ}
    (sel : ∀ {w : List (Fin R.letters)} (m : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount m → List (Fin p))
    {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (n : ℕ) :
    leftOfSel sel (Expr.comp m c) ℓ n = (sel m ℓ.2.1).take ((capWindowPos (Expr.comp m c) ℓ n).headD 0) :=
  rfl

/-- The tree part selection of a composite is the selection of the tree state. -/
theorem treePartSel_comp {L : ExactFieldPresentation} {R : RecordDatum L} {p : ℕ}
    (sel : ∀ {w : List (Fin R.letters)} (m : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount m → List (Fin p))
    {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) : treePartSel sel (Expr.comp m c) ℓ = sel m ℓ.2.1 :=
  rfl

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)



/-! ### The printers at `R⁺` -/

/-- **The printers read the preimage**: a property of the record expressions of `R⁺` and their labels holds at the
expression of an input of the domain `WembDom` when it holds at the images of the read shaped inputs of `R`. -/
theorem printer_input_wemb (laws : R.Laws) (P : Fin R.signature.coupons → Prop) {w : List (Fin (R.letters + 2))}
    {t : Expr (R.adjoinWire W).signature [] w} {c : Expr (R.adjoinWire W).signature w []}
    (hdom : WembDom W laws P t c)
    (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c))
    (Φ : (e : Expr (R.adjoinWire W).signature [] []) →
      Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount e → Prop)
    (key : ∀ {w₀ : List (Fin R.letters)} (t₀ : Expr R.signature [] w₀) (c₀ : Expr R.signature w₀ []),
      IsFlatTreeState t₀ → IsCapSystem c₀ → R.CapsNatural laws c₀ → R.CapsUse P c₀ →
      ∀ ℓ₀ : Expr.Labels R.Perms R.readerCount (Expr.comp (readAll t₀) c₀),
        Φ (Expr.comp (wembExpr W (readAll t₀)) (wembExpr W c₀)) (wembLabels W (Expr.comp (readAll t₀) c₀) ℓ₀)) :
    Φ (Expr.comp (readAll t) c) ℓ := by
  obtain ⟨w₀, t₀, c₀, hw, rfl, rfl, ht₀, hc₀, hn₀, hP₀⟩ := hdom
  subst hw
  have hE : wembExpr W (Expr.comp (readAll t₀) c₀) =
      Expr.comp (readAll (castExpr rfl rfl (wembExpr W t₀))) (castExpr rfl rfl (wembExpr W c₀)) := by
    change Expr.comp (wembExpr W (readAll t₀)) (wembExpr W c₀) = Expr.comp (readAll (wembExpr W t₀)) (wembExpr W c₀)
    rw [wembExpr_readAll]
  suffices h : ∀ (E : Expr (R.adjoinWire W).signature [] []), wembExpr W (Expr.comp (readAll t₀) c₀) = E →
      ∀ ℓ' : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount E, Φ E ℓ' from h _ hE ℓ
  intro E hE' ℓ'
  subst hE'
  obtain ⟨ℓ₀, rfl⟩ := (wembLabels W (Expr.comp (readAll t₀) c₀)).surjective ℓ'
  exact key t₀ c₀ ht₀ hc₀ hn₀ hP₀ ℓ₀

/-- The word of pieces of an image, read on the preimage. -/
theorem selRProgram_wemb (X : TreeFold.XTables) {M tb : ℕ} (hT : TreeFold.TableBound X.toFoldTables M tb)
    (pk : List (ℕ × ℕ)) (pv : ℕ × ℕ → ℕ) {d p : ℕ} (code : R.Perms ↪ Fin d)
    (hr : ∀ a, (R.adjoinWire W).readerCount a ≤ d)
    (hout : ∀ k : Fin R.signature.coupons, X.outLetters k.val = (R.signature.output k).map Fin.val)
    (hact : ∀ (g : R.Perms) (a : Fin R.letters) (i : ℕ), X.actNat (code g).val a.val i = R.slotAct g a i)
    (hin : ∀ k : Fin R.signature.coupons, k.val ∈ X.emptyIn ↔ R.signature.input k = [])
    (pieceAt : (b : Fin R.letters) → Option (Fin (R.readerCount b)) → Fin p)
    (hp : TreeFold.PieceTable (R.pieceOfTable pieceAt) pk pv)
    {w₀ : List (Fin R.letters)} {t₀ : Expr R.signature [] w₀} (ht₀ : IsFlatTreeState t₀) (c₀ : Expr R.signature w₀ [])
    (ℓ₀ : Expr.Labels R.Perms R.readerCount (Expr.comp (readAll t₀) c₀)) :
    (selRProgram X hT pk pv).run
        ((Expr.comp (wembExpr W (readAll t₀)) (wembExpr W c₀)).tokens.map (wembTokenInv (R := R)),
          (Expr.encode code hr (Expr.comp (wembExpr W (readAll t₀)) (wembExpr W c₀))
            (wembLabels W (Expr.comp (readAll t₀) c₀) ℓ₀)).map Fin.val) =
      (wembSel W (R.pieceOfTable pieceAt) (wembExpr W (readAll t₀)) (wembLabels W (readAll t₀) ℓ₀.2.1)).map
        Fin.val := by
  have hr₀ : ∀ b, R.readerCount b ≤ d := fun b => hr (wemb b)
  have h1 := map_wembTokenInv_tokens W (Expr.comp (readAll t₀) c₀)
  have h2 := encode_wembExpr W code hr (Expr.comp (readAll t₀) c₀) ℓ₀
  rw [show (Expr.comp (wembExpr W (readAll t₀)) (wembExpr W c₀)).tokens.map (wembTokenInv (R := R)) =
      (Expr.comp (readAll t₀) c₀).tokens from h1,
    show Expr.encode code hr (Expr.comp (wembExpr W (readAll t₀)) (wembExpr W c₀))
        (wembLabels W (Expr.comp (readAll t₀) c₀) ℓ₀) =
      Expr.encode code hr₀ (Expr.comp (readAll t₀) c₀) ℓ₀ from h2,
    wembSel_wembExpr,
    selRProgram_run X hT pk pv code hr₀ hout hact hin (R.pieceOfTable pieceAt) hp (Bend.readAll_flat ht₀) c₀ ℓ₀]

/-- The token word, the labels as numbers, and the cap index, from the input of the printers. -/
def printerParts (d : ℕ) :
    Program (ℕ × (List ExprToken × List (Fin d))) (ℕ × (List ExprToken × List ℕ))
      (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))) (prodBitEncoding NB TLP) :=
  let I := prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))
  let toksP : Program (ℕ × (List ExprToken × List (Fin d))) (List ExprToken) I TKL :=
    (projectFirst TKL (listBitEncoding (finBitEncoding d))).comp (projectSecond NB _)
  let labsP := (TreeFold.labelValsProgram d).comp
    ((projectSecond TKL (listBitEncoding (finBitEncoding d))).comp (projectSecond NB _))
  (projectFirst NB _).fanout (toksP.fanout labsP)

/-- Running `printerParts` gives the values of the codes. -/
theorem printerParts_run (d : ℕ) (x : ℕ × (List ExprToken × List (Fin d))) :
    (printerParts d).run x = (x.1, (x.2.1, x.2.2.map Fin.val)) := by
  simp only [printerParts, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    TreeFold.labelValsProgram_run]

omit W in
/-- The word of pieces of the preimage, from the input of the printers. -/
def wembSelProgram (X : TreeFold.XTables) {M tb : ℕ} (hT : TreeFold.TableBound X.toFoldTables M tb)
    (pk : List (ℕ × ℕ)) (pv : ℕ × ℕ → ℕ) (d : ℕ) :
    Program (ℕ × (List ExprToken × List (Fin d))) (List ℕ)
      (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))) NL :=
  (selRProgram X hT pk pv).comp ((((wembTokensInvProgram (R := R)).comp (projectFirst TKL NL)).fanout
    (projectSecond TKL NL)).comp ((projectSecond NB TLP).comp (printerParts d)))

omit W in
/-- Running `wembSelProgram` computes the selection of the pulled-back tokens. -/
theorem wembSelProgram_run (X : TreeFold.XTables) {M tb : ℕ} (hT : TreeFold.TableBound X.toFoldTables M tb)
    (pk : List (ℕ × ℕ)) (pv : ℕ × ℕ → ℕ) (d j : ℕ) (toks : List ExprToken) (codes : List (Fin d)) :
    (wembSelProgram (R := R) X hT pk pv d).run (j, (toks, codes)) =
      (selRProgram X hT pk pv).run (toks.map (wembTokenInv (R := R)), codes.map Fin.val) := by
  simp only [wembSelProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    printerParts_run, wembTokensInvProgram_run]

/-- The positions of the window, from the input of the printers. -/
def capPosInput (T : CapFold.CapTables) {M tb : ℕ} (hT : TreeFold.TableBound (CapFold.asFold T) M tb) (d : ℕ) :
    Program (ℕ × (List ExprToken × List (Fin d))) (List ℕ)
      (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))) NL :=
  (capPosProgram T hT).comp (printerParts d)

/-- Running `capPosInput` gives the coded cap position input. -/
theorem capPosInput_run (T : CapFold.CapTables) {M tb : ℕ} (hT : TreeFold.TableBound (CapFold.asFold T) M tb)
    (d j : ℕ) (toks : List ExprToken) (codes : List (Fin d)) :
    (capPosInput T hT d).run (j, (toks, codes)) = (capPosProgram T hT).run (j, (toks, codes.map Fin.val)) := by
  simp only [capPosInput, Program.comp_run, printerParts_run]

/-- The tables of the printers exist: the vertex reading of `R`, the cap reading of `R⁺` and the table of the
pieces. -/
theorem exists_printerTables {d p : ℕ} (code : R.Perms ↪ Fin d)
    (pieceAt : (b : Fin R.letters) → Option (Fin (R.readerCount b)) → Fin p) :
    ∃ (Tw : CapFold.TwTables) (Mt tb : ℕ) (X : TreeFold.XTables) (M tbX : ℕ) (pk : List (ℕ × ℕ)) (pv : ℕ × ℕ → ℕ),
      CapFold.TwBound Tw Mt tb ∧ TreeFold.TableBound X.toFoldTables M tbX ∧
      (∀ k : Fin (R.adjoinWire W).signature.coupons,
        Tw.inLetters k.val = ((R.adjoinWire W).signature.input k).map Fin.val) ∧
      (∀ k : Fin R.signature.coupons, X.outLetters k.val = (R.signature.output k).map Fin.val) ∧
      (∀ (g : R.Perms) (a : Fin R.letters) (i : ℕ), X.actNat (code g).val a.val i = R.slotAct g a i) ∧
      (∀ k : Fin R.signature.coupons, k.val ∈ X.emptyIn ↔ R.signature.input k = []) ∧
      TreeFold.PieceTable (R.pieceOfTable pieceAt) pk pv := by
  classical
  obtain ⟨Tw, Mt, tb, hinT, -, -, hTw⟩ := TreeFold.exists_twtables (S := (R.adjoinWire W).signature) code
  obtain ⟨X, M, tbX, hout, hact, hin, hT⟩ := TreeFold.exists_xtables (S := R.signature) code R.slotAct
    (Finset.univ.sup R.readerCount) (fun g a i hi => by
      have : R.readerCount a ≤ Finset.univ.sup R.readerCount := Finset.le_sup (Finset.mem_univ a)
      simp only [RecordDatum.slotAct, show ¬ i < R.readerCount a by omega, ↓reduceDIte])
  obtain ⟨pk, pv, hpt⟩ := TreeFold.exists_pieceTable_record R pieceAt
  exact ⟨Tw, Mt, tb, X, M, tbX, pk, pv, hTw, hT, hinT, hout, hact, hin, hpt⟩

/-- **lp, the left printer at `R⁺`**: on the images of the shaped inputs of `R`, from the cap index, the token word
and the codes of the labels, the pieces that `wembSel` reads before the window. -/
theorem exists_leftPrinter_wemb (laws : R.Laws) (P : Fin R.signature.coupons → Prop) {d p : ℕ}
    (code : R.Perms ↪ Fin d) (hr : ∀ a, (R.adjoinWire W).readerCount a ≤ d)
    (pieceAt : (b : Fin R.letters) → Option (Fin (R.readerCount b)) → Fin p) :
    ∃ lp : Program (ℕ × (List ExprToken × List (Fin d))) (List (Fin p))
        (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d))))
        (listBitEncoding (finBitEncoding p)),
      ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
        (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
        ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c)) (j : ℕ),
          lp.run (j, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)) =
            leftOfSel (wembSel W (R.pieceOfTable pieceAt)) (Expr.comp (readAll t) c) ℓ j := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · refine ⟨constant _ _ [], fun _ _ _ _ _ => ?_⟩
    rw [constant_run]
    exact (list_fin_zero _).symm
  obtain ⟨Tw, Mt, tb, X, M, tbX, pk, pv, hTw, hT, hinT, hout, hact, hin, hpt⟩ := exists_printerTables W code pieceAt
  let posProgram := capPosInput Tw.toCapTables hTw.fold d
  let startP := (selectFramedListGetD NB 0).comp ((constant _ NB 0).fanout posProgram)
  let selP := wembSelProgram (R := R) X hT pk pv d
  let lpP := (mapFramedList (TreePrint.toFinProgram p hp0)).comp ((takeFramedList NB).comp (startP.fanout selP))
  have hrun : ∀ x, lpP.run x = ((selP.run x).take ((posProgram.run x)[0]?.getD 0)).map (TreePrint.toFinVal p hp0) := by
    intro x
    simp only [lpP, startP, Program.comp_run, Program.fanout_run, constant_run, selectFramedListGetD_run,
      takeFramedList_run, mapFramedList_run, toFinProgram_run_eq]
  refine ⟨lpP, ?_⟩
  intro w t c hdom ℓ j
  apply printer_input_wemb W laws P hdom ℓ
    (fun E ℓ' => lpP.run (j, (E.tokens, Expr.encode code hr E ℓ')) =
      leftOfSel (wembSel W (R.pieceOfTable pieceAt)) E ℓ' j)
  intro w₀ t₀ c₀ ht₀ hc₀ _ _ ℓ₀
  rw [hrun, wembSelProgram_run, capPosInput_run]
  rw [selRProgram_wemb W X hT pk pv code hr hout hact hin pieceAt hpt ht₀ c₀ ℓ₀]
  erw [capPosProgram_run Tw.toCapTables hTw.fold (R' := R.adjoinWire W) code hr hinT (wembExpr W (readAll t₀))
      (isCapSystem_wembExpr W hc₀)]
  rw [getElem?_zero_getD, ← List.map_take, map_toFinVal_val]
  erw [leftOfSel_comp (wembSel W (R.pieceOfTable pieceAt))]
  rw [wembLabels_comp]

/-- **wp, the window printer at `R⁺`**: on the images of the shaped inputs of `R`, the pieces that `wembSel` reads
at the window of the `j`-th cap. -/
theorem exists_windowPrinter_wemb (laws : R.Laws) (P : Fin R.signature.coupons → Prop) {d p : ℕ}
    (code : R.Perms ↪ Fin d) (hr : ∀ a, (R.adjoinWire W).readerCount a ≤ d)
    (pieceAt : (b : Fin R.letters) → Option (Fin (R.readerCount b)) → Fin p) :
    ∃ wp : Program (ℕ × (List ExprToken × List (Fin d))) (List (Fin p))
        (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d))))
        (listBitEncoding (finBitEncoding p)),
      ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
        (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
        ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c)) (j : ℕ),
          wp.run (j, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)) =
            capWinOf (wembSel W (R.pieceOfTable pieceAt) (readAll t) ℓ.2.1) (Expr.comp (readAll t) c) ℓ j := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · refine ⟨constant _ _ [], fun _ _ _ _ _ => ?_⟩
    rw [constant_run]
    exact (list_fin_zero _).symm
  obtain ⟨Tw, Mt, tb, X, M, tbX, pk, pv, hTw, hT, hinT, hout, hact, hin, hpt⟩ := exists_printerTables W code pieceAt
  let posProgram := capPosInput Tw.toCapTables hTw.fold d
  let selP := wembSelProgram (R := R) X hT pk pv d
  let wpP := (mapFramedList (TreePrint.toFinProgram p hp0)).comp ((compactOptionFramedList NB 0).comp
    ((mapFramedList (selectOptionalFramedList NB)).comp ((attachRetainedToFramedList NB NL).comp
      (posProgram.fanout selP))))
  have hrun : ∀ x, wpP.run x =
      ((posProgram.run x).filterMap fun q => (selP.run x)[q]?).map (TreePrint.toFinVal p hp0) := by
    intro x
    simp only [wpP, Program.comp_run, Program.fanout_run, compactOptionFramedList_run, mapFramedList_run,
      attachRetainedToFramedList_run, toFinProgram_run_eq, List.map_map, List.filterMap_map, Function.comp_def,
      selectOptionalFramedList_run, id_eq]
  refine ⟨wpP, ?_⟩
  intro w t c hdom ℓ j
  apply printer_input_wemb W laws P hdom ℓ
    (fun E ℓ' => wpP.run (j, (E.tokens, Expr.encode code hr E ℓ')) =
      capWinOf (treePartSel (wembSel W (R.pieceOfTable pieceAt)) E ℓ') E ℓ' j)
  intro w₀ t₀ c₀ ht₀ hc₀ _ _ ℓ₀
  rw [hrun, wembSelProgram_run, capPosInput_run]
  rw [selRProgram_wemb W X hT pk pv code hr hout hact hin pieceAt hpt ht₀ c₀ ℓ₀]
  erw [capPosProgram_run Tw.toCapTables hTw.fold (R' := R.adjoinWire W) code hr hinT (wembExpr W (readAll t₀))
      (isCapSystem_wembExpr W hc₀)]
  erw [treePartSel_comp (wembSel W (R.pieceOfTable pieceAt))]
  rw [wembLabels_comp]
  unfold capWinOf
  simp only [List.getElem?_map]
  rw [← List.map_filterMap, map_toFinVal_val]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
