module

public import SymPlGH.Even.Direct.TD.TDLeafPrograms
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLiftedRows

/-!
# The handle of the occurrences of the walk at the lifts at the typed datum

Lemma 14.37 (a lifted occurrence starts with its decoded key and the occurrence factors, with the same
representatives as the transition table), at the lifts of the letters (Section 13).

The walk at the lifts reads an occurrence in the table of the occurrences at the lifts (`occTabPL`), on the moves, the
lift and the output selections at the lifts of the typed datum: the move `T.moveSel` of the selected words, the
permutation `T.σ` of the letters and the output selection `T.outSelL` of the coupons at the lifts (`routeOccTP`). The
handle of the occurrences (`routeOccH`) is the entry of the table at the coupon, the variable read off the tuple, the
right lift, the label, the twist and the untyped selected word of the input (`occHL`).

At the root token of an occurrence of the expression of the environment, on an input of at most `mI` letters, the
program of the occurrences of the walk with this table computes the handle (`occBPL_routeOccTP`), and its output
program computes the output handle `tdHoutL` of the occurrence on the input moved by its label at the left lift of the
input word (`occOutLP_routeOccTP`), and at the label `1` on the input itself (`occOutLP_routeOccTP_one`). The input is
read by single-letter cuts at the context of the typed program of the environment (`tdDenLP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL WFrame LiftSt NoDupRef occKeyLBits slotLBits)

section Occ

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  (rowL : H → ∀ {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H →
    ∀ tu tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow)
  (occOK : Fin R₀.signature.coupons → RT.Perms → H → RT.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) →
    Prop)
  (hrep : ∀ (k : Fin R₀.signature.coupons) (g : RT.Perms) (ρ : H) (h : RT.Perms) (s : H)
    (tu : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks)
    (eu : tu.map Sigma.fst = R₀.signature.input k)
    (ev : (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders couponOutL) k g ρ h
      tu).map Sigma.fst = R₀.signature.output k), occOK k g ρ h s tu →
    ∃ x : Tb.Entry, Tb.Represents x (rowL ρ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g h s tu
      (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders couponOutL) k g ρ h tu) eu ev
      col))
  (code : RT.Perms ↪ Fin d)

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons

/-- **The table of the occurrences of the walk at the lifts at the typed datum** (Lemma 14.37): the table
of the occurrences at the lifts (`occTabPL`) for the move, the lift and the output selection at the lifts of the typed
datum, for inputs of at most `mI` letters. -/
abbrev routeOccTP (mI : ℕ) :
    Program (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (readers a)))
      ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin R₀.letters, Fin (readers a)))
      (occKeyLBits RT R₀.letters readers d)
      (prodBitEncoding (EvenProg.colBits Tb LB) (listBitEncoding (slotLBits R₀.letters readers))) :=
  EvenProg.occTabPL Tb T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders couponOutL) rowL occOK hrep code
    LB mI

/-- **The handle of the occurrences at the lifts at the typed datum** (Lemma 14.37): an occurrence is the
entry of the table of the occurrences at its coupon, the variable read off the tuple, the right lift, the label, the
twist and the untyped selected word of its input (`occHL`); any other block has no entry. -/
def routeOccH (c : CExpr R₀.signature) (y : List (Fin d)) (_off : ℕ) (ρ : H) (h : RT.Perms) (s : H)
    (σ : (AL).Sel) (col : Fin M.blocks) : Tb.Entry :=
  match c with
  | .occ k => EvenProg.occHL Tb T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders couponOutL) rowL occOK
      hrep code k y.head? ρ h s ((AL).den σ) col
  | _ => none

/-- **The root token of an occurrence of the expression of the environment carries its coupon.** -/
theorem tokAt_rootAt_occ (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    (c : CExpr R₀.signature) (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl)
    (e : WEnvL Tb Gl R₀ H d)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {k : Fin R₀.signature.coupons} {q v : ℕ} (hs : EvenProg.SubAt c 0 0 (.occ k) q v) :
    (EvenProg.tokAt e.1.1.1 (EvenProg.rootAt q (.occ k))).2.1 = k.val := by
  rw [← he, EvenProg.envLP_run]
  rw [EvenProg.tokAt_root_eq hs]
  rfl

/-- **The key of the table of the occurrences at the root token of an occurrence of the expression of the
environment**: its coupon, the variable read off the tuple, the state and the untyped selected word of the input, when
the input has at most `mI` letters. -/
theorem occInLP_root (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    (c : CExpr R₀.signature) (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl)
    (e : WEnvL Tb Gl R₀ H d)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} (hctx : e.2.2.1.1.1 = (P, lens, vals))
    (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (mI : ℕ) {k : Fin R₀.signature.coupons} {q v : ℕ} (hs : EvenProg.SubAt c 0 0 (.occ k) q v) (t off : ℕ)
    (st : LiftSt H RT.Perms) (σ : (AL).Sel) (hlen : ((AL).den σ).length ≤ mI) :
    (occInLP Tb LB Gl R₀ d readers un hun mI).run
        (e, (t, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1)) =
      (k.val, (EvenProg.yseg y v (.occ k)).head?, st.1, st.2.1, st.2.2, (AL).den σ) := by
  have hden : (DecoSel.den P D σ.1).length ≤ mI := by
    have h1 : ((AL).den σ).length = (DecoSel.den P D σ.1).length := by
      show (untypeSel readers un hun (DecoSel.den P D σ.1)).length = _
      simp [untypeSel]
    omega
  have htok := tokAt_rootAt_occ Tb LB Gl R₀ d T act code X letterP letter_run code₀ c P₀ y b e he hs
  have hys : ((EvenProg.ysELP Tb LB Gl R₀ H d).run (e, (EvenProg.rootAt q (.occ k), v)))[0]? =
      (EvenProg.yseg y v (.occ k)).head? := by
    rw [← he, EvenProg.ysELP_root (laws := laws) c P₀ y b hs]
    exact List.head?_eq_getElem?.symm
  rw [occInLP_run, htok, hys,
    tdDenLP_run Tb LB Gl R₀ d T readers un hun hks P D lens vals e hctx hfits hsl e.2.1.2 σ.1 σ.2 mI hden]
  rfl

/-- **At the root token of an occurrence the program of the occurrences computes the handle of the occurrences**
(Lemma 14.37; the hypothesis `hoccC` of `tdEntryP_run_td`): on the environment of the expression, whose base
holds the context of the typed program with its slot data, at an input of at most `mI` letters. -/
theorem occBPL_routeOccTP (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    (c : CExpr R₀.signature) (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl)
    (e : WEnvL Tb Gl R₀ H d)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} (hctx : e.2.2.1.1.1 = (P, lens, vals))
    (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (mI : ℕ) {k : Fin R₀.signature.coupons} {q v : ℕ} (hs : EvenProg.SubAt c 0 0 (.occ k) q v) (t off : ℕ)
    (st : LiftSt H RT.Perms) (σ : (AL).Sel) (hlen : ((AL).den σ).length ≤ mI) :
    (occBPL Tb LB Gl R₀ d readers un hun (routeOccTP Tb LB R₀ d T readers hreaders couponOutL rowL occOK hrep code mI)
        mI).run (e, (t, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1)) =
      fun col => routeOccH Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons couponOutL rowL occOK hrep code
        (.occ k) (EvenProg.yseg y v (.occ k)) off st.1 st.2.1 st.2.2 σ col := by
  rw [occBPL_run, occInLP_root Tb LB Gl R₀ d T readers hreaders un hun act P D hunlo hS hcons code X letterP
    letter_run code₀ c P₀ y b e he hctx hfits hsl hks mI hs t off st σ hlen]
  rw [EvenProg.occTabPL_run _ _ _ _ _ _ _ _ _ mI _ _ _ _ _ _ hlen]
  simp only [EvenProg.occValL, k.isLt, ↓reduceDIte, Fin.eta]
  rfl

/-- **At the root token of an occurrence the output program of the occurrences computes the output handle**
(Lemma 14.37; the hypothesis `hoccO` of `tdEntryP_run_td`): the output selection of its coupon at the label
of its variable, on the input moved by the label of the state at the left lift of the input word, typed from the left
lift of the output word of the coupon and annotated at the table of the environment. -/
theorem occOutLP_routeOccTP (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    (c : CExpr R₀.signature) (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl)
    (e : WEnvL Tb Gl R₀ H d)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} (hctx : e.2.2.1.1.1 = (P, lens, vals))
    (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
    (Im : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
    (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
    (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (hr : ∀ a, RT.readerCount a ≤ d) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (mI : ℕ) {k : Fin R₀.signature.coupons} {q v : ℕ} (hs : EvenProg.SubAt c 0 0 (.occ k) q v) (t off : ℕ)
    (st : LiftSt H RT.Perms) (σ : (AL).Sel) (hlen : ((AL).den σ).length ≤ mI) :
    (occOutLP Tb LB Gl R₀ d T readers hreaders un hun
        (routeOccTP Tb LB R₀ d T readers hreaders couponOutL rowL occOK hrep code mI) mI).run
        (e, (t, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1)) =
      encTyped T un e.2.1.2 (tdHoutL (laws := laws) T readers hreaders un hun act P D hunlo hS hcons Im lo₀ table₀
        (eraseDecorated P₀) couponOut cl tr trLabel hr couponOutL code Or Ir (.occ k) (EvenProg.yseg y v (.occ k))
        off st.1 ((AL).move st.2.1 (permLift (EvenProg.inPC T X (eraseDecorated P₀) (.occ k)) st.1) σ)).1 := by
  rw [occOutLP_run, occInLP_root Tb LB Gl R₀ d T readers hreaders un hun act P D hunlo hS hcons code X letterP
    letter_run code₀ c P₀ y b e he hctx hfits hsl hks mI hs t off st σ hlen,
    tokAt_rootAt_occ Tb LB Gl R₀ d T act code X letterP letter_run code₀ c P₀ y b e he hs, outPermInv_coupon]
  rw [EvenProg.occTabPL_run _ _ _ _ _ _ _ _ _ mI _ _ _ _ _ _ hlen]
  simp only [EvenProg.occValL, k.isLt, ↓reduceDIte, Fin.eta, EvenProg.occOutL, tdHoutL]
  rw [(AL).den_move]
  rfl

/-- **At the root token of an occurrence, at the label `1`, the output program of the occurrences computes the output
handle on the input itself** (Lemma 14.37; the hypothesis `hoccO'` of `tdEntryP_run_td`): the move by the
label `1` keeps a selected word (`LiftedLetters.moveSel_one`). -/
theorem occOutLP_routeOccTP_one (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    (c : CExpr R₀.signature) (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl)
    (e : WEnvL Tb Gl R₀ H d)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} (hctx : e.2.2.1.1.1 = (P, lens, vals))
    (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
    (Im : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
    (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
    (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (hr : ∀ a, RT.readerCount a ≤ d) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (mI : ℕ) {k : Fin R₀.signature.coupons} {q v : ℕ} (hs : EvenProg.SubAt c 0 0 (.occ k) q v) (t off : ℕ) (ρ s : H)
    (τ : (AL).Sel) (hlen : ((AL).den τ).length ≤ mI) :
    (occOutLP Tb LB Gl R₀ d T readers hreaders un hun
        (routeOccTP Tb LB R₀ d T readers hreaders couponOutL rowL occOK hrep code mI) mI).run
        (e, (t, EvenProg.rootAt q (.occ k), v, off, (ρ, 1, s), encTyped T un e.2.1.2 τ.1)) =
      encTyped T un e.2.1.2 (tdHoutL (laws := laws) T readers hreaders un hun act P D hunlo hS hcons Im lo₀ table₀
        (eraseDecorated P₀) couponOut cl tr trLabel hr couponOutL code Or Ir (.occ k) (EvenProg.yseg y v (.occ k)) off ρ
        τ).1 := by
  rw [occOutLP_run, occInLP_root Tb LB Gl R₀ d T readers hreaders un hun act P D hunlo hS hcons code X letterP
    letter_run code₀ c P₀ y b e he hctx hfits hsl hks mI hs t off (ρ, 1, s) τ hlen,
    tokAt_rootAt_occ Tb LB Gl R₀ d T act code X letterP letter_run code₀ c P₀ y b e he hs, outPermInv_coupon]
  rw [EvenProg.occTabPL_run _ _ _ _ _ _ _ _ _ mI _ _ _ _ _ _ hlen]
  simp only [EvenProg.occValL, k.isLt, ↓reduceDIte, Fin.eta, EvenProg.occOutL, tdHoutL,
    LiftedLetters.moveSel_one]
  rfl

/-! ### The three equations of the occurrences in the form of the walk -/

/-- **The column equation of the occurrences in the form of the walk** (the hypothesis `hoccC` of `tdEntryP_run_td`):
at every occurrence of the expression of the environment, on an input of at most `mI` letters. -/
theorem occBPL_routeOccTP_walk (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    (c : CExpr R₀.signature) (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl)
    (e : WEnvL Tb Gl R₀ H d)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} (hctx : e.2.2.1.1.1 = (P, lens, vals))
    (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (mI : ℕ) :
    ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (st : LiftSt H RT.Perms) (σ : (AL).Sel),
      ((AL).den σ).length ≤ mI →
        (occBPL Tb LB Gl R₀ d readers un hun (routeOccTP Tb LB R₀ d T readers hreaders couponOutL rowL occOK hrep code
            mI) mI).run (e, (0, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1)) =
          fun col => routeOccH Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons couponOutL rowL occOK hrep code
            (.occ k) (EvenProg.yseg y v (.occ k)) off st.1 st.2.1 st.2.2 σ col :=
  fun _ _ _ hs off st σ hlen =>
    occBPL_routeOccTP Tb LB Gl R₀ d T readers hreaders un hun act P D hunlo hS hcons couponOutL rowL occOK hrep code X
      letterP letter_run code₀ c P₀ y b e he hctx hfits hsl hks mI hs 0 off st σ hlen

/-- **The output equation of the occurrences in the form of the walk** (the hypothesis `hoccO` of
`tdEntryP_run_td`). -/
theorem occOutLP_routeOccTP_walk (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    (c : CExpr R₀.signature) (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl)
    (e : WEnvL Tb Gl R₀ H d)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} (hctx : e.2.2.1.1.1 = (P, lens, vals))
    (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
    (Im : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
    (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
    (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (hr : ∀ a, RT.readerCount a ≤ d) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (mI : ℕ) :
    ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (st : LiftSt H RT.Perms) (σ : (AL).Sel),
      ((AL).den σ).length ≤ mI →
        (occOutLP Tb LB Gl R₀ d T readers hreaders un hun
            (routeOccTP Tb LB R₀ d T readers hreaders couponOutL rowL occOK hrep code mI) mI).run
            (e, (0, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1)) =
          encTyped T un e.2.1.2 (tdHoutL (laws := laws) T readers hreaders un hun act P D hunlo hS hcons Im lo₀ table₀
            (eraseDecorated P₀) couponOut cl tr trLabel hr couponOutL code Or Ir (.occ k) (EvenProg.yseg y v (.occ k))
            off st.1 ((AL).move st.2.1 (permLift (EvenProg.inPC T X (eraseDecorated P₀) (.occ k)) st.1) σ)).1 :=
  fun _ _ _ hs off st σ hlen =>
    occOutLP_routeOccTP Tb LB Gl R₀ d T readers hreaders un hun act P D hunlo hS hcons couponOutL rowL occOK hrep code
      X letterP letter_run code₀ c P₀ y b e he hctx hfits hsl hks Im lo₀ table₀ couponOut cl tr trLabel hr Or Ir mI hs 0
      off st σ hlen

/-- **The output equation of the occurrences in the form of the output-only walk** (the hypothesis `hoccO'` of
`tdEntryP_run_td`). -/
theorem occOutLP_routeOccTP_walk_one (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    (c : CExpr R₀.signature) (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl)
    (e : WEnvL Tb Gl R₀ H d)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} (hctx : e.2.2.1.1.1 = (P, lens, vals))
    (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
    (Im : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
    (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
    (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (hr : ∀ a, RT.readerCount a ≤ d) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (mI : ℕ) :
    ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (ρ : H) (t : H) (τ : (AL).Sel),
      ((AL).den τ).length ≤ mI →
        (occOutLP Tb LB Gl R₀ d T readers hreaders un hun
            (routeOccTP Tb LB R₀ d T readers hreaders couponOutL rowL occOK hrep code mI) mI).run
            (e, (5, EvenProg.rootAt q (.occ k), v, off, (ρ, 1, t), encTyped T un e.2.1.2 τ.1)) =
          encTyped T un e.2.1.2 (tdHoutL (laws := laws) T readers hreaders un hun act P D hunlo hS hcons Im lo₀ table₀
            (eraseDecorated P₀) couponOut cl tr trLabel hr couponOutL code Or Ir (.occ k) (EvenProg.yseg y v (.occ k))
            off ρ τ).1 :=
  fun _ _ _ hs off ρ t τ hlen =>
    occOutLP_routeOccTP_one Tb LB Gl R₀ d T readers hreaders un hun act P D hunlo hS hcons couponOutL rowL occOK hrep
      code X letterP letter_run code₀ c P₀ y b e he hctx hfits hsl hks Im lo₀ table₀ couponOut cl tr trLabel hr Or Ir
      mI hs 5 off ρ t τ hlen

end Occ

end SymPlGH.Record.Direct
