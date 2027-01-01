module

public import SymPlGH.Even.Direct.TD.TDLeafPrograms
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTrBlockP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenBaseTabsS

/-!
# The word nodes of the walk at the lifts at the typed datum

Lemma 14.37, at the lifts of the letters (Lemma 13.25). At the
typed datum the tables of the other line keys of a base read the transports relative to the state (`BaseTabsS`); read
by the values of the keys with such transports, they are a context of the loops over the keys of the segments
(`SegCtx.of_restTabsUpToS`).

A word node of the walk at the lifts is read by the programs of the untyped walk on an input made of the base of the
environment at the lifts and of the frame at the twist of its state and the tokens of its annotated input
(`wBridgeProgram`): an identity by the identity fold (`tdIdColProgram_run`), a read cup and a read cap by the loops over the keys of
the segments of their oracle values (`tdCupColProgram_run`, `tdCapColProgram_run`), and a transport by the column of the transport
with two bounded ends at the key of its decorated input word (`tdTrColP_run`). At the typed datum the new current of a
transport is read at the port word of its key, so the one token of the input of a transport carries the port of the
key (`wTrTokProgram`), and the current is read off the tables of the data of the nodes (`curOf_eq_of_nodes`).

By the tag of its root token the program of a word node (`tdWordColProgram`) reads the word handle at the typed datum reading
the table (`tdWordColP_memoHOTS`), and on a base holding the tables with the transports read relative to the state the
word handle at the typed datum itself (`tdWordColP_memoHOS`). Its output program (`tdWordOutProgram`) gives the output of the
word handle at the typed datum, annotated at the table of the permutations of the words (`tdWordOutP_memoHoutS`). The
table entries other than the transports are not read here.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CompressedExpansion DecoProgram DecoNode Letter Word OExpr Forced dualLetter
  eraseDecorated portWordAt trW)
open SymPlGH.Record.Direct.CompileProg (NB BB)

/-! ## The context of the loops at the tables read relative to the state -/

section SegS

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {X : CompressedExpansion R.signature} {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters}
  {tr : Letter → ℕ → ℕ} {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {P : DecoProgram} {D : DecoReading R}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {hF : ∀ a, Forced R laws (letterCap a)} {T : EvenTables M hsize Λ val}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry}
  {lr : ℕ → Letter → Fin R.letters} {clr : ℕ → Fin R.letters} {trr : Letter → ℕ → ℕ}
  {tpr : Letter → ℕ → Fin R.signature.coupons}
  {tinr : ∀ x M, R.signature.input (tpr x M) = [lr M x, clr M]}
  {toutr : ∀ x M, R.signature.output (tpr x M) = [clr (trr x M), lr M x]}
  {Gl : List ℕ} {ri : RIn T Gl} {lens : List ℕ} {vals : List R.Perms}

/-- **The tables of the other line keys with the transports read relative to the state give the values of the read cup
and read cap keys** of the nodes: the context of the loops on the tables `restTabsUpToS`, read by the values of the
keys with these transports (`evalKeyS`). -/
theorem SegCtx.of_restTabsUpToS (hctx : ri.1.1.1 = (P, lens, vals)) (hfits : DCtx.Fits (P, lens, vals) D)
    (hidlen : ri.1.1.2.2.2.length = P.length)
    (hids : ∀ i, i < P.length → ∀ g b h, lookCol T ri.1.1.2.2.2 i g b h = fun col => idRefD P D T leaf i g b h col)
    (hG : ∀ x N, N ∈ Gl.toFinset → tr x N ∈ Gl.toFinset)
    (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl.toFinset)
    (hrests : ri.1.2 = restTabsUpToS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH
      lr clr trr tpr tinr toutr Gl ri.1.1.2.2.2 P.length) :
    SegCtx X P D letterCup letterCap hF T couponOut carries leaf letterH Gl
      (evalKeyS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
        tinr toutr) ri lens vals where
  ctx := hctx
  fits := hfits
  idlen := hidlen
  ids := hids
  lkId _ _ _ _ _ := rfl
  lkCup _ _ _ _ _ := rfl
  lkCap _ _ _ _ _ := rfl
  rest_len := by rw [hrests, length_restTabsUpToS]
  cups j hj b g h col := by
    rw [hrests]
    exact restTabsUpToS_spec X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr
      trr tpr tinr toutr Gl ri.1.1.2.2.2 hids hG hlast P.length (.cup j b g h col) hj trivial
      (fun i hi => by simp only [restNode, Option.some.injEq] at hi; subst hi; exact hj)
  caps j hj b g h col := by
    rw [hrests]
    exact restTabsUpToS_spec X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr
      trr tpr tinr toutr Gl ri.1.1.2.2.2 hids hG hlast P.length (.cap j b g h col) hj trivial
      (fun i hi => by simp only [restNode, Option.some.injEq] at hi; subst hi; exact hj)

end SegS

/-! ## The current of a transport -/

section Cur

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The current of a transport at a port**, read in the tables of the data of the nodes. -/
theorem curOf_eq_of_nodes {P : DecoProgram} {D : DecoReading R} {tr : Letter → ℕ → ℕ} {cl : ℕ → Fin R.letters}
    {Gl : List ℕ} (nt : List (NodeTab R))
    (hnt : ∀ i, i < P.length → ntAt nt i = sumTab Gl (wordSum tr D (P.word i)))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters)) (hcl : ∀ N, N ∈ Gl → clP.run N = cl N)
    (hcl0 : clP.run 0 = cl 0) (s : ℕ × Bool) :
    clP.run (curOf Gl nt P.length s) =
      cl (trW tr (portWordAt (eraseDecorated P) s).dropLast (lastCur (portWordAt (eraseDecorated P) s))) := by
  obtain ⟨i, b⟩ := s
  unfold curOf
  by_cases hi : i < P.length
  · have e := tabApply_trW_dropLast tr P D Gl nt hnt hG hlast hi b
    have hm := trW_mem_list tr hG (pw (eraseDecorated P) i b).dropLast _ (hlast i hi b)
    cases b
    · simp only [hi, ↓reduceIte, Bool.false_eq_true] at e ⊢
      rw [e]
      exact hcl _ hm
    · simp only [hi, ↓reduceIte] at e ⊢
      rw [e]
      exact hcl _ hm
  · have hp : portWordAt (eraseDecorated P) (i, b) = [] := pw_beyond P (by omega) b
    simp only [hi, ↓reduceIte, hp]
    exact hcl0

end Cur

end SymPlGH.Evaluation.Odd.Record.EvenProg

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits elBaseProgram elBaseProgram_run WFrame wgFrBits LiftSt
  liftStBits colBits permsBits swBits NoDupRef SegCtx)

/-! ## The input of a block of the untyped walk at a frame at the lifts -/

section Bridge

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **The input of a block of the untyped walk at a frame of the walk at the lifts**: the environment with the one
token of `tokP`, no records and no variables, and the base of the environment at the lifts; the frame at the position
`0` with the kind, the variable offset and the turn offset of the frame, the twist of its state and the tokens of its
annotated input. -/
def wBridgeProgram (tokP : Program (EL × FRL) CToken FBL ctokenBits) :
    Program (EL × FRL) (EvenProg.LIn Tb Gl d) FBL (EvenProg.linBits Tb LB Gl d) :=
  let e : Program (EL × FRL) EL FBL (wenvLBits Tb LB Gl R₀ H d) := projectFirst _ _
  let fr : Program (EL × FRL) FRL FBL (wgFrBits (liftStBits RT H) (aToksBits RT H)) := projectSecond _ _
  let t : Program _ ℕ FBL NB := (projectFirst _ _).comp fr
  let yv : Program _ ℕ FBL NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp fr))
  let off : Program _ ℕ FBL NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp fr)))
  let sx : Program _ (LiftSt H RT.Perms × List (Tok RT × (H × H))) FBL
      (prodBitEncoding (liftStBits RT H) (aToksBits RT H)) :=
    (projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp fr)))
  let hh : Program _ RT.Perms FBL permsBits :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp sx))
  let xs : Program _ (List (Tok RT × (H × H))) FBL (aToksBits RT H) := (projectSecond _ _).comp sx
  let toks : Program _ (List (Tok RT)) FBL (EvenProg.termBits RT) := mapWithProgram xs ((projectFirst _ _).comp (entProgram _))
  let env : Program _ (EvenProg.WEnv Tb Gl d) FBL (EvenProg.wenvBits Tb LB Gl d) :=
    (((EvenProg.singleProgram tokP).fanout (constant _ (listBitEncoding (EvenProg.arecBits RT)) [])).fanout
      (constant _ (listBitEncoding (finBitEncoding d)) [])).fanout ((elBaseProgram Tb LB Gl R₀ H d).comp e)
  env.fanout (t.fanout ((constant _ NB 0).fanout (yv.fanout (off.fanout (hh.fanout toks)))))

omit [Group H] in
/-- Running the bridge program starts a word node from the token. -/
theorem wBridgeProgram_run (tokP : Program (EL × FRL) CToken FBL ctokenBits) (e : EL) (t p yv off : ℕ)
    (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (wBridgeProgram Tb LB Gl R₀ d tokP).run (e, (t, p, yv, off, st, xs)) =
      (((([tokP.run (e, (t, p, yv, off, st, xs))], []), []), e.2.2), (t, 0, yv, off, st.2.1, xs.map Prod.fst)) := by
  simp only [wBridgeProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, constant_run,
    EvenProg.singleProgram_run, elBaseProgram_run, mapWithProgram_run, entProgram_run]

/-- The token of a block of the untyped walk where its token is not read. -/
def wTok0 : Program (EL × FRL) CToken FBL ctokenBits := constant _ ctokenBits ((0, 0, (0, false), (0, false)) : CToken)

end Bridge

/-! ## The identities, the read cups and the read caps -/

section WordCols

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (EvenProg.eBits Tb LB))
  (capFbP : Program (Word × RT.Perms × SelWord RT × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (EvenProg.eBits Tb LB))

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **The column of an identity at the lifts**: the identity fold of the untyped walk on the base. -/
def tdIdColProgram : Program (EL × FRL) (Fin M.blocks → Tb.Entry) FBL (colBits Tb LB) :=
  (projectFirst _ _).comp ((EvenProg.idBlockProgram Tb LB Gl d leafP LK).comp (wBridgeProgram Tb LB Gl R₀ d (wTok0 Tb LB Gl R₀ d)))

/-- **The column of a read cup at the lifts**: the loop over the keys of the segments of its oracle value. -/
def tdCupColProgram : Program (EL × FRL) (Fin M.blocks → Tb.Entry) FBL (colBits Tb LB) :=
  (projectFirst _ _).comp ((EvenProg.cupBlockProgram Tb LB Gl d cupFbP leafP LK).comp
    (wBridgeProgram Tb LB Gl R₀ d (wTok0 Tb LB Gl R₀ d)))

/-- **The column of a read cap at the lifts**: the loop over the keys of the segments of its oracle value. -/
def tdCapColProgram : Program (EL × FRL) (Fin M.blocks → Tb.Entry) FBL (colBits Tb LB) :=
  (projectFirst _ _).comp ((EvenProg.capBlockProgram Tb LB Gl d capFbP leafP LK).comp
    (wBridgeProgram Tb LB Gl R₀ d (wTok0 Tb LB Gl R₀ d)))

variable {X : CompressedExpansion RT.signature} {P : DecoProgram} {D : DecoReading RT}
  {letterCup : ∀ a : Letter, OExpr RT.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr RT.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {hF : ∀ a, Forced RT laws (letterCap a)} {couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT}
  {carries : Fin RT.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry}
  {letterH : Letter → RT.Perms → (decoAlg P D).Sel → Fin M.blocks → Tb.Entry} {lk : MemoKey RT M.blocks → Tb.Entry}
  {lens : List ℕ} {vals : List RT.Perms} {leafCol : RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry}

omit [Group H] in
/-- **The program of an identity at the lifts is the identity along its input** reading the keys by `lk`, on a base
whose tables are a context of the loops read by `lk`. -/
theorem tdIdColProgram_run (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, EvenProg.cw Tb LB (leafCol h s) ≤ LK * ((swBits (R := RT)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col =>
      leaf (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 : RT.Perms) h s col)
    (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (σ : DecoSel RT RT.Perms) (hσ : NoDupRef σ)
    (xs : List (Tok RT × (H × H))) (hxs : xs.map Prod.fst = σ.tokens)
    (hri : SegCtx X P D letterCup letterCap hF Tb couponOut carries leaf letterH Gl lk (e.2.2.1, DecoNode.empty) lens
      vals) :
    (tdIdColProgram Tb LB Gl R₀ d leafP LK).run (e, (t, p, yv, off, st, xs)) =
      fun col => idSelF P D Tb leaf P.length lk st.2.1 σ col := by
  simp only [tdIdColProgram, Program.comp_run, wBridgeProgram_run, projectFirst_run]
  rw [EvenProg.idBlockProgram_run Tb LB Gl d leafP LK hleafP hleafW]
  dsimp only
  rw [hxs, ← EvenProg.idFoldProgram_run Tb LB leafP hleafP hleafW]
  exact EvenProg.idFoldProgram_seg hri leafP LK hleafP hleafW hleafCol st.2.1 σ hσ

omit [Group H] in
/-- **The program of a read cup at the lifts is the read cup of the segments of its oracle value** reading their keys
by `lk`. -/
theorem tdCupColProgram_run (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, EvenProg.cw Tb LB (leafCol h s) ≤ LK * ((swBits (R := RT)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col =>
      leaf (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 : RT.Perms) h s col)
    (hfbC : ∀ j b g h col, EvenProg.Late P j → cupFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (cupSel (j, b) g), col) =
      readCupL X.letterOf letterCup (decoAlg P D) Tb couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col)
    (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) (σt : DecoSel RT RT.Perms)
    (hturns : EvenProg.otAt e.2.2.2.2.1 off = σt.tokens)
    (hri : SegCtx X P D letterCup letterCap hF Tb couponOut carries leaf letterH Gl lk (e.2.2.1, DecoNode.empty) lens
      vals) :
    (tdCupColProgram Tb LB Gl R₀ d leafP LK cupFbP).run (e, (t, p, yv, off, st, xs)) =
      fun col => cupsL X P D letterCup Tb couponOut carries leaf letterH P.length lk (cupSegKeys σt) st.2.1
        col := by
  simp only [tdCupColProgram, Program.comp_run, wBridgeProgram_run, projectFirst_run]
  rw [EvenProg.cupBlockProgram_run]
  dsimp only
  rw [hturns, EvenProg.cupKeysT_tokens, EvenProg.cupsP_run hri leafP LK hleafP hleafW hleafCol cupFbP hfbC]

omit [Group H] in
/-- **The program of a read cap at the lifts is the read cap of the segments of its oracle value** reading their keys
by `lk`. -/
theorem tdCapColProgram_run (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, EvenProg.cw Tb LB (leafCol h s) ≤ LK * ((swBits (R := RT)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col =>
      leaf (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 : RT.Perms) h s col)
    (hfbA : ∀ j b g h col, EvenProg.Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
      capFallback X.letterOf letterCap hF (decoAlg P D) Tb couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) (σt : DecoSel RT RT.Perms)
    (hturns : EvenProg.otAt e.2.2.2.2.1 off = σt.tokens)
    (hri : SegCtx X P D letterCup letterCap hF Tb couponOut carries leaf letterH Gl lk (e.2.2.1, DecoNode.empty) lens
      vals) :
    (tdCapColProgram Tb LB Gl R₀ d leafP LK capFbP).run (e, (t, p, yv, off, st, xs)) =
      fun col => capsL X P D letterCap hF Tb couponOut carries leaf P.length lk (capSegKeys σt) st.2.1
        col := by
  simp only [tdCapColProgram, Program.comp_run, wBridgeProgram_run, projectFirst_run]
  rw [EvenProg.capBlockProgram_run]
  dsimp only
  rw [hturns, EvenProg.capKeysT_tokens, EvenProg.capsP_run hri leafP LK hleafP hleafW hleafCol capFbP hfbA]

end WordCols

/-! ## The transports -/

section TrCol

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb)
  (capFbP : Program (Word × RT.Perms × SelWord RT × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (EvenProg.eBits Tb LB))
  (leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding EvenProg.letterBits NB) NB)
  (gateEP : Program (Letter × ℕ × RT.Perms) Pt.LEntry
    (prodBitEncoding EvenProg.letterBits (prodBitEncoding NB permsBits)) (EvenProg.plBits Pt LB))
  (idEP : Program ((Σ a : Fin RT.letters, Fin (RT.readerCount a)) × RT.Perms × Fin M.blocks) Pt.Entry
    (prodBitEncoding EvenProg.slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (EvenProg.peBits Pt LB))
  (s₀ : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (WG WI : ℕ) (trLabel : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **The key of the decorated input word of a frame**, read off the base of the environment at the lifts. -/
def wKeyProgram : Program (EL × FRL) (Option (ℕ × RT.Perms × Bool)) FBL (optionBitEncoding (EvenProg.key3Bits RT)) :=
  (EvenProg.tbKeyProgram Tb LB Gl d).comp (wBridgeProgram Tb LB Gl R₀ d (wTok0 Tb LB Gl R₀ d))

/-- **The token of a transport at the port of its key**: a table token at the transport label whose first port is the
node of the key in the other orientation. -/
def wTrTokProgram : Program (EL × FRL) CToken FBL ctokenBits :=
  let k := wKeyProgram Tb LB Gl R₀ d
  (constant _ NB 2).fanout ((constant _ NB trLabel).fanout (((EvenProg.kJ k).fanout
    (EvenProg.notP (EvenProg.kB k))).fanout (constant _ cportBits ((0, false) : ℕ × Bool))))

/-- **The column of a transport at the lifts**: on the input of the untyped walk whose one token carries the port of
the key of the decorated input word, the column of the transport with two bounded ends where there is a key and the
bounded read selects one letter, no column otherwise. -/
def tdTrColProgram : Program (EL × FRL) (Fin M.blocks → Tb.Entry) FBL (colBits Tb LB) :=
  let x := wBridgeProgram Tb LB Gl R₀ d (wTrTokProgram Tb LB Gl R₀ d trLabel)
  ifProgram (EvenProg.andTP (EvenProg.kSome (wKeyProgram Tb LB Gl R₀ d))
      (EvenProg.isNatProgram ((lengthFramedList EvenProg.slotBits).comp ((EvenProg.tbMP Tb LB Gl d clP s₀).comp x)) 1))
    ((EvenProg.tbColProgram Tb LB Gl d Pt Rd capFbP leafP LK clP trProgram gateEP idEP s₀ WG WI).comp x)
    (constant _ (colBits Tb LB) (EvenProg.noneCol Tb))

omit [Group H] in
/-- Running the program `wKeyProgram Tb LB Gl R₀ d` on `(e, (t, p, yv, off, st, xs))` returns
`EvenProg.refKey (EvenProg.otAt e.2.2.2.2.2 off)`. -/
theorem wKeyProgram_run (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (wKeyProgram Tb LB Gl R₀ d).run (e, (t, p, yv, off, st, xs)) = EvenProg.refKey (EvenProg.otAt e.2.2.2.2.2 off) := by
  simp only [wKeyProgram, Program.comp_run, wBridgeProgram_run, EvenProg.tbKeyProgram, EvenProg.refKeyProgram_run, EvenProg.lIrT_run,
    EvenProg.lOff_run]

variable {X : CompressedExpansion RT.signature} {cl : ℕ → Fin RT.letters} {tr : Letter → ℕ → ℕ} {P : DecoProgram}
  {D : DecoReading RT}
  {letterCup : ∀ a : Letter, OExpr RT.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr RT.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {hF : ∀ a, Forced RT laws (letterCap a)} {couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT}
  {carries : Fin RT.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry}
  {letterH : Letter → RT.Perms → (decoAlg P D).Sel → Fin M.blocks → Tb.Entry}
  {gateE : Letter → ℕ → RT.Perms → Pt.LEntry}
  {idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry}
  {lk : MemoKey RT M.blocks → Tb.Entry} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
  {leafCol : RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry}

omit [Group H] in
/-- **The program of a transport at the lifts is the transport with two bounded ends at the key of its decorated input
word** (Lemma 14.37), reading the keys by `lk`, at the selected letter of the bounded read at the new current
of the port word of the key: on a base whose tables of the other line keys are read by `lk`, with its slot data, the
tables of the data of its nodes and its oracle values. -/
theorem tdTrColP_run (hr : ∀ a, RT.readerCount a ≤ d) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H)))
    (hri : SegCtx X P D letterCup letterCap hF Tb couponOut carries leaf letterH Gl lk (e.2.2.1, DecoNode.empty) lens
      vals)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (hnodes : ∀ i, i < P.length → EvenProg.ntAt e.2.2.1.1.2.2.1 i =
      EvenProg.sumTab Gl (EvenProg.wordSum tr D (P.word i)))
    (hturns : EvenProg.otAt e.2.2.2.2.1 off = (Or off).tokens)
    (hinputs : EvenProg.otAt e.2.2.2.2.2 off = (Ir off).tokens) (hOr : NoDupRef (Or off))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (hfbA : ∀ j b g h col, EvenProg.Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
      capFallback X.letterOf letterCap hF (decoAlg P D) Tb couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, EvenProg.cw Tb LB (leafCol h s) ≤ LK * ((swBits (R := RT)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col =>
      leaf (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 : RT.Perms) h s col)
    (hcl : ∀ N, N ∈ Gl → clP.run N = cl N) (hcl0 : clP.run 0 = cl 0) (htrP : ∀ a N, trProgram.run (a, N) = tr a N)
    (hgate : ∀ a N h, gateEP.run (a, N, h) = gateE a N h) (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c)
    (hGw : ∀ a N h, Pt.plw LB.wt (gateE a N h) ≤ WG) (hIw : ∀ s t c, Pt.pew LB.wt (idE s t c) ≤ WI) :
    (tdTrColProgram Tb LB Gl R₀ d Pt Rd capFbP leafP LK clP trProgram gateEP idEP s₀ WG WI trLabel).run
        (e, (t, p, yv, off, st, xs)) =
      fun col => match Ir off with
        | .ref i g fb =>
            match slotSel (cl (trW tr (pw (eraseDecorated P) i (!fb)).dropLast
                (lastCur (pw (eraseDecorated P) i (!fb))))) (selTurns hr (DecoSel.den P D (Or off))) with
            | [m] => trUL X tr P D letterCap hF Tb couponOut carries leaf Pt Rd gateE idE P.length lk i (!fb)
                (st.2.1⁻¹ * g) st.2.1 m col
            | _ => none
        | _ => none := by
  funext col
  simp only [tdTrColProgram, ifProgram_run, EvenProg.andTP_run, EvenProg.kSome_run, EvenProg.isNatProgram_run, Program.comp_run,
    lengthFramedList_run, wKeyProgram_run, wBridgeProgram_run]
  rw [hinputs, EvenProg.refKey_tokens]
  set tok := (wTrTokProgram Tb LB Gl R₀ d trLabel).run (e, (t, p, yv, off, st, xs)) with htok
  set xt : EvenProg.LIn Tb Gl d := (((([tok], []), []), e.2.2), (t, 0, yv, off, st.2.1, xs.map Prod.fst)) with hxt
  have hkey : (EvenProg.tbKeyProgram Tb LB Gl d).run xt = EvenProg.refOf (Ir off) := by
    rw [hxt]
    simp only [EvenProg.tbKeyProgram, EvenProg.refKeyProgram_run, EvenProg.lIrT_run, EvenProg.lOff_run]
    rw [hinputs, EvenProg.refKey_tokens]
  have hw2 : (EvenProg.tbPrefix2Program Tb LB Gl d (EvenProg.orTP Tb LB Gl d)).run xt =
      (DecoSel.den P D (Or off)).take 2 := by
    rw [hxt]
    simp only [EvenProg.tbPrefix2Program, Program.comp_run, Program.fanout_run, EvenProg.lC_run, EvenProg.lSl_run,
      EvenProg.orTP_run, constant_run, EvenProg.denPrefixProgram_run]
    rw [hturns, show ([0, 1] : List ℕ) = List.range 2 from rfl, show e.2.2.1.1.1 = (P, lens, vals) from hri.ctx]
    exact EvenProg.denPrefix_tokens P D hks lens vals hri.fits _ hsl (Or off) hOr 2
  cases hIr : Ir off with
  | ref i g fb =>
      dsimp only
      rw [hIr] at hkey
      set N' := cl (trW tr (pw (eraseDecorated P) i (!fb)).dropLast (lastCur (pw (eraseDecorated P) i (!fb))))
        with hN'
      have htokv : tok = (2, trLabel, (i, !fb), (0, false)) := by
        rw [htok]
        simp only [wTrTokProgram, Program.fanout_run, constant_run, EvenProg.kJ_run, EvenProg.kB_run, EvenProg.notP_run,
          wKeyProgram_run]
        rw [hinputs, EvenProg.refKey_tokens, hIr]
        rfl
      have hcur : (EvenProg.tbCurLP Tb LB Gl d clP).run xt = N' := by
        rw [hxt]
        simp only [EvenProg.tbCurLP, Program.comp_run, EvenProg.curProgram_run]
        rw [show EvenProg.tokAt [tok] 0 = tok from rfl, htokv, show e.2.2.1.2.length = P.length from hri.rest_len]
        exact EvenProg.curOf_eq_of_nodes _ hnodes hG hlast clP hcl hcl0 (i, !fb)
      have hM : (EvenProg.tbMP Tb LB Gl d clP s₀).run xt = slotSel N' (selTurns hr (DecoSel.den P D (Or off))) := by
        rw [← EvenProg.slotSel_selTurns_take hr, EvenProg.slotSel_selTurns hr _ _ s₀]
        simp only [EvenProg.tbMP, ifProgram_run, EvenProg.isNatProgram_run, Program.comp_run, lengthFramedList_run, hw2,
          ofFiniteDomain_run, Program.fanout_run, hcur, EvenProg.getDP_run, constant_run, decide_eq_true_eq]
      rw [hM]
      rcases hsl' : slotSel N' (selTurns hr (DecoSel.den P D (Or off))) with _ | ⟨m, _ | ⟨m', rest⟩⟩
      · simp [EvenProg.refOf, EvenProg.noneCol]
      · simp only [EvenProg.refOf, Option.isSome_some, List.length_singleton, decide_true, Bool.and_self,
          ↓reduceIte]
        exact congrFun (EvenProg.tbCol_eq (env := ((([tok], []), []), e.2.2)) (h := st.2.1) hri hsl hks hnodes hG
          hlast hfbA hleafP hleafW hleafCol htrP hgate hid hGw hIw xt (by rw [hxt]) (by rw [hxt]) hkey
          (hM.trans hsl')) col
      · simp [EvenProg.refOf, EvenProg.noneCol]
  | lit s => simp [EvenProg.refOf, EvenProg.noneCol]
  | cat a b => simp [EvenProg.refOf, EvenProg.noneCol]
  | dupRef s' i g fb => simp [EvenProg.refOf, EvenProg.noneCol]

end TrCol

/-! ## The word nodes -/

section Word

variable {n : ℕ} {S : CouponSignature n}

/-- **The word nodes read by the programs at the lifts**: the identities, the read cups, the read caps and the
transports. -/
def IsTDWordNode (trLabel : ℕ) : CExpr S → Prop
  | .identity _ => True
  | .cup _ => True
  | .cap _ => True
  | .table l _ _ => l = trLabel
  | _ => False

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (EvenProg.eBits Tb LB))
  (capFbP : Program (Word × RT.Perms × SelWord RT × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (EvenProg.eBits Tb LB))
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb)
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding EvenProg.letterBits NB) NB)
  (gateEP : Program (Letter × ℕ × RT.Perms) Pt.LEntry
    (prodBitEncoding EvenProg.letterBits (prodBitEncoding NB permsBits)) (EvenProg.plBits Pt LB))
  (idEP : Program ((Σ a : Fin RT.letters, Fin (RT.readerCount a)) × RT.Perms × Fin M.blocks) Pt.Entry
    (prodBitEncoding EvenProg.slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (EvenProg.peBits Pt LB))
  (s₀ : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (WG WI : ℕ) (trLabel : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **The column of a word node at the lifts**, by the tag of its root token: an identity, a read cup and a read cap by
their programs, any other word node by the program of the transports. -/
def tdWordColProgram (tagP : Program (EL × FRL) ℕ FBL NB) :
    Program (EL × FRL) (Fin M.blocks → Tb.Entry) FBL (colBits Tb LB) :=
  ifProgram (EvenProg.isNatProgram tagP 3) (tdIdColProgram Tb LB Gl R₀ d leafP LK)
    (ifProgram (EvenProg.isNatProgram tagP 4) (tdCupColProgram Tb LB Gl R₀ d leafP LK cupFbP)
      (ifProgram (EvenProg.isNatProgram tagP 5) (tdCapColProgram Tb LB Gl R₀ d leafP LK capFbP)
        (tdTrColProgram Tb LB Gl R₀ d Pt Rd capFbP leafP LK clP trProgram gateEP idEP s₀ WG WI trLabel)))

variable {P : DecoProgram} {D : DecoReading RT}
  {couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT}
  {carries : Fin RT.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry}
  {letterH : Letter → RT.Perms → (decoAlg P D).Sel → Fin M.blocks → Tb.Entry}
  {cl : ℕ → Fin RT.letters} {tr : Letter → ℕ → ℕ} {gateE : Letter → ℕ → RT.Perms → Pt.LEntry}
  {idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry}
  {lk : MemoKey RT M.blocks → Tb.Entry} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
  {leafCol : RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry}

/-- **The program of a word node at the lifts reads the word handle at the typed datum reading the
table** (Lemmas 14.24 and 14.37): at an identity, a read cup, a read cap and a transport, on a base
whose tables of the other
line keys are read by `lk` (`SegCtx`), with its slot data, the tables of the data of its nodes and the oracle values
of the turn slots and of the inputs. -/
theorem tdWordColP_memoHOTS (TL : LiftedLetters RT R₀.letters H)
    {mat : ∀ k, Matrix (WordIdx TL.dim (R₀.signature.output k)) (WordIdx TL.dim (R₀.signature.input k)) L.K}
    (I : TL.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
    (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
    (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a)) (hr : ∀ a, RT.readerCount a ≤ d)
    (Or Ir : ℕ → DecoSel RT RT.Perms) (tagP : Program (EL × FRL) ℕ FBL NB) (c : CExpr R₀.signature)
    (hc : IsTDWordNode trLabel c) (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (ρ : H)
    (σ : DecoSel RT RT.Perms) (hσ : NoDupRef σ) (xs : List (Tok RT × (H × H))) (hxs : xs.map Prod.fst = σ.tokens)
    (htag : tagP.run (e, (t, p, yv, off, st, xs)) = EvenProg.rootTag c)
    (hri : SegCtx (datumExpansion lo' hd' fun _ _ _ => none) P D (letterCupOf lo' hd') (letterCapOf lo' hd') hF' Tb
      couponOut carries leaf letterH Gl lk (e.2.2.1, DecoNode.empty) lens vals)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (hnodes : ∀ i, i < P.length → EvenProg.ntAt e.2.2.1.1.2.2.1 i =
      EvenProg.sumTab Gl (EvenProg.wordSum tr D (P.word i)))
    (hturns : EvenProg.otAt e.2.2.2.2.1 off = (Or off).tokens)
    (hinputs : EvenProg.otAt e.2.2.2.2.2 off = (Ir off).tokens) (hOr : NoDupRef (Or off))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (hfbC : ∀ j b g h col, EvenProg.Late P j → cupFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (cupSel (j, b) g), col) =
      readCupL lo' (letterCupOf lo' hd') (decoAlg P D) Tb couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col)
    (hfbA : ∀ j b g h col, EvenProg.Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
      capFallback lo' (letterCapOf lo' hd') hF' (decoAlg P D) Tb couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, EvenProg.cw Tb LB (leafCol h s) ≤ LK * ((swBits (R := RT)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col =>
      leaf (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 : RT.Perms) h s col)
    (hcl : ∀ N, N ∈ Gl → clP.run N = cl N) (hcl0 : clP.run 0 = cl 0) (htrP : ∀ a N, trProgram.run (a, N) = tr a N)
    (hgate : ∀ a N h, gateEP.run (a, N, h) = gateE a N h) (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c)
    (hGw : ∀ a N h, Pt.plw LB.wt (gateE a N h) ≤ WG) (hIw : ∀ s t c, Pt.pew LB.wt (idE s t c) ≤ WI) :
    (tdWordColProgram Tb LB Gl R₀ d leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel tagP).run
        (e, (t, p, yv, off, st, xs)) =
      fun col => memoHOTS laws TL I lo₀ table₀ ws lo' hd' hF' P D Tb couponOut carries leaf letterH cl tr trLabel hr
        Pt Rd gateE idE P.length lk Or Ir c ρ off st.2.1 σ col := by
  cases c with
  | identity q =>
      simp only [tdWordColProgram, ifProgram_run, EvenProg.isNatProgram_run, htag, EvenProg.rootTag, decide_true, ↓reduceIte]
      rw [tdIdColProgram_run Tb LB Gl R₀ d leafP LK hleafP hleafW hleafCol e t p yv off st σ hσ xs hxs hri]
      rfl
  | cup q =>
      simp only [tdWordColProgram, ifProgram_run, EvenProg.isNatProgram_run, htag, EvenProg.rootTag, decide_true, ↓reduceIte,
        Nat.succ_ne_self, decide_false, Bool.false_eq_true]
      rw [tdCupColProgram_run Tb LB Gl R₀ d leafP LK cupFbP hleafP hleafW hleafCol hfbC e t p yv off st xs (Or off) hturns
        hri]
      rfl
  | cap q =>
      simp only [tdWordColProgram, ifProgram_run, EvenProg.isNatProgram_run, htag, EvenProg.rootTag, decide_true, ↓reduceIte]
      rw [tdCapColProgram_run Tb LB Gl R₀ d leafP LK capFbP hleafP hleafW hleafCol hfbA e t p yv off st xs (Or off) hturns
        hri]
      rfl
  | table l s' t' =>
      obtain rfl : l = trLabel := hc
      simp only [tdWordColProgram, ifProgram_run, EvenProg.isNatProgram_run, htag, EvenProg.rootTag]
      rw [tdTrColP_run Tb LB Gl R₀ d Pt Rd capFbP leafP LK clP trProgram gateEP idEP s₀ WG WI l hr Or Ir e t p yv off st xs
        hri hsl hks hnodes hturns hinputs hOr hG hlast hfbA hleafP hleafW hleafCol hcl hcl0 htrP hgate hid hGw hIw]
      funext col
      simp only [memoHOTS, ↓reduceIte, trULS]
      rfl
  | occ _ => exact hc.elim
  | read _ => exact hc.elim
  | select _ => exact hc.elim
  | comp _ _ => exact hc.elim
  | tensor _ _ => exact hc.elim

/-- **The program of a word node at the lifts reads the word handle at the typed datum** (Lemmas 14.24 and 14.37):
at an identity, a read cup, a read cap and a transport, on a base holding the tables of the program with the
transports read relative to the state (`BaseTabsS`), its context and its slot data. -/
theorem tdWordColP_memoHOS (TL : LiftedLetters RT R₀.letters H)
    {mat : ∀ k, Matrix (WordIdx TL.dim (R₀.signature.output k)) (WordIdx TL.dim (R₀.signature.input k)) L.K}
    (I : TL.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
    (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
    (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a)) (hr : ∀ a, RT.readerCount a ≤ d)
    {lo : ℕ → Letter → Fin RT.letters} {tp : Letter → ℕ → Fin RT.signature.coupons}
    {tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M]}
    {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x]} {K : ℕ}
    (Or Ir : ℕ → DecoSel RT RT.Perms) (tagP : Program (EL × FRL) ℕ FBL NB) (c : CExpr R₀.signature)
    (hc : IsTDWordNode trLabel c) (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (ρ : H)
    (σ : DecoSel RT RT.Perms) (hσ : NoDupRef σ) (xs : List (Tok RT × (H × H))) (hxs : xs.map Prod.fst = σ.tokens)
    (htag : tagP.run (e, (t, p, yv, off, st, xs)) = EvenProg.rootTag c)
    (hT : EvenProg.BaseTabsS (datumExpansion lo' hd' fun _ _ _ => none) lo cl tr tp tin tout P D (letterCupOf lo' hd')
      (letterCapOf lo' hd') hF' Tb couponOut carries leaf letterH lo cl tr tp tin tout Or Ir Gl K e.2.2)
    (hctx : e.2.2.1.1.1 = (P, lens, vals)) (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (hOr : NoDupRef (Or off))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (hfbC : ∀ j b g h col, EvenProg.Late P j → cupFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (cupSel (j, b) g), col) =
      readCupL lo' (letterCupOf lo' hd') (decoAlg P D) Tb couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col)
    (hfbA : ∀ j b g h col, EvenProg.Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
      capFallback lo' (letterCapOf lo' hd') hF' (decoAlg P D) Tb couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, EvenProg.cw Tb LB (leafCol h s) ≤ LK * ((swBits (R := RT)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col =>
      leaf (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 : RT.Perms) h s col)
    (hcl : ∀ N, N ∈ Gl → clP.run N = cl N) (hcl0 : clP.run 0 = cl 0) (htrP : ∀ a N, trProgram.run (a, N) = tr a N)
    (hgate : ∀ a N h, gateEP.run (a, N, h) = gateE a N h) (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c)
    (hGw : ∀ a N h, Pt.plw LB.wt (gateE a N h) ≤ WG) (hIw : ∀ s t c, Pt.pew LB.wt (idE s t c) ≤ WI) :
    (tdWordColProgram Tb LB Gl R₀ d leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel tagP).run
        (e, (t, p, yv, off, st, xs)) =
      fun col => memoHOS laws TL I lo₀ table₀ ws lo' hd' hF' P D Tb couponOut carries leaf letterH cl tr trLabel hr
        Pt Rd gateE idE Or Ir c ρ off st.2.1 σ col := by
  have hGf : ∀ x N, N ∈ Gl.toFinset → tr x N ∈ Gl.toFinset := fun x N hN =>
    List.mem_toFinset.mpr (hG x N (List.mem_toFinset.mp hN))
  have hlastf : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl.toFinset := fun x hx b =>
    List.mem_toFinset.mpr (hlast x hx b)
  have hri := EvenProg.SegCtx.of_restTabsUpToS (ri := (e.2.2.1, DecoNode.empty)) (lens := lens) (vals := vals) hctx
    hfits hT.idlen hT.ids hGf hlastf hT.rests
  rw [tdWordColP_memoHOTS Tb LB Gl R₀ d leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel TL I lo₀
    table₀ ws lo' hd' hF' hr Or Ir tagP c hc e t p yv off st ρ σ hσ xs hxs htag hri hsl hks hT.nodes (hT.turns off)
    (hT.inputs off) hOr hG hlast hfbC hfbA hleafP hleafW hleafCol hcl hcl0 htrP hgate hid hGw hIw,
    memoHOTS_evalKeyS (tp := tp) (tin := tin) (tout := tout) hr P.length Or Ir]

end Word

/-! ## The outputs of the word nodes -/

section WordOut

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) (un : Fin RT.letters → Fin R₀.letters)
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (s₀ : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (trLabel : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- The table of the permutations of the words of the environment of a frame. -/
def wTabProgram : Program (EL × FRL) (List (H × H)) FBL (liftTableBits H) :=
  (EvenProg.elTabProgram Tb LB Gl R₀ H d).comp (projectFirst _ _)

/-- **The annotated tokens of a list of tokens**, at the table of the environment of the frame. -/
def wAnnProgram (ts : Program (EL × FRL) (List (Tok RT)) FBL (EvenProg.termBits RT)) :
    Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H) :=
  mapWithProgram ts ((annTokProgram T un).comp ((projectFirst _ _).fanout ((wTabProgram Tb LB Gl R₀ d).comp (projectSecond _ _))))

/-- Running the program `wAnnProgram Tb LB Gl R₀ d T un ts` on `x` returns `(ts.run x).map (annTok T un
x.1.2.1.2)`. -/
theorem wAnnProgram_run (ts : Program (EL × FRL) (List (Tok RT)) FBL (EvenProg.termBits RT)) (x : EL × FRL) :
    (wAnnProgram Tb LB Gl R₀ d T un ts).run x = (ts.run x).map (annTok T un x.1.2.1.2) := by
  simp only [wAnnProgram, mapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, wTabProgram,
    EvenProg.elTabProgram_run, annTokProgram_run]

/-- The annotated input of a frame. -/
def wXsProgram : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H) :=
  (projectSecond _ _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp (projectSecond _ _)))))

omit [Group H] in
/-- Running the program `wXsProgram Tb LB Gl R₀ d` on `(e, (t, p, yv, off, st, xs))` returns `xs`. -/
@[simp] theorem wXsProgram_run (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (wXsProgram Tb LB Gl R₀ d).run (e, (t, p, yv, off, st, xs)) = xs := rfl

/-- **The output of a word node at the lifts**, by the tag of its root token, annotated at the table of the
environment: at an identity its input, at a read cup its oracle value, at a read cap the empty word, at a transport the
output of the transport of the untyped walk at the port of the key of its decorated input word, and its input where
there is no key. -/
def tdWordOutProgram (tagP : Program (EL × FRL) ℕ FBL NB) :
    Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H) :=
  let cupO := wAnnProgram Tb LB Gl R₀ d T un ((EvenProg.orTP Tb LB Gl d).comp (wBridgeProgram Tb LB Gl R₀ d (wTok0 Tb LB Gl R₀ d)))
  let capO := wAnnProgram Tb LB Gl R₀ d T un (constant _ (EvenProg.termBits RT) [EvenProg.litTok []])
  let trO := ifProgram (EvenProg.kSome (wKeyProgram Tb LB Gl R₀ d))
    (wAnnProgram Tb LB Gl R₀ d T un ((EvenProg.tbOutProgram Tb LB Gl d clP s₀).comp
      (wBridgeProgram Tb LB Gl R₀ d (wTrTokProgram Tb LB Gl R₀ d trLabel))))
    (wXsProgram Tb LB Gl R₀ d)
  ifProgram (EvenProg.isNatProgram tagP 3) (wXsProgram Tb LB Gl R₀ d)
    (ifProgram (EvenProg.isNatProgram tagP 4) cupO (ifProgram (EvenProg.isNatProgram tagP 5) capO trO))

omit [Group H] in
/-- **The token of a transport at a reference key** carries the port of the key in the other orientation. -/
theorem wTrTokProgram_run_ref (Ir : ℕ → DecoSel RT RT.Perms) (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms)
    (xs : List (Tok RT × (H × H))) (hinputs : EvenProg.otAt e.2.2.2.2.2 off = (Ir off).tokens) {i : ℕ}
    {g : RT.Perms} {fb : Bool} (hIr : Ir off = .ref i g fb) :
    (wTrTokProgram Tb LB Gl R₀ d trLabel).run (e, (t, p, yv, off, st, xs)) = (2, trLabel, (i, !fb), (0, false)) := by
  simp only [wTrTokProgram, Program.fanout_run, constant_run, EvenProg.kJ_run, EvenProg.kB_run, EvenProg.notP_run,
    wKeyProgram_run]
  rw [hinputs, EvenProg.refKey_tokens, hIr]
  rfl

omit [Group H] in
/-- **The selected letter of the bounded read of a transport at a reference key** is the slot of the turns at the new
current of the port word of the key. -/
theorem tbMP_wBridge {P : DecoProgram} {D : DecoReading RT} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
    {cl : ℕ → Fin RT.letters} {tr : Letter → ℕ → ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H)))
    (hctx : e.2.2.1.1.1 = (P, lens, vals)) (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (hrl : e.2.2.1.2.length = P.length)
    (hnodes : ∀ i, i < P.length → EvenProg.ntAt e.2.2.1.1.2.2.1 i =
      EvenProg.sumTab Gl (EvenProg.wordSum tr D (P.word i)))
    (hturns : EvenProg.otAt e.2.2.2.2.1 off = (Or off).tokens)
    (hinputs : EvenProg.otAt e.2.2.2.2.2 off = (Ir off).tokens) (hOr : NoDupRef (Or off))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (hcl : ∀ N, N ∈ Gl → clP.run N = cl N) (hcl0 : clP.run 0 = cl 0) {i : ℕ} {g : RT.Perms} {fb : Bool}
    (hIr : Ir off = .ref i g fb) :
    (EvenProg.tbMP Tb LB Gl d clP s₀).run
        ((wBridgeProgram Tb LB Gl R₀ d (wTrTokProgram Tb LB Gl R₀ d trLabel)).run (e, (t, p, yv, off, st, xs))) =
      slotSel (cl (trW tr (pw (eraseDecorated P) i (!fb)).dropLast (lastCur (pw (eraseDecorated P) i (!fb)))))
        (selTurns hr (DecoSel.den P D (Or off))) := by
  rw [wBridgeProgram_run, wTrTokProgram_run_ref Tb LB Gl R₀ d trLabel Ir e t p yv off st xs hinputs hIr]
  set xt : EvenProg.LIn Tb Gl d := (((([((2, trLabel, (i, !fb), (0, false)) : CToken)], []), []), e.2.2),
    (t, 0, yv, off, st.2.1, xs.map Prod.fst)) with hxt
  have hw2 : (EvenProg.tbPrefix2Program Tb LB Gl d (EvenProg.orTP Tb LB Gl d)).run xt =
      (DecoSel.den P D (Or off)).take 2 := by
    rw [hxt]
    simp only [EvenProg.tbPrefix2Program, Program.comp_run, Program.fanout_run, EvenProg.lC_run, EvenProg.lSl_run,
      EvenProg.orTP_run, constant_run, EvenProg.denPrefixProgram_run]
    rw [hturns, show ([0, 1] : List ℕ) = List.range 2 from rfl, hctx]
    exact EvenProg.denPrefix_tokens P D hks lens vals hfits _ hsl (Or off) hOr 2
  have hcur : (EvenProg.tbCurLP Tb LB Gl d clP).run xt =
      cl (trW tr (pw (eraseDecorated P) i (!fb)).dropLast (lastCur (pw (eraseDecorated P) i (!fb)))) := by
    rw [hxt]
    simp only [EvenProg.tbCurLP, Program.comp_run, EvenProg.curProgram_run]
    rw [hrl]
    exact EvenProg.curOf_eq_of_nodes _ hnodes hG hlast clP hcl hcl0 (i, !fb)
  rw [← EvenProg.slotSel_selTurns_take hr, EvenProg.slotSel_selTurns hr _ _ s₀]
  simp only [EvenProg.tbMP, ifProgram_run, EvenProg.isNatProgram_run, Program.comp_run, lengthFramedList_run, hw2,
    ofFiniteDomain_run, Program.fanout_run, hcur, EvenProg.getDP_run, constant_run, decide_eq_true_eq]

/-- **The output program of a word node at the lifts is the output of the word handle at the typed datum**
(Lemmas 14.24 and 14.37), annotated at the table of the environment: at an identity, a read cup, a read cap
and a transport, on a frame at the twist `1` whose input is the annotated typed term `σ`, on a base with its slot
data, the tables of the data of its nodes and the oracle values of the turn slots and of the inputs. -/
theorem tdWordOutP_memoHoutS
    {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
    (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
    {P : DecoProgram} {D : DecoReading RT} {couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT}
    {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} {cl : ℕ → Fin RT.letters} {tr : Letter → ℕ → ℕ}
    (hr : ∀ a, RT.readerCount a ≤ d) (Or Ir : ℕ → DecoSel RT RT.Perms) (tagP : Program (EL × FRL) ℕ FBL NB)
    (c : CExpr R₀.signature) (hc : IsTDWordNode trLabel c) (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms)
    (hst : st.2.1 = 1) (ρ : H) (σ : DecoSel RT RT.Perms) (hσ : NoDupRef σ)
    (htag : tagP.run (e, (t, p, yv, off, st, encTyped T un e.2.1.2 σ)) = EvenProg.rootTag c)
    (hctx : e.2.2.1.1.1 = (P, lens, vals)) (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (hrl : e.2.2.1.2.length = P.length)
    (hnodes : ∀ i, i < P.length → EvenProg.ntAt e.2.2.1.1.2.2.1 i =
      EvenProg.sumTab Gl (EvenProg.wordSum tr D (P.word i)))
    (hturns : EvenProg.otAt e.2.2.2.2.1 off = (Or off).tokens)
    (hinputs : EvenProg.otAt e.2.2.2.2.2 off = (Ir off).tokens) (hOr : NoDupRef (Or off))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (hcl : ∀ N, N ∈ Gl → clP.run N = cl N) (hcl0 : clP.run 0 = cl 0) :
    (tdWordOutProgram Tb LB Gl R₀ d T un clP s₀ trLabel tagP).run (e, (t, p, yv, off, st, encTyped T un e.2.1.2 σ)) =
      encTyped T un e.2.1.2
        (memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws P D couponOut cl tr trLabel hr Or Ir c ρ off σ) := by
  cases c with
  | identity q =>
      simp only [tdWordOutProgram, ifProgram_run, EvenProg.isNatProgram_run, htag, EvenProg.rootTag, decide_true, ↓reduceIte,
        wXsProgram_run]
      rfl
  | cup q =>
      simp only [tdWordOutProgram, ifProgram_run, EvenProg.isNatProgram_run, htag, EvenProg.rootTag, decide_true, ↓reduceIte,
        Nat.succ_ne_self, decide_false, Bool.false_eq_true, wAnnProgram_run, Program.comp_run, wBridgeProgram_run,
        EvenProg.orTP_run]
      exact congrArg (List.map (annTok T un e.2.1.2)) hturns
  | cap q =>
      simp only [tdWordOutProgram, ifProgram_run, EvenProg.isNatProgram_run, htag, EvenProg.rootTag, decide_true, ↓reduceIte,
        wAnnProgram_run, constant_run]
      rfl
  | table l s' t' =>
      obtain rfl : l = trLabel := hc
      simp only [tdWordOutProgram, ifProgram_run, EvenProg.isNatProgram_run, htag, EvenProg.rootTag, EvenProg.kSome_run, wKeyProgram_run,
        show decide ((2 : ℕ) = 3) = false from rfl, show decide ((2 : ℕ) = 4) = false from rfl,
        show decide ((2 : ℕ) = 5) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [hinputs, EvenProg.refKey_tokens]
      have hmo : (memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws P D couponOut cl tr l hr Or Ir (.table l s' t') ρ off σ :
          DecoSel RT RT.Perms) = match Ir off with
          | .ref i _ fb => trOutB (decoAlg P D) (cl (trW tr (pw (eraseDecorated P) i (!fb)).dropLast
              (lastCur (pw (eraseDecorated P) i (!fb))))) (pw (eraseDecorated P) i (!fb)).dropLast.length
              (selTurns hr (DecoSel.den P D (Or off))) σ
          | _ => σ := ite_eq_left rfl
      rw [hmo]
      cases hIr : Ir off with
      | ref i g fb =>
          have hM := tbMP_wBridge Tb LB Gl R₀ d clP s₀ l hr Or Ir e t p yv off st (encTyped T un e.2.1.2 σ) hctx
            hfits hsl hks hrl hnodes hturns hinputs hOr hG hlast hcl hcl0 hIr
          rw [wBridgeProgram_run, wTrTokProgram_run_ref Tb LB Gl R₀ d l Ir e t p yv off st _ hinputs hIr] at hM
          simp only [EvenProg.refOf, Option.isSome_some, ↓reduceIte, wAnnProgram_run, Program.comp_run, wBridgeProgram_run,
            wTrTokProgram_run_ref Tb LB Gl R₀ d l Ir e t p yv off st _ hinputs hIr]
          simp only [EvenProg.tbOutProgram, EvenProg.appP_run, EvenProg.singleProgram_run, EvenProg.mkTok_run, constant_run,
            Program.comp_run, Program.fanout_run, EvenProg.lC_run, EvenProg.mvProgram_run, EvenProg.subP_run,
            EvenProg.lenAtProgram_run, EvenProg.sNodeProgram_run, hM, EvenProg.tokAt, List.getD_cons_zero]
          have hlen : lens.getD i 0 = (pw (eraseDecorated P) i (!fb)).length := by
            rw [show lens = SymPlGH.Record.Direct.CompileProg.lensOf P from hfits.1, List.getD_eq_getElem?_getD,
              EvenProg.lensOf_getElem]
            exact (length_pw_erase (P := P) i (!fb)).symm
          rw [map_fst_encTyped, ← EvenProg.tokens_move, hst, DecoSel.move_one]
          rw [show e.2.2.1.1.1 = (P, lens, vals) from hctx]
          dsimp only
          rw [hlen, EvenProg.termTakeProgram_run D (P, lens, vals) hfits σ hσ, ← List.length_dropLast]
          rfl
      | lit _ => simp [EvenProg.refOf]
      | cat _ _ => simp [EvenProg.refOf]
      | dupRef _ _ _ _ => simp [EvenProg.refOf]
  | occ _ => exact hc.elim
  | read _ => exact hc.elim
  | select _ => exact hc.elim
  | comp _ _ => exact hc.elim
  | tensor _ _ => exact hc.elim

end WordOut

end SymPlGH.Record.Direct
