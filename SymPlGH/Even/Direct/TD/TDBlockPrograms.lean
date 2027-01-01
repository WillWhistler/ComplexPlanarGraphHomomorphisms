module

public import SymPlGH.Even.Direct.Lifted.LiftedIdMemo
public import SymPlGH.Evaluation.Odd.Record.LiftedBlocksP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvL

/-!
# The programs of the blocks of the walk at the typed datum

Lemma 14.37, at the lifts of the letters. The handle of a block of the
walk at the typed datum is the composite step of the column of the identity of its input term at the label, the twist
and the right lift with its handle at the label and the twist `1` on the moved input (`blockHLS`). The input term is a
typed term over the typed decorated program (`liftSelTyped`), encoded by its annotated tokens, so the column of its
identity is read along the term (`idBPL`, `idBPL_run`): from the environment, the memo of the identities of the nodes of
the program at every orientation, member, label, twist and right lift (`idPassLP`), at the values of its decorations,
its slot data and the permutations of its words; from the frame, the fold over the annotated tokens of the input at
their right lifts (`idFoldLP`), the right lifts read off the permutations of the tokens (`rightLiftsP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run zipP zipP_run)

/-! ## The right lifts of the tokens as a program -/

section Lifts

variable {H : Type} [Group H] [Fintype H]

/-- **The right lifts of the tokens of a word as a program** (`rightLifts`): the left lift of the word, the running
lifts from it, every token at the lift after it. -/
def rightLiftsP : Program (H × List H) (List H) (runBits H) (listBitEncoding (liftBits H)) :=
  let πs : Program (H × List H) (List H) (runBits H) (listBitEncoding (liftBits H)) := projectSecond _ _
  let ρ : Program (H × List H) H (runBits H) (liftBits H) := projectFirst _ _
  let l₀ : Program (H × List H) H (runBits H) (liftBits H) :=
    mulHProgram.comp ((invHProgram.comp ((permFoldProgram (H := H)).comp ((constant _ (liftBits H) 1).fanout πs))).fanout ρ)
  let ls : Program (H × List H) (List H) (runBits H) (listBitEncoding (liftBits H)) :=
    (runLiftsProgram (H := H)).comp (l₀.fanout πs)
  mapWithProgram (zipP 1 πs ls) (mulHProgram.comp (((projectFirst _ _).comp (projectFirst _ _)).fanout
    ((projectSecond _ _).comp (projectFirst _ _))))

/-- Running the program `rightLiftsP (H := H)` on `(ρ, πs)` returns `rightLifts ρ πs`. -/
theorem rightLiftsP_run (ρ : H) (πs : List H) : (rightLiftsP (H := H)).run (ρ, πs) = rightLifts ρ πs := by
  simp only [rightLiftsP, mapWithProgram_run, zipP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run, permFoldProgram_run, runLiftsProgram_run, mul_one]
  rw [rightLifts, zipWith_eq_map_zip_swap]
  simp [mulHProgram, invHProgram]

end Lifts

/-! ## The column of the identity of the input of a block as a program -/

section IdBlock

open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tab tabBits colBits noneCol NodeSlots Tok tokBits WEnvL
  wenvLBits elBaseProgram elBaseProgram_run elTabProgram elTabProgram_run TDBase tdBaseBits RCtx rctxBits WFrame wgFrBits LiftSt liftStBits
  idColLetterBits permsBits)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) {n : ℕ} {H : Type} [Group H] [Fintype H] [DecidableEq H] (T : LiftedLetters RT n H)
  (readers : Fin n → ℕ) (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms)
  (letProgram : Program ((H × RT.Perms × H) × (Σ a : Fin n, Fin (readers a))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H)))
      (idColLetterBits readers)) (colBits Tb LB))
  (emptyP : Program (H × RT.Perms × H) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))) (colBits Tb LB)) (LK : ℕ)
  (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ)

/-- **The column of the identity of the input of a block at the lifts, as a program** (Lemma 14.37): from
the environment, the memo of the identities of the nodes of its program (`idPassLP`) at the values of its decorations,
its slot data and the permutations of its words; from the frame, the fold over the annotated tokens of the input at
their right lifts (`idFoldLP`), at the label and the twist of the state. -/
def idBPL : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (colBits Tb LB) :=
  let I := prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))
  let e : Program _ (WEnvL Tb Gl R₀ H d) I (wenvLBits Tb LB Gl R₀ H d) := projectFirst _ _
  let sx : Program _ (LiftSt H RT.Perms × List (Tok RT × (H × H))) I
      (prodBitEncoding (liftStBits RT H) (aToksBits RT H)) :=
    (projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
      (projectSecond _ _))))
  let st : Program _ (LiftSt H RT.Perms) I (liftStBits RT H) := (projectFirst _ _).comp sx
  let xs : Program _ (List (Tok RT × (H × H))) I (aToksBits RT H) := (projectSecond _ _).comp sx
  let ρ : Program _ H I (liftBits H) := (projectFirst _ _).comp st
  let hh : Program _ RT.Perms I permsBits := (projectFirst _ _).comp ((projectSecond _ _).comp st)
  let ss : Program _ H I (liftBits H) := (projectSecond _ _).comp ((projectSecond _ _).comp st)
  let base : Program _ (TDBase Tb Gl) I (tdBaseBits Tb LB Gl) := (elBaseProgram Tb LB Gl R₀ H d).comp e
  let rctx : Program _ (RCtx Tb) I (rctxBits Tb LB) := (projectFirst _ _).comp ((projectFirst _ _).comp base)
  let dctx : Program _ (EvenProg.DCtx RT) I (EvenProg.dctxBits RT) := (projectFirst _ _).comp rctx
  let prog : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp dctx
  let vals : Program _ (List RT.Perms) I (listBitEncoding permsBits) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp dctx)
  let sl : Program _ (List (NodeSlots RT)) I (listBitEncoding EvenProg.nodeSlotsBits) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp rctx)
  let tab : Program _ (List (H × H)) I (liftTableBits H) := (elTabProgram Tb LB Gl R₀ H d).comp e
  let tabs : Program _ (List (Tab Tb (idKeyLCard RT H))) I (listBitEncoding (tabBits Tb LB (idKeyLCard RT H))) :=
    (idPassLP Tb LB T readers un hun act letProgram emptyP LK (LK + EvenProg.tensW Tb LB + 2)).comp
      (((vals.fanout sl).fanout tab).fanout prog)
  let πs : Program _ (List H) I (listBitEncoding (liftBits H)) :=
    mapWithProgram xs ((projectFirst _ _).comp ((projectSecond _ _).comp (entProgram _)))
  let toks : Program _ (List (Tok RT)) I (listBitEncoding (tokBits RT)) :=
    mapWithProgram xs ((projectFirst _ _).comp (entProgram _))
  let lifts : Program _ (List H) I (listBitEncoding (liftBits H)) := (rightLiftsP (H := H)).comp (ρ.fanout πs)
  (idFoldLP Tb LB T readers un hun act letProgram emptyP LK).comp ((tabs.fanout (hh.fanout ss)).fanout (zipP 1 toks lifts))

variable {letE : H → RT.Perms → H → (Σ a : Fin n, Fin (readers a)) → Fin M.blocks → Tb.Entry}
  {emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry}

/-- **The program of the identity of the input of a block computes the column of the identity of its typed term**
(`idTermCol`) at the right lift, the label and the twist of the state, where the environment carries a typed program
with the values of its decorations, its slot data and the permutations of its words, the input is the annotated tokens
of a term without duplicated references, and the lifts act trivially on the labels at the identity. -/
theorem idBPL_run (hletP : ∀ l h s x, letProgram.run ((l, h, s), x) = letE l h s x)
    (hempP : ∀ ρ h s, emptyP.run (ρ, h, s) = emptyE ρ h s)
    (hletW : ∀ l h s x, EvenProg.cw Tb LB (letE l h s x) ≤ LK)
    (hempW : ∀ ρ h s, EvenProg.cw Tb LB (emptyE ρ h s) ≤ LK) (hact : ∀ g, act 1 g = g) {K : ℕ} (hK : 1 ≤ K)
    (PT : DecoProgram) (DT : DecoReading RT) (lens : List ℕ) (vals : List RT.Perms)
    (e : WEnvL Tb Gl R₀ H d) (hctx : e.2.2.1.1.1 = (PT, lens, vals)) (hvals : ∀ k, DT.decoVal k = vals.getD k 1)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots K DT (PT.word j))
    (htab : TabReads T un PT DT e.2.1.2) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (σ : DecoSel RT RT.Perms)
    (hσ : NoDupRef σ) :
    (idBPL Tb LB T readers un hun act letProgram emptyP LK Gl R₀ d).run (e, (t, p, yv, off, st, encTyped T un e.2.1.2 σ)) =
      idTermCol Tb T readers un hun act letE emptyE PT DT σ st.2.1 st.2.2 st.1 := by
  obtain ⟨ρ, h, s⟩ := st
  have hpass := idPassLP_run Tb LB T readers un hun act letProgram emptyP LK PT DT hletP hempP hletW hempW hK vals hvals
    e.2.2.1.1.2.1 hsl e.2.1.2 htab
  have hfold := idFoldLP_run Tb LB T readers un hun act letProgram emptyP LK hletP hempP hletW hempW
  simp only [idBPL, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, elBaseProgram_run,
    elTabProgram_run, mapWithProgram_run, entProgram_run, zipP_run, rightLiftsP_run, hctx, hpass, hfold]
  rw [show (encTyped T un e.2.1.2 σ).map (fun a => a.1) = σ.tokens from map_fst_encTyped T un e.2.1.2 σ,
    idStepL_tokens Tb T readers un hun act letE emptyE PT DT hact e.2.1.2 htab h s σ hσ ρ []]
  rfl

end IdBlock

end SymPlGH.Record.Direct
