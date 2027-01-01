module

public import SymPlGH.Even.Direct.TD.TDLeafPrograms

/-!
# The last letter of an input at the lifts at the typed datum

Lemma 14.37 (the bounded read of the new current at the old
current, the last letter of the input of a transport).

The selected word of a term at a single position is the single-letter cut at the position (`denPrefix_single`). The
last letter of the selected word of an input at the lifts is read by the single-letter cut at the position before its
length, the length read off the tokens of the term (`tdDenLastLP`, `tdDenLastLP_run`), untyped.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The selected word of a term at a single position** is the letter of its selected word at the position, read by
the single-letter cut. -/
theorem denPrefix_single (P : DecoProgram) (D : DecoReading R) {K : ℕ} (hK : 1 ≤ K) (lens : List ℕ)
    (vals : List R.Perms) (hC : DCtx.Fits (P, lens, vals) D) (sl : List (NodeSlots R))
    (hsl : ∀ j, sl.getD j emptySlots = wordSlots K D (P.word j)) (σ : DecoSel R R.Perms) (hσ : NoDupRef σ) (i : ℕ) :
    denPrefix (P, lens, vals) sl σ.tokens [i] = ((DecoSel.den P D σ).drop i).take 1 := by
  have hd : NoDupRef (DecoSel.drop P D i σ) := noDupRef_drop P D i σ hσ
  have ht : NoDupRef (DecoSel.take P D 1 (DecoSel.drop P D i σ)) := noDupRef_take P D 1 _ hd
  have hl : DecoSel.len P (DecoSel.take P D 1 (DecoSel.drop P D i σ)) ≤ K := by
    rw [DecoSel.len_eq P D, DecoSel.den_take, List.length_take]
    omega
  simp only [denPrefix, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [termDropProgram_run D (P, lens, vals) hC σ hσ i, termTakeProgram_run D (P, lens, vals) hC _ hd 1,
    denToks_tokens K P D sl hsl _ (shortRefs_of_len P K _ ht hl), DecoSel.den_take, DecoSel.den_drop]

end SymPlGH.Evaluation.Odd.Record.EvenProg

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits elBaseProgram elBaseProgram_run TDBase tdBaseBits RCtx
  rctxBits NodeSlots NoDupRef denPrefixProgram denPrefixProgram_run tslotBits termLenProgram termLenProgram_run subP subP_run singleProgram
  singleProgram_run)

section Last

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x))

/-- **The untyped last letter of an input at the lifts, as a program**: the single-letter cut of the typed term at the
position before the length of its selected word, the length read off its tokens, untyped. -/
def tdDenLastLP (eSl : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a))) :
    Program (WEnvL Tb Gl R₀ H d × List (Tok RT × (H × H))) (TSel readers)
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (aToksBits RT H)) (listBitEncoding eSl) :=
  let I := prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (aToksBits RT H)
  let e : Program _ (WEnvL Tb Gl R₀ H d) I (wenvLBits Tb LB Gl R₀ H d) := projectFirst _ _
  let xs : Program _ (List (Tok RT × (H × H))) I (aToksBits RT H) := projectSecond _ _
  let base : Program _ (TDBase Tb Gl) I (tdBaseBits Tb LB Gl) := (elBaseProgram Tb LB Gl R₀ H d).comp e
  let rctx : Program _ (RCtx Tb) I (rctxBits Tb LB) := (projectFirst _ _).comp ((projectFirst _ _).comp base)
  let dctx : Program _ (EvenProg.DCtx RT) I (EvenProg.dctxBits RT) := (projectFirst _ _).comp rctx
  let sl : Program _ (List (NodeSlots RT)) I (listBitEncoding EvenProg.nodeSlotsBits) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp rctx)
  let toks : Program _ (List (Tok RT)) I (EvenProg.termBits RT) := mapWithProgram xs ((projectFirst _ _).comp (entProgram _))
  let lens : Program _ (List ℕ) I (listBitEncoding NB) := (projectFirst _ _).comp ((projectSecond _ _).comp dctx)
  let pos : Program _ ℕ I NB := subP ((termLenProgram (R := RT)).comp (lens.fanout toks)) (constant _ NB 1)
  let den : Program _ (SelWord RT) I EvenProg.swBits :=
    denPrefixProgram.comp (((dctx.fanout sl).fanout toks).fanout (singleProgram pos))
  (mapFramedList (ofFiniteDomain (EvenProg.slotBits (R := RT)) eSl
    fun x => (⟨un x.1, finCongr (hun x.1) x.2⟩ : Σ a : Fin R₀.letters, Fin (readers a)))).comp den

/-- **The program of the last letter of an input computes its untyped last letter**, where the environment carries a
typed program fitting the reading with its slot data. -/
theorem tdDenLastLP_run {K : ℕ} (hK : 1 ≤ K) (PT : DecoProgram) (DT : DecoReading RT) (lens : List ℕ)
    (vals : List RT.Perms) (e : WEnvL Tb Gl R₀ H d) (hctx : e.2.2.1.1.1 = (PT, lens, vals))
    (hC : EvenProg.DCtx.Fits (PT, lens, vals) DT)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots K DT (PT.word j))
    (tab : List (H × H)) (σ : DecoSel RT RT.Perms) (hσ : NoDupRef σ)
    (eSl : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a))) :
    (tdDenLastLP Tb LB Gl R₀ d readers un hun eSl).run (e, encTyped T un tab σ) =
      untypeSel readers un hun (((DecoSel.den PT DT σ).drop ((DecoSel.den PT DT σ).length - 1)).take 1) := by
  simp only [tdDenLastLP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, elBaseProgram_run,
    mapWithProgram_run, entProgram_run, constant_run, denPrefixProgram_run, mapFramedList_run, termLenProgram_run, subP_run, singleProgram_run,
    hctx]
  rw [show (encTyped T un tab σ).map (fun a => a.1) = σ.tokens from map_fst_encTyped T un tab σ,
    show lens = SymPlGH.Record.Direct.CompileProg.lensOf PT from hC.1, EvenProg.termLen_tokens PT σ,
    DecoSel.len_eq PT DT, ← show lens = SymPlGH.Record.Direct.CompileProg.lensOf PT from hC.1,
    EvenProg.denPrefix_single PT DT hK lens vals hC _ hsl σ hσ]
  rfl

end Last

end SymPlGH.Record.Direct
