module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandLabP
public import SymPlGH.Paper.Section14RecordPlusDecoRunSearchLabels

/-!
# The labels of the copies of the island entries of a record as a program (Section 14.10, Lemma 14.47;
Lemma 14.37)

At a record the labels of the copies of the island entries of the evaluation expression (`Record.privCopyLab`) are a
program on the offset, the letter and the record (`privCopyLabP`, `privCopyLabP_run`): the label program of the island
entries (`islLabP`) on the tokens of the evaluation expression, the context of its step test and the letters of its
readers, with the labels of the strips read off `D⁺` (`privStripLabP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB WPB)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run wordLens wordLensProgram wordLensProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (tokensP tokensP_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ) (slLP dlLP : Program ℕ Bool NB BB)
  (cP : Program Record (CExpr P.R.signature) recordData compressBits) (wsP : Program Record WordProgram recordData WPB)
  (pdP : Program Record DecoProgram recordData decoProgramBits)
  (privWT pubWT : Program Record (List (ℕ × ℕ × CToken × CToken)) recordData (listBitEncoding WTTB))
  (vP : Program (ℕ × ((ℕ × ℕ) × Record)) ℕ (prodBitEncoding NB (prodBitEncoding (prodBitEncoding NB NB) recordData)) NB)

/-- The context of the chains of the evaluation expression of a record, as a program. -/
def evalCtxP {Z : Type} {eZ : BitEncoding Z} (wsZ : Program Z WordProgram eZ WPB)
    (cZ : Program Z (CExpr P.R.signature) eZ compressBits) : Program Z CCtx eZ CCtxB :=
  wsZ.fanout ((wordLensProgram.comp wsZ).fanout ((natProgram 0).fanout ((tokensP (R := P.R)).comp cZ)))

/-- **The labels of the copies of the island entries of the evaluation expression**, as a program on the offset, the
letter and the record. -/
def privCopyLabP : Program ((ℕ × ℕ) × Record) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB NB) recordData) LabB :=
  let rr : Program ((ℕ × ℕ) × Record) Record _ recordData := projectSecond _ _
  let offP : Program ((ℕ × ℕ) × Record) ℕ _ NB := (projectFirst NB NB).comp (projectFirst _ _)
  let kP : Program ((ℕ × ℕ) × Record) ℕ _ NB := (projectSecond NB NB).comp (projectFirst _ _)
  let cx := evalCtxP (wsP.comp rr) (cP.comp rr)
  islLabP slLP dlLP ((tokensP (R := P.R)).comp (cP.comp rr)) ((sctxProgram P.R.signature).comp cx) (varLettersP cx)
    (privStripLabP (pdP.comp rr) Cat.transLabel slLP (privWT.comp rr) (pubWT.comp rr) vP offP kP) offP kP

/-- **The program prints the labels of the copies**, when its parts print the evaluation expression, the evaluation
program, the decorated program of `D⁺`, the word nodes of the two expressions with their tags and `varOf`, and the
tags name the tokens. -/
theorem privCopyLabP_run (r : Record) (off k : ℕ)
    (hc : cP.run r = (Record.evalWith Cat Ev K starts r).2) (hws : wsP.run r = Record.evalProgram Cat Ev K r)
    (hPd : pdP.run r = Record.plusDecoProgram Cat wl K r)
    (hpriv : privWT.run r = Record.privWordTags Cat Ev K starts r) (hpub : pubWT.run r = Record.pubWordTags Cat K r)
    (hv : ∀ v, vP.run (v, ((off, k), r)) = varOf v)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome) :
    (privCopyLabP Cat slLP dlLP cP wsP pdP privWT pubWT vP).run ((off, k), r) =
      Record.privCopyLab Cat Ev wl K starts slLP.run dlLP.run varOf r off k := by
  have hP := (privTags_tagOK Cat Ev K starts r hsP).1.1
  have hQ := (pubTags_tagOK Cat K r hsQ).1.1
  have hcx : (evalCtxP (wsP.comp (projectSecond (prodBitEncoding NB NB) recordData))
      (cP.comp (projectSecond (prodBitEncoding NB NB) recordData))).run ((off, k), r) =
      cctxOf (Record.evalProgram Cat Ev K r) (Record.evalWith Cat Ev K starts r).2 0 := by
    simp [evalCtxP, Program.comp_run, Program.fanout_run, hws, hc, cctxOf, wordLensProgram_run]
  unfold privCopyLabP
  rw [islLabP_run slLP dlLP _ _ _ _ _ _ (Record.evalProgram Cat Ev K r) (Record.evalWith Cat Ev K starts r).2
    (Record.privStripLab Cat Ev wl K starts slLP.run varOf r) ((off, k), r)
    (by simp [Program.comp_run, hc])
    (by rw [Program.comp_run, hcx, sctxP_cctx])
    (varLettersP_run _ _ _ (by rw [hcx]; rfl))
    (privStripLabP_run _ _ _ _ _ Cat Ev wl K starts varOf _ _ _ r (by simp [Program.comp_run, hPd])
      (by simp [Program.comp_run, hpriv]) (by simp [Program.comp_run, hpub]) hv (le_of_eq hP) (le_of_eq hQ))]
  rfl

end SymPlGH.Paper.Section14Record
