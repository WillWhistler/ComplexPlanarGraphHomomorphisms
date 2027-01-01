module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandCopyValP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandCopyLabP

/-!
# The values of the letters of the copies of a record as a program (Section 14.10, Lemma 14.47; Lemma 14.37)

The leaves of an expression with their regions, on a text tuple and on the text tuple after its variables, with its
number of composites, the lengths of its words and the context of its word program are a program (`privVCtxP`,
`privVCtxP_run`). At a record, the values of the letters of the copies of the island entries of the evaluation
expression (`Record.privIslVal`, at the values of the starts of `D⁺`) are a program on the offset, the letter, the
record and the text tuple (`privIslValRP`, `privIslValRP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB WPB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run wordLens wordLensProgram wordLensProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run
  lengthProgram lengthProgram_run flatMapWithProgram flatMapWithProgram_run dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (tokensP tokensP_run inPC outPC isNatProgram isNatProgram_run singleProgram singleProgram_run)

variable {P : PlusData} (X : CompressedExpansion P.R.signature) {RT : RecordDatum P.L} {G : Type} [Group G]
  [Fintype G] [DecidableEq G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)
  (letterXP : Program (ℕ × Bool) ℕ PB NB) (letterX_run : ∀ x, letterXP.run x = (X.letterOf x).val)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- **The leaves of an expression with their regions and the context of its word program**, as a program. -/
def privVCtxP {W : Type} {eW : BitEncoding W} (cW : Program W (CExpr P.R.signature) eW compressBits)
    (wsW : Program W WordProgram eW WPB) (yW : Program W (List (Fin d)) eW (listBitEncoding (finBitEncoding d))) :
    Program W (VCtx G VG) eW (vctxB G VG) :=
  let toks := (tokensP (R := P.R)).comp cW
  let tab := (wordPermTableProgram TL X letterXP letterX_run).comp wsW
  let nV : Program W ℕ eW NB := naturalListSum.comp (mapWithProgram toks (tokVarsPr (entProgram _)))
  let nc : Program W ℕ eW NB := lengthProgram (flatMapWithProgram toks
    (ifProgram (isNatProgram ((projectFirst _ _).comp (entProgram _)) 8) (singleProgram (entProgram _)) (constant _ _ [])))
  let lens := wordLensProgram.comp wsW
  (((treeLeavesP TL hτ code toks yW tab).fanout (treeLeavesP TL hτ code toks (dropP nV yW) tab)).fanout
    (nc.fanout lens)).fanout (wsW.fanout (lens.fanout tab))

theorem privVCtxP_run {W : Type} {eW : BitEncoding W} (cW : Program W (CExpr P.R.signature) eW compressBits)
    (wsW : Program W WordProgram eW WPB) (yW : Program W (List (Fin d)) eW (listBitEncoding (finBitEncoding d)))
    (w : W) :
    (privVCtxP X TL hτ code letterXP letterX_run cW wsW yW).run w =
      (((emitT hτ code (inPC TL X (wsW.run w)) (outPC TL X (wsW.run w)) (yW.run w) 1 0 0 none 1 0 (cW.run w),
        emitT hτ code (inPC TL X (wsW.run w)) (outPC TL X (wsW.run w)) ((yW.run w).drop (nVars (cW.run w))) 1 0 0
          none 1 0 (cW.run w)),
        (nComps (cW.run w), wordLens (wsW.run w))),
        (wsW.run w, (wordLens (wsW.run w), wordPermTable TL X (wsW.run w)))) := by
  have htab : ((wordPermTableProgram TL X letterXP letterX_run).comp wsW).run w = wordPermTable TL X (wsW.run w) := by
    rw [Program.comp_run, wordPermTableProgram_run]
  have hnV : (naturalListSum.comp (mapWithProgram ((tokensP (R := P.R)).comp cW) (tokVarsPr (entProgram _)))).run w =
      nVars (cW.run w) := by
    rw [Program.comp_run, naturalListSum_run, mapWithProgram_run, nVars_eq_tokVars]
    simp [tokVarsPr_run]
  unfold privVCtxP
  simp only [Program.fanout_run]
  rw [treeLeavesP_run TL hτ X (wsW.run w) code _ _ _ w (cW.run w) (yW.run w) (by simp) rfl htab,
    treeLeavesP_run TL hτ X (wsW.run w) code _ _ _ w (cW.run w) ((yW.run w).drop (nVars (cW.run w))) (by simp)
      (by rw [dropP_run, hnV]) htab, htab]
  simp only [Program.comp_run, wordLensProgram_run, lengthProgram_run, flatMapWithProgram_run, tokensP_run, nComps_eq_count]
  congr 3
  rw [flatMap_ifP_singleV _ _ (fun a i => rfl)]
  simp only [isNatProgram_run, Program.comp_run, projectFirst_run, entProgram_run]
  rfl

section Rec

variable (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (slLP dlLP : Program ℕ Bool NB BB)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)
  (cP : Program Record (CExpr P.R.signature) recordData compressBits) (wsP : Program Record WordProgram recordData WPB)
  (pdP : Program Record DecoProgram recordData decoProgramBits)
  (privWT pubWT : Program Record (List (ℕ × ℕ × CToken × CToken)) recordData (listBitEncoding WTTB))
  (fc : Program (Record × List (Fin d)) (FC G (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) (prodBitEncoding recordData (listBitEncoding (finBitEncoding d)))
    (fcB G (RT.Perms ⋊[actHom hτ.act hτ.mul] G)))
  (dv : Program (Record × List (Fin d)) (List (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) (prodBitEncoding recordData (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G))))

/-- The input of the values of the letters of the copies: the offset and the letter, the record and the text tuple. -/
abbrev iVB (d : ℕ) : BitEncoding ((ℕ × ℕ) × (Record × List (Fin d))) :=
  prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding recordData (listBitEncoding (finBitEncoding d)))

/-- **The values of the letters of the copies of the island entries of the evaluation expression**, as a program on
the offset, the letter, the record and the text tuple. -/
def privIslValRP : Program ((ℕ × ℕ) × (Record × List (Fin d))) VG (iVB d) (valB VG) :=
  let jn : Program ((ℕ × ℕ) × (Record × List (Fin d))) (Record × List (Fin d)) (iVB d) _ := projectSecond _ _
  let rr := (projectFirst recordData _).comp jn
  let yy := (projectSecond recordData _).comp jn
  let offP : Program ((ℕ × ℕ) × (Record × List (Fin d))) ℕ (iVB d) NB := (projectFirst NB NB).comp (projectFirst _ _)
  let kP : Program ((ℕ × ℕ) × (Record × List (Fin d))) ℕ (iVB d) NB := (projectSecond NB NB).comp (projectFirst _ _)
  let cZ := cP.comp rr
  let wsZ := wsP.comp rr
  let cx := evalCtxP wsZ cZ
  privIslValP X TL hτ letterXP letterX_run slLP dlLP ((tokensP (R := P.R)).comp cZ) ((sctxProgram P.R.signature).comp cx)
    (varLettersP cx) (privVCtxP X TL hτ code letterXP letterX_run cZ wsZ yy)
    (privStripValP TL hτ letterP letter_run Cat.transLabel slLP (privWT.comp rr) (pubWT.comp rr) (pdP.comp rr)
      (fc.comp jn) (dv.comp jn) offP kP) offP kP

/-- **The program prints the values of the letters of the copies**, when its parts print the evaluation expression,
the evaluation program, the decorated program of `D⁺`, the word nodes of the two expressions with their tags, the full
context of the values of `D⁺` and the values of its decorations, and the tags name the tokens. -/
theorem privIslValRP_run (r : Record) (y : List (Fin d)) (off k : ℕ)
    (hflat : Cat.flat r.program = flatD wl r.program)
    (hc : cP.run r = (Record.evalWith Cat Ev K starts r).2) (hws : wsP.run r = Record.evalProgram Cat Ev K r)
    (hPd : pdP.run r = Record.plusDecoProgram Cat wl K r)
    (hpriv : privWT.run r = Record.privWordTags Cat Ev K starts r) (hpub : pubWT.run r = Record.pubWordTags Cat K r)
    (hfc : fc.run (r, y) = Record.fullCtx Cat K TL hτ code r y)
    (hdv : dv.run (r, y) = Record.decoVals Cat wl K r TL hτ code y (Record.startValOf Cat K TL hτ code r y))
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome) :
    (privIslValRP X TL hτ code letterXP letterX_run Cat slLP dlLP letterP letter_run cP wsP pdP privWT pubWT fc dv).run
        ((off, k), (r, y)) =
      Record.privIslVal Cat Ev wl K starts X slLP.run dlLP.run TL hτ code r y
        (Record.startValOf Cat K TL hτ code r y) off k := by
  have hP := (privTags_tagOK Cat Ev K starts r hsP).1.1
  have hQ := (pubTags_tagOK Cat K r hsQ).1.1
  have hcx : (evalCtxP (wsP.comp ((projectFirst recordData (listBitEncoding (finBitEncoding d))).comp (projectSecond (prodBitEncoding NB NB) _)))
      (cP.comp ((projectFirst recordData (listBitEncoding (finBitEncoding d))).comp (projectSecond (prodBitEncoding NB NB) _)))).run ((off, k), (r, y)) =
      cctxOf (Record.evalProgram Cat Ev K r) (Record.evalWith Cat Ev K starts r).2 0 := by
    simp [evalCtxP, Program.comp_run, Program.fanout_run, hws, hc, cctxOf, wordLensProgram_run]
  unfold privIslValRP
  rw [privIslValP_run Cat Ev wl K starts X TL hτ code letterXP letterX_run slLP dlLP _ _ _ _ _ _ _ _ r y
    (Record.startValOf Cat K TL hτ code r y)
    (by simp [Program.comp_run, hc])
    (by rw [Program.comp_run, hcx, sctxP_cctx])
    (varLettersP_run _ _ _ (by rw [hcx]; rfl))
    (by rw [privVCtxP_run]; simp [Program.comp_run, hc, hws])
    (privStripValP_run TL hτ letterP letter_run slLP _ _ _ _ _ Cat Ev wl K starts code _ _ _ r y hflat
      (by simp [Program.comp_run, hPd]) (by simp [Program.comp_run, hpriv]) (by simp [Program.comp_run, hpub])
      (by simp [Program.comp_run, hfc]) (by simp [Program.comp_run, hdv]) (le_of_eq hP) (le_of_eq hQ))]
  rfl

end Rec

end SymPlGH.Paper.Section14Record
