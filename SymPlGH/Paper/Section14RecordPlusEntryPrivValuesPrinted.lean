module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoExprPrinted
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoExprInputsP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivValueListP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandValRecordP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoMembers
public import SymPlGH.Paper.Section14RecordPlusEntryPrivInValuesP

/-!
# The values read by the oracle of the private expression, printed (Section 14.10, Lemma 14.47; Lemma 14.37)

From the programs of the catalogue, of the evaluation data and of the kit, the values read by the oracle of the
private expression (`Record.privValues`) are a program on the record with a text tuple (`privValuesKP`): the list
(`valListP`) of the decorated program with the input references (`privP0IKP`), the length of the decorated program of
`D⁺` at private variables (`privPlusDecoLenKP`), the values of its decorations (`privDecoValsKP`, by `decoValsP`), the
values of the copies and the strip nodes address by address (`privCopyValKP`, by `privCopyValP` from the member factors
of the strips `privStripMemberKP` and the values of the letters of the copies `privIslValKP`), and the members of the
word nodes (`privMembersKP`, by `privMembersP` from the public members `memberValsP`). At every record of the run with
a face, listed and old words and a well-typed covered content of the plane it prints the values
(`privValuesKP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB RB PB WPB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (tokensP tokensP_run)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {Ev : EvalData (P := P)} (EP : Ev.Programs)
  {K : RecordKit} (KP : K.PlusPrograms)
  (dZP : Program (Bool × ℕ) Word (prodBitEncoding BB NB) WB) (dLP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB)
  (clP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) (lofP : Program Letter ℕ PB NB)
  (hlof : ∀ a, lofP.run a = (P.X.letterOf a).val)
  (flLetterP : Program Letter Word PB (listBitEncoding PB))
  (vP : Program (ℕ × Record) ℕ (prodBitEncoding NB recordData) NB) (slLP dlLP : Program ℕ Bool NB BB) (wb : ℕ)
  (X : CompressedExpansion P.R.signature) {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G] [DecidableEq G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)
  (letterXP : Program (ℕ × Bool) ℕ PB NB) (letterX_run : ∀ x, letterXP.run x = (X.letterOf x).val)

/-! ## The programs -/

/-- **The decorated program of the evaluation expression with the input references** (`Record.privP0I`), as a
program on the record with a text tuple. -/
abbrev privP0IKP : Program (Record × List (Fin d)) DecoProgram
    (prodBitEncoding recordData (listBitEncoding (finBitEncoding d))) decoProgramBits :=
  ((projectSecond compressBits decoProgramBits).comp (privExprDecoInP Cat (privEvalCP CP EP KP dZP dLP clP lofP)
    (privExLabP CP EP KP dZP dLP clP lofP flLetterP vP) (privPlusDecoP CP KP lofP flLetterP vP)
    (privIslWP CP EP KP dZP) (privEvalWsP CP EP KP dZP flLetterP) (privIn0KP CP EP KP dZP dLP clP lofP flLetterP vP)
    (privInYKP CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP wb)
    (privCoresKP CP EP KP dZP dLP clP lofP flLetterP slLP dlLP wb)
    (privCopyLabKP CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP) (privStripsKP CP EP KP dZP dLP clP lofP slLP))).comp
    (projectFirst recordData (listBitEncoding (finBitEncoding d)))

/-- **The length of the decorated program of `D⁺` at private variables**, as a program on the record with a text
tuple. -/
abbrev privPlusDecoLenKP : Program (Record × List (Fin d)) ℕ
    (prodBitEncoding recordData (listBitEncoding (finBitEncoding d))) NB :=
  (lengthProgram (privPlusDecoP CP KP lofP flLetterP vP)).comp (projectFirst recordData (listBitEncoding (finBitEncoding d)))

/-- **The full context of the values of `D⁺`**, as a program on the record with a text tuple. -/
abbrev privFullCtxKP := fullCtxP Cat TL hτ code lofP hlof (plusTaggedP CP KP) (plusRunsP CP KP lofP) flLetterP

/-- **The values of the decorations of `D⁺`**, as a program on the record with a text tuple. -/
abbrev privDecoValsKP := decoValsP Cat TL hτ code lofP hlof (plusTaggedP CP KP) (plusRunsP CP KP lofP) flLetterP

/-- **The members of the word nodes of `D⁺`**, as a program on the record with a text tuple. -/
abbrev privMemberValsKP := memberValsP Cat TL hτ code lofP hlof (plusTaggedP CP KP) (plusRunsP CP KP lofP) flLetterP

/-- **The values of the letters of the copies of the island entries** (`Record.privIslVal`), as a program on the
offset, the letter, the record and the text tuple. -/
abbrev privIslValKP : Program ((ℕ × ℕ) × (Record × List (Fin d))) (RT.Perms ⋊[actHom hτ.act hτ.mul] G) (iVB d)
    (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) :=
  privIslValRP X TL hτ code letterXP letterX_run Cat slLP dlLP lofP hlof (privEvalCP CP EP KP dZP dLP clP lofP)
    (privEvalWsP CP EP KP dZP flLetterP) (pubDecoP CP KP lofP flLetterP) (privWTP CP EP KP dZP dLP clP lofP)
    (pubWTP CP KP lofP) (privFullCtxKP CP KP lofP hlof flLetterP TL hτ code)
    (privDecoValsKP CP KP lofP hlof flLetterP TL hτ code)

/-- The record of a strip entry at an address with a text tuple. -/
abbrev stripRecP : Program ((ℕ × (ℕ × Bool)) × (ℕ × (Record × List (Fin d)))) Record
    (prodBitEncoding SsB (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d)))))
    recordData :=
  (projectFirst recordData (listBitEncoding (finBitEncoding d))).comp
    ((projectSecond NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d)))).comp
      (projectSecond SsB (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d))))))

/-- **The member factor of a strip** (`Record.privStripMember`), as a program on the strip entry, the address, the
record and the text tuple. -/
abbrev privStripMemberKP : Program ((ℕ × (ℕ × Bool)) × (ℕ × (Record × List (Fin d))))
    (RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    (prodBitEncoding SsB (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d)))))
    (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) :=
  privStripMemberP TL hτ lofP hlof Cat.transLabel slLP ((privWTP CP EP KP dZP dLP clP lofP).comp stripRecP)
    ((pubWTP CP KP lofP).comp stripRecP)
    ((privFullCtxKP CP KP lofP hlof flLetterP TL hτ code).comp
      ((projectSecond NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d)))).comp
        (projectSecond SsB (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d)))))))
    ((projectFirst NB PB).comp
      (projectFirst SsB (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d))))))

/-- The record of an address with a text tuple. -/
abbrev addrRecP : Program (ℕ × (Record × List (Fin d))) Record
    (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d)))) recordData :=
  (projectFirst recordData (listBitEncoding (finBitEncoding d))).comp
    (projectSecond NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d))))

/-- **The values of the decorations of the copies and the strip nodes** (`Record.privCopyVal`), as a program on the
address, the record and the text tuple. -/
abbrev privCopyValKP : Program (ℕ × (Record × List (Fin d))) (RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d))))
    (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) :=
  privCopyValP ((privStripsKP CP EP KP dZP dLP clP lofP slLP).comp addrRecP)
    ((lengthProgram (privP0LeafP (privPlusDecoP CP KP lofP flLetterP vP) (privIslWP CP EP KP dZP)
      (privEvalCP CP EP KP dZP dLP clP lofP) (privExLabP CP EP KP dZP dLP clP lofP flLetterP vP)
      (privEvalWsP CP EP KP dZP flLetterP) (privCoresKP CP EP KP dZP dLP clP lofP flLetterP slLP dlLP wb)
      (privCopyLabKP CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP))).comp addrRecP)
    (privStripMemberKP CP EP KP dZP dLP clP lofP hlof flLetterP slLP TL hτ code)
    ((privCoresKP CP EP KP dZP dLP clP lofP flLetterP slLP dlLP wb).comp addrRecP)
    ((lengthProgram (privP0P (privEvalCP CP EP KP dZP dLP clP lofP) (privExLabP CP EP KP dZP dLP clP lofP flLetterP vP)
      (privPlusDecoP CP KP lofP flLetterP vP) (privIslWP CP EP KP dZP) (privEvalWsP CP EP KP dZP flLetterP))).comp
      addrRecP)
    ((privIslValKP CP EP KP dZP dLP clP lofP hlof flLetterP slLP dlLP X TL hτ code letterXP letterX_run).comp
      ((projectFirst (prodBitEncoding NB NB) (prodBitEncoding NB (prodBitEncoding recordData
        (listBitEncoding (finBitEncoding d))))).fanout
        ((projectSecond NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d)))).comp
          (projectSecond (prodBitEncoding NB NB) (prodBitEncoding NB (prodBitEncoding recordData
            (listBitEncoding (finBitEncoding d))))))))
    (projectFirst NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d))))

/-- **The values of the input nodes of the transports** (`Record.privInVal`), as a program on the address, the record
and the text tuple. -/
abbrev privInValKP : Program (ℕ × (Record × List (Fin d))) (RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d))))
    (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) :=
  privInValP TL hτ lofP hlof (privP0CKP CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP wb)
    (privEvalCP CP EP KP dZP dLP clP lofP) (privWTP CP EP KP dZP dLP clP lofP) (pubWTP CP KP lofP)
    (privFullCtxKP CP KP lofP hlof flLetterP TL hτ code) (n0P flLetterP)
    (privDecoValsKP CP KP lofP hlof flLetterP TL hτ code)

/-- **The values of the decorations after the decorated program of `D⁺`** (`Record.privAfterVal`): the copies and the
strip nodes below the decorated program with the copies, the input nodes after it. -/
abbrev privAfterValKP : Program (ℕ × (Record × List (Fin d))) (RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d))))
    (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) :=
  ifProgram (EvenProg.ltP (projectFirst NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d))))
      ((lengthProgram (privP0CKP CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP wb)).comp addrRecP))
    (privCopyValKP CP EP KP dZP dLP clP lofP hlof flLetterP vP slLP dlLP wb X TL hτ code letterXP letterX_run)
    (privInValKP CP EP KP dZP dLP clP lofP hlof flLetterP vP slLP dlLP wb TL hτ code)

/-- **The members of the word nodes of the evaluation expression** (`Record.privMembers`, the public members at the
word nodes of `D⁺` under the site map, `1` off it), as a program on the record with a text tuple. -/
abbrev privMembersKP : Program (Record × List (Fin d)) (List (RT.Perms ⋊[actHom hτ.act hτ.mul] G))
    (prodBitEncoding recordData (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G))) :=
  privMembersP (1 : RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    ((privWTP CP EP KP dZP dLP clP lofP).comp (projectFirst recordData (listBitEncoding (finBitEncoding d))))
    ((pubWTP CP KP lofP).comp (projectFirst recordData (listBitEncoding (finBitEncoding d))))
    (projectFirst recordData (listBitEncoding (finBitEncoding d)))
    (privMemberValsKP CP KP lofP hlof flLetterP TL hτ code)
    (constant _ (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) 1)
    ((tokensP (R := P.R)).comp ((privEvalCP CP EP KP dZP dLP clP lofP).comp
      (projectFirst recordData (listBitEncoding (finBitEncoding d)))))

/-- **The values read by the oracle of the private expression** (`Record.privValues`), as a program on the record
with a text tuple. -/
abbrev privValuesKP : Program (Record × List (Fin d)) (List (RT.Perms ⋊[actHom hτ.act hτ.mul] G))
    (prodBitEncoding recordData (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G))) :=
  valListP (privP0IKP CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP wb (d := d))
    (privPlusDecoLenKP CP KP lofP flLetterP vP (d := d))
    (privDecoValsKP CP KP lofP hlof flLetterP TL hτ code)
    (privAfterValKP CP EP KP dZP dLP clP lofP hlof flLetterP vP slLP dlLP wb X TL hτ code letterXP letterX_run)
    (privMembersKP CP EP KP dZP dLP clP lofP hlof flLetterP TL hτ code)

/-! ## The run equation -/

section Runs

variable (wl : ℕ → Word) (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
  (r : Record) (hinv : RunInv K r) (hf : r.faces ≠ []) (hl : Cat.WordsListed r.program)
  (hold : Cat.OldWords r.program) (hcov : r.Covered Cat K) (hroot : r.rootNode < r.exprs.length)
  (hflat : Cat.flat r.program = flatD wl r.program)
  (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
  (hZ : DecZReads (Cat := Cat) (Ev := Ev) (K := K) dZP r)
  (hR : ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w →
      IslandReads (Cat := Cat) (Ev := Ev) (K := K) dZP dLP clP r.program t w)
  (varOf : ℕ → ℕ) (hv : ∀ v, vP.run (v, r) = varOf v)
  (slL dlL : ℕ → Bool) (hsl : ∀ l, slLP.run l = slL l) (hdl : ∀ l, dlLP.run l = dlL l)
  (hwin : LeafWindows (Cat := Cat) (Ev := Ev) (K := K) slL dlL wb r)

include hfl hinv hf hl hold hcov hroot hflat hsP hZ hR hv hsl hdl hwin in
set_option maxHeartbeats 1000000 in
/-- **The program prints the values read by the oracle of the private expression** at every record of the run with a
face, listed and old words and a well-typed covered content of the plane, its private variables read by `vP`. -/
theorem privValuesKP_run (y : List (Fin d)) :
    (privValuesKP CP EP KP dZP dLP clP lofP hlof flLetterP vP slLP dlLP wb X TL hτ code letterXP letterX_run).run
        (r, y) =
      Record.privValues Cat Ev wl K (Record.runStarts Cat K r) X slL dlL TL hτ code varOf r y := by
  have hs : slLP.run = slL := funext hsl
  have hd : dlLP.run = dlL := funext hdl
  have hwith := plusRunsP_run CP KP lofP r hinv hf hl hold hcov hroot hlof
  have htag := plusTaggedP_run CP KP r hinv hf hl hold hcov hroot
  have hsQ := privPrinted_hsQ r hinv hl hold hcov hroot
  have hc := privEvalCP_run CP EP KP dZP dLP clP lofP hlof r hinv hf hsP hZ hR
  have hPd := privPlusDecoP_run CP KP lofP flLetterP vP wl hlof hfl r hinv hf hl hold hcov hroot hflat varOf hv
  have hisl := privIslWP_run CP EP KP dZP r hZ
  have hws := privEvalWsP_run CP EP KP dZP flLetterP wl hfl r hflat hZ
  have hlab := fun e (_ : e ∈ wordNodesFrom (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2 0 0) =>
    privExLabP_run CP EP KP dZP dLP clP lofP flLetterP vP wl hlof hfl r hinv hf hl hold hcov hroot hflat hsP hZ hR
      varOf hv e
  have hcs := privCoresKP_run CP EP KP dZP dLP clP lofP flLetterP slLP dlLP wb wl hlof hfl r hinv hf hflat hsP hZ hR
    slL dlL hsl hdl hwin
  have hclab := fun (cw : ℕ × Word) (_ : cw ∈ Record.privCores Cat Ev K (Record.runStarts Cat K r) slL dlL r) (k : ℕ)
      (_ : k < cw.2.length) =>
    privCopyLabKP_run CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP wl hlof hfl r hinv hf hl hold hcov hroot hflat
      hsP hZ hR varOf hv slL dlL hsl hdl cw.1 k
  have hss := privStripsKP_run CP EP KP dZP dLP clP lofP flLetterP slLP wl hlof hfl r hinv hf hl hold hcov hroot hflat
    hsP hZ hR slL hsl
  have h0 := fun e (_ : e ∈ wordNodesFrom (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2 0 0) =>
    privIn0KP_run CP EP KP dZP dLP clP lofP flLetterP vP wl hlof hfl r hinv hf hl hold hcov hroot hflat hsP hZ hR
      varOf hv e
  have hY := fun e (_ : e ∈ wordNodesFrom (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2 0 0) (a b : ℕ) h =>
    privInYKP_run CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP wb wl hlof hfl r hinv hf hl hold hcov hroot hflat
      hsP hZ hR varOf hv slL dlL hsl hdl hwin e a b h
  have hpriv := privWTP_run CP EP KP dZP dLP clP lofP hlof r hinv hf hsP hZ hR
  have hpub := pubWTP_run CP KP lofP flLetterP wl hlof hfl r hinv hf hl hold hcov hroot hflat
  have hpd := pubDecoP_run CP KP lofP flLetterP wl hlof hfl r hinv hf hl hold hcov hroot hflat
  have hfc := fullCtxP_run Cat wl K TL hτ code lofP hlof _ _ flLetterP r y hfl hflat htag hwith
  have hdv := decoValsP_run Cat wl K TL hτ code lofP hlof _ _ flLetterP r y hfl hflat htag hwith
  have hmv := memberValsP_run Cat wl K TL hτ code lofP hlof _ _ flLetterP r y hfl hflat htag hwith
  have hP := (privTags_tagOK Cat Ev K _ r hsP).1.1
  have hQ := (pubTags_tagOK Cat K r hsQ).1.1
  have h0P := privP0P_run Cat Ev wl K _ varOf _ _ _ _ _ r hc hPd hisl hws hlab
  have hL := privP0LeafP_run Cat Ev wl K _ varOf _ _ slL dlL _ _ _ _ _ r hc hPd hisl hws hlab hcs hclab
  refine valListP_privValues Cat Ev wl K _ X slL dlL TL hτ code varOf _ _ _ _ _ (r, y) r y ?_ ?_ hdv ?_ ?_
  · simp only [Program.comp_run, projectFirst_run, projectSecond_run]
    rw [privExprDecoInP_run Cat Ev wl K _ varOf _ _ _ _ _ _ _ _ _ _ slL dlL r hc hPd hisl hws hlab hcs hclab hss h0 hY]
  · simp only [Program.comp_run, projectFirst_run, lengthProgram_run, hPd]
  · intro h _ _
    have hp0c := privP0CKP_run CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP wb wl hlof hfl r hinv hf hl hold hcov
      hroot hflat hsP hZ hR varOf hv slL dlL hsl hdl hwin
    show (if decide (h < ((privP0CKP CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP wb).run r).length) = true then _
      else _) = _
    rw [hp0c]
    unfold Record.privAfterVal
    by_cases hlt : h < (Record.privP0C Cat Ev wl K (Record.runStarts Cat K r) slL dlL varOf r).length
    swap
    · rw [if_neg (by simpa using hlt), if_neg hlt]
      exact privInValP_run Cat Ev wl K (Record.runStarts Cat K r) slL dlL TL hτ code varOf lofP hlof _ _ _ _ _ _ r y h
        hp0c hc hfc (n0P_run Cat wl flLetterP r hfl hflat) _ hflat hdv hpriv hpub hsQ
    rw [if_pos (by simpa using hlt), if_pos hlt]
    refine privCopyValP_run Cat Ev wl K _ X slL dlL TL hτ code varOf _ _ _ _ _ _ _ (h, (r, y)) r y _ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [Program.comp_run, projectFirst_run, projectSecond_run, hss]
    · simp only [Program.comp_run, projectFirst_run, projectSecond_run, lengthProgram_run, hL]
    · intro cw _
      rw [← hs]
      exact privStripMemberP_run TL hτ lofP hlof slLP _ _ _ Cat Ev K _ code _ (cw, (h, (r, y))) r y
        (by simp only [Program.comp_run, projectFirst_run, projectSecond_run, hpriv])
        (by simp only [Program.comp_run, projectFirst_run, projectSecond_run, hpub])
        (by simp only [Program.comp_run, projectFirst_run, projectSecond_run, hfc]) (le_of_eq hP) (le_of_eq hQ)
    · simp only [Program.comp_run, projectFirst_run, projectSecond_run, hcs]
    · simp only [Program.comp_run, projectFirst_run, projectSecond_run, lengthProgram_run, h0P]
    · intro cw _ k _
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
      rw [privIslValRP_run X TL hτ code letterXP letterX_run Cat Ev wl K _ slLP dlLP lofP hlof _ _ _ _ _ _ _ r y cw.1 k
        hflat hc hws hpd hpriv hpub hfc hdv hsP hsQ, hs, hd]
  · rw [privMembersP_run Cat Ev K (Record.runStarts Cat K r) _ _ _ _ _ _ _ (r, y) r (fun _ => 1) rfl
      (by simp only [Program.comp_run, projectFirst_run, tokensP_run, hc])
      (by simp only [Program.comp_run, projectFirst_run, hpriv]) (by simp only [Program.comp_run, projectFirst_run, hpub])
      hsQ (fun _ _ => rfl), hmv]

end Runs

end SymPlGH.Paper.Section14Record
