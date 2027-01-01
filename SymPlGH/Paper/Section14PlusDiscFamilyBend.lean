module

public import SymPlGH.Paper.Section14PlusDiscFamilyClose

/-!
# The program of a bending (Lemma 14.36)

The parts of a bending `.bend a n` (`sBendParts`): a construction (C1) whose local tensor in its port is the cup of the
dual of the first source items beside the identity of the rest, its discs and legs the dual items as a leg and the disc
of the node `a`. Its tokens are those of the disc inside between fixed tokens (`bendToks`). The program (`bendStepP`)
meets the specification of the program of a node (`bendStepP_spec`), and the measures of the parts are at most an own part
and those of the disc inside (`bend_countSpec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length wordLensProgram wordLensProgram_run natProgram natProgram_run
  lengthProgram lengthProgram_run inProgram inProgram_run entProgram entProgram_run mapWithProgram mapWithProgram_run
  revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run singleProgram singleProgram_run appP appP_run)

variable {P : PlusData} {Cat : PlusCatalogue P}

/-! ## The tokens of a bending -/

variable (Cat) in
/-- The disc of a bending round a disc, the cut `c` of the source items given. -/
abbrev bendDisc (ws : WordProgram) (c : List Item × List Item) (Δ : SDisc P) : SDisc P :=
  .local (Cat.ports ws c.2) (some (.tensor (.atom ((sKinds (P := P)).cup (Cat.ports ws (dualItems c.1))))
      (.ident (Cat.ports ws c.2))))
    (.leg (Cat.ports ws (dualItems c.1)) (.disc Δ .nil))

variable (Cat) in
/-- The tokens before the disc inside, with the length of the front of the disc inside. -/
def bendPre (ws : WordProgram) (c : List Item × List Item) (f : ℕ) : List (DTok P) :=
  [(1, [Cat.ports ws c.2], none, [], sWLen Cat ws (Cat.ports ws (dualItems c.1)) + (f + 0)),
    (12, [], none, [], 0), (9, [], some ((sKinds (P := P)).cup (Cat.ports ws (dualItems c.1))), [], 0),
    (10, [Cat.ports ws c.2], none, [], 0), (8, [Cat.ports ws (dualItems c.1)], none, [], 0), tokBodyDisc]

theorem stoks_bend (ws : WordProgram) (c : List Item × List Item) (Δ : SDisc P) :
    Disc.stoks Cat ws (bendDisc Cat ws c Δ) = bendPre Cat ws c (sFrontLen Cat ws Δ) ++ Disc.stoks Cat ws Δ ++ [tokBodyNil] := by
  simp [bendDisc, bendPre, Disc.stoks, Body.stoks, Term.stoks, sTermLocals, sBodyFrontLen, sKinds, sCupPiece, tokBodyDisc,
    tokBodyNil]

theorem sBendParts_eq (ws : WordProgram) (legs : ℕ → Option (List Item × List Item)) (senv : ℕ → SNodeParts P) (a n : ℕ) :
    sBendParts Cat ws legs senv a n =
      match (senv a).disc, (legs a).bind fun la => splitItems ws n la.1 with
      | some da, some c => sDiscParts (bendDisc Cat ws c da)
      | _, _ => sNone := rfl

/-! ## The program -/

section Prog

variable (CP : Cat.Programs)

/-- The cut of the source items of the node `a` after `n` letters. -/
def bendCutP : Program (SIn P) (Option (List Item × List Item)) (sinBits P) OLegsB :=
  splitP sxLens (numP sxE 1) (fstIt (legsOrP sxLegs (numP sxE 0)))

/-- The dual of a list of items, as a program. -/
def dualItemsP {Y : Type} {eY : BitEncoding Y} (l : Program Y (List Item) eY ItemsB) : Program Y (List Item) eY ItemsB :=
  mapWithProgram (revProgram l) (itemDualP.comp (entProgram itemBits))

@[simp] theorem dualItemsP_run {Y : Type} {eY : BitEncoding Y} (l : Program Y (List Item) eY ItemsB) (y : Y) :
    (dualItemsP l).run y = dualItems (l.run y) := by
  simp [dualItemsP, dualItems]

/-- The front length of the disc of the node `a`, from its tokens. -/
def frontOfToksP {Y : Type} {eY : BitEncoding Y} (t : Program Y (List (DTok P)) eY (dtoksBits P)) : Program Y ℕ eY NB :=
  (projectSecond (listBitEncoding compressBits) NB).comp
    ((projectSecond (optionBitEncoding (spieceBits P)) _).comp ((projectSecond (listBitEncoding swBits) _).comp
      ((projectSecond NB _).comp (getDP (natProgram 0) t (dfltTok (P := P))))))

@[simp] theorem frontOfToksP_run {Y : Type} {eY : BitEncoding Y} (t : Program Y (List (DTok P)) eY (dtoksBits P)) (y : Y) :
    (frontOfToksP t).run y = ((t.run y).getD 0 dfltTok).2.2.2.2 := by simp [frontOfToksP]

/-- The tokens of a bending round the disc of the node `a`. -/
def bendToksP : Program (SIn P) (List (DTok P)) (sinBits P) (dtoksBits P) :=
  let c := orNo (bendCutP (P := P))
  let p := portsP CP sxWs (sndIt c)
  let Xd := portsP CP sxWs (dualItemsP (fstIt c))
  let t := discToksOr (P := P) 0
  let cup := spieceP .bend (constant _ _ none) (constant _ swBits []) (appP Xd (dualPortsP Xd))
  consP (sdtokP (constant _ NB 1) (singleProgram p) (constant _ _ none) (constant _ _ [])
      (addP (sWLenP sxPLens Xd) (addP (frontOfToksP t) (natProgram 0))))
    (consP (tagTokP 12) (consP (sdtokP (constant _ NB 9) (constant _ _ []) ((optionSome _).comp cup) (constant _ _ [])
        (constant _ NB 0))
      (consP (sdtokP (constant _ NB 10) (singleProgram p) (constant _ _ none) (constant _ _ []) (constant _ NB 0))
        (consP (sdtokP (constant _ NB 8) (singleProgram Xd) (constant _ _ none) (constant _ _ []) (constant _ NB 0))
          (consP (constant _ (dtokBits P) tokBodyDisc) (appP t (singleProgram (constant _ (dtokBits P) tokBodyNil))))))))

/-- **The program of a bending.** -/
def bendStepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  ifProgram (andP ((optionIsSome _).comp (discToksAtP (P := P) 0)) (andP ((optionIsSome _).comp (legsAtP sxLegs (numP sxE 0)))
      ((optionIsSome _).comp (bendCutP (P := P)))))
    (((optionSome _).comp (bendToksP CP)).fanout (((optionSome _).comp (bodyOneP (bendToksP CP))).fanout
      (constant _ _ none)))
    (constant _ (tokPartsBits P) (none, none, none))

/-- **The program of a bending meets the specification of the program of a node.** -/
theorem bendStepP_spec (c : SDiscCtx) (sl : List (SNodeParts P)) (i a n : ℕ) (hc : c.Sound Cat) :
    (bendStepP CP).run (((i, .bend a n), sl.map (SNodeParts.toks Cat c.1.program)), c) =
      (sBendParts Cat c.1.program c.legs (fun j => sl.getD j sNone) a n).toks Cat c.1.program := by
  set x : SIn P := (((i, .bend a n), sl.map (SNodeParts.toks Cat c.1.program)), c) with hx
  have hws : sxWs.run x = c.1.program := rfl
  have hpl : sxPLens.run x = wordLens (Cat.plusProgram (sxWs.run x)) := hc
  have hlens : sxLens.run x = wordLens c.1.program := by simp [hx, wordLensProgram_run]
  have hdJ : (discToksAtP 0).run x = ((sl.getD a sNone).disc).map (Disc.stoks Cat c.1.program) := by
    simp only [discToksAtP, Program.comp_run, getDP_run, numP_run, hx, ENode.fields, List.getD_cons_zero,
      projectFirst_run, projectSecond_run]
    rw [getD_map_toks]; rfl
  have hla : (legsAtP sxLegs (numP sxE 0)).run x = c.legs a := by
    simp [legsAtP, hx, ENode.fields, SDiscCtx.legs]
  have hLo : (legsOrP sxLegs (numP sxE 0)).run x = (c.legs a).getD noLegs := by simp [legsOrP, hla]
  have hcut : (bendCutP (P := P)).run x = splitItems c.1.program n ((c.legs a).getD noLegs).1 := by
    simp only [bendCutP, splitP_run, hlens, ← splitItems_eq, Program.comp_run, projectFirst_run, hLo]
    simp [hx, ENode.fields]
  have hsw : ∀ w : Program (SIn P) (List SItem) (sinBits P) swBits,
      (sWLenP sxPLens w).run x = sWLen Cat c.1.program (w.run x) := fun w => sWLenP_run c.1.program sxPLens w x hpl
  rw [sBendParts_eq]
  rcases hd : (sl.getD a sNone).disc with _ | Δ
  · have hn : (discToksAtP 0).run x = none := by rw [hdJ, hd]; rfl
    simp [bendStepP, ifProgram_run, hn, constant_run, SNodeParts.toks, sNone]
  have hs : (discToksAtP 0).run x = some (Disc.stoks Cat c.1.program Δ) := by rw [hdJ, hd]; rfl
  rcases hL : c.legs a with _ | la
  · simp [bendStepP, ifProgram_run, hla, hL, constant_run, SNodeParts.toks, sNone]
  rcases hC : splitItems c.1.program n la.1 with _ | cc
  · simp [bendStepP, ifProgram_run, hla, hL, hcut, hC, constant_run, SNodeParts.toks, sNone]
  have htok : (bendToksP CP).run x = Disc.stoks Cat c.1.program (bendDisc Cat c.1.program cc Δ) := by
    rw [stoks_bend, ← stoks_front c.1.program Δ]
    simp only [bendToksP, consP_run, sdtokP_run, singleProgram_run, constant_run, appP_run, addP_run, hsw,
      Program.comp_run, optionSome_run, spieceP_run, dualPortsP_run, hws, frontOfToksP_run, tagTokP_run, natProgram_run,
      optionGetD_run, hs, Option.getD_some, portsProgram_run, projectFirst_run, projectSecond_run, hcut, hL, hC,
      dualItemsP_run, bendPre, List.cons_append, List.singleton_append, List.nil_append]
    simp [sKinds, sCupPiece, sDualW_eq]
  simp only [bendStepP, ifProgram_run, andP_run, Program.comp_run, optionIsSome_run, hs, hla, hL, hcut, hC,
    Option.getD_some, Option.isSome_some, Bool.and_self, if_true, Program.fanout_run, optionSome_run, constant_run,
    htok, SNodeParts.toks, sDiscParts, Option.map_some, Option.map_none, Option.bind_some]
  rw [bodyOneP_run c.1.program (bendToksP CP) x _ htok]

end Prog

/-! ## The measures of the parts -/

section Spec

variable (Cat)

theorem bend_count (ws : WordProgram) (c : List Item × List Item) (Δ : SDisc P) :
    partsCount Cat ws (sDiscParts (bendDisc Cat ws c Δ)) ≤
      partsCount Cat ws (sDiscParts (bendDisc Cat ws c dummyDisc)) + tokCount (some (Disc.stoks Cat ws Δ)) := by
  simp only [partsCount, sDiscParts, Option.map_some, Option.map_none, tokCount, Option.getD_some, Option.getD_none,
    stoks_bend, Body.stoks, bendPre, List.length_cons, List.length_append, List.length_nil, List.cons_append,
    List.singleton_append, List.nil_append]
  omega

/-- The tokens of a bending as a change of tokens with the length of the front. -/
def sBendT (ws : WordProgram) (c : List Item × List Item) (td : TD P) : TD P :=
  (bendPre Cat ws c td.2 ++ td.1 ++ [tokBodyNil], 0)

theorem frames_sBendT (ws : WordProgram) (c : List Item × List Item) : Frames (sBendT Cat ws c) :=
  ⟨zeroToks (bendPre Cat ws c 0), [zeroLen tokBodyNil], fun td => by
    simp only [sBendT, zeroToks, List.map_append, List.map_cons, List.map_nil]
    simp [bendPre, zeroLen]⟩

theorem bend_pay (ws : WordProgram) (c : List Item × List Item) (Δ : SDisc P) :
    partsPay Cat ws (sDiscParts (bendDisc Cat ws c Δ)) ≤
      partsPay Cat ws (sDiscParts (bendDisc Cat ws c dummyDisc)) + payMax (some (Disc.stoks Cat ws Δ)) := by
  have hF := frames_sBendT Cat ws c
  have hd1 := frame_mxz hF (tdOf Cat ws Δ) (tdOf Cat ws dummyDisc)
  have hb1 := frame_mxz (frames_body hF) (tdOf Cat ws Δ) (tdOf Cat ws dummyDisc)
  dsimp only at hb1
  have e1 : ∀ D : SDisc P, Disc.stoks Cat ws (bendDisc Cat ws c D) = (sBendT Cat ws c (tdOf Cat ws D)).1 :=
    fun D => by rw [stoks_bend]; rfl
  have e2 : ∀ D : SDisc P, Body.stoks Cat ws (.disc (bendDisc Cat ws c D) .nil) =
      tokBodyDisc :: ((sBendT Cat ws c (tdOf Cat ws D)).1 ++ [tokBodyNil]) := by
    intro D; rw [← e1]; rfl
  simp only [partsPay, sDiscParts, Option.map_some, Option.map_none, e1, e2, ← mxz_eq_payMax]
  have hn : payMax (none : Option (List (DTok P))) = 0 := rfl
  rw [hn]
  simp only [tdOf] at hd1 hb1 ⊢
  omega

theorem bend_parts_off (c : SDiscCtx) (senv : ℕ → SNodeParts P) (a n : ℕ) (ha : c.2.1.length ≤ a) :
    sBendParts Cat c.1.program c.legs senv a n = sNone := by
  have hl : c.legs a = none := by simp only [SDiscCtx.legs]; rw [List.getD_eq_default _ _ ha]
  rw [sBendParts_eq, hl]
  cases (senv a).disc <;> rfl

/-- **The size specification of a bending.** -/
theorem bend_countSpec (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (sstep : SStep P)
    (hstep : ∀ ws leg legs G senv i a n, sstep ws leg legs G senv i (.bend a n) = sBendParts Cat ws legs senv a n)
    (a n : ℕ) : StepCountSpec Cat legOf sstep (ownD Cat legOf sstep) (.bend a n) := by
  intro c senv i _
  have hr : (ENode.bend a n).refs = [a] := rfl
  simp only [ownD, hr, hstep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  by_cases ha : a < c.2.1.length
  · have hL : senvL c a = (dummyParts (P := P)) := by simp [senvL, ha]
    rw [sBendParts_eq, sBendParts_eq, hL]
    simp only [dummyParts]
    rcases hcd : (c.legs a).bind fun la => splitItems c.1.program n la.1 with _ | cc
    · rcases (senv a).disc <;> simp [partsCount, partsPort, partsPay, sNone, tokCount, payMax, paySum]
    rcases hd : (senv a).disc with _ | Δ
    · simp [partsCount, partsPort, partsPay, sNone, tokCount, payMax, paySum]
    have hc := bend_count Cat c.1.program cc Δ
    have hp := bend_pay Cat c.1.program cc Δ
    have h1 : tokCount (some (Disc.stoks Cat c.1.program Δ)) ≤ partsCount Cat c.1.program (senv a) := by
      have := le_max_left (tokCount ((senv a).disc.map (Disc.stoks Cat c.1.program)))
        (max (tokCount ((senv a).body.map (Body.stoks Cat c.1.program))) (tokCount ((senv a).port.map (Term.stoks (P := P)))))
      simpa [partsCount, hd] using this
    have h2 : payMax (some (Disc.stoks Cat c.1.program Δ)) ≤ partsPay Cat c.1.program (senv a) := by
      have := le_max_left (payMax ((senv a).disc.map (Disc.stoks Cat c.1.program)))
        (max (payMax ((senv a).body.map (Body.stoks Cat c.1.program))) (payMax ((senv a).port.map (Term.stoks (P := P)))))
      simpa [partsPay, hd] using this
    have hport : ∀ D : SDisc P, partsPort (sDiscParts D) = 0 := fun _ => rfl
    simp only [hport, bendDisc] at hc hp ⊢
    refine ⟨?_, ?_, ?_⟩
    · have := le_max_left (partsCount Cat c.1.program (sDiscParts (bendDisc Cat c.1.program cc dummyDisc)))
        (max 0 (partsPay Cat c.1.program (sDiscParts (bendDisc Cat c.1.program cc dummyDisc))))
      simp only [bendDisc] at this; omega
    · omega
    · have := le_trans (le_max_right 0 (partsPay Cat c.1.program (sDiscParts (bendDisc Cat c.1.program cc dummyDisc))))
        (le_max_right (partsCount Cat c.1.program (sDiscParts (bendDisc Cat c.1.program cc dummyDisc))) _)
      simp only [bendDisc] at this; omega
  · rw [bend_parts_off Cat c senv a n (by omega)]
    simp [partsCount, partsPort, partsPay, sNone, tokCount, payMax, paySum]

end Spec

end SymPlGH.Paper.Section14Record
