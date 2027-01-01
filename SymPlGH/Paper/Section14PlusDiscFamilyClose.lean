module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapCount
public import SymPlGH.Paper.Section14PlusDiscFamilyNodes
public import SymPlGH.Paper.Section14PlusDiscFamilyScansProgram

/-!
# The program of a closing (Lemma 14.36)

The parts of a closing `.close a n p` (`sCloseParts`): the pairing (C3) of the string of the node `p` and its dual in
the front of the disc of the node `a`. The pairing token carries the port of the disc inside, which is the first string
of its first token (`stoks_port`). The program (`closeStepP`) meets the specification of the program of a node
(`closeStepP_spec`), and the measures of the parts are at most an own part and those of the disc inside
(`close_countSpec`).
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
  lengthProgram lengthProgram_run inProgram inProgram_run entProgram entProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run ltP ltP_run singleProgram singleProgram_run
  appP appP_run)

variable {P : PlusData} {Cat : PlusCatalogue P}

/-! ## The port of a disc from its tokens -/

/-- **The first string of the first token of a symbolic disc is its port.** -/
theorem stoks_port (ws : WordProgram) (Δ : SDisc P) : ((Disc.stoks Cat ws Δ).getD 0 dfltTok).2.1.getD 0 [] = Δ.port := by
  cases Δ with
  | «local» p l b => cases l <;> simp [Disc.stoks, Disc.port]
  | wrap p X chi d => simp [Disc.stoks, Disc.port]
  | bend X => simp [Disc.stoks, Disc.port]
  | pairing d L Y R a => simp [Disc.stoks, Disc.port]
  | bendFront p d X => simp [Disc.stoks, Disc.port]

theorem sDualW_eq (w : List SItem) : sDualW w = dualPorts w := by
  simp [sDualW, WordNode.dualWord, dualPorts]

/-! ## The data of a closing -/

/-- The cuts of the items of a closing. -/
def closeCuts (ws : WordProgram) (legs : ℕ → Option (List Item × List Item)) (a n p : ℕ) :
    Option ((List Item × List Item) × (List Item × List Item)) :=
  (legs a).bind fun la => (splitItems ws n la.2).bind fun c =>
    (splitItems ws (2 * (ws.word p).length) c.2).map fun d => (c, d)

variable (Cat) in
/-- The tokens of the pairing of a closing round a disc with the given tokens. -/
def closeToks (ws : WordProgram) (p : ℕ) (cd : (List Item × List Item) × (List Item × List Item)) (t : List (DTok P)) :
    List (DTok P) :=
  (4, [(t.getD 0 dfltTok).2.1.getD 0 [], Cat.ports ws cd.1.1, sNodeW Cat ws p, Cat.ports ws cd.2.2],
    some (sClosePiece Cat ws p), [], sWLen Cat ws (Cat.ports ws cd.1.1) + sWLen Cat ws (Cat.ports ws cd.2.2)) :: t

theorem sCloseParts_eq (ws : WordProgram) (legs : ℕ → Option (List Item × List Item)) (senv : ℕ → SNodeParts P)
    (a n p : ℕ) :
    sCloseParts Cat ws legs senv a n p =
      match (senv a).disc, closeCuts ws legs a n p with
      | some da, some cd => sDiscParts (.pairing da (Cat.ports ws cd.1.1) (sNodeW Cat ws p) (Cat.ports ws cd.2.2)
          (sClosePiece Cat ws p))
      | _, _ => sNone := rfl

theorem stoks_close (ws : WordProgram) (p : ℕ) (cd : (List Item × List Item) × (List Item × List Item)) (Δ : SDisc P) :
    Disc.stoks Cat ws (.pairing Δ (Cat.ports ws cd.1.1) (sNodeW Cat ws p) (Cat.ports ws cd.2.2) (sClosePiece Cat ws p)) =
      closeToks Cat ws p cd (Disc.stoks Cat ws Δ) := by
  simp only [Disc.stoks, closeToks]
  rw [stoks_port]

/-! ## The program -/

section Prog

variable (CP : Cat.Programs)

/-- The string of the flattened node given by a program, as a program. -/
def sNodeW1P {Y : Type} {eY : BitEncoding Y} (wsP : Program Y WordProgram eY programBits) (pP : Program Y ℕ eY NB) :
    Program Y (List SItem) eY swBits :=
  singleProgram (ifProgram (ltP pP (lengthProgram wsP)) ((flatAddrP CP wsP pP).fanout (constant _ BB false))
    ((emptyAddrP CP wsP).fanout (constant _ BB false)))

@[simp] theorem sNodeW1P_run {Y : Type} {eY : BitEncoding Y} (wsP : Program Y WordProgram eY programBits)
    (pP : Program Y ℕ eY NB) (y : Y) : (sNodeW1P CP wsP pP).run y = sNodeW Cat (wsP.run y) (pP.run y) := by
  by_cases h : pP.run y < (wsP.run y).length <;>
    simp [sNodeW1P, sNodeW, sNodePort, ifProgram_run, h, constant_run]

/-- The tokens of the disc of the node `a` of the fields, if any. -/
def discToksAtP (k : ℕ) : Program (SIn P) (Option (List (DTok P))) (sinBits P) (optionBitEncoding (dtoksBits P)) :=
  (projectFirst _ _).comp (getDP (numP sxE k) sxSL (none, none, none))

/-- The tokens of the disc of the node `a` of the fields, or none. -/
abbrev discToksOr (k : ℕ) : Program (SIn P) (List (DTok P)) (sinBits P) (dtoksBits P) :=
  (optionGetD (dtoksBits P) []).comp (discToksAtP k)

/-- The port of a disc, from its tokens. -/
def portOfToksP {Y : Type} {eY : BitEncoding Y} (t : Program Y (List (DTok P)) eY (dtoksBits P)) :
    Program Y (List SItem) eY swBits :=
  getDP (natProgram 0) ((projectFirst (listBitEncoding swBits) _).comp ((projectSecond NB _).comp
    (getDP (natProgram 0) t (dfltTok (P := P))))) []

@[simp] theorem portOfToksP_run {Y : Type} {eY : BitEncoding Y} (t : Program Y (List (DTok P)) eY (dtoksBits P)) (y : Y) :
    (portOfToksP t).run y = ((t.run y).getD 0 dfltTok).2.1.getD 0 [] := by simp [portOfToksP]

/-- The cut of the items of the node `a` after `n` letters. -/
def closeCutP : Program (SIn P) (Option (List Item × List Item)) (sinBits P) OLegsB :=
  splitP sxLens (numP sxE 1) (sndIt (legsOrP sxLegs (numP sxE 0)))

/-- The cut of the rest after the string of the node `p` and its dual. -/
def closeCut2P : Program (SIn P) (Option (List Item × List Item)) (sinBits P) OLegsB :=
  let wl := getDP (numP sxE 2) sxLens 0
  splitP sxLens (addP wl wl) (sndIt (orNo (closeCutP (P := P))))

/-- A closing keeps the one cap token, for the discriminator at a pairing. -/
def closeCapP {Y : Type} {eY : BitEncoding Y} (wsP : Program Y WordProgram eY programBits) (pP : Program Y ℕ eY NB) :
    Program Y (CExpr P.R.signature) eY compressBits :=
  ofTokensP (capT (portP (flatAddrP CP wsP pP) true))
    (fun x => .cap (Cat.flatAddr (wsP.run x) (pP.run x), true))
    (by intro x; simp [CExpr.tokens])

/-- The tokens of a closing round the disc of the node `a`. -/
def closeToksP : Program (SIn P) (List (DTok P)) (sinBits P) (dtoksBits P) :=
  let L := portsP CP sxWs (fstIt (orNo (closeCutP (P := P))))
  let R := portsP CP sxWs (sndIt (orNo (closeCut2P (P := P))))
  let Y := sNodeW1P CP sxWs (numP sxE 2)
  consP (sdtokP (constant _ NB 4) (consP (portOfToksP (discToksOr 0)) (consP L (consP Y (singleProgram R))))
      ((optionSome _).comp (spieceP .pairing ((optionSome compressBits).comp
        (closeCapP CP sxWs (numP sxE 2))) (appP Y (dualPortsP Y)) (constant _ swBits [])))
      (constant _ _ []) (addP (sWLenP sxPLens L) (sWLenP sxPLens R)))
    (discToksOr 0)

/-- **The program of a closing.** -/
def closeStepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  ifProgram (andP ((optionIsSome _).comp (discToksAtP 0)) (andP ((optionIsSome _).comp (legsAtP sxLegs (numP sxE 0)))
      (andP ((optionIsSome _).comp (closeCutP (P := P))) ((optionIsSome _).comp (closeCut2P (P := P))))))
    (((optionSome _).comp (closeToksP CP)).fanout (((optionSome _).comp (bodyOneP (closeToksP CP))).fanout
      (constant _ _ none)))
    (constant _ (tokPartsBits P) (none, none, none))

/-- **The program of a closing meets the specification of the program of a node.** -/
theorem closeStepP_spec (c : SDiscCtx) (sl : List (SNodeParts P)) (i a n p : ℕ) (hc : c.Sound Cat) :
    (closeStepP CP).run (((i, .close a n p), sl.map (SNodeParts.toks Cat c.1.program)), c) =
      (sCloseParts Cat c.1.program c.legs (fun j => sl.getD j sNone) a n p).toks Cat c.1.program := by
  set x : SIn P := (((i, .close a n p), sl.map (SNodeParts.toks Cat c.1.program)), c) with hx
  have hws : sxWs.run x = c.1.program := rfl
  have hpl : sxPLens.run x = wordLens (Cat.plusProgram (sxWs.run x)) := hc
  have hlens : sxLens.run x = wordLens c.1.program := by simp [hx, wordLensProgram_run]
  have hdJ : (discToksAtP 0).run x = ((sl.getD a sNone).disc).map (Disc.stoks Cat c.1.program) := by
    simp only [discToksAtP, Program.comp_run, getDP_run, numP_run, hx, ENode.fields, List.getD_cons_zero,
      projectFirst_run, projectSecond_run]
    rw [getD_map_toks]; rfl
  have hla : (legsAtP sxLegs (numP sxE 0)).run x = c.legs a := by
    simp [legsAtP, hx, ENode.fields, SDiscCtx.legs]
  have hlen : (getDP (numP sxE 2) sxLens 0).run x = (c.1.program.word p).length := by
    simp [hx, ENode.fields, wordLensProgram_run, word_length]
  have hLo : (legsOrP sxLegs (numP sxE 0)).run x = (c.legs a).getD noLegs := by
    simp [legsOrP, hla]
  have hc1 : (closeCutP (P := P)).run x = splitItems c.1.program n ((c.legs a).getD noLegs).2 := by
    simp only [closeCutP, splitP_run, hlens, ← splitItems_eq, Program.comp_run, projectSecond_run, hLo]
    simp [hx, ENode.fields]
  have hc2 : (closeCut2P (P := P)).run x =
      splitItems c.1.program (2 * (c.1.program.word p).length) ((splitItems c.1.program n ((c.legs a).getD noLegs).2).getD noLegs).2 := by
    simp only [closeCut2P, splitP_run, hlens, ← splitItems_eq, Program.comp_run, projectSecond_run, optionGetD_run,
      hc1, addP_run, hlen, two_mul]
  rw [sCloseParts_eq]
  rcases hd : (sl.getD a sNone).disc with _ | Δ
  · have hn : (discToksAtP 0).run x = none := by rw [hdJ, hd]; rfl
    simp [closeStepP, ifProgram_run, hn, constant_run, SNodeParts.toks, sNone]
  have hs : (discToksAtP 0).run x = some (Disc.stoks Cat c.1.program Δ) := by rw [hdJ, hd]; rfl
  rcases hL : c.legs a with _ | la
  · have h0 : closeCuts c.1.program c.legs a n p = none := by simp [closeCuts, hL]
    simp [closeStepP, ifProgram_run, hla, hL, h0, constant_run, SNodeParts.toks, sNone]
  rcases hC : splitItems c.1.program n la.2 with _ | cc
  · have h0 : closeCuts c.1.program c.legs a n p = none := by simp [closeCuts, hL, hC]
    simp [closeStepP, ifProgram_run, hla, hL, hc1, hC, h0, constant_run, SNodeParts.toks, sNone]
  rcases hD : splitItems c.1.program (2 * (c.1.program.word p).length) cc.2 with _ | dd
  · have h0 : closeCuts c.1.program c.legs a n p = none := by simp [closeCuts, hL, hC, hD]
    simp [closeStepP, ifProgram_run, hla, hL, hc1, hc2, hC, hD, h0, constant_run, SNodeParts.toks, sNone]
  have h1 : closeCuts c.1.program c.legs a n p = some (cc, dd) := by simp [closeCuts, hL, hC, hD]
  have htok : (closeToksP CP).run x = Disc.stoks Cat c.1.program
      (.pairing Δ (Cat.ports c.1.program (cc, dd).1.1) (sNodeW Cat c.1.program p) (Cat.ports c.1.program (cc, dd).2.2)
        (sClosePiece Cat c.1.program p)) := by
    rw [stoks_close]
    have hp : (numP sxE 2).run x = p := by simp [hx, ENode.fields]
    have hsw : ∀ w : Program (SIn P) (List SItem) (sinBits P) swBits,
        (sWLenP sxPLens w).run x = sWLen Cat c.1.program (w.run x) := fun w => sWLenP_run c.1.program sxPLens w x hpl
    simp only [closeToksP, consP_run, sdtokP_run, singleProgram_run, constant_run, appP_run, addP_run, hsw,
      Program.comp_run, optionSome_run, spieceP_run, dualPortsP_run, sNodeW1P_run, hp, hws, portOfToksP_run,
      optionGetD_run, hs, Option.getD_some, portsProgram_run, projectFirst_run, projectSecond_run, hc1, hc2, hL, hC, hD,
      closeToks, sClosePiece, sDualW_eq, closeCapP, ofTokensP_run]
  simp only [closeStepP, ifProgram_run, andP_run, Program.comp_run, optionIsSome_run, hs, hla, hL, hc1, hc2, hC, hD,
    Option.getD_some, Option.isSome_some, Bool.and_self, if_true, Program.fanout_run, optionSome_run, constant_run,
    htok, h1, SNodeParts.toks, sDiscParts, Option.map_some, Option.map_none]
  rw [bodyOneP_run c.1.program (closeToksP CP) x _ htok]

end Prog

/-! ## The measures of the parts -/

section Count

/-- The pairing token of a closing with the port `dp` of the disc inside. -/
def pairTok (dp L Y R : List SItem) (a : SPiece P) (f : ℕ) : DTok P := (4, [dp, L, Y, R], some a, [], f)

theorem pairTok_size (dp L Y R : List SItem) (a : SPiece P) (f : ℕ) :
    (dtokBits P).size (zeroLen (pairTok dp L Y R a f)) + 4 * swBits.size ([] : List SItem) =
      (dtokBits P).size (zeroLen (pairTok [] L Y R a 0)) + 4 * swBits.size dp := by
  simp only [pairTok, zeroLen, dtokBits, prodBitEncoding_size, listBitEncoding_size_cons']
  omega

theorem port_size_le (t : DTok P) : 4 * swBits.size (t.2.1.getD 0 []) ≤ (dtokBits P).size (zeroLen t) + 4 * swBits.size ([] : List SItem) := by
  obtain ⟨tg, strs, pc, lc, fl⟩ := t
  cases strs with
  | nil => simp
  | cons dp rest =>
      simp only [zeroLen, dtokBits, prodBitEncoding_size, listBitEncoding_size_cons', List.getD_cons_zero]
      omega

theorem payMax_cons (x : DTok P) (t : List (DTok P)) :
    payMax (some (x :: t)) = max ((dtokBits P).size (zeroLen x)) (payMax (some t)) := by
  simp [payMax]

theorem head_le_payMax (t : List (DTok P)) (ht : t ≠ []) : (dtokBits P).size (zeroLen (t.getD 0 dfltTok)) ≤ payMax (some t) := by
  cases t with
  | nil => exact (ht rfl).elim
  | cons x t => rw [payMax_cons]; simp

theorem stoks_ne_nil (ws : WordProgram) (Δ : SDisc P) : Disc.stoks (Cat := Cat) ws Δ ≠ [] := by
  cases Δ with
  | «local» p l b => cases l <;> simp [Disc.stoks]
  | wrap => simp [Disc.stoks]
  | bend => simp [Disc.stoks]
  | pairing => simp [Disc.stoks]
  | bendFront => simp [Disc.stoks]

end Count

section Spec

variable (Cat)

theorem closeCuts_off (c : SDiscCtx) (a n p : ℕ) (ha : c.2.1.length ≤ a) :
    closeCuts c.1.program c.legs a n p = none := by
  have hl : c.legs a = none := by simp only [SDiscCtx.legs]; rw [List.getD_eq_default _ _ ha]
  simp [closeCuts, hl]

/-- The pairing of a closing round a disc. -/
abbrev closeDisc (ws : WordProgram) (p : ℕ) (cd : (List Item × List Item) × (List Item × List Item)) (Δ : SDisc P) :
    SDisc P := .pairing Δ (Cat.ports ws cd.1.1) (sNodeW Cat ws p) (Cat.ports ws cd.2.2) (sClosePiece Cat ws p)

theorem close_count (ws : WordProgram) (p : ℕ) (cd : (List Item × List Item) × (List Item × List Item)) (Δ : SDisc P) :
    partsCount Cat ws (sDiscParts (closeDisc Cat ws p cd Δ)) ≤
      partsCount Cat ws (sDiscParts (closeDisc Cat ws p cd dummyDisc)) + tokCount (some (Disc.stoks Cat ws Δ)) := by
  simp only [partsCount, sDiscParts, Option.map_some, Option.map_none, tokCount, Option.getD_some, Option.getD_none,
    closeDisc, stoks_close, closeToks, Body.stoks, List.length_cons, List.length_append, List.length_nil]
  simp only [max_def]
  split_ifs <;> omega

theorem closeToks_eq (ws : WordProgram) (p : ℕ) (cd : (List Item × List Item) × (List Item × List Item))
    (t : List (DTok P)) :
    closeToks Cat ws p cd t = pairTok ((t.getD 0 dfltTok).2.1.getD 0 []) (Cat.ports ws cd.1.1) (sNodeW Cat ws p)
      (Cat.ports ws cd.2.2) (sClosePiece Cat ws p) (sWLen Cat ws (Cat.ports ws cd.1.1) + sWLen Cat ws (Cat.ports ws cd.2.2)) :: t := rfl

theorem payMax_snoc (t : List (DTok P)) (z : DTok P) :
    payMax (some (t ++ [z])) = max (payMax (some t)) ((dtokBits P).size (zeroLen z)) := by
  simp only [payMax, Option.getD_some, List.map_append, List.map_cons, List.map_nil, foldr_max_append, List.foldr_cons,
    List.foldr_nil, max_zero]

theorem close_pay (ws : WordProgram) (p : ℕ) (cd : (List Item × List Item) × (List Item × List Item)) (Δ : SDisc P) :
    partsPay Cat ws (sDiscParts (closeDisc Cat ws p cd Δ)) ≤
      partsPay Cat ws (sDiscParts (closeDisc Cat ws p cd dummyDisc)) + payMax (some (Disc.stoks Cat ws Δ)) := by
  set L := Cat.ports ws cd.1.1
  set Yw := sNodeW Cat ws p
  set R := Cat.ports ws cd.2.2
  set pc := sClosePiece Cat ws p
  set f := sWLen Cat ws L + sWLen Cat ws R
  set dp := ((Disc.stoks Cat ws Δ).getD 0 dfltTok).2.1.getD 0 []
  set m := payMax (some (Disc.stoks Cat ws Δ))
  have hT := pairTok_size dp L Yw R pc f
  have hT0 := pairTok_size ([] : List SItem) L Yw R pc f
  have hp : 4 * swBits.size dp ≤ (dtokBits P).size (zeroLen ((Disc.stoks Cat ws Δ).getD 0 dfltTok)) +
      4 * swBits.size ([] : List SItem) := port_size_le _
  have hh : (dtokBits P).size (zeroLen ((Disc.stoks Cat ws Δ).getD 0 dfltTok)) ≤ m :=
    head_le_payMax (Disc.stoks Cat ws Δ) (stoks_ne_nil ws Δ)
  have ha : (dtokBits P).size (zeroLen (pairTok dp L Yw R pc f)) ≤ (dtokBits P).size (zeroLen (pairTok [] L Yw R pc f)) + m := by
    omega
  have hd0 : ((Disc.stoks Cat ws (dummyDisc (P := P))).getD 0 dfltTok).2.1.getD 0 [] = [] := rfl
  have e1 : Disc.stoks Cat ws (closeDisc Cat ws p cd Δ) = pairTok dp L Yw R pc f :: Disc.stoks Cat ws Δ := by
    rw [closeDisc, stoks_close, closeToks_eq]
  have e2 : Disc.stoks Cat ws (closeDisc Cat ws p cd dummyDisc) = pairTok [] L Yw R pc f :: Disc.stoks Cat ws dummyDisc := by
    rw [closeDisc, stoks_close, closeToks_eq, hd0]
  simp only [partsPay, sDiscParts, Option.map_some, Option.map_none, Body.stoks, e1, e2]
  have hn : payMax (none : Option (List (DTok P))) = 0 := rfl
  rw [hn]
  simp only [payMax_cons, payMax_snoc, List.cons_append]
  generalize (dtokBits P).size (zeroLen (pairTok [] L Yw R pc f)) = aD at ha ⊢
  generalize (dtokBits P).size (zeroLen (pairTok dp L Yw R pc f)) = a0 at ha ⊢
  generalize payMax (some (Disc.stoks Cat ws (dummyDisc (P := P)))) = md
  generalize (dtokBits P).size (zeroLen (tokBodyDisc (P := P))) = b7
  generalize (dtokBits P).size (zeroLen (tokBodyNil (P := P))) = b6
  omega

theorem close_parts_off (c : SDiscCtx) (senv : ℕ → SNodeParts P) (a n p : ℕ) (ha : c.2.1.length ≤ a) :
    sCloseParts Cat c.1.program c.legs senv a n p = sNone := by
  rw [sCloseParts_eq, closeCuts_off c a n p ha]
  cases (senv a).disc <;> rfl

/-- **The size specification of a closing.** -/
theorem close_countSpec (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (sstep : SStep P)
    (hstep : ∀ ws leg legs G senv i a n p, sstep ws leg legs G senv i (.close a n p) = sCloseParts Cat ws legs senv a n p)
    (a n p : ℕ) : StepCountSpec Cat legOf sstep (ownD Cat legOf sstep) (.close a n p) := by
  intro c senv i _
  have hr : (ENode.close a n p).refs = [a] := rfl
  simp only [ownD, hr, hstep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  by_cases ha : a < c.2.1.length
  · have hL : senvL c a = (dummyParts (P := P)) := by simp [senvL, ha]
    rw [sCloseParts_eq, sCloseParts_eq, hL]
    simp only [dummyParts]
    rcases hcd : closeCuts c.1.program c.legs a n p with _ | cd
    · rcases (senv a).disc <;> simp [partsCount, partsPort, partsPay, sNone, tokCount, payMax, paySum]
    rcases hd : (senv a).disc with _ | Δ
    · simp [partsCount, partsPort, partsPay, sNone, tokCount, payMax, paySum]
    have hc := close_count Cat c.1.program p cd Δ
    have hp := close_pay Cat c.1.program p cd Δ
    have h1 : tokCount (some (Disc.stoks Cat c.1.program Δ)) ≤ partsCount Cat c.1.program (senv a) := by
      have := le_max_left (tokCount ((senv a).disc.map (Disc.stoks Cat c.1.program)))
        (max (tokCount ((senv a).body.map (Body.stoks Cat c.1.program))) (tokCount ((senv a).port.map (Term.stoks (P := P)))))
      simpa [partsCount, hd] using this
    have h2 : payMax (some (Disc.stoks Cat c.1.program Δ)) ≤ partsPay Cat c.1.program (senv a) := by
      have := le_max_left (payMax ((senv a).disc.map (Disc.stoks Cat c.1.program)))
        (max (payMax ((senv a).body.map (Body.stoks Cat c.1.program))) (payMax ((senv a).port.map (Term.stoks (P := P)))))
      simpa [partsPay, hd] using this
    have hport : ∀ D : SDisc P, partsPort (sDiscParts D) = 0 := fun _ => rfl
    simp only [hport, closeDisc] at hc hp ⊢
    refine ⟨?_, ?_, ?_⟩
    · have := le_max_left (partsCount Cat c.1.program (sDiscParts (closeDisc Cat c.1.program p cd dummyDisc)))
        (max 0 (partsPay Cat c.1.program (sDiscParts (closeDisc Cat c.1.program p cd dummyDisc))))
      simp only [closeDisc] at this; omega
    · omega
    · have := le_trans (le_max_right 0 (partsPay Cat c.1.program (sDiscParts (closeDisc Cat c.1.program p cd dummyDisc))))
        (le_max_right (partsCount Cat c.1.program (sDiscParts (closeDisc Cat c.1.program p cd dummyDisc))) _)
      simp only [closeDisc] at this; omega
  · rw [close_parts_off Cat c senv a n p (by omega)]
    simp [partsCount, partsPort, partsPay, sNone, tokCount, payMax, paySum]

end Spec

end SymPlGH.Paper.Section14Record
