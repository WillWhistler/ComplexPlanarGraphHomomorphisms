module

public import SymPlGH.Paper.Section14PlusDiscFamilyDetProg
public import SymPlGH.Paper.Section14PlusDiscFamilyDetOcc

/-!
# The disc of a detached subtree, as a program (Lemma 14.36)

Every event of the tree read backwards writes its tokens by a program (`dtEmitP`, `dtEmitP_run`), from the quantities
of `Section14PlusDiscFamilyDetProg`; the tokens of the events, joined, with the sum of the fronts and the counter, are a
program on the events (`detEvalP`). On a backward word program, with the lengths of the words of the program of the
expansion, it gives the tokens, the front and the counter of the disc of the tree (`detEvalP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (PB TB RB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run takeP takeP_run dropP dropP_run lengthProgram lengthProgram_run
  enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run revProgram revProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run
  addP addP_run subP subP_run isNatProgram isNatProgram_run notP notP_run orBP orBP_run)

/-! ## Lists of indexed events -/

theorem dtIxs_drop : ∀ (l : List Ev) (a n : ℕ), (dtIxs l a).drop n = dtIxs (l.drop n) (a + n)
  | [], a, n => by simp [dtIxs]
  | e :: l, a, 0 => by simp
  | e :: l, a, n + 1 => by
      rw [dtIxs, List.drop_succ_cons, List.drop_succ_cons, dtIxs_drop l (a + 1) n]
      congr 1; omega

theorem dtIxs_take : ∀ (l : List Ev) (a n : ℕ), (dtIxs l a).take n = dtIxs (l.take n) a
  | [], a, n => by simp [dtIxs]
  | e :: l, a, 0 => by simp [dtIxs]
  | e :: l, a, n + 1 => by
      rw [dtIxs, List.take_succ_cons, List.take_succ_cons, dtIxs, dtIxs_take l (a + 1) n]

/-- The join of optional lists, by the test that all are present. -/
theorem dtOptCat_eq {α : Type} : ∀ l : List (Option (List α)),
    dtOptCat l = if (l.filter fun o => !o.isSome).length = 0 then some (l.flatMap fun o => o.getD []) else none
  | [] => rfl
  | none :: l => by simp [dtOptCat]
  | some a :: l => by
      rw [dtOptCat, dtOptCat_eq l]
      by_cases h : (l.filter fun o => !o.isSome).length = 0
      · simp
      · simp

/-! ## The program -/

section Eval

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
  (ws : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
  (G0 : Program I (List ℕ) eI LNB) (i : Program I ℕ eI NB) (s : Program I Bool eI BB)
  (r : Program I Record eI recordData)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  (L : Program I (List Ev) eI evsB)

/-- The input of the program of an event: the event with its index, and the input. -/
abbrev dtYB : BitEncoding ((ℕ × Ev) × I) := prodBitEncoding dtQB eI

/-- The index and the event. -/
abbrev dtK : Program ((ℕ × Ev) × I) ℕ (dtYB (eI := eI)) NB := (projectFirst NB evBits).comp (entProgram dtQB)
abbrev dtE : Program ((ℕ × Ev) × I) Ev (dtYB (eI := eI)) evBits := (projectSecond NB evBits).comp (entProgram dtQB)

/-- The lists of the amounts of the events. -/
def dtPosL : Program I (List ℕ) eI LNB := mapWithProgram L (dtPosEP CP ws lens)
def dtNegL : Program I (List ℕ) eI LNB := mapWithProgram L (dtNegEP CP ws lens)
def dtCostL : Program I (List ℕ) eI LNB := mapWithProgram L dtCostEP
def dtLenL : Program I (List ℕ) eI LNB := mapWithProgram L (evLenP Cat CP ws lens)

/-- The shift of the gaps before the event at `m`. -/
def dtOffP (m : Program ((ℕ × Ev) × I) ℕ (dtYB (eI := eI)) NB) : Program ((ℕ × Ev) × I) ℕ (dtYB (eI := eI)) NB :=
  subP (sumP (takeP m (inProgram (dtPosL CP ws lens L)))) (sumP (takeP m (inProgram (dtNegL CP ws lens L))))

/-- The gaps at the event at `m`. -/
def dtGP (m : Program ((ℕ × Ev) × I) ℕ (dtYB (eI := eI)) NB) : Program ((ℕ × Ev) × I) (List ℕ) (dtYB (eI := eI)) LNB :=
  innerGapsP (dtOffP CP ws lens L m) (inProgram G0)

/-- The counter at the event at `m`. -/
def dtJP (m : Program ((ℕ × Ev) × I) ℕ (dtYB (eI := eI)) NB) : Program ((ℕ × Ev) × I) ℕ (dtYB (eI := eI)) NB :=
  addP (natProgram 2) (sumP (dropP (addP m (natProgram 1)) (inProgram (dtCostL L))))

/-- The end of the block opened at the event. -/
def dtCloseY : Program ((ℕ × Ev) × I) ℕ (dtYB (eI := eI)) NB := dtCloseP (inProgram (dtPairsP L)) dtK

/-- The number of events inside the block opened at the event. -/
def dtBlkN : Program ((ℕ × Ev) × I) ℕ (dtYB (eI := eI)) NB := subP (dtCloseY L) (addP dtK (natProgram 1))

/-- The sum of a list over the events inside the block opened at the event. -/
def dtBlkSum (l : Program I (List ℕ) eI LNB) : Program ((ℕ × Ev) × I) ℕ (dtYB (eI := eI)) NB :=
  sumP (takeP (dtBlkN L) (dropP (addP dtK (natProgram 1)) (inProgram l)))

/-- The references of the wraps of the crossing whose back is the event. -/
def dtRefsP : Program ((ℕ × Ev) × I) (List (ℕ × Bool)) (dtYB (eI := eI)) cutRefsB :=
  refsCutP CP (inProgram ws) (inProgram lens) (evAP dtE) (notP (isNatProgram (evBP dtE) 1))
    (wrapCutsP (cutWidthP CP (inProgram ws) (inProgram lens) (evAP dtE)) (dtBlkSum L (dtLenL CP ws lens L))
      (dtGP CP ws lens G0 L dtK))

/-- The disc of the readout that is the event. -/
def dtReadP : Program ((ℕ × Ev) × I) (Option (TD P)) (dtYB (eI := eI)) (optionBitEncoding (TDB P)) :=
  detReadFullP CP (inProgram ws) (inProgram s) legP legOf hleg (inProgram r) (inProgram i) (dtJP L dtK)
    (evAP dtE) (evBP dtE) (inProgram lens) (evCP dtE) (dtGP CP ws lens G0 L dtK)

/-- The length of the front the event adds. -/
def dtFcP : Program ((ℕ × Ev) × I) ℕ (dtYB (eI := eI)) NB :=
  let w := sWLenP (inProgram lens) (crossFlatP CP (inProgram ws) (dtRefsP CP ws lens G0 L))
  ifProgram (isNatProgram (evTagP dtE) 4) (addP w w)
    (ifProgram (isNatProgram (evTagP dtE) 2)
      ((projectSecond (dtoksBits P) NB).comp ((optionGetD (TDB P) ([], 0)).comp
        (dtReadP CP ws lens G0 i s r legP legOf hleg L)))
      (natProgram 0))

/-- The lengths of the fronts the events add. -/
def dtFcL : Program I (List ℕ) eI LNB := mapWithProgram (enumProgram L) (dtFcP CP ws lens G0 i s r legP legOf hleg L)

/-- The length of the front of the block opened at the event. -/
def dtFrontP : Program ((ℕ × Ev) × I) ℕ (dtYB (eI := eI)) NB :=
  dtBlkSum L (dtFcL CP ws lens G0 i s r legP legOf hleg L)

variable {Z : Type} {eZ : BitEncoding Z}

/-- The tokens of an equality tensor before the disc of its further subtrees, as a program. -/
def dtEqHeadP (wsZ : Program Z WordProgram eZ programBits) (sZ : Program Z Bool eZ BB)
    (dup : Program Z (CExpr P.R.signature) eZ compressBits) (f : Program Z ℕ eZ NB) :
    Program Z (List (DTok P)) eZ (dtoksBits P) :=
  let dual := sLetP CP wsZ (sColourLetterP (Cat := Cat) sZ true)
  let col := sLetP CP wsZ (sColourLetterP (Cat := Cat) sZ false)
  let a := sDupCupPieceP CP wsZ sZ dup
  let T := (projectFirst (dtoksBits P) NB).comp (localTP (sDetPortP CP wsZ sZ) (tensToksP (identToksP (singleProgram dual))
    (tensToksP (atomToksP a) (identToksP (singleProgram col)))) (pieceLocalsP a)
    ((constant eZ (dtoksBits P) []).fanout f))
  takeP (subP (lengthProgram T) (natProgram 1)) T

theorem dtEqHeadP_run (wsZ : Program Z WordProgram eZ programBits) (sZ : Program Z Bool eZ BB)
    (dup : Program Z (CExpr P.R.signature) eZ compressBits) (f : Program Z ℕ eZ NB) (z : Z) :
    (dtEqHeadP CP wsZ sZ dup f).run z = dtEqHead Cat (wsZ.run z) (sZ.run z) (dup.run z) (f.run z) := by
  let l : STerm P := dtEqTerm Cat (wsZ.run z) (sZ.run z) (dup.run z)
  have hl := localTP_run (sDetPortP CP wsZ sZ) (tensToksP (identToksP (singleProgram
      (sLetP CP wsZ (sColourLetterP (Cat := Cat) sZ true))))
    (tensToksP (atomToksP (sDupCupPieceP CP wsZ sZ dup)) (identToksP (singleProgram
      (sLetP CP wsZ (sColourLetterP (Cat := Cat) sZ false))))))
    (pieceLocalsP (sDupCupPieceP CP wsZ sZ dup)) ((constant eZ (dtoksBits P) []).fanout f) z l
    (by simp [l, dtEqTerm, stoks_tensor, sLets]) (by simp [l, dtEqTerm, sTermLocals, pieceLocals])
  simp only [dtEqHeadP, takeP_run, subP_run, lengthProgram_run, natProgram_run, Program.comp_run,
    projectFirst_run, hl, localT, Program.fanout_run, constant_run, sDetPortP_run]
  rw [← List.dropLast_eq_take]
  have e : ∀ (h x y : DTok P) (T : List (DTok P)), (h :: (T ++ [x, y])).dropLast = h :: (T ++ [x]) := by
    intro h x y T
    rw [show h :: (T ++ [x, y]) = (h :: (T ++ [x])) ++ [y] by simp, List.dropLast_concat]
  simp only [dtEqHead, l, List.nil_append]
  exact e _ _ _ _

/-- The tokens of the event, without the token of a disc of a first subtree. -/
def dtCoreP : Program ((ℕ × Ev) × I) (Option (List (DTok P))) (dtYB (eI := eI)) (optionBitEncoding (dtoksBits P)) :=
  let tag := evTagP dtE
  let cross := (projectFirst (dtoksBits P) NB).comp (detWrapsTP CP (inProgram ws) (inProgram lens) (inProgram s)
    (crossFlatP CP (inProgram ws) (dtRefsP CP ws lens G0 L))
    ((constant _ (dtoksBits P) []).fanout (dtFrontP CP ws lens G0 i s r legP legOf hleg L)))
  let dup := detDupP CP (inProgram ws) (inProgram s) legP legOf hleg (inProgram r) (inProgram i) (dtJP L (dtCloseY L))
  let swapT := obindProgram dup (.identity (0, false)) ((optionSome (dtoksBits P)).comp
    (dtEqHeadP CP (inProgram (inProgram ws)) (inProgram (inProgram s)) (entProgram compressBits)
      (inProgram (dtFrontP CP ws lens G0 i s r legP legOf hleg L))))
  let readT := obindProgram (dtReadP CP ws lens G0 i s r legP legOf hleg L) ([], 0)
    ((optionSome (dtoksBits P)).comp ((projectFirst (dtoksBits P) NB).comp (entProgram (TDB P))))
  ifProgram (isNatProgram tag 4) ((optionSome (dtoksBits P)).comp cross)
    (ifProgram (isNatProgram tag 3) (constant _ _ (some []))
      (ifProgram (isNatProgram tag 7) swapT
        (ifProgram (isNatProgram tag 1) (constant _ _ (some [tokBodyNil]))
          (ifProgram (isNatProgram tag 2) readT (constant _ _ none)))))

/-- The test that the event starts the first subtree of an equality tensor. -/
def dtBndP : Program ((ℕ × Ev) × I) Bool (dtYB (eI := eI)) BB :=
  andP (notP (isNatProgram dtK 0))
    (andP (notP (evOpenP (getDP (subP dtK (natProgram 1)) (inProgram L) .empty))) (notP (evCloseP dtE)))

/-- **The tokens an event writes**, as a program. -/
def dtEmitP : Program ((ℕ × Ev) × I) (Option (List (DTok P))) (dtYB (eI := eI)) (optionBitEncoding (dtoksBits P)) :=
  ifProgram (dtBndP L)
    (obindProgram (dtCoreP CP ws lens G0 i s r legP legOf hleg L) []
      ((optionSome (dtoksBits P)).comp (consP (constant _ (dtokBits P) tokBodyDisc) (entProgram (dtoksBits P)))))
    (dtCoreP CP ws lens G0 i s r legP legOf hleg L)

/-- The join of optional lists, as a program. -/
def dtOptCatP {A : Type} {eA : BitEncoding A} (l : Program Z (List (Option (List A))) eZ
    (listBitEncoding (optionBitEncoding (listBitEncoding eA)))) : Program Z (Option (List A)) eZ
    (optionBitEncoding (listBitEncoding eA)) :=
  ifProgram (isNatProgram (lengthProgram (filterWithProgram l (notP ((optionIsSome _).comp (entProgram _))))) 0)
    ((optionSome _).comp (flatMapWithProgram l ((optionGetD _ []).comp (entProgram _))))
    (constant _ _ none)

theorem dtOptCatP_run {A : Type} {eA : BitEncoding A} (l : Program Z (List (Option (List A))) eZ
    (listBitEncoding (optionBitEncoding (listBitEncoding eA)))) (z : Z) :
    (dtOptCatP l).run z = dtOptCat (l.run z) := by
  rw [dtOptCat_eq]
  simp only [dtOptCatP, ifProgram_run, isNatProgram_run, lengthProgram_run, filterWithProgram_run, notP_run,
    Program.comp_run, optionIsSome_run, entProgram_run, optionSome_run, flatMapWithProgram_run, optionGetD_run,
    constant_run, decide_eq_true_eq]

/-- **The disc of a detached subtree, with its front and its counter**, as a program. -/
def detEvalP : Program I (Option (TD P × ℕ)) eI (optionBitEncoding (prodBitEncoding (TDB P) NB)) :=
  obindProgram (dtOptCatP (mapWithProgram (enumProgram L) (dtEmitP CP ws lens G0 i s r legP legOf hleg L))) []
    ((optionSome _).comp (((entProgram (dtoksBits P)).fanout
      (inProgram (sumP (dtFcL CP ws lens G0 i s r legP legOf hleg L)))).fanout
      (inProgram (addP (natProgram 2) (sumP (dtCostL L))))))

end Eval

/-! ## The programs compute the quantities of the events -/

section Runs

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
  (ws : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
  (G0 : Program I (List ℕ) eI LNB) (i : Program I ℕ eI NB) (s : Program I Bool eI BB)
  (r : Program I Record eI recordData)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  (L : Program I (List Ev) eI evsB) (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x)))

include hl

theorem dtPosL_run : (dtPosL CP ws lens L).run x = (L.run x).map (dtPosE Cat (ws.run x)) := by
  simp only [dtPosL, mapWithProgram_run]
  exact List.map_congr_left fun e _ => dtPosEP_run CP ws lens e x hl

theorem dtNegL_run : (dtNegL CP ws lens L).run x = (L.run x).map (dtNegE Cat (ws.run x)) := by
  simp only [dtNegL, mapWithProgram_run]
  exact List.map_congr_left fun e _ => dtNegEP_run CP ws lens e x hl

theorem dtLenL_run : (dtLenL CP ws lens L).run x = (L.run x).map (evLen Cat (ws.run x)) := by
  simp only [dtLenL, mapWithProgram_run]
  exact List.map_congr_left fun e _ => evLenP_run Cat CP ws lens e x hl

omit hl in
theorem dtCostL_run : (dtCostL (eI := eI) L).run x = (L.run x).map evCost := by
  simp only [dtCostL, mapWithProgram_run]
  exact List.map_congr_left fun e _ => dtCostEP_run e x

theorem dtOffP_run (m : Program ((ℕ × Ev) × I) ℕ (dtYB (eI := eI)) NB) (q : ℕ × Ev) :
    (dtOffP CP ws lens L m).run (q, x) = dtOffAt Cat (ws.run x) (L.run x) (m.run (q, x)) := by
  simp only [dtOffP, subP_run, sumP_run, takeP_run, inProgram_run, dtPosL_run CP ws lens L x hl,
    dtNegL_run CP ws lens L x hl, dtOffAt, dtOffS, dtPosS, dtNegS, List.map_take]

theorem dtGP_run (m : Program ((ℕ × Ev) × I) ℕ (dtYB (eI := eI)) NB) (q : ℕ × Ev) :
    (dtGP CP ws lens G0 L m).run (q, x) = dtGAt Cat (ws.run x) (G0.run x) (L.run x) (m.run (q, x)) := by
  simp only [dtGP, innerGapsP_run, dtOffP_run CP ws lens L x hl, inProgram_run, dtGAt]

omit hl in
theorem dtJP_run (m : Program ((ℕ × Ev) × I) ℕ (dtYB (eI := eI)) NB) (q : ℕ × Ev) :
    (dtJP L m).run (q, x) = dtJAt 2 (L.run x) (m.run (q, x)) := by
  simp only [dtJP, addP_run, natProgram_run, sumP_run, dropP_run, inProgram_run, dtCostL_run L x, dtJAt, dtCostS,
    List.map_drop]

omit hl in
theorem dtCloseY_run (q : ℕ × Ev) : (dtCloseY L).run (q, x) = dtCloseOf (L.run x) q.1 := by
  rw [dtCloseY, dtCloseP_run _ _ _ (L.run x) (by rw [inProgram_run, dtPairsP_run])]
  rfl

omit hl in
theorem dtBlkSum_run (l : Program I (List ℕ) eI LNB) (f : Ev → ℕ) (hf : l.run x = (L.run x).map f) (q : ℕ × Ev) :
    (dtBlkSum L l).run (q, x) = ((dtBlk (L.run x) q.1).map f).sum := by
  simp only [dtBlkSum, dtBlkN, sumP_run, takeP_run, dropP_run, subP_run, addP_run, natProgram_run, inProgram_run,
    hf, dtCloseY_run L x q, dtBlk, List.map_take, List.map_drop]
  rfl

theorem dtRefsP_run (q : ℕ × Ev) :
    (dtRefsP CP ws lens G0 L).run (q, x) = refsCut Cat (ws.run x) (q.2.fields.2.2.1 + 1) q.2.fields.2.2.1
      (!decide (q.2.fields.2.2.2.1 = 1)) (wrapCuts (oflat Cat (ws.run x) q.2.fields.2.2.1 true).length
        (dtItemsAt Cat (ws.run x) (L.run x) q.1) (dtGAt Cat (ws.run x) (G0.run x) (L.run x) q.1)) := by
  rw [dtRefsP, refsCutP_run _ _ _ _ _ _ _ (by simpa using hl), wrapCutsP_run,
    cutWidthP_run _ _ _ _ _ (by simpa using hl) true,
    dtBlkSum_run L x _ (evLen Cat (ws.run x)) (dtLenL_run CP ws lens L x hl), dtGP_run CP ws lens G0 L x hl]
  simp only [inProgram_run, evAP_run, evBP_run, notP_run, isNatProgram_run, Program.comp_run, projectSecond_run,
    projectFirst_run, entProgram_run, dtItemsAt, dtEvS]
  rfl

theorem dtRefsP_xpost (k p : ℕ) (inv : Bool) :
    (dtRefsP CP ws lens G0 L).run ((k, .xpost p inv), x) = dtRefsAt Cat (ws.run x) (G0.run x) (L.run x) k p inv := by
  rw [dtRefsP_run CP ws lens G0 L x hl, dtRefsAt, oflat_len_any (Cat := Cat) _ p (!inv)]
  cases inv <;> rfl

theorem dtReadP_run (hb : Backward (ws.run x)) (q : ℕ × Ev) :
    (dtReadP CP ws lens G0 i s r legP legOf hleg L).run (q, x) =
      (sDetRead Cat (ws.run x) (legOf (r.run x)) (i.run x) (s.run x) q.2.fields.2.2.1 q.2.fields.2.2.2.2
        q.2.fields.2.2.2.1 (dtJAt 2 (L.run x) q.1) (dtGAt Cat (ws.run x) (G0.run x) (L.run x) q.1)).map
        (tdOf Cat (ws.run x)) := by
  rw [dtReadP, detReadFullP_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa using hb) (by simpa using hl)]
  simp only [inProgram_run, evAP_run, evBP_run, evCP_run, Program.comp_run, projectSecond_run, projectFirst_run,
    entProgram_run, dtJP_run L x, dtGP_run CP ws lens G0 L x hl]

theorem dtFcP_run (hb : Backward (ws.run x)) (q : ℕ × Ev) :
    (dtFcP CP ws lens G0 i s r legP legOf hleg L).run (q, x) =
      dtFc Cat (ws.run x) (legOf (r.run x)) (i.run x) (s.run x) (G0.run x) 2 (L.run x) q := by
  obtain ⟨k, e⟩ := q
  have hw : (sWLenP (inProgram lens) (crossFlatP CP (inProgram ws) (dtRefsP CP ws lens G0 L))).run ((k, e), x) =
      sWLen Cat (ws.run x) (crossFlat Cat (ws.run x) ((dtRefsP CP ws lens G0 L).run ((k, e), x))) := by
    rw [sWLenP_run (ws.run x) _ _ _ (by simpa using hl), crossFlatP_run, inProgram_run]
  have hr := dtReadP_run CP ws lens G0 i s r legP legOf hleg L x hl hb (k, e)
  simp only [dtFcP, ifProgram_run, isNatProgram_run, evTagP_run, Program.comp_run, projectSecond_run,
    entProgram_run, addP_run, hw, optionGetD_run, hr, natProgram_run]
  cases e with
  | xpost p inv =>
      simp only [Ev.fields, decide_true, ite_true, dtFc]
      rw [dtRefsP_xpost CP ws lens G0 L x hl k p inv]; omega
  | rd kk p d =>
      simp only [Ev.fields, dtFc, dtReadAt]
      cases sDetRead Cat (ws.run x) (legOf (r.run x)) (i.run x) (s.run x) kk d p (dtJAt 2 (L.run x) k)
        (dtGAt Cat (ws.run x) (G0.run x) (L.run x) k) <;> simp [tdOf]
  | _ => simp [Ev.fields, dtFc]

theorem dtFcL_run (hb : Backward (ws.run x)) :
    (dtFcL CP ws lens G0 i s r legP legOf hleg L).run x =
      (dtIxs (L.run x) 0).map (dtFc Cat (ws.run x) (legOf (r.run x)) (i.run x) (s.run x) (G0.run x) 2 (L.run x)) := by
  simp only [dtFcL, mapWithProgram_run, enumProgram_run, enum_eq_dtIxs]
  exact List.map_congr_left fun q _ => dtFcP_run CP ws lens G0 i s r legP legOf hleg L x hl hb q

theorem dtFrontP_run (hb : Backward (ws.run x)) (q : ℕ × Ev) :
    (dtFrontP CP ws lens G0 i s r legP legOf hleg L).run (q, x) =
      dtFrontAt Cat (ws.run x) (legOf (r.run x)) (i.run x) (s.run x) (G0.run x) 2 (L.run x) q.1 := by
  simp only [dtFrontP, dtBlkSum, dtBlkN, sumP_run, takeP_run, dropP_run, subP_run, addP_run, natProgram_run,
    inProgram_run, dtFcL_run CP ws lens G0 i s r legP legOf hleg L x hl hb, dtCloseY_run L x q, dtFrontAt, dtBlk]
  rw [← List.map_drop, ← List.map_take, dtIxs_drop, dtIxs_take]
  simp only [Program.comp_run, projectFirst_run, entProgram_run, Nat.zero_add]

end Runs

section Runs2

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
  (ws : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
  (G0 : Program I (List ℕ) eI LNB) (i : Program I ℕ eI NB) (s : Program I Bool eI BB)
  (r : Program I Record eI recordData)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  (L : Program I (List Ev) eI evsB) (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x)))
  (hb : Backward (ws.run x))

include hl hb

theorem dtCoreP_run (q : ℕ × Ev) :
    (dtCoreP CP ws lens G0 i s r legP legOf hleg L).run (q, x) =
      dtCoreE Cat (ws.run x) (legOf (r.run x)) (i.run x) (s.run x) (G0.run x) 2 (L.run x) q := by
  obtain ⟨k, e⟩ := q
  have hf := dtFrontP_run CP ws lens G0 i s r legP legOf hleg L x hl hb (k, e)
  cases e with
  | xpost p inv =>
      simp only [dtCoreP, ifProgram_run, isNatProgram_run, evTagP_run, Program.comp_run, projectSecond_run,
        entProgram_run, Ev.fields, decide_true, ite_true, optionSome_run, projectFirst_run]
      rw [detWrapsTP_run _ _ _ _ _ _ _ (by simpa using hl), crossFlatP_run, inProgram_run,
        dtRefsP_xpost CP ws lens G0 L x hl k p inv]
      simp only [Program.fanout_run, constant_run, hf, List.append_nil, inProgram_run, dtCoreE]
  | swap =>
      simp only [dtCoreP, ifProgram_run, isNatProgram_run, evTagP_run, Program.comp_run, projectSecond_run,
        entProgram_run, Ev.fields, obindProgram_run, detDupP_run, inProgram_run, dtJP_run L x, dtCloseY_run L x,
        dtCoreE, dtDupAt]
      simp only [Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ite_false, decide_true, ite_true]
      cases Cat.occAt (ws.run x) (legOf (r.run x)) (i.run x) (dtJAt 2 (L.run x) (dtCloseOf (L.run x) k))
        (Cat.eqDup (s.run x)) [Cat.colourLetter (s.run x) false]
        [Cat.colourLetter (s.run x) false, Cat.colourLetter (s.run x) false] with
      | none => rfl
      | some dup =>
          simp only [Option.bind_some, Option.map_some, optionSome_run]
          rw [dtEqHeadP_run]
          simp only [inProgram_run, entProgram_run, hf]
  | rd kk p d =>
      simp only [dtCoreP, ifProgram_run, isNatProgram_run, evTagP_run, Program.comp_run, projectSecond_run,
        entProgram_run, Ev.fields, obindProgram_run, dtReadP_run CP ws lens G0 i s r legP legOf hleg L x hl hb,
        dtCoreE, dtReadAt]
      simp only [Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ite_false, decide_true, ite_true]
      cases sDetRead Cat (ws.run x) (legOf (r.run x)) (i.run x) (s.run x) kk d p (dtJAt 2 (L.run x) k)
        (dtGAt Cat (ws.run x) (G0.run x) (L.run x) k) <;> simp [tdOf]
  | _ => simp [dtCoreP, ifProgram_run, Ev.fields, dtCoreE, constant_run]

omit hl hb in
theorem dtBndP_run (q : ℕ × Ev) : (dtBndP L).run (q, x) = dtBnd (L.run x) q := by
  obtain ⟨k, e⟩ := q
  simp only [dtBndP, andP_run, notP_run, isNatProgram_run, evOpenP_run, evCloseP_run, getDP_run, subP_run,
    natProgram_run, inProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, dtBnd]
  cases k <;> simp

theorem dtEmitP_run (q : ℕ × Ev) :
    (dtEmitP CP ws lens G0 i s r legP legOf hleg L).run (q, x) =
      dtEmit Cat (ws.run x) (legOf (r.run x)) (i.run x) (s.run x) (G0.run x) 2 (L.run x) q := by
  simp only [dtEmitP, ifProgram_run, dtBndP_run L x, obindProgram_run, dtCoreP_run CP ws lens G0 i s r legP legOf hleg
    L x hl hb, dtEmit]
  cases dtBnd (L.run x) q <;>
    cases dtCoreE Cat (ws.run x) (legOf (r.run x)) (i.run x) (s.run x) (G0.run x) 2 (L.run x) q <;>
    simp [consP_run, constant_run]

/-- **The program gives the disc of the subtree, its front and its counter.** -/
theorem detEvalP_run (t : RTree) (hL : L.run x = rEvs t) :
    (detEvalP CP ws lens G0 i s r legP legOf hleg L).run x =
      (sDetTree Cat (ws.run x) (legOf (r.run x)) (i.run x) (s.run x) t 2 (G0.run x)).map
        fun v => (tdOf Cat (ws.run x) v.1, v.2) := by
  rw [← detToks_eq Cat (ws.run x) (legOf (r.run x)) (i.run x) (s.run x) (G0.run x) 2 t]
  simp only [detEvalP, obindProgram_run, dtOptCatP_run, mapWithProgram_run, enumProgram_run, enum_eq_dtIxs]
  have he : ((dtIxs (L.run x) 0).map fun q => (dtEmitP CP ws lens G0 i s r legP legOf hleg L).run (q, x)) =
      (dtIxs (L.run x) 0).map (dtEmit Cat (ws.run x) (legOf (r.run x)) (i.run x) (s.run x) (G0.run x) 2 (L.run x)) :=
    List.map_congr_left fun q _ => dtEmitP_run CP ws lens G0 i s r legP legOf hleg L x hl hb q
  rw [he, hL]
  cases dtOptCat ((dtIxs (rEvs t) 0).map (dtEmit Cat (ws.run x) (legOf (r.run x)) (i.run x) (s.run x) (G0.run x) 2
      (rEvs t))) with
  | none => rfl
  | some toks =>
      simp only [Option.bind_some, Option.map_some, Program.comp_run, optionSome_run, Program.fanout_run,
        entProgram_run, inProgram_run, sumP_run, addP_run, natProgram_run,
        dtFcL_run CP ws lens G0 i s r legP legOf hleg L x hl hb, dtCostL_run L x, hL, dtCostS]

end Runs2

end SymPlGH.Paper.Section14Record
