module

public import SymPlGH.Even.Direct.LegWindow

/-!
# The free legs of the route as a program

Lemmas 14.23 and 14.34. The
free legs at which strands start are listed from the coupons of the owner recipes: for each coupon, the ends of the
letters at the places below a fixed bound of its two words and the current argument of a transport (`legCands`), kept
when the end has no partner through a join (a marked band of the band system of its recipe), is no end of the target,
lies off the rails and its letter points into the letter there (`legTest`), each with the representative of its
strand (`legsRP`, `legsRP_run`). At the route the list holds exactly the free legs (`legsRP_route`), by the window of
the free legs (`legStart_window`), and at each of them the letter and the start read from its representative are those
of the decorated replay.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

/-- **The numbers of a list of blocks** are the numbers inside one of its blocks. -/
theorem mem_blockCoords_iff (bs : List (ℕ × ℕ × Bool)) (c : ℕ) :
    c ∈ blockCoords bs ↔ ∃ b ∈ bs, b.1 ≤ c ∧ c < b.1 + b.2.1 := by
  unfold blockCoords
  rw [List.mem_flatMap]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  split_ifs <;> simp [List.mem_range'_1]

/-- **The letter of a recipe word read off the drawing** is the letter of the word program. -/
theorem drawing_letter (p : MacroState) {w : ℕ} (hw : w < p.1.1.length) (j : ℕ) :
    (((((drawingProg p).word w)[j]?).map DecoLetter.erase).getD ((0, false), (0, 0))).1 =
      Expr.letterOf p.1.1 (w, j) := by
  have h := word_eraseDecorated (drawingProg p) w
  have hm := drawingProg_word_min p w
  rw [Nat.min_eq_left hw.le] at hm
  rw [hm] at h
  unfold Expr.letterOf
  rw [List.getD_eq_getElem?_getD, ← h, List.getElem?_map]
  cases ((drawingProg p).word w)[j]? <;> rfl

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {r : SymPlGH.Record.Direct.Expr}

/-- **An end without a partner is a free number of the band system of its recipe.** -/
theorem stateCoord_mem_freeCoords_iff (TP : TablePieces listOne tsrc) (hr : r.CircleTyped ws listOne tsrc)
    {e : (ℕ × ℕ) × Bool} (he : e.1 ∈ positions ws r) :
    stateCoord ws (fun _ => false) r (e, false) ∈ freeCoords ws TP r ↔ joinPartner ws listOne tsrc r e = none := by
  rw [mem_freeCoords TP hr]
  constructor
  · rintro ⟨e', he', hj, hc⟩
    have := stateCoord_inj (ws := ws) (rail := fun _ => false) (r := r) (s := (e, false)) (s' := (e', false))
      (by rw [retained_noRail]; exact he) (by rw [retained_noRail]; exact he') hc
    cases this
    exact hj
  · exact fun hj => ⟨e, he, hj, rfl⟩

/-- **An end of the target is a number of an end of the target.** -/
theorem stateCoord_mem_tgtEndCoords_iff {e : (ℕ × ℕ) × Bool} (he : e.1 ∈ positions ws r) :
    stateCoord ws (fun _ => false) r (e, false) ∈ tgtEndCoords ws r ↔ e ∈ tgtEnds ws r := by
  unfold tgtEndCoords
  constructor
  · intro h
    obtain ⟨e', he', hc⟩ := List.mem_map.mp h
    have := stateCoord_inj (ws := ws) (rail := fun _ => false) (r := r) (s := (e', false)) (s' := (e, false))
      (by rw [retained_noRail]; exact mem_positions_of_tgtEnds ws he') (by rw [retained_noRail]; exact he) hc
    cases this
    exact he'
  · exact fun h => List.mem_map_of_mem h

end Expr

namespace StrandProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB SlB vertB tableB WPB ifProgram ifProgram_run eqP ltP leP andP andP_run LabB
  decoLetterAtProgram decoLetterAtProgram_run drawingProgProgram drawingProgProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run flatMapWithProgram
  flatMapWithProgram_run filterWithProgram filterWithProgram_run lengthProgram lengthProgram_run wordLensProgram wordLensProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run singleProgram singleProgram_run appP
  appP_run)

section Generic

variable {I : Type} {eI : BitEncoding I}

/-- **Whether a number lies in a list of blocks** as a program. -/
def inBlocksProgram (c : Program I ℕ eI NB) (bs : Program I (List (ℕ × ℕ × Bool)) eI (listBitEncoding SlB)) :
    Program I Bool eI BB :=
  let E := prodBitEncoding SlB eI
  let st : Program _ ℕ E NB := (projectFirst NB _).comp (entProgram SlB)
  let ln : Program _ ℕ E NB := (projectFirst NB BB).comp ((projectSecond NB _).comp (entProgram SlB))
  ltP (natProgram 0) (lengthProgram (filterWithProgram bs (andP (leP st (inProgram c)) (ltP (inProgram c) (addP st ln)))))

/-- Running the program `inBlocksProgram c bs` on `i` returns `decide (c.run i ∈ blockCoords (bs.run i))`. -/
theorem inBlocksProgram_run (c : Program I ℕ eI NB) (bs : Program I (List (ℕ × ℕ × Bool)) eI (listBitEncoding SlB))
    (i : I) : (inBlocksProgram c bs).run i = decide (c.run i ∈ blockCoords (bs.run i)) := by
  simp only [inBlocksProgram, ltP, leP, Program.comp_run, Program.fanout_run, natProgram_run, lengthProgram_run, filterWithProgram_run,
    andP_run, lessThan_run, CompileProg.notP_run, addP_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.length_pos_iff_exists_mem, List.mem_filter, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt, mem_blockCoords_iff]

end Generic

/-- The input of the tests at a candidate end: the end and the state. -/
abbrev CandIn := ((ℕ × ℕ) × Bool) × MacroState

/-- The bit encoding of the candidate input. -/
abbrev candInB : BitEncoding CandIn := prodBitEncoding CutGraph.EndB macroStateBits

/-- The state and the letter of a candidate end. -/
def candKin : Program CandIn KIn candInB KInB :=
  (projectSecond CutGraph.EndB macroStateBits).fanout
    ((projectFirst (prodBitEncoding NB NB) BB).comp (projectFirst _ _))

/-- Running the program `candKin` on `(e, p)` returns `(p, e.1)`. -/
@[simp] theorem candKin_run (e : (ℕ × ℕ) × Bool) (p : MacroState) : candKin.run (e, p) = (p, e.1) := rfl

variable (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
  (listBitEncoding JoinProg.PieceB)) (listOneP : Program ℕ Bool NB BB) (argP : Program ℕ Bool NB BB)
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)

/-- **The number of the first end of a candidate** in the band system of its recipe. -/
def candCoordProgram : Program CandIn ℕ candInB NB := endCoordProgram (ctxP.comp candKin) (projectFirst _ _) false

/-- **The letter of a candidate end**, read off the drawing. -/
def candLetterProgram : Program CandIn Letter candInB PB :=
  (projectFirst PB _).comp ((optionGetD LabB ((0, false), (0, 0))).comp (decoLetterAtProgram.comp
    ((drawingProgProgram.comp (projectSecond _ _)).fanout ((projectFirst (prodBitEncoding NB NB) BB).comp
      (projectFirst _ _)))))

/-- **The test of a free leg at which a strand starts**: the end has no partner through a join, is no end of the
target, lies off the rails, and its letter points into the letter there. -/
def legTestProgram : Program CandIn Bool candInB BB :=
  let free : Program CandIn Bool candInB BB :=
    inBlocksProgram (candCoordProgram) (markedBlocksProgram.comp ((bandsP piecesP listOneP).comp candKin))
  let tgt : Program CandIn Bool candInB BB := inBlocksProgram (candCoordProgram) (tcbProgram.comp candKin)
  let rl : Program CandIn Bool candInB BB := railP.comp candLetterProgram
  let dir : Program CandIn Bool candInB BB := (ownerDirProgram piecesP listOneP argP).comp candKin
  let b : Program CandIn Bool candInB BB := (projectSecond _ BB).comp (projectFirst _ _)
  andP (andP (andP free (CompileProg.notP tgt)) (CompileProg.notP rl)) (ifProgram b (CompileProg.notP dir) dir)

/-- **The free leg at a candidate end with the representative of its strand**, if the end passes the test. -/
def legOutProgram : Program CandIn (List (CutGraph.CEnd × CutGraph.StartRep)) candInB CutGraph.cERLB :=
  ifProgram (legTestProgram piecesP listOneP argP railP)
    (singleProgram ((CutGraph.ownEndProgram ((projectFirst (prodBitEncoding NB NB) BB).comp (projectFirst _ _))
      ((projectSecond _ BB).comp (projectFirst _ _))).fanout ((repOfProgram piecesP listOneP).comp candKin)))
    (constant _ _ [])

/-- The input of the candidates of a coupon: the coupon and the state. -/
abbrev CoupIn := (ℕ × ℕ × ℕ) × MacroState

/-- The bit encoding of the coupon input. -/
abbrev coupInB : BitEncoding CoupIn := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)) macroStateBits

/-- **The candidate ends of a word of a coupon at the places below `K`**, read in the orientation `b`. -/
def windowP (K : ℕ) (w : Program CoupIn ℕ coupInB NB) (b : Bool) :
    Program CoupIn (List ((ℕ × ℕ) × Bool)) coupInB (listBitEncoding CutGraph.EndB) :=
  let n : Program CoupIn ℕ coupInB NB :=
    getDP w (wordLensProgram.comp ((projectFirst WPB _).comp ((projectFirst _ _).comp (projectSecond _ _)))) 0
  mapWithProgram (filterWithProgram (constant _ (listBitEncoding NB) (List.range K)) (ltP (entProgram NB) (inProgram n)))
    (((inProgram w).fanout (entProgram NB)).fanout (constant _ BB b))

/-- **The candidate ends of a coupon**: both ends of the letters at the places below `K` of its two words, and the
current argument of a transport with a longer input word. -/
def legCandsProgram (K TL : ℕ) : Program CoupIn (List ((ℕ × ℕ) × Bool)) coupInB (listBitEncoding CutGraph.EndB) :=
  let l : Program CoupIn ℕ coupInB NB := (projectFirst NB _).comp (projectFirst _ _)
  let s : Program CoupIn ℕ coupInB NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let t : Program CoupIn ℕ coupInB NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let ns : Program CoupIn ℕ coupInB NB :=
    getDP s (wordLensProgram.comp ((projectFirst WPB _).comp ((projectFirst _ _).comp (projectSecond _ _)))) 0
  appP (appP (appP (appP (windowP K t false) (windowP K t true)) (windowP K s false)) (windowP K s true))
    (ifProgram (andP (eqP l (natProgram TL)) (ltP (natProgram K) ns))
      (singleProgram ((s.fanout (subP ns (natProgram 1))).fanout (constant _ BB true))) (constant _ _ []))

/-- **The candidate ends of a coupon** (`legCandsProgram`). -/
def legCands (K TL : ℕ) (p : MacroState) (c : ℕ × ℕ × ℕ) : List ((ℕ × ℕ) × Bool) :=
  ((List.range K).filter fun j => decide (j < (p.1.1.word c.2.2).length)).map (fun j => ((c.2.2, j), false)) ++
    ((List.range K).filter fun j => decide (j < (p.1.1.word c.2.2).length)).map (fun j => ((c.2.2, j), true)) ++
    ((List.range K).filter fun j => decide (j < (p.1.1.word c.2.1).length)).map (fun j => ((c.2.1, j), false)) ++
    ((List.range K).filter fun j => decide (j < (p.1.1.word c.2.1).length)).map (fun j => ((c.2.1, j), true)) ++
    (if c.1 = TL ∧ K < (p.1.1.word c.2.1).length then [((c.2.1, (p.1.1.word c.2.1).length - 1), true)] else [])

/-- Running the window program returns the positions of the word in the window. -/
theorem windowP_run (K : ℕ) (w : Program CoupIn ℕ coupInB NB) (b : Bool) (c : ℕ × ℕ × ℕ) (p : MacroState) :
    (windowP K w b).run (c, p) = ((List.range K).filter fun j => decide (j < (p.1.1.word (w.run (c, p))).length)).map
      (fun j => ((w.run (c, p), j), b)) := by
  simp only [windowP, mapWithProgram_run, filterWithProgram_run, constant_run, ltP, Program.comp_run, Program.fanout_run,
    lessThan_run, entProgram_run, inProgram_run, getDP_run, wordLensProgram_run, projectFirst_run, projectSecond_run,
    ← CoreProg.word_length]

/-- Running the program `legCandsProgram K TL` on `(c, p)` returns `legCands K TL p c`. -/
theorem legCandsProgram_run (K TL : ℕ) (c : ℕ × ℕ × ℕ) (p : MacroState) :
    (legCandsProgram K TL).run (c, p) = legCands K TL p c := by
  simp only [legCandsProgram, appP_run, windowP_run, Program.comp_run, projectFirst_run, projectSecond_run, ifProgram_run,
    andP_run, eqP, equal_run, ltP, lessThan_run, Program.fanout_run, natProgram_run, singleProgram_run, subP_run, constant_run,
    getDP_run, wordLensProgram_run, ← CoreProg.word_length]
  unfold legCands
  congr 1
  by_cases h : c.1 = TL ∧ K < (p.1.1.word c.2.1).length
  · simp [h]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, h, ↓reduceIte]

/-- **The free legs at which strands start, with the representatives of their strands** as a program: over the coupons
of the owner recipes, the candidate ends passing the test. -/
def legsRP (K TL : ℕ) : Program MacroState (List (CutGraph.CEnd × CutGraph.StartRep)) macroStateBits CutGraph.cERLB :=
  let verts : Program MacroState (List MacroVertex) macroStateBits (listBitEncoding vertB) :=
    (projectSecond tableB _).comp ((projectSecond _ _).comp (projectFirst _ _))
  let V := prodBitEncoding vertB macroStateBits
  let trips : Program (MacroVertex × MacroState) (List (ℕ × ℕ × ℕ)) V
      (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))) := triplesP (CutGraph.recipeOfProgram (entProgram vertB))
  let C3 := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)) V
  let cands : Program ((ℕ × ℕ × ℕ) × (MacroVertex × MacroState)) (List ((ℕ × ℕ) × Bool)) C3
      (listBitEncoding CutGraph.EndB) :=
    (legCandsProgram K TL).comp ((entProgram _).fanout (inProgram (projectSecond vertB macroStateBits)))
  let C4 := prodBitEncoding CutGraph.EndB C3
  let out : Program (((ℕ × ℕ) × Bool) × ((ℕ × ℕ × ℕ) × (MacroVertex × MacroState)))
      (List (CutGraph.CEnd × CutGraph.StartRep)) C4 CutGraph.cERLB :=
    (legOutProgram piecesP listOneP argP railP).comp ((entProgram _).fanout (inProgram (inProgram (projectSecond vertB macroStateBits))))
  flatMapWithProgram verts (flatMapWithProgram trips (flatMapWithProgram cands out))

end StrandProg

end SymPlGH.Record.Direct
