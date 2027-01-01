module

public import SymPlGH.Even.Direct.Cut.CutReadsP3

/-!
# The segments of the ports, the keys, the inputs and the carried members as programs

See Lemmas 14.34 and 14.37. The segments of the exposed ends of a port come from the table of the vertices: the
runs of the port cut at the blocks of the owners, each with the end bit at its first coordinate read off the vertex
whose block contains it (`blockOfProgram`, `bitOfProgram`, `portSegsProgram`). The segments at the origins of the keys
(`originSegsProgram`), at the keys (`keysProgram`) and at the inputs (`inputsProgram`) follow; the members of the carried positions are
read at the coordinates of their ends token by token (`memberAtProgram`, `carriedP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands SymPlGH.Evaluation.Odd.Record
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB WPB ifProgram ifProgram_run andP andP_run optCase optCase_run kindProgram
  WInfo winfo windowsOf WIB wIsB)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run flatMapWithProgram
  flatMapWithProgram_run filterWithProgram filterWithProgram_run enumProgram enumProgram_run sumNP sumNP_run lookupDP lookupDP_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run ltP ltP_run leP leP_run
  singleProgram singleProgram_run consP consP_run appP appP_run isNatProgram isNatProgram_run notP notP_run)
open SymPlGH.Record.Direct.JoinProg (jCtxB runB runSt runSt_run runLen runLen_run runRev runRev_run)

/-! ## The segments of the exposed ends of a port -/

section Ports

variable {L : ExactFieldPresentation} {R : RecordDatum L} {I : Type} {eI : BitEncoding I}

/-- The first coordinate of a run, read from its first end (`runAt a 0`). -/
def runFirstProgram (a : Program I Run eI runB) : Program I ℕ eI NB :=
  ifProgram (runRev a) (subP (addP (runSt a) (runLen a)) (natProgram 1)) (runSt a)

/-- Running the program `runFirstProgram a` on `i` returns `runAt (a.run i) 0`. -/
@[simp] theorem runFirstProgram_run (a : Program I Run eI runB) (i : I) : (runFirstProgram a).run i = runAt (a.run i) 0 := by
  simp only [runFirstProgram, ifProgram_run, runRev_run, subP_run, addP_run, runSt_run, runLen_run, natProgram_run, runAt]
  cases (a.run i).2.2 <;> simp

/-- **The vertex whose block contains a coordinate as a program** (`blockOfC`). -/
def blockOfProgram (y : Program I ℕ eI NB) (z : Program I RCx eI rCxB) : Program I (Option ℕ) eI (optionBitEncoding NB) :=
  let u : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB := entProgram NB
  let sizes := inProgram (zSizes z)
  let pred : Program (ℕ × I) Bool (prodBitEncoding NB eI) BB :=
    andP (leP (sumTakeProgram u sizes) (inProgram y)) (ltP (inProgram y) (addP (sumTakeProgram u sizes) (getDP u sizes 0)))
  let range : Program I (List ℕ) eI (listBitEncoding NB) := mapWithProgram (enumProgram (xVerts (zX z))) (fstK (entProgram _))
  (selectOptionalFramedList NB).comp ((natProgram 0).fanout (filterWithProgram range pred))

/-- **The end bit at a coordinate as a program** (`bitOfC`). -/
def bitOfProgram (y : Program I ℕ eI NB) (z : Program I RCx eI rCxB) : Program I Bool eI BB :=
  optCase (blockOfProgram y z) 0 (bitTP (fstK (getDP (entProgram NB) (inProgram (zVt z)) dVRec)) (inProgram y)) (constant _ BB true)

/-- **The segments of the exposed ends of a port as a program**, each run read forwards or backwards
(`portSegsFC`). -/
def portSegsProgram (fl : Bool) (q : Program I (ℕ × Bool) eI PB) (d : Program I Bool eI BB)
    (g : Program I AccTerm eI accTermBits) (z : Program I RCx eI rCxB) :
    Program I (List (ReadSeg R)) eI (listBitEncoding (readSegBits R)) :=
  let J := prodBitEncoding (prodBitEncoding NB NB) eI
  let vk : Program ((ℕ × ℕ) × I) (ℕ × ℕ) J (prodBitEncoding NB NB) := entProgram _
  let vt := inProgram (eA := prodBitEncoding NB NB) (zVt z)
  let runs : Program ((ℕ × ℕ) × I) (List Run) J runsB := getDP (sndK vk) (fstK (sndK (getDP (fstK vk) vt dVRec))) []
  let bbs : Program ((ℕ × ℕ) × I) (List ℕ) J (listBitEncoding NB) :=
    flatMapWithProgram vt (sndK (sndK (sndK (sndK (entProgram vRecB)))))
  let a : Program (Run × ((ℕ × ℕ) × I)) Run (prodBitEncoding runB J) runB := entProgram runB
  let rv := runRev a
  let seg : Program (Run × ((ℕ × ℕ) × I)) (ReadSeg R) (prodBitEncoding runB J) (readSegBits R) :=
    mkRunSegProgram (addP (inProgram (inProgram (sumNP (zSizes z)))) (runSt a)) (runLen a) (if fl then notP rv else rv)
      (beqBP (inProgram (inProgram d)) (bitOfProgram (runFirstProgram a) (inProgram (inProgram z)))) (inProgram (inProgram g))
  optCase (portVertexProgram (xVerts (zX z)) q) (0, 0) (mapWithProgram (refineRunsProgram.comp (runs.fanout bbs)) seg)
    (constant _ _ [])

variable {rail : Letter → Bool} (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {TP : TablePieces listOne tsrc}
  (z : Program I RCx eI rCxB) (i : I) (x : CSIn) (cl : List ℕ × List ℕ) (wct : List (ℕ × ℕ))
  (wins : List (ℕ × ℕ) × List WInfo)

/-- Running the block program returns the block of the end. -/
theorem blockOfProgram_run (y : Program I ℕ eI NB) (vt : List VRec)
    (hz : z.run i = ((vt, ((sizesC railP.run x.1, cl), x)), (wct, wins))) :
    (blockOfProgram y z).run i = blockOfC railP.run x.1 (y.run i) := by
  simp only [blockOfProgram, Program.comp_run, Program.fanout_run, natProgram_run, selectOptionalFramedList_run, filterWithProgram_run,
    mapWithProgram_run, enumProgram_run, xVerts_run, zX_run, hz, fstK_run, entProgram_run, andP_run, leP_run, sumTakeProgram_run, inProgram_run,
    zSizes_run, ltP_run, addP_run, getDP_run, ← List.head?_eq_getElem?]
  unfold blockOfC
  rw [← head?_filter, mapIdx_pair_eq_range _ (.inl 0, []), List.map_map]
  congr 1
  simp only [Function.comp_def, List.map_id', voffC]
  exact List.filter_congr fun u _ => by simp

/-- Running the bit program returns the bit of the end. -/
theorem bitOfProgram_run (y : Program I ℕ eI NB)
    (hz : z.run i = (((List.range x.1.1.2.2.length).map (vrecC railP.run x.1 TP x.2.1 x.2.2.1),
      ((sizesC railP.run x.1, cl), x)), (wct, wins))) :
    (bitOfProgram y z).run i = bitOfC railP.run x.1 (y.run i) := by
  unfold bitOfProgram bitOfC
  rw [optCase_run, blockOfProgram_run railP z i x cl wct wins y _ hz]
  cases hb : blockOfC railP.run x.1 (y.run i) with
  | none => rfl
  | some u =>
      have hu : u < x.1.1.2.2.length := List.mem_range.mp (List.mem_of_find?_eq_some hb)
      simp only [bitTP_run, fstK_run, getDP_run, entProgram_run, inProgram_run, zVt_run, hz, vrecs_getD hu, vrecC_bit]

/-- Running the port segments program returns the segments of the port. -/
theorem portSegsProgram_run (fl : Bool) (q : Program I (ℕ × Bool) eI PB) (d : Program I Bool eI BB)
    (g : Program I AccTerm eI accTermBits)
    (hz : z.run i = (((List.range x.1.1.2.2.length).map (vrecC railP.run x.1 TP x.2.1 x.2.2.1),
      ((sizesC railP.run x.1, cl), x)), (wct, wins))) :
    (portSegsProgram (R := R) fl q d g z).run i = portSegsFC railP.run x.1 fl (q.run i) (d.run i) (g.run i) := by
  unfold portSegsProgram
  rw [optCase_run, portVertexProgram_run (xVerts (zX z)) q x.1 i (by simp [hz])]
  unfold portSegsFC
  cases hpv : portVertex x.1 (q.run i) with
  | none => rfl
  | some vk =>
      obtain ⟨hv, hk, -⟩ := portVertex_spec hpv
      simp only [mapWithProgram_run, Program.comp_run, Program.fanout_run, refineRunsProgram_run, getDP_run, fstK_run, sndK_run,
        entProgram_run, inProgram_run, zVt_run, hz, vrecs_getD hv, flatMapWithProgram_run]
      rw [vrecC_runs _ _ hk, vrecs_blockBounds]
      refine List.map_congr_left fun a _ => ?_
      have hb := bitOfProgram_run railP (TP := TP) (inProgram (eA := runB) (inProgram (eA := prodBitEncoding NB NB) z)) (a, (vk, i))
        x cl wct wins
        (runFirstProgram (entProgram runB)) (by simp only [inProgram_run, hz])
      simp only [mkRunSegProgram_run, addP_run, inProgram_run, sumNP_run, zSizes_run, hz, runSt_run, runLen_run, beqBP_run, hb,
        runFirstProgram_run, entProgram_run, totalC]
      cases fl <;> simp [runRev_run]

end Ports

/-! ## The segments at the origins, the keys and the inputs -/

section Keys

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (listOneP : Program ℕ Bool NB BB)
  (kdP : Program ℕ ℕ NB NB) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)
  {I : Type} {eI : BitEncoding I}

/-- **The segments at the origin of a key as a program**, input `(key, input)` (`originSegsC`). -/
def originSegsProgram (z : Program I RCx eI rCxB) :
    Program ((ℕ × KeyOrigin) × I) (List (ReadSeg R)) (prodBitEncoding keyBits eI) (listBitEncoding (readSegBits R)) :=
  let code := keyCodeEP (eI := eI)
  let tag := fstK code
  let q₀ := fstK (sndK code)
  let P₀ := fstK (sndK (sndK code))
  let q₁ := fstK (sndK (sndK (sndK code)))
  let P₁ := sndK (sndK (sndK (sndK code)))
  let z' := inProgram (eA := keyBits) z
  ifProgram (isNatProgram tag 0) (wordSegsProgram railP listOneP kdP tl xt bw K (fstK q₀) (fstK q₁) z')
    (ifProgram (isNatProgram tag 3)
      (appP (portSegsProgram false q₀ (constant _ BB false) P₀ z') (portSegsProgram false q₁ (constant _ BB false) P₁ z'))
      (appP (revProgram (portSegsProgram true q₀ (constant _ BB true) P₀ z')) (portSegsProgram false q₀ (constant _ BB false) P₀ z')))

/-- **The segments at the keys as a program** (`originSegsC` at every key). -/
def keysProgram (z : Program I RCx eI rCxB) : Program I (List (ℕ × List (ReadSeg R))) eI (kSB R) :=
  mapWithProgram (xKeys (zX z)) ((fstK (entProgram keyBits)).fanout (originSegsProgram railP listOneP kdP tl xt bw K z))

/-- The code of an origin computed from the input (the same bits). -/
def originCodeProgram (o : Program I KeyOrigin eI keyOriginBits) :
    Program I (ℕ × (ℕ × Bool) × AccTerm × (ℕ × Bool) × AccTerm) eI keyCodeBits :=
  Program.ofEncodedWord keyCodeBits ((encodeAsBits keyOriginBits).comp o) (fun i => (o.run i).code) fun _ => rfl

/-- Running the program `originCodeProgram o` on `i` returns `(o.run i).code`. -/
@[simp] theorem originCodeProgram_run (o : Program I KeyOrigin eI keyOriginBits) (i : I) :
    (originCodeProgram o).run i = (o.run i).code := rfl

/-- **The segment at the input of an origin as a program** (`inputSegOfC`). -/
def inputSegOfProgram (o : Program I KeyOrigin eI keyOriginBits) (z : Program I RCx eI rCxB) :
    Program I (Option (ReadSeg R)) eI (optionBitEncoding (readSegBits R)) :=
  let code := originCodeProgram o
  ifProgram (isNatProgram (fstK code) 0)
    (wordInSegProgram railP listOneP tl (fstK (fstK (sndK code))) (fstK (fstK (sndK (sndK (sndK code))))) z)
    (constant _ _ none)

/-- **The segments at the inputs as a program**: at every key of the list, the segment at the input of its
origin. -/
def inputsProgram (ins : Program I (List ℕ) eI (listBitEncoding NB)) (z : Program I RCx eI rCxB) :
    Program I (List (ℕ × ReadSeg R)) eI (listBitEncoding (prodBitEncoding NB (readSegBits R))) :=
  let k : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB := entProgram NB
  let found : Program (ℕ × I) (Option KeyOrigin) (prodBitEncoding NB eI) (optionBitEncoding keyOriginBits) :=
    lookupGP k (inProgram (xKeys (zX z)))
  let seg : Program (ℕ × I) (ReadSeg R) (prodBitEncoding NB eI) (readSegBits R) :=
    optCase found (.word 0 0) ((optionGetD (readSegBits R) (.run 0 0 false false .one)).comp
      (inputSegOfProgram railP listOneP tl (entProgram keyOriginBits) (inProgram (inProgram z)))) (constant _ _ (.run 0 0 false false .one))
  mapWithProgram ins (k.fanout seg)

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {TP : TablePieces listOne tsrc}
  (z : Program I RCx eI rCxB) (i : I) (x : CSIn) (cl : List ℕ × List ℕ) (wct iwt : List (ℕ × ℕ))

/-- Running the origin segments program returns the origin segments of the key. -/
theorem originSegsProgram_run (t : ℕ × KeyOrigin)
    (hz : z.run i = (((List.range x.1.1.2.2.length).map (vrecC railP.run x.1 TP x.2.1 x.2.2.1),
      ((sizesC railP.run x.1, cl), x)), (wct, (iwt, windowsOf bw x.1.1.1)))) :
    (originSegsProgram railP listOneP kdP tl xt bw K z).run (t, i) =
      originSegsC railP.run x.1 listOneP.run kdP.run tl xt bw K wct iwt t.2 := by
  have hz' : (inProgram (eA := keyBits) (eI := eI) (eX := rCxB) z).run (t, i) = z.run i := rfl
  obtain ⟨off, o⟩ := t
  cases o with
  | word v k =>
      simp only [originSegsProgram, ifProgram_run, isNatProgram_run, fstK_run, keyCodeEP_run, KeyOrigin.code, decide_true,
        ↓reduceIte]
      rw [wordSegsProgram_run railP listOneP kdP tl xt bw K _ _ x cl _ wct iwt _ _ (hz'.trans hz)]
      rfl
  | rotCup q P =>
      simp only [originSegsProgram, ifProgram_run, isNatProgram_run, fstK_run, keyCodeEP_run, KeyOrigin.code,
        show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 3 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, appP_run,
        revProgram_run]
      rw [portSegsProgram_run railP _ _ x cl wct _ true _ _ _ (hz'.trans hz),
        portSegsProgram_run railP _ _ x cl wct _ false _ _ _ (hz'.trans hz)]
      simp only [originSegsC, portOriginSegsC, revSegs_portSegsC, portSegsFC_false, fstK_run, sndK_run,
        keyCodeEP_run, KeyOrigin.code, constant_run]
  | rotCap q P =>
      simp only [originSegsProgram, ifProgram_run, isNatProgram_run, fstK_run, keyCodeEP_run, KeyOrigin.code,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 3 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, appP_run,
        revProgram_run]
      rw [portSegsProgram_run railP _ _ x cl wct _ true _ _ _ (hz'.trans hz),
        portSegsProgram_run railP _ _ x cl wct _ false _ _ _ (hz'.trans hz)]
      simp only [originSegsC, portOriginSegsC, revSegs_portSegsC, portSegsFC_false, fstK_run, sndK_run,
        keyCodeEP_run, KeyOrigin.code, constant_run]
  | ribCap q₀ P₀ q₁ P₁ =>
      simp only [originSegsProgram, ifProgram_run, isNatProgram_run, fstK_run, keyCodeEP_run, KeyOrigin.code,
        show (3 : ℕ) ≠ 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true, appP_run]
      rw [portSegsProgram_run railP _ _ x cl wct _ false _ _ _ (hz'.trans hz),
        portSegsProgram_run railP _ _ x cl wct _ false _ _ _ (hz'.trans hz)]
      simp only [originSegsC, portOriginSegsC, portSegsFC_false, fstK_run, sndK_run, keyCodeEP_run, KeyOrigin.code,
        constant_run]

/-- Running the keys program returns the keys of the cut graph. -/
theorem keysProgram_run
    (hz : z.run i = (((List.range x.1.1.2.2.length).map (vrecC railP.run x.1 TP x.2.1 x.2.2.1),
      ((sizesC railP.run x.1, cl), x)), (wct, (iwt, windowsOf bw x.1.1.1)))) :
    (keysProgram railP listOneP kdP tl xt bw K z).run i =
      x.2.2.2.1.map fun t => (t.1, originSegsC railP.run x.1 listOneP.run kdP.run tl xt bw K wct iwt t.2) := by
  simp only [keysProgram, mapWithProgram_run, Program.fanout_run, fstK_run, entProgram_run, xKeys_run, zX_run, hz]
  refine List.map_congr_left fun t _ => ?_
  rw [originSegsProgram_run railP listOneP kdP tl xt bw K z i x cl wct iwt t hz]

/-- Running the input segment program returns the input segment of the key. -/
theorem inputSegOfProgram_run (o : Program I KeyOrigin eI keyOriginBits) (vt : List VRec)
    (hz : z.run i = ((vt, ((sizesC railP.run x.1, cl), x)), (wct, (iwt, windowsOf bw x.1.1.1)))) :
    (inputSegOfProgram (R := R) railP listOneP tl o z).run i =
      inputSegOfC railP.run x.1 listOneP.run tl wct iwt (o.run i) := by
  unfold inputSegOfProgram
  rw [ifProgram_run]
  cases ho : o.run i with
  | word v k =>
      simp only [isNatProgram_run, fstK_run, originCodeProgram_run, ho, KeyOrigin.code, decide_true, ↓reduceIte]
      rw [wordInSegProgram_run railP listOneP tl bw z i x cl vt wct iwt _ _ hz]
      simp only [fstK_run, sndK_run, originCodeProgram_run, ho, KeyOrigin.code]
  | rotCup q P => simp [isNatProgram_run, originCodeProgram_run, ho, KeyOrigin.code, inputSegOfC]
  | rotCap q P => simp [isNatProgram_run, originCodeProgram_run, ho, KeyOrigin.code, inputSegOfC]
  | ribCap q₀ P₀ q₁ P₁ => simp [isNatProgram_run, originCodeProgram_run, ho, KeyOrigin.code, inputSegOfC]

/-- Running the inputs program returns the inputs of the cut graph. -/
theorem inputsProgram_run (ins : Program I (List ℕ) eI (listBitEncoding NB)) (vt : List VRec)
    (hz : z.run i = ((vt, ((sizesC railP.run x.1, cl), x)), (wct, (iwt, windowsOf bw x.1.1.1)))) :
    (inputsProgram (R := R) railP listOneP tl ins z).run i =
      (ins.run i).map fun k => (k, ((x.2.2.2.1.lookup k).bind
        (inputSegOfC railP.run x.1 listOneP.run tl wct iwt)).getD (.run 0 0 false false .one)) := by
  simp only [inputsProgram, mapWithProgram_run, Program.fanout_run, entProgram_run]
  refine List.map_congr_left fun k _ => ?_
  rw [optCase_run]
  simp only [lookupGP_run, entProgram_run, inProgram_run, xKeys_run, zX_run, hz]
  cases x.2.2.2.1.lookup k with
  | none => rfl
  | some o =>
      simp only [Program.comp_run, optionGetD_run, Option.bind_some]
      rw [inputSegOfProgram_run railP listOneP tl bw (inProgram (inProgram z)) (o, (k, i)) x cl wct iwt (entProgram keyOriginBits) vt
        (by simp only [inProgram_run, hz])]
      rfl

end Keys

/-! ## The members of the carried positions -/

section Members

/-- **A member read at coordinates given by a function of its ends.** -/
def memberMapD (f : CEnd → ℕ) : MemberRead → MemberAt
  | .at e g => .coord (f e) g
  | .ratio t a b => .ratio (memberMapD f t) (memberMapD f a) (memberMapD f b)

/-- The token of a member read at coordinates from the token of the member read. -/
def memTokD (f : CEnd → ℕ) : Option (CEnd × AccTerm) → ℕ × ℕ × AccTerm
  | some eg => (0, f eg.1, eg.2)
  | none => (1, 0, .one)

/-- The tokens of a member mapped at its ends are the mapped tokens. -/
theorem tokens_memberMapD (f : CEnd → ℕ) : ∀ m : MemberRead, (memberMapD f m).tokens = m.tokens.map (memTokD f)
  | .at e g => rfl
  | .ratio t a b => by
      simp only [memberMapD, MemberAt.tokens, MemberRead.tokens, List.map_append, tokens_memberMapD f t,
        tokens_memberMapD f a, tokens_memberMapD f b]
      rfl

/-- Mapping a member to the coordinates of its ends is the member at its coordinates. -/
theorem memberMapD_eq (rail : Letter → Bool) (p : MacroState) :
    ∀ m : MemberRead, memberMapD (fun e => totalC rail p + endPosC rail p e) m = memberAtOfC rail p m
  | .at e g => rfl
  | .ratio t a b => by
      simp only [memberMapD, memberAtOfC, memberMapD_eq rail p t, memberMapD_eq rail p a, memberMapD_eq rail p b]

variable (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) {I : Type} {eI : BitEncoding I}

/-- The coordinate of an end as a program, input `(end, input)`. -/
def coordOfProgram (sb : Program I SB eI sBB) : Program (CEnd × I) ℕ (prodBitEncoding cEndBits eI) NB :=
  addP (inProgram (sumNP (fstK (fstK sb)))) (endPosCP railP (inProgram sb) (entProgram cEndBits))

/-- The token of a member read at coordinates as a program, input `(token, input)`. -/
def memTokProgram (sb : Program I SB eI sBB) :
    Program (Option (CEnd × AccTerm) × I) (ℕ × ℕ × AccTerm) (prodBitEncoding readTokBits eI) memTokBits :=
  let J := prodBitEncoding readTokBits eI
  let eg : Program ((CEnd × AccTerm) × (Option (CEnd × AccTerm) × I)) (CEnd × AccTerm)
    (prodBitEncoding (prodBitEncoding cEndBits accTermBits) J) _ := entProgram _
  let iI : Program ((CEnd × AccTerm) × (Option (CEnd × AccTerm) × I)) I
    (prodBitEncoding (prodBitEncoding cEndBits accTermBits) J) eI := sndK (projectSecond _ J)
  optCase (entProgram readTokBits) (.term 0 0 0, .one)
    ((natProgram 0).fanout (((coordOfProgram railP sb).comp ((fstK eg).fanout iI)).fanout (sndK eg)))
    (constant _ memTokBits (1, 0, .one))

/-- Running the program `memTokProgram railP sb` on `(tok, i)` returns `memTokD (fun e => (coordOfProgram railP
sb).run (e, i)) tok`. -/
theorem memTokProgram_run (sb : Program I SB eI sBB) (tok : Option (CEnd × AccTerm)) (i : I) :
    (memTokProgram railP sb).run (tok, i) = memTokD (fun e => (coordOfProgram railP sb).run (e, i)) tok := by
  unfold memTokProgram
  rw [optCase_run]
  cases tok with
  | none => rfl
  | some eg => rfl

/-- **A member read at the coordinates of its ends as a program.** -/
def memberAtProgram (sb : Program I SB eI sBB) (m : Program I MemberRead eI memberReadBits) :
    Program I MemberAt eI memberAtBits :=
  Program.ofEncodedWord memberAtBits ((encodeAsBits (listBitEncoding memTokBits)).comp
    (mapWithProgram (readToksProgram m) (memTokProgram railP sb)))
    (fun i => memberMapD (fun e => (coordOfProgram railP sb).run (e, i)) (m.run i)) fun i => by
      simp only [Program.comp_run, encodeAsBits_run, mapWithProgram_run]
      show _ = (listBitEncoding memTokBits).encode (memberMapD _ (m.run i)).tokens
      rw [tokens_memberMapD]
      congr 1
      exact List.map_congr_left fun tok _ => memTokProgram_run railP sb tok i

/-- Running the member program returns the member at its coordinates. -/
theorem memberAtProgram_run (sb : Program I SB eI sBB) (m : Program I MemberRead eI memberReadBits) (i : I) (x : CSIn)
    (hsb : sb.run i = ((sizesC railP.run x.1, (cntsS railP.run x.1, lensS x.1)), x)) :
    (memberAtProgram railP sb m).run i = memberAtOfC railP.run x.1 (m.run i) := by
  rw [← memberMapD_eq]
  show memberMapD _ (m.run i) = _
  congr 1
  funext e
  simp only [coordOfProgram, addP_run, inProgram_run, sumNP_run, fstK_run, hsb]
  rw [endPosCP_run railP (inProgram sb) (entProgram cEndBits) (e, i) x (by simp only [inProgram_run, hsb]), entProgram_run]
  rfl

/-- **The carried positions with their members read at coordinates as a program.** -/
def carriedP (sb : Program I SB eI sBB)
    (cl : Program I (List (MemberRead × (ℕ × ℕ × Bool) × ℕ)) eI (listBitEncoding carriedBits)) :
    Program I (List (MemberAt × (ℕ × ℕ × Bool) × ℕ)) eI (listBitEncoding carriedReadBits) :=
  mapWithProgram cl ((memberAtProgram railP (inProgram sb) (fstK (entProgram carriedBits))).fanout (sndK (entProgram carriedBits)))

/-- Running the carried program returns the carried members at their coordinates. -/
theorem carriedProgram_run (sb : Program I SB eI sBB)
    (cl : Program I (List (MemberRead × (ℕ × ℕ × Bool) × ℕ)) eI (listBitEncoding carriedBits)) (i : I) (x : CSIn)
    (hsb : sb.run i = ((sizesC railP.run x.1, (cntsS railP.run x.1, lensS x.1)), x)) :
    (carriedP railP sb cl).run i = (cl.run i).map fun c => (memberAtOfC railP.run x.1 c.1, c.2) := by
  simp only [carriedP, mapWithProgram_run, Program.fanout_run, sndK_run, entProgram_run]
  refine List.map_congr_left fun c _ => ?_
  rw [memberAtProgram_run railP (inProgram sb) _ (c, i) x (by simp only [inProgram_run, hsb])]
  rfl

end Members

end SymPlGH.Record.Direct.CutGraph
