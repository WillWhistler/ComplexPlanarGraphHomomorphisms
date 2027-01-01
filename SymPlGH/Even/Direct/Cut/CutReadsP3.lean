module

public import SymPlGH.Even.Direct.Cut.CutReadsP2
public import SymPlGH.Even.Direct.Cut.CutRunsRefine

/-!
# The reads of the cut graph as programs

Lemmas 14.23 and 14.37 (the positions are never expanded; every group word is evaluated once). With the table
of the vertices, the table of word nodes and the windows of the words (`RCx`):
* the segments at a word origin of a key are those of the owner of the vertex at its word node (`wordSegsProgram`);
* the segments of the exposed ends of a port are the runs of the port from the table of the vertices cut at the blocks
  of the owners, each with the end bit at its first coordinate read off the vertex whose block contains it
  (`portSegsProgram`, `bitOfProgram`), read backwards at the cup and the cap of a rotation (`portSegsFC`, `revSegs_portSegsC`);
* the segments at the keys and at the inputs (`keysProgram`, `keysProgram_run`, `inputsProgram`, `inputsProgram_run`), and the members of the
  carried positions read at the coordinates of their ends, token by token (`memberAtProgram`, `carriedP`, `carriedProgram_run`).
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
open SymPlGH.Record.Direct.JoinProg (jCtxB jctxProgram jctxProgram_run runB runSt runSt_run runLen runLen_run runRev
  runRev_run)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## Forms read by the programs -/

section Forms

variable {L : ExactFieldPresentation} {R : RecordDatum L} (rail : Letter → Bool) (p : MacroState)

/-- Whether a vertex is an owner. -/
def isOwner (vert : MacroVertex) : Bool :=
  match vert.1 with
  | .inr _ => true
  | .inl _ => false

/-- **The segments of the exposed ends of a port, each run read forwards or backwards** (`portSegsC`). -/
def portSegsFC (fl : Bool) (q : ℕ × Bool) (d : Bool) (g : AccTerm) : List (ReadSeg R) :=
  match portVertex p q with
  | some vk => (refineRuns (blockBoundsC rail p) (portRunsC rail p vk.1 vk.2)).map fun a =>
      .run (totalC rail p + a.1) a.2.1 (if fl then !a.2.2 else a.2.2) (d == bitOfC rail p (runAt a 0)) g
  | none => []

/-- The port segments from numbers in the unflipped orientation are the plain port segments. -/
theorem portSegsFC_false (q : ℕ × Bool) (d : Bool) (g : AccTerm) :
    portSegsFC (R := R) rail p false q d g = portSegsC rail p q d g := by
  unfold portSegsFC portSegsC
  cases portVertex p q <;> rfl

/-- **The segments of a port read backwards** are its runs read backwards, in the reverse order. -/
theorem revSegs_portSegsC (q : ℕ × Bool) (d : Bool) (g : AccTerm) :
    revSegs (portSegsC (R := R) rail p q d g) = (portSegsFC rail p true q d g).reverse := by
  unfold revSegs portSegsFC portSegsC
  cases portVertex p q with
  | none => rfl
  | some vk =>
      dsimp only
      rw [List.map_map]
      rfl

variable (listOne : ℕ → Bool) (kd : ℕ → ℕ) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R)))
  (bw K : ℕ) (wct iwt : List (ℕ × ℕ))

/-- The origin segments of a word node from numbers, in closed form. -/
theorem originSegsC_word (v k : ℕ) :
    originSegsC rail p listOne kd tl xt bw K wct iwt (.word v k) =
      if isOwner (vertexAt p v) then
        ((ownerSegsK (rail (0, false)) (ctxOf rail p.1.1 (recipeOf (vertexAt p v))) (totalC rail p + voffC rail p v)
          listOne kd tl xt bw K (windowsOf bw p.1.1) wct iwt (recipeOf (vertexAt p v))).lookup k).getD []
      else [] := by
  dsimp only [originSegsC]
  cases h : (vertexAt p v).1 <;> simp [isOwner, recipeOf, h]

/-- The input segment of a word node from numbers, in closed form. -/
theorem inputSegOfC_word (v k : ℕ) :
    inputSegOfC (R := R) rail p listOne tl wct iwt (.word v k) =
      if isOwner (vertexAt p v) then
        (ownerInSegsK (ctxOf rail p.1.1 (recipeOf (vertexAt p v))) (totalC rail p + voffC rail p v) listOne tl wct iwt
          (recipeOf (vertexAt p v))).lookup k
      else none := by
  dsimp only [inputSegOfC]
  cases h : (vertexAt p v).1 <;> simp [isOwner, recipeOf, h]

end Forms

/-! ## The context of the reads -/

section Ctx

/-- **The context of the reads**: the table of the vertices with the data, the table of word nodes, the table of the
word nodes of the readers of the read inputs and the windows of the words. -/
abbrev RCx := SC × (List (ℕ × ℕ) × (List (ℕ × ℕ) × List WInfo))
/-- The encoding of the context of the reads. -/
abbrev rCxB : BitEncoding RCx := prodBitEncoding SCB (prodBitEncoding PLB (prodBitEncoding PLB wIsB))

variable {I : Type} {eI : BitEncoding I} (z : Program I RCx eI rCxB)

/-- The table of the vertices. -/
def zVt : Program I (List VRec) eI (listBitEncoding vRecB) := fstK (fstK z)
/-- The data with the sizes. -/
def zSB : Program I SB eI sBB := sndK (fstK z)
/-- The sizes of the blocks. -/
def zSizes : Program I (List ℕ) eI (listBitEncoding NB) := fstK (fstK (zSB z))
/-- The data of the band system. -/
def zX : Program I CSIn eI cSInB := sndK (zSB z)
/-- The table of word nodes. -/
def zWct : Program I (List (ℕ × ℕ)) eI PLB := fstK (sndK z)
/-- The table of the numbers of word nodes of the readers of the read inputs of the coupons, by their targets. -/
def zIwt : Program I (List (ℕ × ℕ)) eI PLB := fstK (sndK (sndK z))
/-- The windows of the words. -/
def zWins : Program I (List WInfo) eI wIsB := sndK (sndK (sndK z))

/-- Running the program `zVt z` on `i` returns `(z.run i).1.1`. -/
@[simp] theorem zVt_run (i : I) : (zVt z).run i = (z.run i).1.1 := rfl
/-- Running the program `zSB z` on `i` returns `(z.run i).1.2`. -/
@[simp] theorem zSB_run (i : I) : (zSB z).run i = (z.run i).1.2 := rfl
/-- Running the program `zSizes z` on `i` returns `(z.run i).1.2.1.1`. -/
@[simp] theorem zSizes_run (i : I) : (zSizes z).run i = (z.run i).1.2.1.1 := rfl
/-- Running the program `zX z` on `i` returns `(z.run i).1.2.2`. -/
@[simp] theorem zX_run (i : I) : (zX z).run i = (z.run i).1.2.2 := rfl
/-- Running the program `zWct z` on `i` returns `(z.run i).2.1`. -/
@[simp] theorem zWct_run (i : I) : (zWct z).run i = (z.run i).2.1 := rfl
/-- Running the program `zIwt z` on `i` returns `(z.run i).2.2.1`. -/
@[simp] theorem zIwt_run (i : I) : (zIwt z).run i = (z.run i).2.2.1 := rfl
/-- Running the program `zWins z` on `i` returns `(z.run i).2.2.2`. -/
@[simp] theorem zWins_run (i : I) : (zWins z).run i = (z.run i).2.2.2 := rfl

/-- **Whether a vertex is an owner as a program.** -/
def isOwnerProgram (vert : Program I MacroVertex eI macroVertexBits) : Program I Bool eI BB :=
  optCase ((projectSecond _ _).comp (kindProgram.comp (fstK vert))) (.identity 0) (constant _ BB true)
    (constant _ BB false)

/-- Running the program `isOwnerProgram vert` on `i` returns `isOwner (vert.run i)`. -/
@[simp] theorem isOwnerProgram_run (vert : Program I MacroVertex eI macroVertexBits) (i : I) :
    (isOwnerProgram vert).run i = isOwner (vert.run i) := by
  unfold isOwnerProgram isOwner
  rw [optCase_run]
  cases h : (vert.run i).1 with
  | inl c => simp [kindProgram, h]
  | inr r => simp [kindProgram, h]

end Ctx

/-! ## The segments at a word origin -/

section Word

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (listOneP : Program ℕ Bool NB BB)
  (kdP : Program ℕ ℕ NB NB) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)
  {I : Type} {eI : BitEncoding I}

/-- The context of the leaves of the owner at a vertex. -/
def ownerCtxProgram (v : Program I ℕ eI NB) (z : Program I RCx eI rCxB) : Program I LCx eI lCxB :=
  let vert := getDP v (xVerts (zX z)) (.inl 0, [])
  (((jctxProgram railP).comp ((xWs (zX z)).fanout (recipeOfProgram vert))).fanout
    (addP (sumNP (zSizes z)) (sumTakeProgram v (zSizes z)))).fanout ((zWins z).fanout ((zWct z).fanout (zIwt z)))

/-- **The segments at a word origin as a program** (`originSegsC` at `.word v k`). -/
def wordSegsProgram (v k : Program I ℕ eI NB) (z : Program I RCx eI rCxB) :
    Program I (List (ReadSeg R)) eI (listBitEncoding (readSegBits R)) :=
  let vert := getDP v (xVerts (zX z)) (.inl 0, [])
  ifProgram (isOwnerProgram vert)
    (lookupDP k ((ownerSegsProgram railP listOneP kdP tl xt bw K).comp ((recipeOfProgram vert).fanout (ownerCtxProgram railP v z)))
      (constant _ _ []))
    (constant _ _ [])

/-- **The segment at the input of a word origin as a program** (`inputSegOfC` at `.word v k`). -/
def wordInSegProgram (v k : Program I ℕ eI NB) (z : Program I RCx eI rCxB) :
    Program I (Option (ReadSeg R)) eI (optionBitEncoding (readSegBits R)) :=
  let vert := getDP v (xVerts (zX z)) (.inl 0, [])
  ifProgram (isOwnerProgram vert)
    (lookupGP k ((ownerInSegsProgram listOneP tl).comp ((recipeOfProgram vert).fanout (ownerCtxProgram railP v z))))
    (constant _ _ none)

variable (z : Program I RCx eI rCxB) (i : I) (x : CSIn) (cl : List ℕ × List ℕ) (vt : List VRec)
  (wct iwt : List (ℕ × ℕ))

/-- Running the owner context program returns the owner context of the vertex. -/
theorem ownerCtxProgram_run (v : Program I ℕ eI NB)
    (hz : z.run i = ((vt, ((sizesC railP.run x.1, cl), x)), (wct, (iwt, windowsOf bw x.1.1.1)))) :
    (ownerCtxProgram railP v z).run i = ((ctxOf railP.run x.1.1.1 (recipeOf (vertexAt x.1 (v.run i))),
      totalC railP.run x.1 + voffC railP.run x.1 (v.run i)), (windowsOf bw x.1.1.1, (wct, iwt))) := by
  simp only [ownerCtxProgram, Program.fanout_run, Program.comp_run, jctxProgram_run, xWs_run, zX_run, recipeOfProgram_run,
    getDP_run, xVerts_run, addP_run, sumNP_run, zSizes_run, sumTakeProgram_run, zWins_run, zWct_run, zIwt_run, hz]
  rfl

/-- Running the word segments program returns the segments of the word node. -/
theorem wordSegsProgram_run (v k : Program I ℕ eI NB)
    (hz : z.run i = ((vt, ((sizesC railP.run x.1, cl), x)), (wct, (iwt, windowsOf bw x.1.1.1)))) :
    (wordSegsProgram railP listOneP kdP tl xt bw K v k z).run i =
      originSegsC railP.run x.1 listOneP.run kdP.run tl xt bw K wct iwt (.word (v.run i) (k.run i)) := by
  rw [originSegsC_word]
  simp only [wordSegsProgram, ifProgram_run, isOwnerProgram_run, getDP_run, xVerts_run, zX_run, hz, lookupDP_run, Program.comp_run,
    Program.fanout_run, recipeOfProgram_run, ownerCtxProgram_run railP bw z i x cl vt wct iwt v hz, ownerSegsProgram_run, constant_run]
  rfl

/-- Running the word input segment program returns the input segment of the word node. -/
theorem wordInSegProgram_run (v k : Program I ℕ eI NB)
    (hz : z.run i = ((vt, ((sizesC railP.run x.1, cl), x)), (wct, (iwt, windowsOf bw x.1.1.1)))) :
    (wordInSegProgram (R := R) railP listOneP tl v k z).run i =
      inputSegOfC railP.run x.1 listOneP.run tl wct iwt (.word (v.run i) (k.run i)) := by
  rw [inputSegOfC_word]
  simp only [wordInSegProgram, ifProgram_run, isOwnerProgram_run, getDP_run, xVerts_run, zX_run, hz, lookupGP_run, Program.comp_run,
    Program.fanout_run, recipeOfProgram_run, ownerCtxProgram_run railP bw z i x cl vt wct iwt v hz, ownerInSegsProgram_run, constant_run]
  rfl

end Word

end SymPlGH.Record.Direct.CutGraph
