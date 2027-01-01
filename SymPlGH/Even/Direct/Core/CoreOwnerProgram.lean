module

public import SymPlGH.Even.Direct.Core.CoreOwnerTokens
public import SymPlGH.Even.Direct.Core.CoreIslandWords

/-!
# The enlarged recipe of an island owner, as a program

Lemmas 14.22 and 14.23. The recipe of the
enlarged owner of a root tree reads the words written by `islandProgramE`, at the addresses `treeAddrs`,
`islandAddrs` and `enlargedAddrs`; each of them is the address of one word of a list of crossing lists
(`islandAtProgram`, `enlargedAtProgram`). When the labels of its coupons do not depend on the words of their shapes, its tokens
are maps over the grafts and the strips (`CoreOwnerTokens`), so a program writes them (`ownerTokProgram`), and the recipe
written is the enlarged recipe of the tree (`ownerP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run tableAddr tableB RB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run appP appP_run singleProgram singleProgram_run consP consP_run getDP
  getDP_run isNatProgram isNatProgram_run ltP ltP_run)

/-! ## Recipes are determined by their tokens -/

/-- Serialization of expressions is injective. -/
theorem Expr.serialize_injective : Function.Injective Expr.serialize := by
  intro e e' h
  have h1 := parseExpr_serialize e
  rw [h, parseExpr_serialize] at h1
  exact (Option.some.inj h1).symm

/-! ## The labels -/

/-- **The labels of the coupons of an enlarged recipe** that do not read the words of the shapes: one label for the
strip coupons, one for the leaf coupons, one for the unit and one for the split of the enlarged COPY of each shore, and
the closure label of the chart. -/
def progLab (slT dlT cuT dpT : Bool → ℕ) (clL : ℕ) (s : Bool) : IslandShape → ℕ
  | .sl _ _ => slT s
  | .dl _ _ => dlT s
  | .cu _ => cuT s
  | .dp _ => dpT s
  | .cl _ _ _ => clL

/-! ## The context of the recipe -/

/-- The input of the recipe of the owner: the input of its words and the chart label. -/
abbrev JIn := OwnIn × ℕ

/-- The encoding of the input of the recipe of the owner. -/
abbrev jInB : BitEncoding JIn := prodBitEncoding OwnInB NB

section JCtx

variable {X : Type} {eX : BitEncoding X} (J : Program X JIn eX jInB)

/-- The input of the words of the owner. -/
def jOwn : Program X OwnIn eX OwnInB := (projectFirst OwnInB NB).comp J
/-- The chart label. -/
def jChart : Program X ℕ eX NB := (projectSecond OwnInB NB).comp J
/-- The tree. -/
def jT : Program X RootTree eX rootTreeBits := ltT.comp (oLT.comp (jOwn J))
/-- The strand leg ribbon. -/
def jL : Program X ℕ eX NB := ltL.comp (oLT.comp (jOwn J))

/-- Running the program `jOwn J` on `x` returns `(J.run x).1`. -/
@[simp] theorem jOwn_run (x : X) : (jOwn J).run x = (J.run x).1 := by simp [jOwn]
/-- Running the program `jChart J` on `x` returns `(J.run x).2`. -/
@[simp] theorem jChart_run (x : X) : (jChart J).run x = (J.run x).2 := by simp [jChart]
/-- Running the program `jT J` on `x` returns `(J.run x).1.2.1.2`. -/
@[simp] theorem jT_run (x : X) : (jT J).run x = (J.run x).1.2.1.2 := by simp [jT, ltT]
/-- Running the program `jL J` on `x` returns `(J.run x).1.2.1.1`. -/
@[simp] theorem jL_run (x : X) : (jL J).run x = (J.run x).1.2.1.1 := by simp [jL, ltL]

/-- **The address of the word `i` of the owner.** -/
def islandAtProgram (i : Program X ℕ eX NB) : Program X ℕ eX NB :=
  crossSeqAddrProgram.comp (i.fanout (((addP (oN.comp (jOwn J)) (constant _ NB 2)).fanout
    (islandListsProgram.comp (oLT.comp (jOwn J)))).fanout (oTbl.comp (jOwn J))))

/-- Running the program `islandAtProgram J i` on `x` returns the value of `islandAt` given in the
statement. -/
theorem islandAtProgram_run (i : Program X ℕ eX NB) (x : X) :
    (islandAtProgram J i).run x = islandAt (tableAddr (J.run x).1.2.2) (J.run x).1.1.1 (J.run x).1.2.1.1
      (J.run x).1.2.1.2 (i.run x) := by
  simp only [islandAtProgram, Program.comp_run, Program.fanout_run, addP_run, constant_run, oN_run, oLT_run, oTbl_run,
    jOwn_run]
  generalize J.run x = y
  obtain ⟨⟨⟨n, N⟩, ⟨ℓ, t⟩, tbl⟩, ch⟩ := y
  dsimp only
  rw [islandListsProgram_run, crossSeqAddrProgram_run]
  rfl

/-- **The address of the word `i` of the enlarged ports.** -/
def enlargedAtProgram (i : Program X ℕ eX NB) : Program X ℕ eX NB :=
  crossSeqAddrProgram.comp (i.fanout (((addP (oN.comp (jOwn J))
    ((lengthFramedList wordNodeBits).comp (islandProgramProgram.comp (jOwn J)))).fanout
      (enlargedListsProgram.comp (oLT.comp (jOwn J)))).fanout (oTbl.comp (jOwn J))))

/-- Running the program `enlargedAtProgram J i` on `x` returns the value of `enlargedAt` given in the
statement. -/
theorem enlargedAtProgram_run (i : Program X ℕ eX NB) (x : X) :
    (enlargedAtProgram J i).run x = enlargedAt (tableAddr (J.run x).1.2.2) (J.run x).1.1.1 (J.run x).1.1.2
      (J.run x).1.2.1.1 (J.run x).1.2.1.2 (i.run x) := by
  simp only [enlargedAtProgram, Program.comp_run, Program.fanout_run, addP_run, lengthFramedList_run, oN_run, oLT_run,
    oTbl_run, jOwn_run]
  generalize J.run x = y
  obtain ⟨⟨⟨n, N⟩, ⟨ℓ, t⟩, tbl⟩, ch⟩ := y
  dsimp only
  rw [enlargedListsProgram_run, crossSeqAddrProgram_run, islandProgramProgram_run]
  rfl

/-- The number of words of the branches before the graft `j`. -/
def graftOffsetProgram (j : Program X ℕ eX NB) : Program X ℕ eX NB :=
  (lengthFramedList RB).comp ((flattenFramedList RB).comp ((mapFramedList branchListsProgram).comp
    ((attachRetainedToFramedList graftBits NB).comp (((takeFramedList graftBits).comp (j.fanout (tGrafts (jT J)))).fanout
      (jL J)))))

/-- Running the program `graftOffsetProgram J j` on `x` returns `graftOffset (J.run x).1.2.1.1 (J.run
x).1.2.1.2.grafts (j.run x)`. -/
theorem graftOffsetProgram_run (j : Program X ℕ eX NB) (x : X) :
    (graftOffsetProgram J j).run x = graftOffset (J.run x).1.2.1.1 (J.run x).1.2.1.2.grafts (j.run x) := by
  have h : branchListsProgram.run = fun p => branchLists p.2 p.1.links p.1.input := funext fun p => branchListsProgram_run p.1 p.2
  simp only [graftOffsetProgram, Program.comp_run, Program.fanout_run, lengthFramedList_run, flattenFramedList_run,
    mapFramedList_run, attachRetainedToFramedList_run, takeFramedList_run, tGrafts_run, jT_run, jL_run, h,
    List.map_map, graftOffset, List.flatMap_def]
  rfl

/-- The number of enlarged port words of the branches before the graft `j`. -/
def enlargedOffsetProgram (j : Program X ℕ eX NB) : Program X ℕ eX NB :=
  (lengthFramedList RB).comp ((flattenFramedList RB).comp ((mapFramedList enlargedBranchListsProgram).comp
    ((attachRetainedToFramedList graftBits NB).comp (((takeFramedList graftBits).comp (j.fanout (tGrafts (jT J)))).fanout
      (jL J)))))

/-- Running the program `enlargedOffsetProgram J j` on `x` returns `enlargedOffset (J.run x).1.2.1.1
(J.run x).1.2.1.2.grafts (j.run x)`. -/
theorem enlargedOffsetProgram_run (j : Program X ℕ eX NB) (x : X) :
    (enlargedOffsetProgram J j).run x = enlargedOffset (J.run x).1.2.1.1 (J.run x).1.2.1.2.grafts (j.run x) := by
  have h : enlargedBranchListsProgram.run = fun p => enlargedBranchLists p.2 p.1.links p.1.input :=
    funext fun p => enlargedBranchListsProgram_run p.1 p.2
  simp only [enlargedOffsetProgram, Program.comp_run, Program.fanout_run, lengthFramedList_run, flattenFramedList_run,
    mapFramedList_run, attachRetainedToFramedList_run, takeFramedList_run, tGrafts_run, jT_run, jL_run, h,
    List.map_map, enlargedOffset, List.flatMap_def]
  rfl

/-- A grafted decoder without strips. -/
def emptyGraft : GraftedDecoder := ⟨false, 0, [], 0, 0⟩

/-- The graft length is the number of links of the graft at `j`. -/
theorem graftLength_eq (gs : List GraftedDecoder) (j : ℕ) : graftLength gs j = (gs.getD j emptyGraft).links.length := by
  unfold graftLength
  rw [List.getD_eq_getElem?_getD]
  cases gs[j]? <;> rfl

/-- The number of strips of the graft `j`. -/
def graftLengthProgram (j : Program X ℕ eX NB) : Program X ℕ eX NB :=
  (lengthFramedList LinkB).comp (gLinks (getDP j (tGrafts (jT J)) emptyGraft))

/-- Running the program `graftLengthProgram J j` on `x` returns `graftLength (J.run x).1.2.1.2.grafts
(j.run x)`. -/
theorem graftLengthProgram_run (j : Program X ℕ eX NB) (x : X) :
    (graftLengthProgram J j).run x = graftLength (J.run x).1.2.1.2.grafts (j.run x) := by
  rw [graftLength_eq]
  simp [graftLengthProgram]

end JCtx

/-! ## The tokens -/

variable (slT dlT cuT dpT : Bool → ℕ) (clP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB)

/-- The input of the tokens of a strip: its position and link, the position and graft of its chain, the input of the
recipe. -/
abbrev SIn := (ℕ × StripLink) × ((ℕ × GraftedDecoder) × JIn)
/-- The encoding of the input of the tokens of a strip. -/
abbrev sInB : BitEncoding SIn := prodBitEncoding (prodBitEncoding NB LinkB) (prodBitEncoding (prodBitEncoding NB graftBits) jInB)

/-- The input of the tokens of a chain: the position and graft, the input of the recipe. -/
abbrev GIn := (ℕ × GraftedDecoder) × JIn
/-- The encoding of the input of the tokens of a chain. -/
abbrev gInB : BitEncoding GIn := prodBitEncoding (prodBitEncoding NB graftBits) jInB

/-- The fields of the input of the tokens of a strip. -/
def sK : Program SIn ℕ sInB NB := (projectFirst NB LinkB).comp (projectFirst _ _)
/-- The position of the chain. -/
def sJ : Program SIn ℕ sInB NB := (projectFirst NB graftBits).comp ((projectFirst _ jInB).comp (projectSecond _ _))
/-- The input of the recipe. -/
def sIn : Program SIn JIn sInB jInB := (projectSecond (prodBitEncoding NB graftBits) jInB).comp (projectSecond _ _)

/-- Running the program `sK` on `x` returns `x.1.1`. -/
@[simp] theorem sK_run (x : SIn) : sK.run x = x.1.1 := by simp [sK]
/-- Running the program `sJ` on `x` returns `x.2.1.1`. -/
@[simp] theorem sJ_run (x : SIn) : sJ.run x = x.2.1.1 := by simp [sJ]
/-- Running the program `sIn` on `x` returns `x.2.2`. -/
@[simp] theorem sIn_run (x : SIn) : sIn.run x = x.2.2 := by simp [sIn]

/-- The fields of the input of the tokens of a chain. -/
def gJ : Program GIn ℕ gInB NB := (projectFirst NB graftBits).comp (projectFirst _ jInB)
/-- The graft. -/
def gG : Program GIn GraftedDecoder gInB graftBits := (projectSecond NB graftBits).comp (projectFirst _ jInB)
/-- The input of the recipe. -/
def gIn : Program GIn JIn gInB jInB := projectSecond _ jInB

/-- Running the program `gJ` on `x` returns `x.1.1`. -/
@[simp] theorem gJ_run (x : GIn) : gJ.run x = x.1.1 := by simp [gJ]
/-- Running the program `gG` on `x` returns `x.1.2`. -/
@[simp] theorem gG_run (x : GIn) : gG.run x = x.1.2 := by simp [gG]
/-- Running the program `gIn` on `x` returns `x.2`. -/
@[simp] theorem gIn_run (x : GIn) : gIn.run x = x.2 := by simp [gIn]

/-- Four times a number. -/
def times4Program {X : Type} {eX : BitEncoding X} (x : Program X ℕ eX NB) : Program X ℕ eX NB := addP (addP x x) (addP x x)

/-- Running the program `times4Program x` on `i` returns `4 * x.run i`. -/
@[simp] theorem times4Program_run {X : Type} {eX : BitEncoding X} (x : Program X ℕ eX NB) (i : X) :
    (times4Program x).run i = 4 * x.run i := by
  simp only [times4Program, addP_run]
  omega

/-- A label of the shore of the tree, from a table on the shores. -/
def shoreLabProgram {X : Type} {eX : BitEncoding X} (f : Bool → ℕ) (J : Program X JIn eX jInB) : Program X ℕ eX NB :=
  (ofFiniteDomain BB NB f).comp (tShore (jT J))

/-- Running the program `shoreLabProgram f J` on `x` returns `f (J.run x).1.2.1.2.shore`. -/
@[simp] theorem shoreLabProgram_run {X : Type} {eX : BitEncoding X} (f : Bool → ℕ) (J : Program X JIn eX jInB) (x : X) :
    (shoreLabProgram f J).run x = f (J.run x).1.2.1.2.shore := by
  simp [shoreLabProgram, ofFiniteDomain_run]

/-- A list of tokens from programs of its tokens. -/
def tokListProgram {X : Type} {eX : BitEncoding X} : List (Program X Token eX tokenBits) → Program X (List Token) eX TokB
  | [] => constant _ TokB []
  | p :: ps => consP p (tokListProgram ps)

/-- Running a list of token programs returns the list of their outputs. -/
@[simp] theorem tokListProgram_run {X : Type} {eX : BitEncoding X} :
    ∀ (ps : List (Program X Token eX tokenBits)) (x : X), (tokListProgram ps).run x = ps.map fun p => p.run x
  | [], _ => rfl
  | p :: ps, x => by simp [tokListProgram, tokListProgram_run ps x]

/-- The tensor token, as a program. -/
def tensorP {X : Type} {eX : BitEncoding X} : Program X Token eX tokenBits := constant _ tokenBits tensorTok
/-- The composite token, as a program. -/
def compP {X : Type} {eX : BitEncoding X} : Program X Token eX tokenBits := constant _ tokenBits compTok
/-- A token on one address. -/
def tok1Program {X : Type} {eX : BitEncoding X} (tag : ℕ) (w : Program X ℕ eX NB) : Program X Token eX tokenBits :=
  tokP (constant _ NB tag) w (constant _ NB 0) (constant _ NB 0)

/-- Running the program `tensorP : Program X Token eX tokenBits` on `x` returns `tensorTok`. -/
@[simp] theorem tensorP_run {X : Type} {eX : BitEncoding X} (x : X) : (tensorP : Program X Token eX tokenBits).run x =
    tensorTok := rfl
/-- Running the program `compP : Program X Token eX tokenBits` on `x` returns `compTok`. -/
@[simp] theorem compProgram_run {X : Type} {eX : BitEncoding X} (x : X) : (compP : Program X Token eX tokenBits).run x =
    compTok := rfl
/-- Running the program `tok1Program tag w` on `x` returns `(tag, w.run x, 0, 0)`. -/
@[simp] theorem tok1Program_run {X : Type} {eX : BitEncoding X} (tag : ℕ) (w : Program X ℕ eX NB) (x : X) :
    (tok1Program tag w).run x = (tag, w.run x, 0, 0) := rfl

/-- The addresses of the recipe of the tree of an input. -/
abbrev taOf (x : JIn) : TreeAddrs := treeAddrs (tableAddr x.1.2.2) x.1.1.1 x.1.2.1.1 x.1.2.1.2
/-- The addresses of the enlarged ports of the tree of an input. -/
abbrev eaOf (x : JIn) : EnlargedAddrs := enlargedAddrs (tableAddr x.1.2.2) x.1.1.1 x.1.1.2 x.1.2.1.1 x.1.2.1.2
/-- The addresses of the owner of the tree of an input. -/
abbrev adOf (x : JIn) : IslandAddrs := islandAddrs (tableAddr x.1.2.2) x.1.1.1 x.1.2.1.1 x.1.2.1.2

/-- **The tokens of a chain before the rest at a strip.** -/
def preProgram : Program SIn (List Token) sInB TokB :=
  let off : Program SIn ℕ sInB NB := addP (constant _ NB 10) (graftOffsetProgram sIn sJ)
  let stripOut : Program SIn ℕ sInB NB :=
    enlargedAtProgram sIn (addP (addP (constant _ NB 2) (enlargedOffsetProgram sIn sJ)) sK)
  let yFirst : Program SIn ℕ sInB NB :=
    islandAtProgram sIn (addP off (addP (times4Program sK) (constant _ NB 2)))
  tokListProgram [tokP (constant _ NB 0) (shoreLabProgram slT sIn) (enlargedAtProgram sIn (constant _ NB 0)) stripOut, tok1Program 1 yFirst]

/-- Running the program `preProgram slT` on `((k, l), ((j, g), x))` returns `preToks (taOf x) (eaOf x)
(slT x.1.2.1.2.shore) j k`. -/
theorem preProgram_run (k : ℕ) (l : StripLink) (j : ℕ) (g : GraftedDecoder) (x : JIn) :
    (preProgram slT).run ((k, l), ((j, g), x)) = preToks (taOf x) (eaOf x) (slT x.1.2.1.2.shore) j k := by
  simp only [preProgram, tokListProgram_run, List.map_cons, List.map_nil, tokP_run, tok1Program_run, constant_run, addP_run,
    times4Program_run, sK_run, sJ_run, sIn_run, shoreLabProgram_run, islandAtProgram_run, enlargedAtProgram_run, graftOffsetProgram_run,
    enlargedOffsetProgram_run]
  rfl

/-- **The tokens of a chain after the rest at a strip.** -/
def postP : Program SIn (List Token) sInB TokB :=
  let off : Program SIn ℕ sInB NB := addP (constant _ NB 10) (graftOffsetProgram sIn sJ)
  let yLast : Program SIn ℕ sInB NB := islandAtProgram sIn (addP off (addP (times4Program sK) (constant _ NB 3)))
  tokListProgram [tok1Program 1 yLast, tensorP, tensorP, compP]

/-- Running the program `postP` on `((k, l), ((j, g), x))` returns `postToks (taOf x) j k`. -/
theorem postP_run (k : ℕ) (l : StripLink) (j : ℕ) (g : GraftedDecoder) (x : JIn) :
    postP.run ((k, l), ((j, g), x)) = postToks (taOf x) j k := by
  simp only [postP, tokListProgram_run, List.map_cons, List.map_nil, tok1Program_run, tensorP_run, compProgram_run, constant_run,
    addP_run, times4Program_run, sK_run, sJ_run, sIn_run, islandAtProgram_run, graftOffsetProgram_run]
  rfl

/-- **The tokens of the enlarged leaf of a chain.** -/
def leafTokP : Program GIn (List Token) gInB TokB :=
  let len : Program GIn ℕ gInB NB := graftLengthProgram gIn gJ
  let off : Program GIn ℕ gInB NB := addP (constant _ NB 10) (graftOffsetProgram gIn gJ)
  let dS : Program GIn ℕ gInB NB := islandAtProgram gIn (constant _ NB 2)
  let emp : Program GIn ℕ gInB NB := islandAtProgram gIn (constant _ NB 0)
  let str : Program GIn ℕ gInB NB := islandAtProgram gIn (constant _ NB 1)
  let decWord : Program GIn ℕ gInB NB := islandAtProgram gIn (addP off (times4Program len))
  let input : Program GIn ℕ gInB NB := islandAtProgram gIn (addP off (addP (times4Program len) (constant _ NB 1)))
  let leafIn : Program GIn ℕ gInB NB :=
    enlargedAtProgram gIn (addP (addP (constant _ NB 2) (enlargedOffsetProgram gIn gJ)) len)
  tokListProgram [tok1Program 1 dS, tokP (constant _ NB 0) (gDec gG) emp decWord, tok1Program 1 dS, tensorP, tok1Program 1 input,
    tok1Program 3 dS, tok1Program 1 emp, tensorP, tensorP, compP, tok1Program 1 str, tensorP, tensorP,
    tokP (constant _ NB 0) (shoreLabProgram dlT gIn) leafIn input, compP]

/-- Running the program `leafTokP dlT` on `((j, g), x)` returns `leafToks (taOf x) (eaOf x) (dlT
x.1.2.1.2.shore) g.decoder j`. -/
theorem leafTokP_run (j : ℕ) (g : GraftedDecoder) (x : JIn) :
    (leafTokP dlT).run ((j, g), x) = leafToks (taOf x) (eaOf x) (dlT x.1.2.1.2.shore) g.decoder j := by
  simp only [leafTokP, tokListProgram_run, List.map_cons, List.map_nil, tokP_run, tok1Program_run, tensorP_run, compProgram_run,
    constant_run, addP_run, times4Program_run, gJ_run, gG_run, gIn_run, gDec_run, shoreLabProgram_run, islandAtProgram_run,
    enlargedAtProgram_run, graftOffsetProgram_run, enlargedOffsetProgram_run, graftLengthProgram_run]
  rfl

/-- **The tokens of the enlarged chain of a graft.** -/
def chainP : Program GIn (List Token) gInB TokB :=
  let strips : Program GIn (List ((ℕ × StripLink) × GIn)) gInB (listBitEncoding sInB) :=
    (attachRetainedToFramedList (prodBitEncoding NB LinkB) gInB).comp
      (((enumerateFramedList LinkB).comp (gLinks gG)).fanout (Program.identity gInB))
  appP ((flattenFramedList tokenBits).comp ((mapFramedList (preProgram slT)).comp strips))
    (appP (leafTokP dlT) ((flattenFramedList tokenBits).comp ((reverseFramedList TokB).comp
      ((mapFramedList postP).comp strips))))

/-- Running the program `chainP slT dlT` on `((j, g), x)` returns the value of `chainToks` given in
the statement. -/
theorem chainP_run (j : ℕ) (g : GraftedDecoder) (x : JIn) :
    (chainP slT dlT).run ((j, g), x) =
      chainToks (taOf x) (eaOf x) (slT x.1.2.1.2.shore) (dlT x.1.2.1.2.shore) g.decoder j 0 g.links := by
  have h1 : (preProgram slT).run = fun p : SIn => preToks (taOf p.2.2) (eaOf p.2.2) (slT p.2.2.1.2.1.2.shore) p.2.1.1 p.1.1 :=
    funext fun p => preProgram_run slT p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2
  have h2 : postP.run = fun p : SIn => postToks (taOf p.2.2) p.2.1.1 p.1.1 :=
    funext fun p => postP_run p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2
  simp only [chainP, appP_run, Program.comp_run, Program.fanout_run, flattenFramedList_run, mapFramedList_run,
    reverseFramedList_run, attachRetainedToFramedList_run, enumerateFramedList_run, Program.identity_run, gLinks_run,
    gG_run, h1, h2, List.map_map, leafTokP_run, chainToks, map_mapIdx_eq, Nat.zero_add]

/-- **The tokens of a graft in the enlarged COPY of the legs**: the split of the enlarged leg unless the graft is the
last, then its chain. -/
def combGraftProgram : Program GIn (List Token) gInB TokB :=
  let n : Program GIn ℕ gInB NB := (lengthFramedList graftBits).comp (tGrafts (jT gIn))
  appP (ifProgram (ltP (addP gJ (constant _ NB 1)) n)
      (singleProgram (tokP (constant _ NB 0) (shoreLabProgram dpT gIn) (enlargedAtProgram gIn (constant _ NB 0))
        (enlargedAtProgram gIn (constant _ NB 1))))
      (constant _ TokB []))
    (chainP slT dlT)

/-- Running the comb graft program returns the tokens of a graft of the comb. -/
theorem combGraftProgram_run (j : ℕ) (g : GraftedDecoder) (x : JIn) :
    (combGraftProgram slT dlT dpT).run ((j, g), x) =
      (if j + 1 < x.1.2.1.2.grafts.length then [dpTok (eaOf x) (dpT x.1.2.1.2.shore)] else []) ++
        chainToks (taOf x) (eaOf x) (slT x.1.2.1.2.shore) (dlT x.1.2.1.2.shore) g.decoder j 0 g.links := by
  simp only [combGraftProgram, appP_run, ifProgram_run, ltP_run, addP_run, constant_run, gJ_run, Program.comp_run,
    lengthFramedList_run, tGrafts_run, jT_run, gIn_run, singleProgram_run, tokP_run, shoreLabProgram_run, enlargedAtProgram_run,
    chainP_run]
  by_cases h : j + 1 < x.1.2.1.2.grafts.length <;> simp [h, dpTok, eaOf, enlargedAddrs]

/-- **The tokens of the enlarged COPY of the legs.** -/
def combProgram : Program JIn (List Token) jInB TokB :=
  let gs : Program JIn (List GraftedDecoder) jInB (listBitEncoding graftBits) := tGrafts (jT (Program.identity jInB))
  ifProgram (isNatProgram ((lengthFramedList graftBits).comp gs) 0)
    (singleProgram (tok1Program 1 (islandAtProgram (Program.identity jInB) (constant _ NB 0))))
    (appP ((flattenFramedList tokenBits).comp ((mapFramedList (combGraftProgram slT dlT dpT)).comp
        ((attachRetainedToFramedList (prodBitEncoding NB graftBits) jInB).comp
          (((enumerateFramedList graftBits).comp gs).fanout (Program.identity jInB)))))
      ((flattenFramedList tokenBits).comp ((mapFramedList (constant graftBits TokB [tensorTok, compTok])).comp
        ((dropVariableFramedList graftBits).comp ((constant _ NB 1).fanout gs)))))

/-- Running the program `combProgram slT dlT dpT` on `x` returns the value of `combToks` given in the
statement. -/
theorem combProgram_run (x : JIn) :
    (combProgram slT dlT dpT).run x =
      combToks (taOf x) (eaOf x) (slT x.1.2.1.2.shore) (dlT x.1.2.1.2.shore) (dpT x.1.2.1.2.shore) 0
        x.1.2.1.2.grafts := by
  have h : (combGraftProgram slT dlT dpT).run = fun p : GIn =>
      (if p.1.1 + 1 < p.2.1.2.1.2.grafts.length then [dpTok (eaOf p.2) (dpT p.2.1.2.1.2.shore)] else []) ++
        chainToks (taOf p.2) (eaOf p.2) (slT p.2.1.2.1.2.shore) (dlT p.2.1.2.1.2.shore) p.1.2.decoder p.1.1 0
          p.1.2.links :=
    funext fun ⟨⟨j, g⟩, y⟩ => combGraftProgram_run slT dlT dpT j g y
  have hc : (constant graftBits TokB [tensorTok, compTok]).run = fun _ => [tensorTok, compTok] :=
    funext fun _ => rfl
  cases hg : x.1.2.1.2.grafts with
  | nil =>
      simp only [combProgram, ifProgram_run, isNatProgram_run, Program.comp_run, lengthFramedList_run, tGrafts_run, jT_run,
        Program.identity_run, hg, List.length_nil, decide_true, ↓reduceIte, singleProgram_run, tok1Program_run,
        islandAtProgram_run, constant_run, combToks]
      rfl
  | cons g gs =>
      rw [combToks_eq _ _ _ _ _ _ _ (List.cons_ne_nil g gs)]
      simp only [combProgram, ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run, lengthFramedList_run,
        tGrafts_run, jT_run, Program.identity_run, hg, List.length_cons, Nat.add_one_ne_zero, decide_false,
        Bool.false_eq_true, ↓reduceIte, appP_run, flattenFramedList_run, mapFramedList_run,
        attachRetainedToFramedList_run, enumerateFramedList_run, dropVariableFramedList_run, constant_run, h, hc,
        List.map_map, map_mapIdx_eq, Nat.zero_add, List.drop_one, List.tail_cons, List.map_const',
        Nat.add_sub_cancel]

/-- **The tokens of the enlarged recipe of the owner.** -/
def ownerTokProgram : Program JIn (List Token) jInB TokB :=
  let I := Program.identity jInB
  consP (tokP (constant _ NB 0) (clP.comp ((tShore (jT I)).fanout (jChart I))) (addP (oN.comp (jOwn I))
      (constant _ NB 1)) (islandAtProgram I (constant _ NB 3)))
    (consP (tokP (constant _ NB 0) (shoreLabProgram cuT I) (islandAtProgram I (constant _ NB 3)) (enlargedAtProgram I (constant _ NB 0)))
      (appP (combProgram slT dlT dpT) (constant _ TokB [compTok, compTok])))

/-- Running the program `ownerTokProgram slT dlT cuT dpT clP` on `x` returns the value of `ownerToks`
given in the statement. -/
theorem ownerTokProgram_run (x : JIn) :
    (ownerTokProgram slT dlT cuT dpT clP).run x =
      ownerToks (taOf x) (eaOf x) (slT x.1.2.1.2.shore) (dlT x.1.2.1.2.shore) (cuT x.1.2.1.2.shore)
        (dpT x.1.2.1.2.shore) (clP.run (x.1.2.1.2.shore, x.2)) (adOf x) x.1.2.1.2.grafts := by
  simp only [ownerTokProgram, consP_run, appP_run, tokP_run, constant_run, addP_run, Program.comp_run, Program.fanout_run,
    tShore_run, jT_run, jChart_run, jOwn_run, oN_run, Program.identity_run, shoreLabProgram_run, islandAtProgram_run,
    enlargedAtProgram_run, combProgram_run, ownerToks]
  rfl

/-- The enlarged recipe written by the program, with the labels of the program. -/
def ownerOf (x : JIn) : Expr :=
  islandJE (taOf x) (eaOf x) [] (progLab slT dlT cuT dpT (clP.run (x.1.2.1.2.shore, x.2)) x.1.2.1.2.shore) 0
    (adOf x) x.1.1.2 x.2 x.1.2.1.2.grafts

/-- Running the owner token program returns the serialization of the owner recipe. -/
theorem ownerTokProgram_serialize (x : JIn) :
    (ownerTokProgram slT dlT cuT dpT clP).run x = (ownerOf slT dlT cuT dpT clP x).serialize := by
  rw [ownerTokProgram_run, ownerOf, serialize_islandJE (taOf x) (eaOf x) [] _ 0 (fun _ => rfl) (fun _ => rfl) rfl rfl
    (fun _ => rfl)]
  rfl

/-- **The program of the enlarged recipe of the owner.** -/
def ownerP : Program JIn Expr jInB exprBits :=
  exprOfTokensProgram (ownerTokProgram slT dlT cuT dpT clP) (ownerOf slT dlT cuT dpT clP)
    (ownerTokProgram_serialize slT dlT cuT dpT clP)

/-- **The program writes the enlarged recipe of the owner of the tree**, for labels that do not read the words of
their shapes and agree with the label tables of the program. -/
theorem ownerP_run (x : JIn) (ws : WordProgram) (lab : IslandShape → ℕ) (A : ℕ)
    (hsl : ∀ Y, lab (.sl A Y) = slT x.1.2.1.2.shore) (hdl : ∀ Z, lab (.dl A Z) = dlT x.1.2.1.2.shore)
    (hcu : lab (.cu A) = cuT x.1.2.1.2.shore) (hdp : lab (.dp A) = dpT x.1.2.1.2.shore)
    (hcl : ∀ N, lab (.cl A N x.2) = clP.run (x.1.2.1.2.shore, x.2)) :
    (ownerP slT dlT cuT dpT clP).run x = islandJE (taOf x) (eaOf x) ws lab A (adOf x) x.1.1.2 x.2 x.1.2.1.2.grafts := by
  apply Expr.serialize_injective
  rw [show (ownerP slT dlT cuT dpT clP).run x = ownerOf slT dlT cuT dpT clP x from rfl, ← ownerTokProgram_serialize,
    ownerTokProgram_run, serialize_islandJE (taOf x) (eaOf x) ws lab A hsl hdl hcu hdp hcl]

end SymPlGH.Record.Direct.CoreProg
