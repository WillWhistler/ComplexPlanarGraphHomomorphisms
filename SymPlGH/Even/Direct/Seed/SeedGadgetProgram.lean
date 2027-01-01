module

public import SymPlGH.Even.Direct.Seed.SeedGadgetCodes
public import SymPlGH.Even.Direct.Seed.SeedVertex
public import SymPlGH.Even.Direct.Seed.SeedProgramKit
public import SymPlGH.Complexity.Structured.FramedListDropPrefix

/-!
# The gadget of one vertex as a program

Lemmas 14.3 and 14.23: from the record of a
vertex of the seed (its shore, its normalized state, and its black darts in rotation order, each
with the host ribbon its corner reads), the ribbons of its gadget by word codes
(`gadgetCodesProgram`), the nodes of its gadget (`gadgetNodesProgram`) and the corners of its other
black darts (`otherCornersProgram`), with the ribbon names `seedName` of Lemma 14.23.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Record.Direct.SeedKit

noncomputable section

/-! ### Encodings and small programs -/

/-- The record of a vertex: shore, state, black darts with the host ribbon read by their corners. -/
abbrev VertexRecord := Bool × ℕ × List (ℕ × ℕ)

/-- The bit encoding of a pair of numbers. -/
abbrev pairBits : BitEncoding (ℕ × ℕ) := prodBitEncoding natBitEncoding natBitEncoding

/-- The bit encoding of a vertex record. -/
abbrev vertexRecordBits : BitEncoding VertexRecord :=
  prodBitEncoding boolBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding pairBits))

section Small

variable {I : Type} {eI : BitEncoding I}

/-- A value chosen by a Boolean. -/
def boolChoice {α : Type} (eα : BitEncoding α) (f : Bool → α) (arg : Program I Bool eI boolBitEncoding) :
    Program I α eI eα :=
  (selectByBool eα).comp (arg.fanout ((constant eI eα (f true)).fanout (constant eI eα (f false))))

/-- Running the program `boolChoice eα f arg` on `i` returns `f (arg.run i)`. -/
@[simp] theorem boolChoice_run {α : Type} (eα : BitEncoding α) (f : Bool → α)
    (arg : Program I Bool eI boolBitEncoding) (i : I) : (boolChoice eα f arg).run i = f (arg.run i) := by
  simp only [boolChoice,Program.comp_run,Program.fanout_run,selectByBool_run,constant_run]
  cases arg.run i <;> rfl

/-- The ribbon name `seedName t` of a natural. -/
def nameProgram (t : ℕ) (arg : Program I ℕ eI natBitEncoding) : Program I ℕ eI natBitEncoding :=
  if t = 4 then affine 3 0 arg else if t = 8 then affine 3 1 arg else affine 24 (3 * t + 2) arg

/-- Running the program `nameProgram t arg` on `i` returns `seedName t (arg.run i)`. -/
@[simp] theorem nameProgram_run (t : ℕ) (arg : Program I ℕ eI natBitEncoding) (i : I) :
    (nameProgram t arg).run i = seedName t (arg.run i) := by
  unfold nameProgram seedName legName hostName
  split_ifs <;> simp only [affine_run] <;> ring

/-- A port read unflagged or flagged. -/
def portProgram (flag : Bool) (arg : Program I ℕ eI natBitEncoding) :
    Program I (ℕ × Bool) eI (prodBitEncoding natBitEncoding boolBitEncoding) :=
  arg.fanout (constant eI boolBitEncoding flag)

/-- Running the program `portProgram flag arg` on `i` returns `(arg.run i,flag)`. -/
@[simp] theorem portProgram_run (flag : Bool) (arg : Program I ℕ eI natBitEncoding) (i : I) :
    (portProgram flag arg).run i = (arg.run i,flag) := by
  simp [portProgram]

/-- A list of one, two, three or four values. -/
def list1 {α : Type} {eα : BitEncoding α} (a : Program I α eI eα) : Program I (List α) eI (listBitEncoding eα) :=
  (singletonFramedList eα).comp a

/-- The program prepending the output of `a` to the list output of `l`. -/
def consP {α : Type} {eα : BitEncoding α} (a : Program I α eI eα) (l : Program I (List α) eI (listBitEncoding eα)) :
    Program I (List α) eI (listBitEncoding eα) :=
  (consFramedList eα).comp (a.fanout l)

/-- Running the program `list1 a` on `i` returns `[a.run i]`. -/
@[simp] theorem list1_run {α : Type} {eα : BitEncoding α} (a : Program I α eI eα) (i : I) :
    (list1 a).run i = [a.run i] := by simp [list1,singletonFramedList_run]

/-- Running the program `consP a l` on `i` returns `a.run i :: l.run i`. -/
@[simp] theorem consP_run {α : Type} {eα : BitEncoding α} (a : Program I α eI eα)
    (l : Program I (List α) eI (listBitEncoding eα)) (i : I) : (consP a l).run i = a.run i :: l.run i := by
  simp [consP]

/-- The bit encoding of a list of ports. -/
abbrev portsBits : BitEncoding (List (ℕ × Bool)) := listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)

/-- A node with a coupon label. -/
def labelNode (label : Program I ℕ eI natBitEncoding) (ports : Program I (List (ℕ × Bool)) eI portsBits) :
    Program I MacroVertex eI macroVertexBits :=
  ((sumInl natBitEncoding exprBits).comp label).fanout ports

/-- A node with an owner recipe. -/
def recipeNode (recipe : Program I Expr eI exprBits) (ports : Program I (List (ℕ × Bool)) eI portsBits) :
    Program I MacroVertex eI macroVertexBits :=
  ((sumInr natBitEncoding exprBits).comp recipe).fanout ports

/-- Running the program `labelNode label ports` on `i` returns `(.inl (label.run i),ports.run i)`. -/
@[simp] theorem labelNode_run (label : Program I ℕ eI natBitEncoding) (ports : Program I (List (ℕ × Bool)) eI portsBits)
    (i : I) : (labelNode label ports).run i = (.inl (label.run i),ports.run i) := by simp [labelNode]

/-- Running the program `recipeNode recipe ports` on `i` returns `(.inr (recipe.run i),ports.run
i)`. -/
@[simp] theorem recipeNode_run (recipe : Program I Expr eI exprBits) (ports : Program I (List (ℕ × Bool)) eI portsBits)
    (i : I) : (recipeNode recipe ports).run i = (.inr (recipe.run i),ports.run i) := by simp [recipeNode]

/-- A corner node. -/
def cornerProgram (label leg hin hout : Program I ℕ eI natBitEncoding) : Program I MacroVertex eI macroVertexBits :=
  labelNode label (consP (portProgram false leg) (consP (portProgram false hin) (list1 (portProgram false hout))))

/-- Running the program `cornerProgram label leg hin hout` on `i` returns `cornerNode (label.run i)
(leg.run i) (hin.run i) (hout.run i)`. -/
@[simp] theorem cornerProgram_run (label leg hin hout : Program I ℕ eI natBitEncoding) (i : I) :
    (cornerProgram label leg hin hout).run i = cornerNode (label.run i) (leg.run i) (hin.run i) (hout.run i) := by
  simp [cornerProgram,cornerNode]

end Small

/-! ### Projections of a vertex record -/

/-- The program reading the shore of a vertex record. -/
def pS : Program VertexRecord Bool vertexRecordBits boolBitEncoding :=
  projectFirst boolBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding pairBits))

/-- The program reading the tail of a vertex record. -/
def pTail : Program VertexRecord (ℕ × List (ℕ × ℕ)) vertexRecordBits (prodBitEncoding natBitEncoding (listBitEncoding pairBits)) :=
  projectSecond boolBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding pairBits))

/-- The program reading the field number of a vertex record. -/
def pN : Program VertexRecord ℕ vertexRecordBits natBitEncoding :=
  (projectFirst natBitEncoding (listBitEncoding pairBits)).comp pTail

/-- The program reading the darts with their host ribbons of a vertex record. -/
def pDH : Program VertexRecord (List (ℕ × ℕ)) vertexRecordBits (listBitEncoding pairBits) :=
  (projectSecond natBitEncoding (listBitEncoding pairBits)).comp pTail

/-- The program reading the darts of a vertex record. -/
def pDarts : Program VertexRecord (List ℕ) vertexRecordBits (listBitEncoding natBitEncoding) :=
  (mapFramedList (projectFirst natBitEncoding natBitEncoding)).comp pDH

/-- The program reading the later darts with their host ribbons of a vertex record. -/
def pRestH : Program VertexRecord (List (ℕ × ℕ)) vertexRecordBits (listBitEncoding pairBits) :=
  (dropFirstFramedList pairBits).comp pDH

/-- The program reading the later darts of a vertex record. -/
def pRest : Program VertexRecord (List ℕ) vertexRecordBits (listBitEncoding natBitEncoding) :=
  (mapFramedList (projectFirst natBitEncoding natBitEncoding)).comp pRestH

/-- The program reading the first dart of a vertex record. -/
def pFirst : Program VertexRecord ℕ vertexRecordBits natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp ((constant vertexRecordBits natBitEncoding 0).fanout pDarts)

/-- The program reading the host input of the first dart of a vertex record. -/
def pHinFirst : Program VertexRecord ℕ vertexRecordBits natBitEncoding :=
  (projectSecond natBitEncoding natBitEncoding).comp
    ((selectFramedListGetD pairBits (0,0)).comp ((constant vertexRecordBits natBitEncoding 0).fanout pDH))

/-- The program reading the last dart of a vertex record. -/
def pLast : Program VertexRecord ℕ vertexRecordBits natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp
    ((subtract.comp (((lengthFramedList natBitEncoding).comp pDarts).fanout (constant vertexRecordBits natBitEncoding 1))).fanout
      pDarts)

section Proj

variable (s : Bool) (n f h : ℕ) (rest : List (ℕ × ℕ))

/-- Running the program `pS` on `(s,n,(f,h) :: rest)` returns `s`. -/
@[simp] theorem pS_run : pS.run (s,n,(f,h) :: rest) = s := rfl
/-- Running the program `pN` on `(s,n,(f,h) :: rest)` returns `n`. -/
@[simp] theorem pN_run : pN.run (s,n,(f,h) :: rest) = n := rfl
/-- Running the program `pDH` on `(s,n,(f,h) :: rest)` returns `(f,h) :: rest`. -/
@[simp] theorem pDH_run : pDH.run (s,n,(f,h) :: rest) = (f,h) :: rest := rfl
/-- Running the program `pDarts` on `(s,n,(f,h) :: rest)` returns `f :: rest.map Prod.fst`. -/
@[simp] theorem pDarts_run : pDarts.run (s,n,(f,h) :: rest) = f :: rest.map Prod.fst := by
  simp [pDarts,pDH,pTail,projectFirst_fun]
/-- Running the program `pRestH` on `(s,n,(f,h) :: rest)` returns `rest`. -/
@[simp] theorem pRestH_run : pRestH.run (s,n,(f,h) :: rest) = rest := by simp [pRestH,pDH,pTail]
/-- Running the program `pRest` on `(s,n,(f,h) :: rest)` returns `rest.map Prod.fst`. -/
@[simp] theorem pRest_run : pRest.run (s,n,(f,h) :: rest) = rest.map Prod.fst := by
  simp [pRest,projectFirst_fun]
/-- Running the program `pFirst` on `(s,n,(f,h) :: rest)` returns `f`. -/
@[simp] theorem pFirst_run : pFirst.run (s,n,(f,h) :: rest) = f := by simp [pFirst,selectFramedListGetD_run]
/-- Running the program `pHinFirst` on `(s,n,(f,h) :: rest)` returns `h`. -/
@[simp] theorem pHinFirst_run : pHinFirst.run (s,n,(f,h) :: rest) = h := by
  simp [pHinFirst,selectFramedListGetD_run]

/-- Running the program `pLast` on `(s,n,(f,h) :: rest)` returns `(f :: rest.map Prod.fst).getLast
(List.cons_ne_nil _ _)`. -/
theorem pLast_run : pLast.run (s,n,(f,h) :: rest) =
    (f :: rest.map Prod.fst).getLast (List.cons_ne_nil _ _) := by
  simp only [pLast,Program.comp_run,Program.fanout_run,selectFramedListGetD_run,subtract_run,lengthFramedList_run,
    constant_run,pDarts_run]
  rw [List.getLast_eq_getElem]
  simp

end Proj

/-! ### The ribbons of a gadget by codes -/

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field)

section Codes

variable {I : Type} {eI : BitEncoding I}

/-- The string code of a grade. -/
def strCodeProgram (s : Program I Bool eI boolBitEncoding) (j : Program I ℕ eI natBitEncoding) :
    Program I ℕ eI natBitEncoding :=
  add.comp ((boolChoice natBitEncoding (fun b => 3 + if b then E.N else 0) s).fanout
    (subtract.comp (j.fanout (constant eI natBitEncoding 1))))

/-- Running the program `strCodeProgram T E s j` on `i` returns `strCode T E (s.run i) (j.run i)`. -/
@[simp] theorem strCodeProgram_run (s : Program I Bool eI boolBitEncoding) (j : Program I ℕ eI natBitEncoding) (i : I) :
    (strCodeProgram T E s j).run i = strCode T E (s.run i) (j.run i) := by
  simp [strCodeProgram,strCode,add_run]

/-- The predecessor grade. -/
def predGradeProgram (g : Program I ℕ eI natBitEncoding) : Program I ℕ eI natBitEncoding :=
  (selectByBool natBitEncoding).comp ((equal.comp (g.fanout (constant eI natBitEncoding 1))).fanout
    ((constant eI natBitEncoding E.N).fanout (subtract.comp (g.fanout (constant eI natBitEncoding 1)))))

/-- Running the program `predGradeProgram T E g` on `i` returns `predGrade E.N (g.run i)`. -/
@[simp] theorem predGradeProgram_run (g : Program I ℕ eI natBitEncoding) (i : I) :
    (predGradeProgram T E g).run i = predGrade E.N (g.run i) := by
  simp only [predGradeProgram,Program.comp_run,Program.fanout_run,selectByBool_run,equal_run,constant_run,
    subtract_run,predGrade]
  by_cases h : g.run i = 1 <;> simp [h]

end Codes

/-- The context of one visit of the tail: shore, darts, and the number of further darts. -/
abbrev visitCtxBits : BitEncoding (Bool × List ℕ × ℕ) :=
  prodBitEncoding boolBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding)

/-- The bit encoding of a visit of the tail. -/
abbrev visitBits : BitEncoding ((ℕ × ℕ) × (Bool × List ℕ × ℕ)) := prodBitEncoding pairBits visitCtxBits

/-- The triple of one visit `(i, e)` of the tail: the grade `gradeOf N (k + 1 - i)`, the dart
`d_i` and the next dart `e`. -/
def visitGrade : Program ((ℕ × ℕ) × (Bool × List ℕ × ℕ)) ℕ visitBits natBitEncoding :=
  let i := (projectFirst natBitEncoding natBitEncoding).comp (projectFirst pairBits visitCtxBits)
  let ctx := projectSecond pairBits visitCtxBits
  let k := (projectSecond (listBitEncoding natBitEncoding) natBitEncoding).comp
    ((projectSecond boolBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding)).comp ctx)
  gradeProgram E.N (subtract.comp ((successor.comp k).fanout i))

/-- The program reading the previous dart of a visit. -/
def visitPrev : Program ((ℕ × ℕ) × (Bool × List ℕ × ℕ)) ℕ visitBits natBitEncoding :=
  let i := (projectFirst natBitEncoding natBitEncoding).comp (projectFirst pairBits visitCtxBits)
  let ctx := projectSecond pairBits visitCtxBits
  let darts := (projectFirst (listBitEncoding natBitEncoding) natBitEncoding).comp
    ((projectSecond boolBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding)).comp ctx)
  (selectFramedListGetD natBitEncoding 0).comp (i.fanout darts)

/-- The program reading the next dart of a visit. -/
abbrev visitNext : Program ((ℕ × ℕ) × (Bool × List ℕ × ℕ)) ℕ visitBits natBitEncoding :=
  (projectSecond natBitEncoding natBitEncoding).comp (projectFirst pairBits visitCtxBits)

/-- The program reading the shore of a visit. -/
abbrev visitShore : Program ((ℕ × ℕ) × (Bool × List ℕ × ℕ)) Bool visitBits boolBitEncoding :=
  (projectFirst boolBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding)).comp
    (projectSecond pairBits visitCtxBits)

/-- Running the program `visitGrade T E` on `((i,e),(s,darts,k))` returns `gradeOf E.N (k + 1 - i)`. -/
@[simp] theorem visitGrade_run (i e : ℕ) (s : Bool) (darts : List ℕ) (k : ℕ) :
    (visitGrade T E).run ((i,e),(s,darts,k)) = gradeOf E.N (k + 1 - i) := by
  simp only [visitGrade,gradeProgram_run,Program.comp_run,Program.fanout_run,subtract_run,successor_run,
    projectFirst_run,projectSecond_run,gradeOf]

/-- Running the program `visitPrev` on `((i,e),(s,darts,k))` returns `darts[i]?.getD 0`. -/
@[simp] theorem visitPrev_run (i e : ℕ) (s : Bool) (darts : List ℕ) (k : ℕ) :
    visitPrev.run ((i,e),(s,darts,k)) = darts[i]?.getD 0 := by
  simp [visitPrev,selectFramedListGetD_run]

/-- The codes of one visit of the tail. -/
def visitCodesProgram : Program ((ℕ × ℕ) × (Bool × List ℕ × ℕ)) (List (ℕ × ℕ)) visitBits (listBitEncoding pairBits) :=
  consP ((nameProgram 0 visitPrev).fanout (strCodeProgram T E visitShore (visitGrade T E)))
    (consP ((nameProgram 1 visitPrev).fanout (strCodeProgram T E visitShore (constant visitBits natBitEncoding 1)))
      (list1 ((nameProgram 2 visitNext).fanout (strCodeProgram T E visitShore (predGradeProgram T E (visitGrade T E))))))

/-- Running the program `visitCodesProgram T E` on `((i,e),(s,darts,k))` returns `tailVisitCodes T E
seedName s (gradeOf E.N (k + 1 - i),darts[i]?.getD 0,e)`. -/
theorem visitCodesProgram_run (i e : ℕ) (s : Bool) (darts : List ℕ) (k : ℕ) :
    (visitCodesProgram T E).run ((i,e),(s,darts,k)) =
      tailVisitCodes T E seedName s (gradeOf E.N (k + 1 - i),darts[i]?.getD 0,e) := by
  simp [visitCodesProgram,tailVisitCodes]

/-- The context of the tail of a vertex. -/
def tailCtx : Program VertexRecord (Bool × List ℕ × ℕ) vertexRecordBits visitCtxBits :=
  pS.fanout (pDarts.fanout ((lengthFramedList natBitEncoding).comp pRest))

/-- The codes of the tail visits of a vertex. -/
def tailCodesProgram : Program VertexRecord (List (ℕ × ℕ)) vertexRecordBits (listBitEncoding pairBits) :=
  (flatMapWith (visitCodesProgram T E)).comp (((enumerateFramedList natBitEncoding).comp pRest).fanout tailCtx)

/-- Running the tail codes program returns the codes of the tail triples. -/
theorem tailCodesProgram_run (s : Bool) (n f h : ℕ) (rest : List (ℕ × ℕ)) :
    (tailCodesProgram T E).run (s,n,(f,h) :: rest) =
      (tailTriples E.N (gradeOf E.N ((rest.map Prod.fst).length + 1)) f (rest.map Prod.fst)).flatMap
        (tailVisitCodes T E seedName s) := by
  rw [tailTriples_closed E.N E.N_pos]
  simp only [tailCodesProgram,tailCtx,Program.comp_run,Program.fanout_run,flatMapWith_run,enumerateFramedList_run,
    pRest_run,pS_run,pDarts_run,lengthFramedList_run]
  simp only [List.mapIdx_eq_zipIdx_map,List.flatMap_map,List.length_map]
  exact List.flatMap_congr fun a _ => visitCodesProgram_run T E _ _ _ _ _

/-- The code of the decoder input word of the state of a vertex. -/
def zCodeProgram : Program VertexRecord ℕ vertexRecordBits natBitEncoding :=
  add.comp ((boolChoice natBitEncoding (fun b => 3 + 2 * E.N + if b then E.fieldCount false else 0) pS).fanout pN)

/-- Running the program `zCodeProgram T E` on `(s,n,(f,h) :: rest)` returns `zCode T E s n`. -/
@[simp] theorem zCodeProgram_run (s : Bool) (n f h : ℕ) (rest : List (ℕ × ℕ)) :
    (zCodeProgram T E).run (s,n,(f,h) :: rest) = zCode T E s n := by
  cases s <;> simp [zCodeProgram,zCode,add_run]

/-- The bit encoding of a number with a shore. -/
abbrev nbBits : BitEncoding (ℕ × Bool) := prodBitEncoding natBitEncoding boolBitEncoding

/-- `(seedName t d, code of the strand of s)`. -/
def strandRibbon (t : ℕ) : Program (ℕ × Bool) (ℕ × ℕ) nbBits pairBits :=
  (nameProgram t (projectFirst natBitEncoding boolBitEncoding)).fanout
    (boolChoice natBitEncoding strandCode (projectSecond natBitEncoding boolBitEncoding))

/-- Running the program `strandRibbon t` on `(d,s)` returns `(seedName t d,strandCode s)`. -/
@[simp] theorem strandRibbon_run (t d : ℕ) (s : Bool) : (strandRibbon t).run (d,s) = (seedName t d,strandCode s) := by
  simp [strandRibbon]

/-- **The ribbons of the gadget of a vertex by codes.** -/
def gadgetCodesProgram : Program VertexRecord (List (ℕ × ℕ)) vertexRecordBits (listBitEncoding pairBits) :=
  let c1 := (mapWith (strandRibbon 4)).comp (pDarts.fanout pS)
  let c2 := (mapFramedList ((nameProgram 8 (Program.identity natBitEncoding)).fanout
    (constant natBitEncoding natBitEncoding hostCode))).comp pDarts
  let c3 := consP ((nameProgram 7 pFirst).fanout (constant vertexRecordBits natBitEncoding hostCode))
    (consP ((nameProgram 5 pFirst).fanout (boolChoice natBitEncoding strandCode pS))
      (list1 ((nameProgram 6 pFirst).fanout (zCodeProgram T E))))
  let c4 := (mapWith (strandRibbon 3)).comp (pRest.fanout pS)
  let c6 := list1 ((nameProgram 0 pLast).fanout (strCodeProgram T E pS (constant vertexRecordBits natBitEncoding 1)))
  appendBoth (appendBoth (appendBoth (appendBoth c1 c2) c3) c4) (appendBoth (tailCodesProgram T E) c6)

/-- Running the program `gadgetCodesProgram T E` on `(s,n,(f,h) :: rest)` returns `gadgetCodes T E
seedName s n f (rest.map Prod.fst)`. -/
theorem gadgetCodesProgram_run (s : Bool) (n f h : ℕ) (rest : List (ℕ × ℕ)) :
    (gadgetCodesProgram T E).run (s,n,(f,h) :: rest) = gadgetCodes T E seedName s n f (rest.map Prod.fst) := by
  simp only [gadgetCodesProgram,appendBoth_run,Program.comp_run,Program.fanout_run,mapWith_run,mapFramedList_run,
    pDarts_run,pS_run,pRest_run,strandRibbon_run,consP_run,list1_run,nameProgram_run,pFirst_run,constant_run,
    boolChoice_run,zCodeProgram_run,strCodeProgram_run,tailCodesProgram_run,pLast_run]
  simp [gadgetCodes,List.map_map,Function.comp_def]

/-! ### The nodes of a gadget -/

/-- The keys `(s, n)` of the normalized states. -/
def stateKeys : List (Bool × ℕ) := [false,true].flatMap fun s => (List.range (E.fieldCount s)).map (s,·)

/-- Every field number below the field count gives a state key. -/
theorem mem_stateKeys (s : Bool) (n : ℕ) (hn : n < E.fieldCount s) : (s,n) ∈ stateKeys T E := by
  cases s <;> simp [stateKeys,hn]

/-- The keys `(s, g)` of the grades. -/
def gradeKeys : List (Bool × ℕ) := [false,true].flatMap fun s => (List.range E.N).map fun g => (s,g + 1)

/-- Every grade in range gives a grade key. -/
theorem mem_gradeKeys (s : Bool) (g : ℕ) (h1 : 1 ≤ g) (h2 : g ≤ E.N) : (s,g) ∈ gradeKeys T E := by
  have : ∃ a < E.N, a + 1 = g := ⟨g - 1,by omega,by omega⟩
  cases s <;> simpa [gradeKeys] using this

/-- The bit encoding of a shore with a number. -/
abbrev bnBits : BitEncoding (Bool × ℕ) := prodBitEncoding boolBitEncoding natBitEncoding

/-- The decoder of a state. -/
def decTable : Program (Bool × ℕ) ℕ bnBits natBitEncoding :=
  fixedFiniteValueTableProgram bnBits natBitEncoding (stateKeys T E) (fun k => E.dec k.1 k.2) 0

/-- The completed vertex state of a state. -/
def vnodeTable : Program (Bool × ℕ) Expr bnBits exprBits :=
  fixedFiniteValueTableProgram bnBits exprBits (stateKeys T E) (fun k => E.vnode k.1 k.2) (E.vnode false 0)

/-- The junction of a grade. -/
def jnTable : Program (Bool × ℕ) Expr bnBits exprBits :=
  fixedFiniteValueTableProgram bnBits exprBits (gradeKeys T E) (fun k => E.jn k.1 k.2) (E.jn false 1)

/-- Under `hn`, running the program `decTable T E` on `(s,n)` returns `E.dec s n`. -/
theorem decTable_run (s : Bool) (n : ℕ) (hn : n < E.fieldCount s) : (decTable T E).run (s,n) = E.dec s n :=
  fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_stateKeys T E s n hn)

/-- Under `hn`, running the program `vnodeTable T E` on `(s,n)` returns `E.vnode s n`. -/
theorem vnodeTable_run (s : Bool) (n : ℕ) (hn : n < E.fieldCount s) : (vnodeTable T E).run (s,n) = E.vnode s n :=
  fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_stateKeys T E s n hn)

/-- Under `h1` and `h2`, running the program `jnTable T E` on `(s,g)` returns `E.jn s g`. -/
theorem jnTable_run (s : Bool) (g : ℕ) (h1 : 1 ≤ g) (h2 : g ≤ E.N) : (jnTable T E).run (s,g) = E.jn s g :=
  fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_gradeKeys T E s g h1 h2)

/-- The two nodes of one visit of the tail. -/
def visitNodesProgram : Program ((ℕ × ℕ) × (Bool × List ℕ × ℕ)) (List MacroVertex) visitBits
    (listBitEncoding macroVertexBits) :=
  consP (recipeNode ((jnTable T E).comp (visitShore.fanout (visitGrade T E)))
      (consP (portProgram false (nameProgram 0 visitPrev)) (consP (portProgram true (nameProgram 1 visitPrev))
        (list1 (portProgram true (nameProgram 2 visitNext))))))
    (list1 (labelNode (boolChoice natBitEncoding T.strip visitShore)
      (consP (portProgram false (nameProgram 3 visitNext)) (consP (portProgram false (nameProgram 2 visitNext))
        (consP (portProgram false (nameProgram 4 visitNext)) (list1 (portProgram true (nameProgram 0 visitNext))))))))

/-- Running the program `visitNodesProgram T E` on `((i,e),(s,darts,k))` returns `tailVisitNodes T E
seedName s (gradeOf E.N (k + 1 - i),darts[i]?.getD 0,e)`. -/
theorem visitNodesProgram_run (i e : ℕ) (s : Bool) (darts : List ℕ) (k : ℕ) :
    (visitNodesProgram T E).run ((i,e),(s,darts,k)) =
      tailVisitNodes T E seedName s (gradeOf E.N (k + 1 - i),darts[i]?.getD 0,e) := by
  simp only [visitNodesProgram,consP_run,list1_run,recipeNode_run,labelNode_run,Program.comp_run,Program.fanout_run,
    portProgram_run,nameProgram_run,visitPrev_run,visitGrade_run,boolChoice_run,tailVisitNodes,junctionNode,stripNode]
  rw [jnTable_run T E _ _ (gradeOf_pos _ _) (gradeOf_le _ _ E.N_pos)]
  simp

/-- The tail nodes of a vertex. -/
def tailNodesProgram : Program VertexRecord (List MacroVertex) vertexRecordBits (listBitEncoding macroVertexBits) :=
  (flatMapWith (visitNodesProgram T E)).comp (((enumerateFramedList natBitEncoding).comp pRest).fanout tailCtx)

/-- Running the program `tailNodesProgram T E` on `(s,n,(f,h) :: rest)` returns the value of
`tailNodes` given in the statement. -/
theorem tailNodesProgram_run (s : Bool) (n f h : ℕ) (rest : List (ℕ × ℕ)) :
    (tailNodesProgram T E).run (s,n,(f,h) :: rest) =
      tailNodes T E s seedName (gradeOf E.N ((rest.map Prod.fst).length + 1)) f (rest.map Prod.fst) := by
  rw [tailNodes_eq,tailTriples_closed E.N E.N_pos]
  simp only [tailNodesProgram,tailCtx,Program.comp_run,Program.fanout_run,flatMapWith_run,enumerateFramedList_run,
    pRest_run,pS_run,pDarts_run,lengthFramedList_run]
  simp only [List.mapIdx_eq_zipIdx_map,List.flatMap_map,List.length_map]
  exact List.flatMap_congr fun a _ => visitNodesProgram_run T E _ _ _ _ _

/-- The corner label of a shore. -/
abbrev cornerLabel (s : Program VertexRecord Bool vertexRecordBits boolBitEncoding) :
    Program VertexRecord ℕ vertexRecordBits natBitEncoding :=
  boolChoice natBitEncoding T.L.corner s

/-- **The nodes of the gadget of a vertex.** -/
def gadgetNodesProgram : Program VertexRecord (List MacroVertex) vertexRecordBits (listBitEncoding macroVertexBits) :=
  let n1 := cornerProgram (cornerLabel T pS) (nameProgram 4 pFirst) pHinFirst (nameProgram 8 pFirst)
  let n2 := cornerProgram (cornerLabel T pS) (nameProgram 5 pFirst) (nameProgram 8 pFirst) (nameProgram 7 pFirst)
  let n3 := labelNode ((decTable T E).comp (pS.fanout pN))
    (consP (portProgram false (nameProgram 6 pFirst)) (list1 (portProgram false (nameProgram 5 pFirst))))
  let n4 := recipeNode ((vnodeTable T E).comp (pS.fanout pN))
    (consP (portProgram true (nameProgram 0 pFirst)) (list1 (portProgram true (nameProgram 6 pFirst))))
  let n5 := labelNode (constant vertexRecordBits natBitEncoding T.L.copy)
    (consP (portProgram false (nameProgram 4 pFirst))
      ((mapFramedList (portProgram false (nameProgram 3 (Program.identity natBitEncoding)))).comp pRest))
  consP n1 (consP n2 (consP n3 (consP n4 (consP n5 (tailNodesProgram T E)))))

/-- Under `hn`, running the program `gadgetNodesProgram T E` on `(s,n,(f,h) :: rest)` returns
`gadgetNodes T E seedName s n f (rest.map Prod.fst) h`. -/
theorem gadgetNodesProgram_run (s : Bool) (n f h : ℕ) (rest : List (ℕ × ℕ)) (hn : n < E.fieldCount s) :
    (gadgetNodesProgram T E).run (s,n,(f,h) :: rest) = gadgetNodes T E seedName s n f (rest.map Prod.fst) h := by
  simp only [gadgetNodesProgram,consP_run,list1_run,cornerProgram_run,labelNode_run,recipeNode_run,Program.comp_run,
    Program.fanout_run,portProgram_run,nameProgram_run,pFirst_run,pHinFirst_run,pS_run,pN_run,boolChoice_run,
    constant_run,mapFramedList_run,pRest_run,tailNodesProgram_run,decTable_run T E s n hn,
    vnodeTable_run T E s n hn]
  simp [gadgetNodes,decoderNode,vstateNode,copyNode,List.map_map,Function.comp_def]

/-- The corner of a further black dart, with the host ribbon it reads. -/
def otherCornerClient : Program ((ℕ × ℕ) × Bool) MacroVertex (prodBitEncoding pairBits boolBitEncoding) macroVertexBits :=
  let d := (projectFirst natBitEncoding natBitEncoding).comp (projectFirst pairBits boolBitEncoding)
  let hin := (projectSecond natBitEncoding natBitEncoding).comp (projectFirst pairBits boolBitEncoding)
  cornerProgram (boolChoice natBitEncoding T.L.corner (projectSecond pairBits boolBitEncoding))
    (nameProgram 4 d) hin (nameProgram 8 d)

/-- **The corners of the further black darts of a vertex.** -/
def otherCornersProgram : Program VertexRecord (List MacroVertex) vertexRecordBits (listBitEncoding macroVertexBits) :=
  (mapWith (otherCornerClient T)).comp (pRestH.fanout pS)

/-- Running the program `otherCornersProgram T` on `(s,n,(f,h) :: rest)` returns the value of
`rest.map` given in the statement. -/
theorem otherCornersProgram_run (s : Bool) (n f h : ℕ) (rest : List (ℕ × ℕ)) :
    (otherCornersProgram T).run (s,n,(f,h) :: rest) =
      rest.map fun p => cornerNode (T.L.corner s) (seedName 4 p.1) p.2 (seedName 8 p.1) := by
  simp [otherCornersProgram,otherCornerClient]

end

end SymPlGH.Record.Direct
