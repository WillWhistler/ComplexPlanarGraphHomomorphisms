module

public import SymPlGH.Decision.Even.Exist.SlotTable
public import SymPlGH.Decision.Even.Exist.PieceLayout
public import SymPlGH.Decision.Even.Exist.Headers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The frame of an even certificate

Section 42 and Theorem 42.2, the construction at FRT: the integer data of the even
certificate constructed at FRT. A frame (`CertFrame`) holds the numbers of the construction: the colours, the replica
base and the grades, the names and the whole letters with their dimensions, the letters of the strings of the
entrance, the currents of the banks with their products and transports, the vacua of the terms of the coupons, the
vertex coupons, the codes of the blocks of the decompositions, the paths of the names and the completion generators.

From a frame the slots of the certificate are named (`SlotName`) and listed (`slotNames`); the slot of a name is its
position in the list (`pos`). The roles of the certificate point to these positions: the roles of the table
(`roles`), of the entrance (`entRoles`), of the coupons (`cpnRoles`), of the banks (`bankRoles`), of the decoders of
the unit (`udecRoles`), of the pieces (`pRoles`), of the cups (`gRoles`) and of the names (`nRoles`). With the layout
(`lay`), the dimensions of the remainders (`dims`), the decompositions (`eblocks`), the generators (`catGens`) and the
actions of the reference (`actL`), they make the parts of the certificate (`parts`), which carry no matrix. The
matrices are an assignment of the names (`slots`), with the literal unit columns and identities fixed (`fullM`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct

/-- A term of a coupon of the frame: the currents of its two vacua, `none` for the empty word. -/
abbrev FTerm := Option ℕ × Option ℕ

/-- A vertex coupon of the frame: its grade, its field pair, the letter of its decoder word and its term. -/
abbrev FVn := ℕ × ℕ × ℕ × FTerm

/-- **The frame of an even certificate** (Section 42 and Theorem 42.2): the colours `q`, the replica base `q₀` and the
grades `N`; the names with their dimensions; the whole letters with their dimensions; the letters of the strings of
the entrance; the currents (shore, oriented letter, index of the dual current); the products (two currents and the
output current) and the transports (oriented letter, current, output current); the terms of the junctions, the
vertex coupons and the term of the edge coupon; the numbers and the codes of the blocks of the decompositions; the
paths of the names; the completion generators (name, oriented letter, block) with their terms. -/
structure CertFrame where
  q : ℕ
  q₀ : ℕ
  N : ℕ
  nN : ℕ
  ndim : ℕ → ℕ
  nL : ℕ
  ldim : ℕ → ℕ
  xs : Bool → ℕ → ℕ
  curs : List (Bool × Letter × ℕ)
  prods : List (ℕ × ℕ × ℕ)
  trans : List (Letter × ℕ × ℕ)
  jnT : Bool → ℕ → FTerm
  vns : Bool → List FVn
  edgeT : FTerm
  bm : ℕ → ℕ → ℕ
  bcode : ℕ → ℕ → ℕ → ℕ
  path : ℕ → List (Letter × ℕ)
  gens : List ((ℕ × Letter × ℕ) × List FTerm)

/-- **The names of the slots of an even certificate**: the Hadamard slot, the crossing, the column of ones, the
constant one, `ζ`, the column and the map of the edge coupon; the passages of the letters; the literal unit
columns; the decoders of the currents and of the vertex coupons; the class vectors and their transposes, the columns
and the maps of the junctions and of the vertex coupons; the vacua, products and transports of the banks and their
adjoints; the tensors of the pieces; the cups; the blocks of the decompositions; the columns and the maps of the
completion generators; the actions of the reference. -/
inductive SlotName
  | had | cross | ones | one | zeta | edge | edgeJ
  | pass (x : ℕ) (sh o : Bool)
  | unit (d a : ℕ)
  | rdec (i : ℕ)
  | vdec (sh : Bool) (n : ℕ)
  | vec (sh : Bool) (j : ℕ)
  | vecT (sh : Bool) (j : ℕ)
  | jnCol (sh : Bool) (j : ℕ)
  | jnJ (sh : Bool) (j : ℕ)
  | vnCol (sh : Bool) (n : ℕ)
  | vnJ (sh : Bool) (n : ℕ)
  | vac (i : ℕ)
  | prodR (p : ℕ)
  | prodS (p : ℕ)
  | transB (t : ℕ)
  | transS (t : ℕ)
  | piece (i : ℕ)
  | cup (x : ℕ) (b : Bool)
  | blk (c l k : ℕ)
  | genCol (g : ℕ)
  | genJ (g t : ℕ)
  | act (c : ℕ)
  deriving DecidableEq, Inhabited

namespace CertFrame

variable (F : CertFrame)

/-! ### Counts, dimensions and words -/

/-- The number of currents. -/
def nC : ℕ := F.curs.length
/-- The number of products. -/
def nP : ℕ := F.prods.length
/-- The number of transports. -/
def nT : ℕ := F.trans.length
/-- The number of vertex coupons of a shore. -/
def nV (sh : Bool) : ℕ := (F.vns sh).length
/-- The number of completion generators. -/
def nG : ℕ := F.gens.length
/-- The number of remainders: the names and the two orientations of every letter. -/
def nrem : ℕ := F.nN + 2 * F.nL
/-- The number of decoders. -/
def nDec : ℕ := 2 + F.nC + F.nV false + F.nV true
/-- The number of pieces. -/
def nTag : ℕ := 6 + 4 * F.nL + F.nDec

/-- The current of an index. -/
def cur (i : ℕ) : Bool × Letter × ℕ := F.curs.getD i default
/-- The product of an index. -/
def prod (p : ℕ) : ℕ × ℕ × ℕ := F.prods.getD p default
/-- The transport of an index. -/
def tr (t : ℕ) : Letter × ℕ × ℕ := F.trans.getD t default
/-- The vertex coupon of a shore and an index. -/
def vn (sh : Bool) (n : ℕ) : FVn := (F.vns sh).getD n default
/-- The completion generator of an index. -/
def gen (g : ℕ) : (ℕ × Letter × ℕ) × List FTerm := F.gens.getD g default

/-- The dimension of a letter, zero off the letters. -/
def dimL (x : ℕ) : ℕ := if x < F.nL then F.ldim x else 0

/-- The flat dimension of a word of letters. -/
def wd (W : Word) : ℕ := (dimsOf F.dimL W).prod

/-- **The dimensions of the remainders**: the names, then every letter in both orientations. -/
def dims : List ℕ := (List.range F.nN).map F.ndim ++ (List.range F.nL).flatMap fun x => List.replicate 2 (F.ldim x)

/-- The dimension of a code, `1` for the unit code `0`. -/
def cdimF (c : ℕ) : ℕ := if c = 0 then 1 else F.dims.getD (c - 1) 0

/-- The word of a term: the letters of the currents of its two vacua. -/
def termW (v : FTerm) : Word := (v.1.elim [] fun i => [(F.cur i).2.1]) ++ (v.2.elim [] fun i => [(F.cur i).2.1])

/-- The word of the junction of a shore and a grade. -/
def jnW (sh : Bool) (j : ℕ) : Word := [(F.xs sh j, false), (F.xs sh 1, true), (F.xs sh (predGrade F.N j), true)]

/-- The word of a vertex coupon. -/
def vnW (sh : Bool) (n : ℕ) : Word := [(F.xs sh (F.vn sh n).1, true), ((F.vn sh n).2.2.1, true)]

/-- The word of the edge coupon. -/
def edgeW : Word := [(F.xs true 1, false), (F.xs false 1, false)]

/-- The output word of a completion generator: the path word of its name and its letter. -/
def genOutW (g : ℕ) : Word := pathWord (F.path (F.gen g).1.1) ++ [(F.gen g).1.2.1]

/-- The input word of a completion generator: the path word of the code of its block. -/
def genInW (g : ℕ) : Word :=
  pathWord (F.path (F.bcode (F.gen g).1.1 (pieceRem F.nN (F.gen g).1.2.1) (F.gen g).1.2.2))

/-- The word of a completion generator: its output word and its bent input word. -/
def genW (g : ℕ) : Word := F.genOutW g ++ bentW (F.genInW g)

/-- The dimensions of the unit columns of the letters: the letter, its square, its strips and its passages. -/
def unitsLetters : List ℕ :=
  (List.range F.nL).flatMap fun x =>
    [F.ldim x, F.ldim x * F.ldim x, F.ldim x * F.q * F.ldim x, F.ldim x * F.q, F.q * F.ldim x]

/-- The dimensions of the unit columns of the junctions. -/
def unitsJn : List ℕ := [false, true].flatMap fun sh => (List.range F.N).map fun j => F.wd (F.jnW sh (j + 1))

/-- The dimensions of the unit columns of the vertex coupons. -/
def unitsVn : List ℕ := [false, true].flatMap fun sh => (List.range (F.nV sh)).map fun n => F.wd (F.vnW sh n)

/-- The dimensions of the unit columns of the completion generators. -/
def unitsGen : List ℕ :=
  (List.range F.nG).flatMap fun g => [F.wd (F.genW g), F.wd (F.genOutW g), F.wd (F.genInW g)]

/-- **The dimensions of the literal unit columns**: of every letter, its square, its strips and its passages, of
the empty word and of the edge, and of the words of the coupons and of the completion generators. -/
def unitDims : List ℕ := F.unitsLetters ++ [1, F.wd F.edgeW] ++ F.unitsJn ++ F.unitsVn ++ F.unitsGen

/-! ### The slots -/

/-- The names of the slots of the table and of the edge coupon. -/
def namesBase : List SlotName := [.had, .cross, .ones, .one, .zeta, .edge, .edgeJ]

/-- The names of the passages and cups of the letters. -/
def namesLetters : List SlotName :=
  (List.range F.nL).flatMap fun x =>
    [.pass x false false, .pass x false true, .pass x true false, .pass x true true, .cup x false, .cup x true]

/-- The names of the literal unit columns. -/
def namesUnits : List SlotName := F.unitDims.flatMap fun d => (List.range d).map (.unit d)

/-- The names of the readers and vacua of the currents. -/
def namesCurs : List SlotName := (List.range F.nC).flatMap fun i => [.rdec i, .vac i]

/-- The names of the class vectors, their transposes and the junctions of the grades. -/
def namesStrs : List SlotName :=
  [false, true].flatMap fun sh => (List.range F.N).flatMap fun j =>
    [.vec sh (j + 1), .vecT sh (j + 1), .jnCol sh (j + 1), .jnJ sh (j + 1)]

/-- The names of the decoders, columns and maps of the vertex coupons. -/
def namesVns : List SlotName :=
  [false, true].flatMap fun sh => (List.range (F.nV sh)).flatMap fun n => [.vdec sh n, .vnCol sh n, .vnJ sh n]

/-- The names of the products and their adjoints. -/
def namesProds : List SlotName := (List.range F.nP).flatMap fun p => [.prodR p, .prodS p]

/-- The names of the transports and their adjoints. -/
def namesTrans : List SlotName := (List.range F.nT).flatMap fun t => [.transB t, .transS t]

/-- The names of the tensors of the pieces. -/
def namesPieces : List SlotName := (List.range F.nTag).map .piece

/-- The names of the blocks of the decompositions. -/
def namesBlks : List SlotName :=
  (List.range (F.nrem + 1)).flatMap fun c => (List.range F.nrem).flatMap fun l => (List.range (F.bm c l)).map (.blk c l)

/-- The names of the columns and maps of the completion generators. -/
def namesGens : List SlotName :=
  (List.range F.nG).flatMap fun g => .genCol g :: (List.range (F.gen g).2.length).map (.genJ g)

/-- The names of the actions of the reference. -/
def namesActs : List SlotName := (List.range (F.dims.length + 1)).map .act

/-- **The names of the slots of the certificate.** -/
def slotNames : List SlotName :=
  namesBase ++ F.namesLetters ++ F.namesUnits ++ F.namesCurs ++ F.namesStrs ++ F.namesVns ++ F.namesProds ++
    F.namesTrans ++ F.namesPieces ++ F.namesBlks ++ F.namesGens ++ F.namesActs

/-- **The slot of a name**: its position in the list of the names. -/
@[irreducible] def pos (n : SlotName) : ℕ := F.slotNames.idxOf n

/-- The position of a slot name is its index in the list of slot names. -/
theorem pos_eq (n : SlotName) : F.pos n = F.slotNames.idxOf n := by unfold pos; rfl

/-! ### The roles -/

/-- The record of a letter: its dimension, its four passage slots, and the source one at both ends. -/
def letterRec (x : ℕ) : RoleLetter :=
  (F.ldim x, F.pos (.pass x false false), F.pos (.pass x false true), F.pos (.pass x true false),
    F.pos (.pass x true true), 1, 1)

/-- The literal unit columns of every listed dimension. -/
def units : List (ℕ × List ℕ) := F.unitDims.map fun d => (d, (List.range d).map fun a => F.pos (.unit d a))

/-- The index of the decoder of a vertex coupon. -/
def vdecIdx (sh : Bool) (n : ℕ) : ℕ := 2 + F.nC + (if sh then F.nV false else 0) + n

/-- **The decoders**: the decoders of the unit of both shores (the column of ones on the empty word), the reader of
every current on its dual letter, and the decoder of every vertex coupon on its dual letter. -/
def decs : List RoleDecoder :=
  [(0, false, [], F.pos .ones), (0, true, [], F.pos .ones)] ++
  (List.range F.nC).map (fun i => (0, (F.cur i).1, [((F.cur i).2.1.1, !(F.cur i).2.1.2)], F.pos (.rdec i))) ++
  (List.range (F.nV false)).map (fun n => (0, false, [((F.vn false n).2.2.1, true)], F.pos (.vdec false n))) ++
  (List.range (F.nV true)).map (fun n => (0, true, [((F.vn true n).2.2.1, true)], F.pos (.vdec true n)))

/-- **The roles of the table**: the letters, the unit columns, the Hadamard slot, the crossing at the source one,
no coupon, and the decoders. -/
def roles : EvenRoles :=
  ((List.range F.nL).map F.letterRec, F.units, F.pos .had, [F.pos .cross, F.pos .cross], [], F.decs)

/-- The strings of a shore: one whole letter per grade, with its class vector and its transpose. -/
def strings (sh : Bool) : List EntString :=
  (List.range F.N).map fun j => ([(F.xs sh (j + 1), false)], F.pos (.vec sh (j + 1)), F.pos (.vecT sh (j + 1)))

/-- **The entrance roles**: `ζ`, the column of ones as both gauges, the strings, the column of the edge coupon and
the constant one as the edge constant and its inverse. -/
def entRoles : EntRoles :=
  (F.pos .zeta, (F.pos .ones, F.pos .ones), (F.strings false, F.strings true), (F.pos .edge, F.pos .one, F.pos .one))

/-- The vacuum of a current of a term. -/
def vref (o : Option ℕ) : NFVac := o.map fun i => ((F.cur i).2.1, F.pos (.vac i))

/-- The term of a coupon in its map slot. -/
def term (J : SlotName) (v : FTerm) : NFTerm := (F.pos J, F.vref v.1, F.vref v.2)

/-- The junction of a shore and a grade. -/
def jnCp (sh : Bool) (j : ℕ) : NFCoupon := (F.jnW sh j, F.pos (.jnCol sh j), [F.term (.jnJ sh j) (F.jnT sh j)])

/-- The vertex coupon of a shore and an index. -/
def vnCp (sh : Bool) (n : ℕ) : VnRole :=
  ((F.vnW sh n, F.pos (.vnCol sh n), [F.term (.vnJ sh n) (F.vn sh n).2.2.2]), F.vdecIdx sh n, (F.vn sh n).1,
    F.pos .one, F.pos .one, (F.vn sh n).2.1)

/-- The edge coupon. -/
def edgeCp : NFCoupon := (F.edgeW, F.pos .edge, [F.term .edgeJ F.edgeT])

/-- **The coupon roles**: the junctions of every grade, the vertex coupons and the edge coupon. -/
def cpnRoles : CpnRoles :=
  (((List.range F.N).map fun j => F.jnCp false (j + 1), (List.range F.N).map fun j => F.jnCp true (j + 1)),
    ((List.range (F.nV false)).map (F.vnCp false), (List.range (F.nV true)).map (F.vnCp true)), F.edgeCp)

/-- The bank current of an index. -/
def curRole (i : ℕ) : BankCur := ((F.cur i).1, (F.cur i).2.1, F.pos (.vac i), (F.cur i).2.2)

/-- The bank product of an index. -/
def prodRole (p : ℕ) : BankProd := ((F.prod p).1, (F.prod p).2.1, (F.prod p).2.2, F.pos (.prodR p), F.pos (.prodS p))

/-- The bank transport of an index. -/
def transRole (t : ℕ) : BankTrans := ((F.tr t).1, (F.tr t).2.1, (F.tr t).2.2, F.pos (.transB t), F.pos (.transS t))

/-- **The bank roles**: the currents, products and transports, the reader of every current, and the constant one
as the reader constants and their inverses. -/
def bankRoles : BankRoles :=
  ((List.range F.nC).map F.curRole, (List.range F.nP).map F.prodRole, (List.range F.nT).map F.transRole,
    (List.range F.nC).map (fun i => (i, 2 + i)), ((F.pos .one, F.pos .one), (F.pos .one, F.pos .one)))

/-- **The decoders of the unit**: the first two decoders. -/
def udecRoles : UDecRoles := (0, 1)

/-- **The piece roles** of the table at the decoders. -/
def pRoles : PRoles := pieceRoles F.nN F.nL F.decs

/-- The layout before its pieces. -/
def lay₀ : EvenLayout := (F.nN, [F.q, F.q], 0, [], F.q₀, F.N)

/-- **The pieces**: the shape of every tag and the tensor slot of its piece. -/
def pieces : List (ℕ × List ℕ × ℕ) :=
  (List.range F.nTag).map fun i =>
    ((pieceShape F.lay₀ F.roles F.pRoles (F.pRoles.tag i)).1, (pieceShape F.lay₀ F.roles F.pRoles (F.pRoles.tag i)).2,
      F.pos (.piece i))

/-- **The layout**: the names, the two kinds of dimension `q` (the mark kind `A_L` first), the pieces, the replica
base and the grades. -/
def lay : EvenLayout := (F.nN, [F.q, F.q], 0, F.pieces, F.q₀, F.N)

/-- **The cup roles**: the two cups of every letter. -/
def gRoles : GRoles := (List.range F.nL).map fun x => (F.pos (.cup x false), F.pos (.cup x true))

/-- The completion generator of an index, with its word, column and terms. -/
def genRole (g : ℕ) : (ℕ × Letter × ℕ) × NFCoupon :=
  ((F.gen g).1, (F.genW g, F.pos (.genCol g),
    (List.range (F.gen g).2.length).map fun t => F.term (.genJ g t) ((F.gen g).2.getD t default)))

/-- **The name roles**: the paths of the names and the unit, and the completion generators. -/
def nRoles : NRoles := ((List.range (F.nN + 1)).map F.path, (List.range F.nG).map F.genRole)

/-! ### The parts -/

/-- **The decompositions**: for every code and remainder, the blocks with their codes and slots. -/
def eblocks : List (List (List (ℕ × List ℕ × ℕ))) :=
  (List.range (F.nrem + 1)).map fun c => (List.range F.nrem).map fun l =>
    (List.range (F.bm c l)).map fun k => (F.bcode c l k, [0], F.pos (.blk c l k))

/-- The generators of the terms of the coupons. -/
def cpnGens : List (List ℕ × List ℕ × ℕ) :=
  F.cpnRoles.all.flatMap fun cp => cp.2.2.map fun t => (remCodes F.pRoles (termWord t), remCodes F.pRoles cp.1, t.1)

/-- The vacua of the currents. -/
def vacGens : List (List ℕ × List ℕ × ℕ) :=
  F.bankRoles.curs.map fun m => ([], remCodes F.pRoles (curWord m), m.2.2.1)

/-- The products of the banks. -/
def prodGens : List (List ℕ × List ℕ × ℕ) :=
  F.bankRoles.prods.map fun p => (remCodes F.pRoles (curWord (F.bankRoles.cur p.1) ++ curWord (F.bankRoles.cur p.2.1)),
    remCodes F.pRoles (curWord (F.bankRoles.cur p.2.2.1)), p.2.2.2.1)

/-- The transports of the banks. -/
def transGens : List (List ℕ × List ℕ × ℕ) :=
  F.bankRoles.trans.map fun t => (remCodes F.pRoles ([t.1] ++ curWord (F.bankRoles.cur t.2.1)),
    remCodes F.pRoles (curWord (F.bankRoles.cur t.2.2.1) ++ [t.1]), t.2.2.2.1)

/-- The cups. -/
def cupGens : List (List ℕ × List ℕ × ℕ) :=
  (List.range F.nL).flatMap fun x => [false, true].map fun b =>
    ([], remCodes F.pRoles [(x, b), (x, !b)], cupSlot F.gRoles (x, b))

/-- The blocks of the decompositions. -/
def blkGens : List (List ℕ × List ℕ × ℕ) :=
  (List.range (F.nrem + 1)).flatMap fun c => (List.range F.nrem).flatMap fun l =>
    (List.range (F.bm c l)).map fun k => ([c, l + 1], [F.bcode c l k, 0], F.pos (.blk c l k))

/-- The terms of the completion generators. -/
def complGens : List (List ℕ × List ℕ × ℕ) :=
  F.nRoles.2.flatMap fun g => g.2.2.2.map fun t => (remCodes F.pRoles (termWord t), remCodes F.pRoles g.2.1, t.1)

/-- **The generators of the whole category**: the terms of the coupons, the vacua, products and transports of the
banks, the cups, the blocks and the terms of the completion generators. -/
def catGens : List (List ℕ × List ℕ × ℕ) :=
  F.cpnGens ++ F.vacGens ++ F.prodGens ++ F.transGens ++ F.cupGens ++ F.blkGens ++ F.complGens

/-- **The actions of the reference**: the identity of every code. -/
def actL : List (List ℕ) := (List.range (F.dims.length + 1)).map fun c => [F.pos (.act c)]

/-- **The headers**: the eight roles. -/
def hdr : List ℕ :=
  [Encodable.encode F.roles, Encodable.encode F.entRoles, Encodable.encode F.cpnRoles, Encodable.encode F.bankRoles,
    Encodable.encode udecRoles, Encodable.encode F.pRoles, Encodable.encode F.gRoles, Encodable.encode F.nRoles]

/-- **The size of a slot.** -/
def szOf : SlotName → ℕ × ℕ
  | .had => (F.q, F.q)
  | .cross => (F.q * F.q, F.q * F.q)
  | .ones => (F.q, 1)
  | .one => (1, 1)
  | .zeta => (1, 1)
  | .edge => (wdim F.roles F.edgeW, 1)
  | .edgeJ => (wdim F.roles F.edgeW, wdim F.roles (termWord (F.term .edgeJ F.edgeT)))
  | .pass x _ _ => (F.roles.dim x * F.q, F.q * F.roles.dim x)
  | .unit d _ => (d, 1)
  | .rdec i => (F.q, wdim F.roles [((F.cur i).2.1.1, !(F.cur i).2.1.2)])
  | .vdec sh n => (F.q, wdim F.roles [((F.vn sh n).2.2.1, true)])
  | .vec sh j => (strDim F.roles ([(F.xs sh j, false)], 0, 0), F.q)
  | .vecT sh j => (F.q, strDim F.roles ([(F.xs sh j, false)], 0, 0))
  | .jnCol sh j => (wdim F.roles (F.jnW sh j), 1)
  | .jnJ sh j => (wdim F.roles (F.jnW sh j), wdim F.roles (termWord (F.term (.jnJ sh j) (F.jnT sh j))))
  | .vnCol sh n => (wdim F.roles (F.vnW sh n), 1)
  | .vnJ sh n => (wdim F.roles (F.vnW sh n), wdim F.roles (termWord (F.term (.vnJ sh n) (F.vn sh n).2.2.2)))
  | .vac i => (F.roles.dim (F.cur i).2.1.1, 1)
  | .prodR p => (F.roles.dim (F.cur (F.prod p).2.2).2.1.1,
      F.roles.dim (F.cur (F.prod p).1).2.1.1 * F.roles.dim (F.cur (F.prod p).2.1).2.1.1)
  | .prodS p => (F.roles.dim (F.cur (F.prod p).1).2.1.1 * F.roles.dim (F.cur (F.prod p).2.1).2.1.1,
      F.roles.dim (F.cur (F.prod p).2.2).2.1.1)
  | .transB t => (F.roles.dim (F.cur (F.tr t).2.2).2.1.1 * F.roles.dim (F.tr t).1.1,
      F.roles.dim (F.tr t).1.1 * F.roles.dim (F.cur (F.tr t).2.1).2.1.1)
  | .transS t => (F.roles.dim (F.tr t).1.1 * F.roles.dim (F.cur (F.tr t).2.1).2.1.1,
      F.roles.dim (F.cur (F.tr t).2.2).2.1.1 * F.roles.dim (F.tr t).1.1)
  | .piece i => tagSize F.lay F.roles (F.pRoles.tag i)
  | .cup x _ => (F.roles.dim x * F.roles.dim x, 1)
  | .blk c l k => (F.cdimF (F.bcode c l k), F.cdimF c * F.cdimF (l + 1))
  | .genCol g => (wdim F.roles (F.genW g), 1)
  | .genJ g t => (wdim F.roles (F.genW g), wdim F.roles (termWord (F.term (.genJ g t) ((F.gen g).2.getD t default))))
  | .act c => (F.cdimF c, F.cdimF c)

/-- **The literal entries of a slot**: the unit columns and the identities of the actions. -/
def litN : SlotName → Option (List (List NumC))
  | .unit d a => some (unitLit d a)
  | .act c => some (idLit (F.cdimF c))
  | _ => none

/-- **The matrix list of the certificate.** -/
def codes : List (ℕ × ℕ × Option (List (List NumC))) :=
  F.slotNames.map fun n => ((F.szOf n).1, (F.szOf n).2, F.litN n)

/-- **The parts of the certificate.** -/
def parts : EvenParts := ⟨F.lay, F.hdr, F.dims, F.codes, F.eblocks, F.catGens, F.actL, F.actL⟩

/-- The matrix of a name, with the literal unit columns and identities. -/
def fullM (M : SlotName → FM) : SlotName → FM
  | .unit d a => unitCol d a
  | .act c => fid (F.cdimF c)
  | n => M n

/-- **The slots of the certificate** at an assignment of the names. -/
def slots (M : SlotName → FM) : List CertSlot :=
  F.slotNames.map fun n => ⟨(F.szOf n).1, (F.szOf n).2, F.litN n, F.fullM M n⟩

/-- The sizes and literals of the slots of a frame are its codes. -/
theorem slotMats_slots (M : SlotName → FM) : slotMats (F.slots M) = F.codes := by
  simp [slotMats, slots, codes, CertSlot.code]

/-- The matrices of the frame parts are the slot matrices. -/
theorem mats_parts' (M : SlotName → FM) : F.parts.mats = slotMats (F.slots M) := (F.slotMats_slots M).symm

end CertFrame

end SymPlGH.Decision.Even.Exist
