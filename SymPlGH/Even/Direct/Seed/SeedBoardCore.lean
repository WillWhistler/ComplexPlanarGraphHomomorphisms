module

public import SymPlGH.Even.Direct.Seed.SeedAssemble
public import SymPlGH.Complexity.Structured.FramedListFirstIndex

/-!
# The records of the seed vertices from the numeric tables of the board

Lemmas 14.2 and 14.3: from the site rows of the input (darts in the
inverse rotation order), its field marks, the rotation and pairing tables of its plane map and the
checkerboard bits, the program `boardCoreProgram` writes, site by site, the shore, the normalized
state (by a selector program), the black darts in rotation order with the host ribbon read by each
corner, and, edge by edge of `E_-`, the dropped letters at its two ends. `boardCore` is the same
function written with lists.

The inverse rotation is read by the first index of a dart in the rotation table, the face
predecessor as `pair ∘ rot⁻¹` (the face successor is `rot ∘ pair`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Record.Direct.SeedKit

noncomputable section

/-! ### The list function -/

/-- The checkerboard bit of a dart number. -/
def bitAt (bits : List Bool) (d : ℕ) : Bool := bits[d]?.getD false

/-- The black darts of a site row, in rotation order. -/
def blacksOf (bits : List Bool) (row : List ℕ) : List ℕ := row.reverse.filter (bitAt bits)

/-- The sites: shore, marks, black darts. -/
def sitesOf (rows left right : List (List ℕ)) (bits : List Bool) : List (Bool × List ℕ × List ℕ) :=
  (rows.mapIdx fun i row => (row,(left ++ right)[i]?.getD [])).mapIdx fun i p =>
    (decide (left.length ≤ i),p.2,blacksOf bits p.1)

/-- The inverse rotation, by the first index in the rotation table. -/
def rotPredOf (rot : List ℕ) (d : ℕ) : ℕ := rot.idxOf d

/-- The pairing, by the pairing table. -/
def pairOfT (pair : List ℕ) (d : ℕ) : ℕ := pair[d]?.getD 0

/-- The host ribbon read by the corner of a black dart: the host ribbon written after its face
predecessor `pair (rot⁻¹ d)`, after the fringe leaf when that predecessor is the first black dart
of its site. -/
def hinOf (firsts rot pair : List ℕ) (d : ℕ) : ℕ :=
  let p := pairOfT pair (rotPredOf rot d)
  if p ∈ firsts then seedName 7 p else seedName 8 p

/-- The dropped letter at the white angle after a black dart. -/
def dropOfT (lasts : List ℕ) (d : ℕ) : ℕ := if d ∈ lasts then seedName 0 d else seedName 1 d

/-- The first black dart of a site. -/
def firstOf (bl : List ℕ) : ℕ := bl[0]?.getD 0

/-- The last black dart of a site. -/
def lastOf (bl : List ℕ) : ℕ := bl[bl.length - 1]?.getD 0

/-- **The records of the seed vertices and the drops of the edges of `E_-`.** -/
def boardCore (sel : Bool → List ℕ → ℕ → ℕ) (rows left right : List (List ℕ)) (rot pair : List ℕ) (bits : List Bool) :
    List VertexRecord × List (ℕ × ℕ) :=
  let sites := sitesOf rows left right bits
  let firsts := sites.map fun t => firstOf t.2.2
  let lasts := sites.map fun t => lastOf t.2.2
  (sites.map fun t => (t.1,sel t.1 t.2.1 t.2.2.length,t.2.2.map fun d => (d,hinOf firsts rot pair d)),
    (sites.filter fun t => t.1).flatMap fun t =>
      t.2.2.map fun b => (dropOfT lasts b,dropOfT lasts (rotPredOf rot (pairOfT pair b))))

/-! ### The program -/

/-- The bit encoding of a row of numbers. -/
abbrev rowBits : BitEncoding (List ℕ) := listBitEncoding natBitEncoding
/-- The bit encoding of a list of rows. -/
abbrev rowsBits : BitEncoding (List (List ℕ)) := listBitEncoding rowBits
/-- The bit encoding of a list of bits. -/
abbrev bitsBits : BitEncoding (List Bool) := listBitEncoding boolBitEncoding

/-- The bit encoding of the board input. -/
abbrev boardInBits : BitEncoding ((List (List ℕ) × (List (List ℕ) × List (List ℕ))) × ((List ℕ × List ℕ) × List Bool)) :=
  prodBitEncoding (prodBitEncoding rowsBits (prodBitEncoding rowsBits rowsBits))
    (prodBitEncoding (prodBitEncoding rowBits rowBits) bitsBits)

/-- The bit encoding of a site. -/
abbrev siteBits : BitEncoding (Bool × List ℕ × List ℕ) := prodBitEncoding boolBitEncoding (prodBitEncoding rowBits rowBits)

/-- The black darts of a row. -/
def blacksProgram : Program (List ℕ × List Bool) (List ℕ) (prodBitEncoding rowBits bitsBits) rowBits :=
  let bitP : Program (ℕ × List Bool) Bool (prodBitEncoding natBitEncoding bitsBits) boolBitEncoding :=
    selectFramedListGetD boolBitEncoding false
  (mapFramedList (projectFirst natBitEncoding bitsBits)).comp
    ((filterFramedList bitP).comp
      ((attachRetainedToFramedList natBitEncoding bitsBits).comp
        ((reverseFramedList natBitEncoding).parallel (Program.identity bitsBits))))

/-- Running the program `blacksProgram` on `(row,bits)` returns `blacksOf bits row`. -/
theorem blacksProgram_run (row : List ℕ) (bits : List Bool) : blacksProgram.run (row,bits) = blacksOf bits row := by
  simp only [blacksProgram,Program.comp_run,Program.parallel_run,reverseFramedList_run,Program.identity_run,
    attachRetainedToFramedList_run,filterFramedList_run,mapFramedList_run,projectFirst_fun,blacksOf,List.filter_map]
  rw [List.map_map]
  simp [Function.comp_def,selectFramedListGetD_run]
  rfl

/-- The bit encoding of the input of the site client. -/
abbrev siteClientBits : BitEncoding ((ℕ × (List ℕ × List ℕ)) × (ℕ × List Bool)) :=
  prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding rowBits rowBits)) (prodBitEncoding natBitEncoding bitsBits)

/-- One site from its index, row and marks. -/
def siteClient : Program ((ℕ × (List ℕ × List ℕ)) × (ℕ × List Bool)) (Bool × List ℕ × List ℕ) siteClientBits siteBits :=
  let i := (projectFirst natBitEncoding (prodBitEncoding rowBits rowBits)).comp
    (projectFirst (prodBitEncoding natBitEncoding (prodBitEncoding rowBits rowBits)) (prodBitEncoding natBitEncoding bitsBits))
  let rm := (projectSecond natBitEncoding (prodBitEncoding rowBits rowBits)).comp
    (projectFirst (prodBitEncoding natBitEncoding (prodBitEncoding rowBits rowBits)) (prodBitEncoding natBitEncoding bitsBits))
  let ctx := projectSecond (prodBitEncoding natBitEncoding (prodBitEncoding rowBits rowBits)) (prodBitEncoding natBitEncoding bitsBits)
  let L := (projectFirst natBitEncoding bitsBits).comp ctx
  let bits := (projectSecond natBitEncoding bitsBits).comp ctx
  let shore := boolChoice boolBitEncoding (fun b => !b) (lessThan.comp (i.fanout L))
  shore.fanout (((projectSecond rowBits rowBits).comp rm).fanout
    (blacksProgram.comp (((projectFirst rowBits rowBits).comp rm).fanout bits)))

/-- Running the program `siteClient` on `((i,(row,mk)),(L,bits))` returns `(decide (L ≤
i),mk,blacksOf bits row)`. -/
theorem siteClient_run (i : ℕ) (row mk : List ℕ) (L : ℕ) (bits : List Bool) :
    siteClient.run ((i,(row,mk)),(L,bits)) = (decide (L ≤ i),mk,blacksOf bits row) := by
  simp only [siteClient,Program.fanout_run,Program.comp_run,boolChoice_run,lessThan_run,projectFirst_run,
    projectSecond_run,blacksProgram_run]
  by_cases h : i < L
  · simp [h]
  · simp [h]; omega

/-- The sites of the input. -/
def sitesProgram : Program ((List (List ℕ) × (List (List ℕ) × List (List ℕ))) × ((List ℕ × List ℕ) × List Bool))
    (List (Bool × List ℕ × List ℕ)) boardInBits (listBitEncoding siteBits) :=
  let rows := (projectFirst rowsBits (prodBitEncoding rowsBits rowsBits)).comp
    (projectFirst (prodBitEncoding rowsBits (prodBitEncoding rowsBits rowsBits)) (prodBitEncoding (prodBitEncoding rowBits rowBits) bitsBits))
  let lr := (projectSecond rowsBits (prodBitEncoding rowsBits rowsBits)).comp
    (projectFirst (prodBitEncoding rowsBits (prodBitEncoding rowsBits rowsBits)) (prodBitEncoding (prodBitEncoding rowBits rowBits) bitsBits))
  let left := (projectFirst rowsBits rowsBits).comp lr
  let marks := (appendFramedList rowBits).comp lr
  let bits := (projectSecond (prodBitEncoding rowBits rowBits) bitsBits).comp
    (projectSecond (prodBitEncoding rowsBits (prodBitEncoding rowsBits rowsBits)) (prodBitEncoding (prodBitEncoding rowBits rowBits) bitsBits))
  let zipped := (zipFramedListsWithDefault rowBits rowBits []).comp (rows.fanout marks)
  (mapWith siteClient).comp (((enumerateFramedList (prodBitEncoding rowBits rowBits)).comp zipped).fanout
    (((lengthFramedList rowBits).comp left).fanout bits))

/-- Running the program `sitesProgram` on `((rows,(left,right)),((rot,pair),bits))` returns `sitesOf
rows left right bits`. -/
theorem sitesProgram_run (rows left right : List (List ℕ)) (rot pair : List ℕ) (bits : List Bool) :
    sitesProgram.run ((rows,(left,right)),((rot,pair),bits)) = sitesOf rows left right bits := by
  simp only [sitesProgram,Program.comp_run,Program.fanout_run,mapWith_run,enumerateFramedList_run,
    zipFramedListsWithDefault_run,appendFramedList_run,lengthFramedList_run,projectFirst_run,projectSecond_run,sitesOf]
  simp only [List.mapIdx_eq_zipIdx_map,List.map_map]
  exact List.map_congr_left fun a _ => siteClient_run _ _ _ _ _

/-- The board context: first and last black darts of the sites, rotation and pairing tables. -/
abbrev ctxBits : BitEncoding ((List ℕ × List ℕ) × (List ℕ × List ℕ)) :=
  prodBitEncoding (prodBitEncoding rowBits rowBits) (prodBitEncoding rowBits rowBits)

section Ctx

variable {I : Type} {eI : BitEncoding I}

/-- The program of the rotation predecessor of a dart. -/
def rotPredProgram (d : Program I ℕ eI natBitEncoding) (rot : Program I (List ℕ) eI rowBits) : Program I ℕ eI natBitEncoding :=
  (firstIndexFramedList natBitEncoding).comp (d.fanout rot)

/-- Running the program `rotPredProgram d rot` on `i` returns `rotPredOf (rot.run i) (d.run i)`. -/
@[simp] theorem rotPredProgram_run (d : Program I ℕ eI natBitEncoding) (rot : Program I (List ℕ) eI rowBits) (i : I) :
    (rotPredProgram d rot).run i = rotPredOf (rot.run i) (d.run i) := by
  simp [rotPredProgram,rotPredOf]

/-- The program of the pair of a dart. -/
def pairProgram (d : Program I ℕ eI natBitEncoding) (pair : Program I (List ℕ) eI rowBits) : Program I ℕ eI natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp (d.fanout pair)

/-- Running the program `pairProgram d pair` on `i` returns `pairOfT (pair.run i) (d.run i)`. -/
@[simp] theorem pairProgram_run (d : Program I ℕ eI natBitEncoding) (pair : Program I (List ℕ) eI rowBits) (i : I) :
    (pairProgram d pair).run i = pairOfT (pair.run i) (d.run i) := by
  simp [pairProgram,pairOfT,selectFramedListGetD_run]

/-- The program naming a dart by `t` when it is in the set and by `u` otherwise. -/
def namedIf (t u : ℕ) (d : Program I ℕ eI natBitEncoding) (set : Program I (List ℕ) eI rowBits) :
    Program I ℕ eI natBitEncoding :=
  (selectByBool natBitEncoding).comp ((memProgram.comp (d.fanout set)).fanout ((nameProgram t d).fanout (nameProgram u d)))

/-- Running the program `namedIf t u d set` on `i` returns `if d.run i ∈ set.run i then seedName t
(d.run i) else seedName u (d.run i)`. -/
@[simp] theorem namedIf_run (t u : ℕ) (d : Program I ℕ eI natBitEncoding) (set : Program I (List ℕ) eI rowBits) (i : I) :
    (namedIf t u d set).run i = if d.run i ∈ set.run i then seedName t (d.run i) else seedName u (d.run i) := by
  simp only [namedIf,Program.comp_run,Program.fanout_run,selectByBool_run,memProgram_run,nameProgram_run]
  by_cases h : d.run i ∈ set.run i <;> simp [h]

end Ctx

/-- The bit encoding of a dart with the context. -/
abbrev dctxBits : BitEncoding (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) := prodBitEncoding natBitEncoding ctxBits

/-- The program reading the dart of a context. -/
abbrev cD : Program (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) ℕ dctxBits natBitEncoding := projectFirst natBitEncoding ctxBits
/-- The program reading the first darts of a context. -/
abbrev cFirsts : Program (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) (List ℕ) dctxBits rowBits :=
  ((projectFirst rowBits rowBits).comp (projectFirst (prodBitEncoding rowBits rowBits) (prodBitEncoding rowBits rowBits))).comp
    (projectSecond natBitEncoding ctxBits)
/-- The program reading the last darts of a context. -/
abbrev cLasts : Program (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) (List ℕ) dctxBits rowBits :=
  ((projectSecond rowBits rowBits).comp (projectFirst (prodBitEncoding rowBits rowBits) (prodBitEncoding rowBits rowBits))).comp
    (projectSecond natBitEncoding ctxBits)
/-- The program reading the rotation table of a context. -/
abbrev cRot : Program (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) (List ℕ) dctxBits rowBits :=
  ((projectFirst rowBits rowBits).comp (projectSecond (prodBitEncoding rowBits rowBits) (prodBitEncoding rowBits rowBits))).comp
    (projectSecond natBitEncoding ctxBits)
/-- The program reading the pairing table of a context. -/
abbrev cPair : Program (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) (List ℕ) dctxBits rowBits :=
  ((projectSecond rowBits rowBits).comp (projectSecond (prodBitEncoding rowBits rowBits) (prodBitEncoding rowBits rowBits))).comp
    (projectSecond natBitEncoding ctxBits)

/-- A black dart with the host ribbon its corner reads. -/
def hinClient : Program (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) (ℕ × ℕ) dctxBits pairBits :=
  cD.fanout (namedIf 7 8 (pairProgram (rotPredProgram cD cRot) cPair) cFirsts)

/-- Running the program `hinClient` on `(d,((firsts,lasts),(rot,pair)))` returns `(d,hinOf firsts
rot pair d)`. -/
theorem hinClient_run (d : ℕ) (firsts lasts rot pair : List ℕ) :
    hinClient.run (d,((firsts,lasts),(rot,pair))) = (d,hinOf firsts rot pair d) := by
  simp [hinClient,hinOf]

/-- The drops at the two ends of the edge of a black dart of the shore R. -/
def dropClient : Program (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) (ℕ × ℕ) dctxBits pairBits :=
  (namedIf 0 1 cD cLasts).fanout (namedIf 0 1 (rotPredProgram (pairProgram cD cPair) cRot) cLasts)

/-- Running the program `dropClient` on `(d,((firsts,lasts),(rot,pair)))` returns `(dropOfT lasts
d,dropOfT lasts (rotPredOf rot (pairOfT pair d)))`. -/
theorem dropClient_run (d : ℕ) (firsts lasts rot pair : List ℕ) :
    dropClient.run (d,((firsts,lasts),(rot,pair))) =
      (dropOfT lasts d,dropOfT lasts (rotPredOf rot (pairOfT pair d))) := by
  simp only [dropClient,Program.fanout_run,namedIf_run,rotPredProgram_run,pairProgram_run,dropOfT]
  simp only [cD,cLasts,cRot,cPair,Program.comp_run,projectFirst_run,projectSecond_run]
  congr 1

/-- The bit encoding of a site with the context. -/
abbrev sctxBits : BitEncoding ((Bool × List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) :=
  prodBitEncoding siteBits ctxBits

/-- The program reading the shore of a site. -/
abbrev sS : Program ((Bool × List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) Bool sctxBits boolBitEncoding :=
  (projectFirst boolBitEncoding (prodBitEncoding rowBits rowBits)).comp (projectFirst siteBits ctxBits)
/-- The program reading the marks of a site. -/
abbrev sMarks : Program ((Bool × List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) (List ℕ) sctxBits rowBits :=
  ((projectFirst rowBits rowBits).comp (projectSecond boolBitEncoding (prodBitEncoding rowBits rowBits))).comp
    (projectFirst siteBits ctxBits)
/-- The program reading the blacks of a site. -/
abbrev sBlacks : Program ((Bool × List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) (List ℕ) sctxBits rowBits :=
  ((projectSecond rowBits rowBits).comp (projectSecond boolBitEncoding (prodBitEncoding rowBits rowBits))).comp
    (projectFirst siteBits ctxBits)
/-- The program reading the context of a site. -/
abbrev sCtx : Program ((Bool × List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))
    ((List ℕ × List ℕ) × (List ℕ × List ℕ)) sctxBits ctxBits :=
  projectSecond siteBits ctxBits

/-- The record of one site. -/
def recordClient (sel : Program (Bool × List ℕ × ℕ) ℕ
      (prodBitEncoding boolBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding)) natBitEncoding) :
    Program ((Bool × List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) VertexRecord sctxBits vertexRecordBits :=
  sS.fanout ((sel.comp (sS.fanout (sMarks.fanout ((lengthFramedList natBitEncoding).comp sBlacks)))).fanout
    ((mapWith hinClient).comp (sBlacks.fanout sCtx)))

/-- The drops of one site of the shore R (none at the shore L). -/
def dropsClient : Program ((Bool × List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) (List (ℕ × ℕ)) sctxBits
    (listBitEncoding pairBits) :=
  (selectByBool (listBitEncoding pairBits)).comp
    (sS.fanout (((mapWith dropClient).comp (sBlacks.fanout sCtx)).fanout (constant sctxBits (listBitEncoding pairBits) [])))

/-- The first black dart of a site, as a program. -/
def firstProgram : Program (Bool × List ℕ × List ℕ) ℕ siteBits natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp
    ((constant siteBits natBitEncoding 0).fanout ((projectSecond rowBits rowBits).comp
      (projectSecond boolBitEncoding (prodBitEncoding rowBits rowBits))))

/-- The first program returns the first dart of the row. -/
theorem firstProgram_fun : firstProgram.run = fun t => firstOf t.2.2 := by
  funext t; simp [firstProgram,firstOf,selectFramedListGetD_run]

/-- The last black dart of a site, as a program. -/
def lastProgram : Program (Bool × List ℕ × List ℕ) ℕ siteBits natBitEncoding :=
  let bl := (projectSecond rowBits rowBits).comp (projectSecond boolBitEncoding (prodBitEncoding rowBits rowBits))
  (selectFramedListGetD natBitEncoding 0).comp
    ((subtract.comp (((lengthFramedList natBitEncoding).comp bl).fanout (constant siteBits natBitEncoding 1))).fanout bl)

/-- The last program returns the last dart of the row. -/
theorem lastProgram_fun : lastProgram.run = fun t => lastOf t.2.2 := by
  funext t; simp [lastProgram,lastOf,selectFramedListGetD_run]

/-- A flat map of a conditional is the flat map over the filtered list. -/
theorem flatMap_ite_filter {α β : Type} (l : List α) (p : α → Bool) (g : α → List β) :
    l.flatMap (fun a => if p a then g a else []) = (l.filter p).flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h,ih]

/-- **The board program.** -/
def boardCoreProgram (sel : Program (Bool × List ℕ × ℕ) ℕ
      (prodBitEncoding boolBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding)) natBitEncoding) :
    Program ((List (List ℕ) × (List (List ℕ) × List (List ℕ))) × ((List ℕ × List ℕ) × List Bool))
      (List VertexRecord × List (ℕ × ℕ)) boardInBits (prodBitEncoding (listBitEncoding vertexRecordBits) (listBitEncoding pairBits)) :=
  let sites := sitesProgram
  let firsts := (mapFramedList firstProgram).comp sites
  let lasts := (mapFramedList lastProgram).comp sites
  let tables := (projectFirst (prodBitEncoding rowBits rowBits) bitsBits).comp
    (projectSecond (prodBitEncoding rowsBits (prodBitEncoding rowsBits rowsBits)) (prodBitEncoding (prodBitEncoding rowBits rowBits) bitsBits))
  let ctx := (firsts.fanout lasts).fanout tables
  ((mapWith (recordClient sel)).comp (sites.fanout ctx)).fanout ((flatMapWith dropsClient).comp (sites.fanout ctx))

/-- Running the program `boardCoreProgram sel` on `((rows,(left,right)),((rot,pair),bits))` returns
`boardCore (fun s mk m => sel.run (s,mk,m)) rows left right rot pair bits`. -/
theorem boardCoreProgram_run (sel : Program (Bool × List ℕ × ℕ) ℕ
      (prodBitEncoding boolBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding)) natBitEncoding)
    (rows left right : List (List ℕ)) (rot pair : List ℕ) (bits : List Bool) :
    (boardCoreProgram sel).run ((rows,(left,right)),((rot,pair),bits)) =
      boardCore (fun s mk m => sel.run (s,mk,m)) rows left right rot pair bits := by
  simp only [boardCoreProgram,Program.fanout_run,Program.comp_run,mapWith_run,flatMapWith_run,mapFramedList_run,
    sitesProgram_run,projectFirst_run,projectSecond_run,boardCore,firstProgram_fun,lastProgram_fun]
  refine Prod.ext ?_ ?_
  · refine List.map_congr_left fun t _ => ?_
    simp [recordClient,hinClient_run]
  · rw [← flatMap_ite_filter]
    refine List.flatMap_congr fun t _ => ?_
    simp [dropsClient,dropClient_run]

end

end SymPlGH.Record.Direct
