module

public import SymPlGH.Even.Direct.Core.CoreWriterOps
public import SymPlGH.Even.Direct.Tag3.Tag3Core

/-!
# The steps of the clearing of a white bigon, as programs

Theorem 14.10 and Lemma 14.23: the clearing of a white bigon acts on
a drawing together with its drawing data at the darts: the host ribbon read by a corner, the COPY legs at a vertex,
the root and the stem of a corner and its fringe leaves (`ClearData`). A program carries these data as a table: the
data at the listed darts, the first entry of a dart counting, and the data at every other dart (`DataTab`, read by
`tabAt`). The clearing data of a drawing and a table have no old nodes and no face assignment (`toClear`); the steps
of the clearing read neither (`ClearData.SameCore`).

Every step of the clearing replaces the data at a few darts and maps the data at the others (`tabUpdate`,
`tabAt_tabUpdate`): the pass of a corner (`passP`, `ReplayTable.clearPassD`), a COPY node read from another leg
(`rotRootProgram`, `ReplayTable.rotateD`), the clearing of a stem (`rootP`, `ReplayTable.clearRootD`), a strip on the empty
word at the root after the COPY node is read from it (`rotInsProgram`, `ReplayTable.insertRootD`) and the bundlings from
the root and from the corner (`bunRootProgram`, `bunCornerProgram`, `ReplayTable.bundleRootD`, `ReplayTable.bundleCornerD`). On
the clearing data of a drawing and a table, each program writes data with the drawing data of the step
(`*_sameCore`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run tableAddr tableAddrProgram tableAddrProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run addP addP_run subP subP_run appP appP_run
  singleProgram singleProgram_run consP consP_run notP notP_run optCaseE optCaseE_run)
open SymPlGH.Record.Direct.ReplayTable (leafOld pathInternal leafCrossings pathCrossings revChain)

/-! ## Tables of drawing data -/

/-- **The drawing data at a dart**: the host ribbon read by its corner, the COPY legs (at a vertex), the root and the
stem of its corner, and its fringe leaves. -/
abbrev DartData := ℕ × (List ℕ × (ℕ × (List StripLink × List FringeLeaf)))

/-- The encoding of the drawing data at a dart. -/
abbrev dDB : BitEncoding DartData :=
  prodBitEncoding NB (prodBitEncoding nsB (prodBitEncoding NB (prodBitEncoding linksB fLsB)))

/-- **A table of drawing data**: the data at the listed darts, the first entry of a dart counting, and the data at
the other darts. -/
abbrev DataTab := List (ℕ × DartData) × DartData

/-- The encoding of a table of drawing data. -/
abbrev dTB : BitEncoding DataTab := prodBitEncoding (listBitEncoding (prodBitEncoding NB dDB)) dDB

/-- The data of a table at a dart. -/
def tabAt (t : DataTab) (k : ℕ) : DartData := (t.1.lookup k).getD t.2

/-- The drawing data of clearing data at a dart. -/
def recOf (D : ClearData) (k : ℕ) : DartData := (D.hostIn k, D.legs k, D.root k, D.stem k, D.fringe k)

/-- **The clearing data of a drawing and a table**: no old nodes, no face assignment. -/
def toClear (m : Macro) (t : DataTab) : ClearData :=
  ⟨m, fun k => (tabAt t k).1, fun k => (tabAt t k).2.1, fun k => (tabAt t k).2.2.1, fun k => (tabAt t k).2.2.2.1,
    fun k => (tabAt t k).2.2.2.2, [], fun _ => 0⟩

/-- The clearing data read off a table keep the drawing. -/
@[simp] theorem toClear_m (m : Macro) (t : DataTab) : (toClear m t).m = m := rfl
/-- The host input of the clearing data read off a table is the table entry. -/
@[simp] theorem toClear_hostIn (m : Macro) (t : DataTab) (k : ℕ) : (toClear m t).hostIn k = (tabAt t k).1 := rfl
/-- The legs of the clearing data read off a table are the table entry. -/
@[simp] theorem toClear_legs (m : Macro) (t : DataTab) (k : ℕ) : (toClear m t).legs k = (tabAt t k).2.1 := rfl
/-- The root of the clearing data read off a table is the table entry. -/
@[simp] theorem toClear_root (m : Macro) (t : DataTab) (k : ℕ) : (toClear m t).root k = (tabAt t k).2.2.1 := rfl
/-- The stem of the clearing data read off a table is the table entry. -/
@[simp] theorem toClear_stem (m : Macro) (t : DataTab) (k : ℕ) : (toClear m t).stem k = (tabAt t k).2.2.2.1 := rfl
/-- The fringe of the clearing data read off a table is the table entry. -/
@[simp] theorem toClear_fringe (m : Macro) (t : DataTab) (k : ℕ) : (toClear m t).fringe k = (tabAt t k).2.2.2.2 :=
  rfl

/-- Data with the drawing `m` and the data of a table at every dart have the drawing data of the clearing data of `m`
and the table. -/
theorem sameCore_toClear {D : ClearData} {m : Macro} {t : DataTab} (hm : D.m = m) (ht : ∀ k, tabAt t k = recOf D k) :
    D.SameCore (toClear m t) :=
  ⟨hm, funext fun k => by simp [ht, recOf], funext fun k => by simp [ht, recOf], funext fun k => by simp [ht, recOf],
    funext fun k => by simp [ht, recOf], funext fun k => by simp [ht, recOf]⟩

/-- Having the same core is transitive. -/
theorem _root_.SymPlGH.Record.Direct.ClearData.SameCore.trans {D D' D'' : ClearData} (h : D.SameCore D')
    (h' : D'.SameCore D'') :
    D.SameCore D'' :=
  ⟨h.m.trans h'.m, h.hostIn.trans h'.hostIn, h.legs.trans h'.legs, h.root.trans h'.root, h.stem.trans h'.stem,
    h.fringe.trans h'.fringe⟩

/-- **A table updated**: the data at the darts `S` replaced by `F`, the data elsewhere mapped by `g`. -/
def tabUpdate (t : DataTab) (g : DartData → DartData) (S : List ℕ) (F : ℕ → DartData) : DataTab :=
  (S.map (fun k => (k, F k)) ++ t.1.map (fun p => (p.1, g p.2)), g t.2)

/-- Looking up in a graph table gives the value at a listed key. -/
theorem lookup_map_keys (F : ℕ → DartData) (k : ℕ) : ∀ S : List ℕ,
    (S.map fun j => (j, F j)).lookup k = if k ∈ S then some (F k) else none
  | [] => rfl
  | j :: S => by
      by_cases h : k = j
      · subst h
        simp [List.lookup_cons]
      · have hb : (k == j) = false := beq_false_of_ne h
        simp only [List.map_cons, List.lookup_cons, hb, List.mem_cons, h, false_or]
        exact lookup_map_keys F k S

/-- Looking up in a table with mapped values maps the lookup. -/
theorem lookup_map_values (g : DartData → DartData) (k : ℕ) : ∀ A : List (ℕ × DartData),
    (A.map fun p => (p.1, g p.2)).lookup k = (A.lookup k).map g
  | [] => rfl
  | (j, r) :: A => by
      by_cases h : k = j
      · subst h
        simp [List.lookup_cons]
      · have hb : (k == j) = false := beq_false_of_ne h
        simp only [List.map_cons, List.lookup_cons, hb]
        exact lookup_map_values g k A

/-- **The data of an updated table** are `F` at every dart, when `F` is `g` of the old data off `S`. -/
theorem tabAt_tabUpdate (t : DataTab) (g : DartData → DartData) (S : List ℕ) (F : ℕ → DartData)
    (hF : ∀ k, k ∉ S → F k = g (tabAt t k)) (k : ℕ) : tabAt (tabUpdate t g S F) k = F k := by
  have e := hF k
  unfold tabUpdate tabAt at *
  rw [List.lookup_append, lookup_map_keys, lookup_map_values]
  by_cases h : k ∈ S
  · simp [h]
  · simp only [h, ↓reduceIte, Option.none_or, Option.getD_map]
    exact (e h).symm

/-! ## Programs on the data -/

section Ctx

variable {I : Type} {eI : BitEncoding I}

section Fields

variable (r : Program I DartData eI dDB)

/-- The host ribbon of drawing data. -/
def ddHostInProgram : Program I ℕ eI NB := (projectFirst NB _).comp r
/-- The COPY legs of drawing data. -/
def ddLegsProgram : Program I (List ℕ) eI nsB := (projectFirst nsB _).comp ((projectSecond NB _).comp r)
/-- The root of drawing data. -/
def ddRootProgram : Program I ℕ eI NB := (projectFirst NB _).comp ((projectSecond nsB _).comp ((projectSecond NB _).comp r))
/-- The stem of drawing data. -/
def ddStemProgram : Program I (List StripLink) eI linksB :=
  (projectFirst linksB fLsB).comp ((projectSecond NB _).comp ((projectSecond nsB _).comp ((projectSecond NB _).comp r)))
/-- The fringe leaves of drawing data. -/
def ddFringeProgram : Program I (List FringeLeaf) eI fLsB :=
  (projectSecond linksB fLsB).comp ((projectSecond NB _).comp ((projectSecond nsB _).comp
    ((projectSecond NB _).comp r)))

/-- Running the program `ddHostInProgram r` on `i` returns `(r.run i).1`. -/
@[simp] theorem ddHostInProgram_run (i : I) : (ddHostInProgram r).run i = (r.run i).1 := rfl
/-- Running the program `ddLegsProgram r` on `i` returns `(r.run i).2.1`. -/
@[simp] theorem ddLegsProgram_run (i : I) : (ddLegsProgram r).run i = (r.run i).2.1 := rfl
/-- Running the program `ddRootProgram r` on `i` returns `(r.run i).2.2.1`. -/
@[simp] theorem ddRootProgram_run (i : I) : (ddRootProgram r).run i = (r.run i).2.2.1 := rfl
/-- Running the program `ddStemProgram r` on `i` returns `(r.run i).2.2.2.1`. -/
@[simp] theorem ddStemProgram_run (i : I) : (ddStemProgram r).run i = (r.run i).2.2.2.1 := rfl
/-- Running the program `ddFringeProgram r` on `i` returns `(r.run i).2.2.2.2`. -/
@[simp] theorem ddFringeProgram_run (i : I) : (ddFringeProgram r).run i = (r.run i).2.2.2.2 := rfl

end Fields

/-- Drawing data from its fields. -/
def mkDDP (h : Program I ℕ eI NB) (legs : Program I (List ℕ) eI nsB) (root : Program I ℕ eI NB)
    (stem : Program I (List StripLink) eI linksB) (fringe : Program I (List FringeLeaf) eI fLsB) :
    Program I DartData eI dDB :=
  h.fanout (legs.fanout (root.fanout (stem.fanout fringe)))

/-- Under `h`, running the program `mkDDP h legs root stem fringe` on `i` returns `(h.run i,
legs.run i, root.run i, stem.run i, fringe.run i)`. -/
@[simp] theorem mkDDP_run (h : Program I ℕ eI NB) (legs : Program I (List ℕ) eI nsB) (root : Program I ℕ eI NB)
    (stem : Program I (List StripLink) eI linksB) (fringe : Program I (List FringeLeaf) eI fLsB) (i : I) :
    (mkDDP h legs root stem fringe).run i = (h.run i, legs.run i, root.run i, stem.run i, fringe.run i) := rfl

/-- **The data of a table at a dart** (`tabAt`). -/
def tabAtProgram (t : Program I DataTab eI dTB) (k : Program I ℕ eI NB) : Program I DartData eI dDB :=
  lookupDP k ((projectFirst _ dDB).comp t) ((projectSecond _ dDB).comp t)

/-- Running the program `tabAtProgram t k` on `i` returns `tabAt (t.run i) (k.run i)`. -/
@[simp] theorem tabAtProgram_run (t : Program I DataTab eI dTB) (k : Program I ℕ eI NB) (i : I) :
    (tabAtProgram t k).run i = tabAt (t.run i) (k.run i) := by
  simp [tabAtProgram, tabAt]

/-- **A table updated** (`tabUpdate`), the map and the new data read with the input. -/
def tabUpdateProgram (t : Program I DataTab eI dTB) (g : Program (DartData × I) DartData (prodBitEncoding dDB eI) dDB)
    (S : Program I (List ℕ) eI nsB) (F : Program (ℕ × I) DartData (prodBitEncoding NB eI) dDB) :
    Program I DataTab eI dTB :=
  let entry : Program ((ℕ × DartData) × I) (ℕ × DartData) (prodBitEncoding (prodBitEncoding NB dDB) eI)
      (prodBitEncoding NB dDB) :=
    ((projectFirst NB dDB).comp (entProgram _)).fanout (g.comp (((projectSecond NB dDB).comp (entProgram _)).fanout
      (projectSecond _ eI)))
  (appP (mapWithProgram S ((entProgram NB).fanout F)) (mapWithProgram ((projectFirst _ dDB).comp t) entry)).fanout
    (g.comp (((projectSecond _ dDB).comp t).fanout (Program.identity eI)))

/-- Running the program `tabUpdateProgram t g S F` on `i` returns `tabUpdate (t.run i) (fun r => g.run (r,
i)) (S.run i) (fun k => F.run (k, i))`. -/
@[simp] theorem tabUpdateProgram_run (t : Program I DataTab eI dTB)
    (g : Program (DartData × I) DartData (prodBitEncoding dDB eI) dDB) (S : Program I (List ℕ) eI nsB)
    (F : Program (ℕ × I) DartData (prodBitEncoding NB eI) dDB) (i : I) :
    (tabUpdateProgram t g S F).run i = tabUpdate (t.run i) (fun r => g.run (r, i)) (S.run i) (fun k => F.run (k, i)) := by
  simp [tabUpdateProgram, tabUpdate]

/-- **A choice on the equality of two numbers.** -/
def ifEqProgram {O : Type} {eO : BitEncoding O} (x y : Program I ℕ eI NB) (a b : Program I O eI eO) : Program I O eI eO :=
  ifProgram (eqP x y) a b

/-- Running the conditional program returns `a` when the two values agree and `b` otherwise. -/
@[simp] theorem ifEqProgram_run {O : Type} {eO : BitEncoding O} (x y : Program I ℕ eI NB) (a b : Program I O eI eO) (i : I) :
    (ifEqProgram x y a b).run i = if x.run i = y.run i then a.run i else b.run i := by
  simp only [ifEqProgram, ifProgram_run, eqP_run]
  by_cases h : x.run i = y.run i <;> simp [h]

/-- The renaming of the three numbers of a link. -/
def renameLinkProgram (σ : RenProgram I eI) : Program (StripLink × I) StripLink (prodBitEncoding LinkB eI) LinkB :=
  let l := entProgram (eI := eI) LinkB
  (renAtProgram (liftRenP σ) (linkY₁P.comp l)).fanout ((renAtProgram (liftRenP σ) (linkY₂P.comp l)).fanout
    ((renAtProgram (liftRenP σ) (nextP.comp l)).fanout (linkFlagProgram.comp l)))

/-- Running the program `renameLinkProgram σ` on `(l, i)` returns `renameLink (fun e => σ.run (e, i)) l`. -/
@[simp] theorem renameLinkProgram_run (σ : RenProgram I eI) (l : StripLink) (i : I) :
    (renameLinkProgram σ).run (l, i) = renameLink (fun e => σ.run (e, i)) l := rfl

/-- The transposition of two numbers of the input, a renaming. -/
def swapRenProgram (a b : Program I ℕ eI NB) : RenProgram I eI := swapProgram (inProgram a) (inProgram b) (entProgram NB)

/-- Running the program `swapRenProgram a b` on `(e, i)` returns `Equiv.swap (a.run i) (b.run i) e`. -/
@[simp] theorem swapRenProgram_run (a b : Program I ℕ eI NB) (e : ℕ) (i : I) :
    (swapRenProgram a b).run (e, i) = Equiv.swap (a.run i) (b.run i) e := by
  simp [swapRenProgram]

end Ctx

/-! ## The input of a step -/

/-- The state of the clearing: a drawing and a table of its drawing data. -/
abbrev CS := Macro × DataTab

/-- The encoding of the state of the clearing. -/
abbrev cSB : BitEncoding CS := prodBitEncoding MB dTB

/-- The clearing data of a state. -/
def toClearS (x : CS) : ClearData := toClear x.1 x.2

/-- **The dart of a step**: the dart, its face, the dart before the interval of its corner (`pair (rotBefore i)`),
its shore, its original name and its vertex. -/
abbrev DartCtx := ℕ × (ℕ × (ℕ × (Bool × (ℕ × ℕ))))

/-- The encoding of the dart of a step. -/
abbrev dartCB : BitEncoding DartCtx := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding BB
  (prodBitEncoding NB NB))))

/-- The dart of a step at a dart of a live map. -/
def dartCtx (M : LiveMap) (i : ℕ) : DartCtx := (i, M.face i, M.pair (M.rotBefore i), M.shore i, M.name i, M.vertex i)

/-- **The input of a step**: the state, the dart, the base, the step and the empty word, and a list of darts. -/
abbrev ClrStepIn := CS × (DartCtx × ((ℕ × (ℕ × ℕ)) × List ℕ))

/-- The encoding of the input of a step. -/
abbrev clrStepInB : BitEncoding ClrStepIn :=
  prodBitEncoding cSB (prodBitEncoding dartCB (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)) nsB))

section Step

variable {I : Type} {eI : BitEncoding I} (x : Program I ClrStepIn eI clrStepInB)

/-- The drawing of a step input. -/
def sxM : Program I Macro eI MB := (projectFirst MB dTB).comp ((projectFirst cSB _).comp x)
/-- The table of a step input. -/
def sxT : Program I DataTab eI dTB := (projectSecond MB dTB).comp ((projectFirst cSB _).comp x)
/-- The dart context of a step input. -/
def sxC : Program I DartCtx eI dartCB := (projectFirst dartCB _).comp ((projectSecond cSB _).comp x)
/-- The dart of a step input. -/
def sxI : Program I ℕ eI NB := (projectFirst NB _).comp (sxC x)
/-- The face of the dart. -/
def sxF : Program I ℕ eI NB := (projectFirst NB _).comp ((projectSecond NB _).comp (sxC x))
/-- The dart before the interval of the corner. -/
def sxPr : Program I ℕ eI NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (sxC x)))
/-- The shore of the dart. -/
def sxS : Program I Bool eI BB := (projectFirst BB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
  ((projectSecond NB _).comp (sxC x))))
/-- The original name of the dart. -/
def sxN : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectSecond BB _).comp ((projectSecond NB _).comp
  ((projectSecond NB _).comp ((projectSecond NB _).comp (sxC x)))))
/-- The vertex of the dart. -/
def sxV : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectSecond BB _).comp ((projectSecond NB _).comp
  ((projectSecond NB _).comp ((projectSecond NB _).comp (sxC x)))))
/-- The numbers of a step input: the base, the step and the empty word. -/
def sxNums : Program I (ℕ × (ℕ × ℕ)) eI (prodBitEncoding NB (prodBitEncoding NB NB)) :=
  (projectFirst (prodBitEncoding NB (prodBitEncoding NB NB)) nsB).comp ((projectSecond dartCB _).comp
    ((projectSecond cSB _).comp x))
/-- The base of a step input. -/
def sxB : Program I ℕ eI NB := (projectFirst NB _).comp (sxNums x)
/-- The step of a step input. -/
def sxK : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (sxNums x))
/-- The empty word of a step input. -/
def sxE : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (sxNums x))
/-- The list of darts of a step input. -/
def sxDs : Program I (List ℕ) eI nsB :=
  (projectSecond (prodBitEncoding NB (prodBitEncoding NB NB)) nsB).comp ((projectSecond dartCB _).comp
    ((projectSecond cSB _).comp x))

/-- Running the program `sxM x` on `i` returns `(x.run i).1.1`. -/
@[simp] theorem sxM_run (i : I) : (sxM x).run i = (x.run i).1.1 := rfl
/-- Running the program `sxT x` on `i` returns `(x.run i).1.2`. -/
@[simp] theorem sxT_run (i : I) : (sxT x).run i = (x.run i).1.2 := rfl
/-- Running the program `sxI x` on `i` returns `(x.run i).2.1.1`. -/
@[simp] theorem sxI_run (i : I) : (sxI x).run i = (x.run i).2.1.1 := rfl
/-- Running the program `sxF x` on `i` returns `(x.run i).2.1.2.1`. -/
@[simp] theorem sxF_run (i : I) : (sxF x).run i = (x.run i).2.1.2.1 := rfl
/-- Running the program `sxPr x` on `i` returns `(x.run i).2.1.2.2.1`. -/
@[simp] theorem sxPr_run (i : I) : (sxPr x).run i = (x.run i).2.1.2.2.1 := rfl
/-- Running the program `sxS x` on `i` returns `(x.run i).2.1.2.2.2.1`. -/
@[simp] theorem sxS_run (i : I) : (sxS x).run i = (x.run i).2.1.2.2.2.1 := rfl
/-- Running the program `sxN x` on `i` returns `(x.run i).2.1.2.2.2.2.1`. -/
@[simp] theorem sxN_run (i : I) : (sxN x).run i = (x.run i).2.1.2.2.2.2.1 := rfl
/-- Running the program `sxV x` on `i` returns `(x.run i).2.1.2.2.2.2.2`. -/
@[simp] theorem sxV_run (i : I) : (sxV x).run i = (x.run i).2.1.2.2.2.2.2 := rfl
/-- Running the program `sxB x` on `i` returns `(x.run i).2.2.1.1`. -/
@[simp] theorem sxB_run (i : I) : (sxB x).run i = (x.run i).2.2.1.1 := rfl
/-- Running the program `sxK x` on `i` returns `(x.run i).2.2.1.2.1`. -/
@[simp] theorem sxK_run (i : I) : (sxK x).run i = (x.run i).2.2.1.2.1 := rfl
/-- Running the program `sxE x` on `i` returns `(x.run i).2.2.1.2.2`. -/
@[simp] theorem sxE_run (i : I) : (sxE x).run i = (x.run i).2.2.1.2.2 := rfl
/-- Running the program `sxDs x` on `i` returns `(x.run i).2.2.2`. -/
@[simp] theorem sxDs_run (i : I) : (sxDs x).run i = (x.run i).2.2.2 := rfl

/-- The slot `j` of the step. -/
def sxSlot (j : ℕ) : Program I ℕ eI NB := sweepNameProgram (sxB x) (sxK x) (natProgram j)

/-- Running the program `sxSlot x j` on `i` returns `sweepName (x.run i).2.2.1.1 (x.run i).2.2.1.2.1
j`. -/
@[simp] theorem sxSlot_run (j : ℕ) (i : I) :
    (sxSlot x j).run i = sweepName (x.run i).2.2.1.1 (x.run i).2.2.1.2.1 j := by
  simp [sxSlot]

end Step

/-- The identity map of the data, a map body. -/
def idDD {I : Type} {eI : BitEncoding I} : Program (DartData × I) DartData (prodBitEncoding dDB eI) dDB := entProgram dDB

/-- Running the program `idDD` on `(r, i)` returns `r`. -/
@[simp] theorem idDD_run {I : Type} {eI : BitEncoding I} (r : DartData) (i : I) :
    (idDD (eI := eI)).run (r, i) = r := rfl

/-- The step input itself. -/
abbrev xS : Program ClrStepIn ClrStepIn clrStepInB clrStepInB := Program.identity clrStepInB

/-- The step input read in a map body. -/
abbrev xB {A : Type} (eA : BitEncoding A) :
    Program (A × ClrStepIn) ClrStepIn (prodBitEncoding eA clrStepInB) clrStepInB :=
  projectSecond eA clrStepInB

/-! ## The pass of a corner -/

section Pass

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The renaming of the old ribbons of the leaves passed at a dart. -/
def passSigma (t : DataTab) (i b kk : ℕ) : ℕ → ℕ := passName b kk 3 ((tabAt t i).2.2.2.2.flatMap leafOld)

/-- **The data after the pass of the corner of `i`** at a dart. -/
def passRec (t : DataTab) (i fi pr nm b kk k : ℕ) : DartData :=
  let sw := Equiv.swap (sweepName b kk 0) (legName nm)
  ((if k = i then (tabAt t fi).1 else if k = fi then hostName nm else (tabAt t k).1),
    (tabAt t k).2.1.map sw, sw (tabAt t k).2.2.1,
    (if k = i then ((tabAt t i).2.2.2.1 ++ [(sweepName b kk 1, sweepName b kk 2, sweepName b kk 0, true)]).map
      (renameLink sw) else (tabAt t k).2.2.2.1),
    (if k = i then [] else if k = pr then (tabAt t k).2.2.2.2 ++
      shiftPath (tabAt t i).1 (tabAt t fi).1 ((tabAt t i).2.2.2.2.map (renameLeaf (passSigma t i b kk)))
      else (tabAt t k).2.2.2.2))

/-- The data off the darts of a pass. -/
def passMap (nm b kk : ℕ) (r : DartData) : DartData :=
  (r.1, r.2.1.map (Equiv.swap (sweepName b kk 0) (legName nm)), Equiv.swap (sweepName b kk 0) (legName nm) r.2.2.1,
    r.2.2.2.1, r.2.2.2.2)

/-- The pass record away from the touched darts is the pass map of the table entry. -/
theorem passRec_off (t : DataTab) (i fi pr nm b kk k : ℕ) (hk : k ∉ [i, fi, pr]) :
    passRec t i fi pr nm b kk k = passMap nm b kk (tabAt t k) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  simp [passRec, passMap, hk.1, hk.2.1, hk.2.2]

/-- The pass record is the record of the clearing pass. -/
theorem passRec_eq (M : LiveMap) (m : Macro) (t : DataTab) (i b kk e₀ : ℕ) (ne : (tabAt t i).2.2.2.2 ≠ []) (k : ℕ) :
    passRec t i (M.face i) (M.pair (M.rotBefore i)) (M.name i) b kk k =
      recOf (T.clearPassD M (toClear m t) i b kk e₀) k := by
  simp only [ReplayTable.clearPassD, toClear_fringe, ne, ↓reduceIte, recOf, passRec, passedHostIn, passedStem,
    passedFringe, toClear_hostIn, toClear_legs, toClear_root, toClear_stem, passSigma]

/-- **The pass of the corner of a dart** (`ReplayTable.clearPassD`) in the slots of the step, nothing when the
interval of the corner is empty. -/
def passP (C : CoreLabels) : Program ClrStepIn CS clrStepInB cSB :=
  let x := xS
  let ri := tabAtProgram (sxT x) (sxI x)
  let rfi := tabAtProgram (sxT x) (sxF x)
  let fs := ddFringeProgram ri
  let ℓ := legNameProgram (sxN x)
  let h := hostNameProgram (sxN x)
  let passIn : Program ClrStepIn PassIn clrStepInB passInB :=
    (sxM x).fanout ((sxS x).fanout (((sxB x).fanout (sxK x)).fanout (fs.fanout (ℓ.fanout ((ddHostInProgram ri).fanout
      ((ddHostInProgram rfi).fanout (h.fanout ((sxSlot x 0).fanout ((sxSlot x 1).fanout ((sxSlot x 2).fanout (sxE x)))))))))))
  let m' := swapRenameProgram.comp (((passOptProgram C).comp passIn).fanout ((sxSlot x 0).fanout (ℓ.fanout (h.fanout
    (ddHostInProgram rfi)))))
  -- the new data at a dart `k` of the body
  let k : Program (ℕ × ClrStepIn) ℕ (prodBitEncoding NB clrStepInB) NB := entProgram NB
  let y := xB NB
  let r := tabAtProgram (sxT y) k
  let rI := tabAtProgram (sxT y) (sxI y)
  let rF := tabAtProgram (sxT y) (sxF y)
  let sw := swapRenProgram (sxSlot y 0) (legNameProgram (sxN y))
  let σ := passNameProgram (sxB y) (sxK y) (natProgram 3) (pathOldProgram (ddFringeProgram rI))
  let F : Program (ℕ × ClrStepIn) DartData (prodBitEncoding NB clrStepInB) dDB :=
    mkDDP (ifEqProgram k (sxI y) (ddHostInProgram rF) (ifEqProgram k (sxF y) (hostNameProgram (sxN y)) (ddHostInProgram r)))
      (mapWithProgram (ddLegsProgram r) (renAtProgram (liftRenP sw) (entProgram NB))) (renAtProgram sw (ddRootProgram r))
      (ifEqProgram k (sxI y) (mapWithProgram (appP (ddStemProgram rI) (singleProgram ((sxSlot y 1).fanout ((sxSlot y 2).fanout
        ((sxSlot y 0).fanout (constant _ BB true)))))) (renameLinkProgram sw)) (ddStemProgram r))
      (ifEqProgram k (sxI y) (constant _ _ []) (ifEqProgram k (sxPr y) (appP (ddFringeProgram r)
        (shiftPathProgram (ddHostInProgram rI) (ddHostInProgram rF) (mapWithProgram (ddFringeProgram rI) (renameLeafProgram (liftRenP σ) (entProgram fLB)))))
        (ddFringeProgram r)))
  let rr : Program (DartData × ClrStepIn) DartData (prodBitEncoding dDB clrStepInB) dDB := entProgram dDB
  let z := xB dDB
  let g : Program (DartData × ClrStepIn) DartData (prodBitEncoding dDB clrStepInB) dDB :=
    mkDDP (ddHostInProgram rr) (mapWithProgram (ddLegsProgram rr) (renAtProgram (liftRenP (swapRenProgram (sxSlot z 0) (legNameProgram (sxN z))))
      (entProgram NB))) (renAtProgram (swapRenProgram (sxSlot z 0) (legNameProgram (sxN z))) (ddRootProgram rr)) (ddStemProgram rr) (ddFringeProgram rr)
  ifProgram (isNilProgram fs) ((sxM x).fanout (sxT x))
    (m'.fanout (tabUpdateProgram (sxT x) g (consP (sxI x) (consP (sxF x) (singleProgram (sxPr x)))) F))

/-- Running the pass program performs the optional pass when the fringe is nonempty. -/
theorem passProgram_run (m : Macro) (t : DataTab) (c : DartCtx) (b kk e₀ : ℕ) (ds : List ℕ) :
    (passP (ofTable T)).run ((m, t), (c, ((b, (kk, e₀)), ds))) =
      if (tabAt t c.1).2.2.2.2 = [] then (m, t) else
        (((T.passOpt m c.2.2.2.1 (passSigma t c.1 b kk) (tabAt t c.1).2.2.2.2 (legName c.2.2.2.2.1)
          (tabAt t c.1).1 (tabAt t c.2.1).1 (hostName c.2.2.2.2.1) (sweepName b kk 0) (sweepName b kk 1)
          (sweepName b kk 2) e₀).rename (passSwap (sweepName b kk 0) (legName c.2.2.2.2.1) (hostName c.2.2.2.2.1)
            (tabAt t c.2.1).1)),
          tabUpdate t (passMap c.2.2.2.2.1 b kk) [c.1, c.2.1, c.2.2.1]
            (fun k => passRec t c.1 c.2.1 c.2.2.1 c.2.2.2.2.1 b kk k)) := by
  obtain ⟨i, fi, pr, sh, nm, vi⟩ := c
  by_cases hf : (tabAt t i).2.2.2.2 = []
  · simp [passP, hf]
  · simp only [passP, ifProgram_run, isNilProgram_run, ddFringeProgram_run, tabAtProgram_run, sxT_run, sxI_run, Program.identity_run, hf,
      decide_false, Bool.false_eq_true, ↓reduceIte, Program.fanout_run, Program.comp_run, swapRenameProgram_run,
      passOptProgram_run, sxM_run, sxS_run, sxB_run, sxK_run, legNameProgram_run, sxN_run, ddHostInProgram_run, sxF_run, hostNameProgram_run,
      sxSlot_run, sxE_run, tabUpdateProgram_run, consP_run, singleProgram_run, sxPr_run]
    refine Prod.ext rfl ?_
    dsimp only
    congr 1
    · funext r
      simp [passMap]
    · funext k
      simp [passRec, passSigma]

/-- The pass program has the core of the clearing pass. -/
theorem passProgram_sameCore (M : LiveMap) (m : Macro) (t : DataTab) (i b kk e₀ : ℕ) (ds : List ℕ) :
    (T.clearPassD M (toClear m t) i b kk e₀).SameCore
      (toClearS ((passP (ofTable T)).run ((m, t), (dartCtx M i, ((b, (kk, e₀)), ds))))) := by
  rw [passProgram_run]
  simp only [dartCtx]
  by_cases hf : (tabAt t i).2.2.2.2 = []
  · simp only [hf, ↓reduceIte]
    have e : T.clearPassD M (toClear m t) i b kk e₀ = toClear m t := by
      simp [ReplayTable.clearPassD, hf]
    rw [e]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hf, ↓reduceIte, toClearS]
    refine sameCore_toClear ?_ (fun k => ?_)
    · simp [ReplayTable.clearPassD, hf, passSigma, passSwap]
    · rw [tabAt_tabUpdate _ _ _ _ (fun k hk => passRec_off t _ _ _ _ _ _ k hk)]
      exact passRec_eq T M m t i b kk e₀ hf k

end Pass

/-! ## A COPY node read from a dart -/

section Rot

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The data after the COPY node of the vertex `v` is read as `l'`**, at a dart. -/
def rotRec (t : DataTab) (v : ℕ) (l' : List ℕ) (k : ℕ) : DartData :=
  if k = v then ((tabAt t k).1, l', (tabAt t k).2.2) else tabAt t k

/-- The rotation record away from the vertex is the table entry. -/
theorem rotRec_off (t : DataTab) (v : ℕ) (l' : List ℕ) (k : ℕ) (hk : k ∉ [v]) : rotRec t v l' k = id (tabAt t k) := by
  simp only [List.mem_singleton] at hk
  simp [rotRec, hk]

/-- The rotation record is the record of the rotation. -/
theorem rotRec_eq (m : Macro) (t : DataTab) (v : ℕ) (l' : List ℕ) (k : ℕ) :
    rotRec t v l' k = recOf (T.rotateD (toClear m t) v l') k := by
  by_cases h : k = v
  · subst h
    simp [rotRec, recOf, ReplayTable.rotateD]
  · simp [rotRec, recOf, ReplayTable.rotateD, h, Function.update_apply]

/-- **The COPY node of the vertex of the dart read from the dart**, the darts `ds` after it (`ReplayTable.rotateD`
with the roots of the dart and of `ds`). -/
def rotRootProgram (C : CoreLabels) : Program ClrStepIn CS clrStepInB cSB :=
  let x := xS
  let l' : Program ClrStepIn (List ℕ) clrStepInB nsB :=
    mapWithProgram (consP (sxI x) (sxDs x)) (ddRootProgram (tabAtProgram (inProgram (sxT x)) (entProgram NB)))
  let y := xB NB
  let k : Program (ℕ × ClrStepIn) ℕ (prodBitEncoding NB clrStepInB) NB := entProgram NB
  let r := tabAtProgram (sxT y) k
  let F : Program (ℕ × ClrStepIn) DartData (prodBitEncoding NB clrStepInB) dDB :=
    ifEqProgram k (sxV y) (mkDDP (ddHostInProgram r) (inProgram l') (ddRootProgram r) (ddStemProgram r) (ddFringeProgram r)) r
  ((permCopyProgram C).comp ((sxM x).fanout ((ddLegsProgram (tabAtProgram (sxT x) (sxV x))).fanout l'))).fanout
    (tabUpdateProgram (sxT x) idDD (singleProgram (sxV x)) F)

/-- Running the root rotation program permutes the copy of the vertex. -/
theorem rotRootProgram_run (m : Macro) (t : DataTab) (c : DartCtx) (nums : ℕ × (ℕ × ℕ)) (ds : List ℕ) :
    (rotRootProgram (ofTable T)).run ((m, t), (c, (nums, ds))) =
      (T.permCopy m (tabAt t c.2.2.2.2.2).2.1 ((c.1 :: ds).map fun k => (tabAt t k).2.2.1),
        tabUpdate t id [c.2.2.2.2.2] (rotRec t c.2.2.2.2.2 ((c.1 :: ds).map fun k => (tabAt t k).2.2.1))) := by
  obtain ⟨i, fi, pr, sh, nm, vi⟩ := c
  simp only [rotRootProgram, Program.fanout_run, Program.comp_run, Program.identity_run, permCopyProgram_run, sxM_run, ddLegsProgram_run,
    tabAtProgram_run, sxT_run, sxV_run, mapWithProgram_run, consP_run, sxI_run, sxDs_run, ddRootProgram_run, inProgram_run, entProgram_run,
    tabUpdateProgram_run, singleProgram_run, idDD_run]
  refine Prod.ext rfl ?_
  dsimp only
  congr 1
  funext k
  by_cases h : k = vi
  · subst h
    simp [rotRec]
  · simp [rotRec, h]

/-- The root rotation program has the core of the rotation. -/
theorem rotRootProgram_sameCore (M : LiveMap) (m : Macro) (t : DataTab) (i : ℕ) (nums : ℕ × (ℕ × ℕ)) (ds : List ℕ) :
    (T.rotateD (toClear m t) (M.vertex i) ((i :: ds).map (toClear m t).root)).SameCore
      (toClearS ((rotRootProgram (ofTable T)).run ((m, t), (dartCtx M i, (nums, ds))))) := by
  rw [rotRootProgram_run]
  refine sameCore_toClear ?_ (fun k => ?_)
  · simp [ReplayTable.rotateD, dartCtx]
    rfl
  · rw [tabAt_tabUpdate _ _ _ _ (fun k hk => rotRec_off t _ _ k hk)]
    exact rotRec_eq T m t _ _ k

end Rot

/-! ## The clearing of a stem -/

section Ctx

variable {I : Type} {eI : BitEncoding I}

/-- **The values of a key in a table**: the first one, or none (`(l.lookup k).toList`). -/
def lookupListProgram {V : Type} {eV : BitEncoding V} (k : Program I ℕ eI NB)
    (tbl : Program I (List (ℕ × V)) eI (listBitEncoding (prodBitEncoding NB eV))) :
    Program I (List V) eI (listBitEncoding eV) :=
  optCaseE ((firstOptionalValueForKey NB eV).comp (k.fanout (((mapFramedList (projectFirst NB eV)).comp tbl).fanout
    ((mapFramedList (projectSecond NB eV)).comp tbl)))) (singleProgram (projectFirst eV eI)) (constant _ _ [])

/-- Running the program `lookupListProgram k tbl` on `i` returns `((tbl.run i).lookup (k.run i)).toList`. -/
@[simp] theorem lookupListProgram_run {V : Type} {eV : BitEncoding V} (k : Program I ℕ eI NB)
    (tbl : Program I (List (ℕ × V)) eI (listBitEncoding (prodBitEncoding NB eV))) (i : I) :
    (lookupListProgram k tbl).run i = ((tbl.run i).lookup (k.run i)).toList := by
  have h1 : (projectFirst NB eV).run = Prod.fst := funext fun _ => rfl
  have h2 : (projectSecond NB eV).run = Prod.snd := funext fun _ => rfl
  simp only [lookupListProgram, optCaseE_run, Program.comp_run, Program.fanout_run, mapFramedList_run,
    firstOptionalValueForKey_run, h1, h2, ← lookup_eq_getElem?_idxOf]
  cases (tbl.run i).lookup (k.run i) <;> rfl

end Ctx

section Root

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The chain of the clearing of a stem through the darts `ds`, in the slots of the step `kk`. -/
def rootTs (t : DataTab) (ds : List ℕ) (b kk : ℕ) : List (ℕ × ℕ × ℕ) :=
  clearChain b kk (ds.map fun k => (tabAt t k).2.2.1) 0

/-- The data off the darts of the clearing of a stem: the old legs of the chain move to the new ones, and the moved
strip is the first of the stems at the new legs. -/
def rootMap (ts : List (ℕ × ℕ × ℕ)) (B : ℕ) (r : DartData) : DartData :=
  (r.1, r.2.1, clearLeg (revChain ts) r.2.2.1, ((clearLinks B (revChain ts)).lookup r.2.2.1).toList ++ r.2.2.2.1,
    r.2.2.2.2)

/-- **The data after the clearing of the stem of `i`**, at a dart. -/
def rootRec (t : DataTab) (i vi nm : ℕ) (ts : List (ℕ × ℕ × ℕ)) (B k : ℕ) : DartData :=
  ((tabAt t k).1, (if k = vi then legName nm :: ts.map (·.2.1) else (tabAt t k).2.1),
    (if k = i then legName nm else clearLeg (revChain ts) (tabAt t k).2.2.1),
    (if k = i then [] else ((clearLinks B (revChain ts)).lookup (tabAt t k).2.2.1).toList ++ (tabAt t k).2.2.2.1),
    (tabAt t k).2.2.2.2)

/-- The root record away from the touched darts is the root map of the table entry. -/
theorem rootRec_off (t : DataTab) (i vi nm : ℕ) (ts : List (ℕ × ℕ × ℕ)) (B k : ℕ) (hk : k ∉ [i, vi]) :
    rootRec t i vi nm ts B k = rootMap ts B (tabAt t k) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  simp [rootRec, rootMap, hk.1, hk.2]

/-- The root record is the record of the root clearing. -/
theorem rootRec_eq (M : LiveMap) (m : Macro) (t : DataTab) (i : ℕ) (ds : List ℕ) (b kk e₀ : ℕ)
    (ne : (tabAt t i).2.2.2.1 ≠ []) (k : ℕ) :
    rootRec t i (M.vertex i) (M.name i) (rootTs t ds b kk) (sweepName b kk 0) k =
      recOf (T.clearRootD M (toClear m t) i ds b kk e₀) k := by
  simp only [ReplayTable.clearRootD, toClear_stem, ne, ↓reduceIte, recOf, rootRec, rootTs, clearedRoot, clearedStem,
    Function.update_apply, toClear_hostIn, toClear_legs, toClear_root, toClear_fringe]
  rfl

/-- **The clearing of the stem of the dart through the darts `ds`** (`ReplayTable.clearRootD`), nothing when the stem
is bare. -/
def rootP (C : CoreLabels) : Program ClrStepIn CS clrStepInB cSB :=
  let x := xS
  let ri := tabAtProgram (sxT x) (sxI x)
  let ts : Program ClrStepIn (List (ℕ × ℕ × ℕ)) clrStepInB tripsB :=
    clearChainProgram (sxB x) (sxK x) (mapWithProgram (sxDs x) (ddRootProgram (tabAtProgram (inProgram (sxT x)) (entProgram NB)))) (natProgram 0)
  let B := sxSlot x 0
  let m' := (clearOptProgram C).comp ((sxM x).fanout ((sxS x).fanout ((ddRootProgram ri).fanout ((ddStemProgram ri).fanout (ts.fanout
    (B.fanout ((chainOutProgram B ts).fanout (sxE x))))))))
  let y := xB NB
  let k : Program (ℕ × ClrStepIn) ℕ (prodBitEncoding NB clrStepInB) NB := entProgram NB
  let r := tabAtProgram (sxT y) k
  let tsY : Program (ℕ × ClrStepIn) (List (ℕ × ℕ × ℕ)) (prodBitEncoding NB clrStepInB) tripsB := inProgram ts
  let F : Program (ℕ × ClrStepIn) DartData (prodBitEncoding NB clrStepInB) dDB :=
    mkDDP (ddHostInProgram r) (ifEqProgram k (sxV y) (consP (legNameProgram (sxN y)) (chainNewsProgram tsY)) (ddLegsProgram r))
      (ifEqProgram k (sxI y) (legNameProgram (sxN y)) (renAtProgram (clearLegProgram (revChainProgram tsY)) (ddRootProgram r)))
      (ifEqProgram k (sxI y) (constant _ _ []) (appP (lookupListProgram (ddRootProgram r) (clearLinksProgram (sxSlot y 0) (revChainProgram tsY)))
        (ddStemProgram r)))
      (ddFringeProgram r)
  let z := xB dDB
  let rr : Program (DartData × ClrStepIn) DartData (prodBitEncoding dDB clrStepInB) dDB := entProgram dDB
  let tsZ : Program (DartData × ClrStepIn) (List (ℕ × ℕ × ℕ)) (prodBitEncoding dDB clrStepInB) tripsB := inProgram ts
  let g : Program (DartData × ClrStepIn) DartData (prodBitEncoding dDB clrStepInB) dDB :=
    mkDDP (ddHostInProgram rr) (ddLegsProgram rr) (renAtProgram (clearLegProgram (revChainProgram tsZ)) (ddRootProgram rr))
      (appP (lookupListProgram (ddRootProgram rr) (clearLinksProgram (sxSlot z 0) (revChainProgram tsZ))) (ddStemProgram rr)) (ddFringeProgram rr)
  ifProgram (isNilProgram (ddStemProgram ri)) ((sxM x).fanout (sxT x))
    (m'.fanout (tabUpdateProgram (sxT x) g (consP (sxI x) (singleProgram (sxV x))) F))

/-- Running the root program performs the optional clearing when the stem is nonempty. -/
theorem rootP_run (m : Macro) (t : DataTab) (c : DartCtx) (b kk e₀ : ℕ) (ds : List ℕ) :
    (rootP (ofTable T)).run ((m, t), (c, ((b, (kk, e₀)), ds))) =
      if (tabAt t c.1).2.2.2.1 = [] then (m, t) else
        (T.clearOpt m c.2.2.2.1 (tabAt t c.1).2.2.1 (tabAt t c.1).2.2.2.1 (rootTs t ds b kk) (sweepName b kk 0)
          (chainOut (sweepName b kk 0) (rootTs t ds b kk)) e₀,
          tabUpdate t (rootMap (rootTs t ds b kk) (sweepName b kk 0)) [c.1, c.2.2.2.2.2]
            (fun k => rootRec t c.1 c.2.2.2.2.2 c.2.2.2.2.1 (rootTs t ds b kk) (sweepName b kk 0) k)) := by
  obtain ⟨i, fi, pr, sh, nm, vi⟩ := c
  by_cases hs : (tabAt t i).2.2.2.1 = []
  · simp [rootP, hs]
  · simp only [rootP, ifProgram_run, isNilProgram_run, ddStemProgram_run, tabAtProgram_run, sxT_run, sxI_run, Program.identity_run, hs,
      decide_false, Bool.false_eq_true, ↓reduceIte, Program.fanout_run, Program.comp_run, clearOptProgram_run, sxM_run,
      sxS_run, ddRootProgram_run, clearChainProgram_run, sxB_run, sxK_run, mapWithProgram_run, sxDs_run, inProgram_run, entProgram_run, natProgram_run,
      sxSlot_run, chainOutProgram_run, sxE_run, tabUpdateProgram_run, consP_run, singleProgram_run, sxV_run]
    refine Prod.ext rfl ?_
    dsimp only
    congr 1
    · funext r
      simp [rootMap, rootTs]
    · funext k
      simp [rootRec, rootTs]

/-- The root program has the core of the root clearing. -/
theorem rootProgram_sameCore (M : LiveMap) (m : Macro) (t : DataTab) (i : ℕ) (ds : List ℕ) (b kk e₀ : ℕ) :
    (T.clearRootD M (toClear m t) i ds b kk e₀).SameCore
      (toClearS ((rootP (ofTable T)).run ((m, t), (dartCtx M i, ((b, (kk, e₀)), ds))))) := by
  rw [rootP_run]
  simp only [dartCtx]
  by_cases hs : (tabAt t i).2.2.2.1 = []
  · simp only [hs, ↓reduceIte]
    have e : T.clearRootD M (toClear m t) i ds b kk e₀ = toClear m t := by
      simp [ReplayTable.clearRootD, hs]
    rw [e]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hs, ↓reduceIte, toClearS]
    refine sameCore_toClear ?_ (fun k => ?_)
    · simp [ReplayTable.clearRootD, hs, rootTs]
      rfl
    · rw [tabAt_tabUpdate _ _ _ _ (fun k hk => rootRec_off t _ _ _ _ _ k hk)]
      exact rootRec_eq T M m t i ds b kk e₀ hs k

end Root

/-! ## A strip on the empty word at the root -/

section Ins

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The legs of the vertex of `i` read from the root of `i`. -/
def rotLegs (t : DataTab) (i vi : ℕ) : List ℕ := rotateAt (tabAt t i).2.2.1 (tabAt t vi).2.1

/-- **The data after a strip on the empty word at the root of `i`**, the COPY node read from the root, at a dart. -/
def insRec (t : DataTab) (i vi b kk : ℕ) (others : List ℕ) (k : ℕ) : DartData :=
  ((tabAt t k).1, (if k = vi then sweepName b kk 0 :: others else (tabAt t k).2.1),
    (if k = i then sweepName b kk 0 else (tabAt t k).2.2.1),
    (if k = i then (sweepName b kk 1, sweepName b kk 2, (tabAt t k).2.2.1, false) :: (tabAt t k).2.2.2.1
      else (tabAt t k).2.2.2.1),
    (tabAt t k).2.2.2.2)

/-- The insertion record away from the touched darts is the table entry. -/
theorem insRec_off (t : DataTab) (i vi b kk : ℕ) (others : List ℕ) (k : ℕ) (hk : k ∉ [i, vi]) :
    insRec t i vi b kk others k = id (tabAt t k) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  simp [insRec, hk.1, hk.2]

/-- The insertion record is the record of the insertion after the rotation. -/
theorem insRec_eq (M : LiveMap) (m : Macro) (t : DataTab) (i b kk e₀ k : ℕ) :
    insRec t i (M.vertex i) b kk (rotLegs t i (M.vertex i)).tail k =
      recOf (T.insertRootD M (T.rotateD (toClear m t) (M.vertex i) (rotLegs t i (M.vertex i))) i
        (rotLegs t i (M.vertex i)).tail b kk e₀) k := by
  by_cases h : k = i
  · subst h
    simp [insRec, recOf, ReplayTable.insertRootD, ReplayTable.rotateD, Function.update_apply]
  · simp [insRec, recOf, ReplayTable.insertRootD, ReplayTable.rotateD, Function.update_apply, h]

/-- **A strip on the empty word at the root of the dart**, the COPY node of its vertex read from the root
(`ReplayTable.insertRootD` after `ReplayTable.rotateD`). -/
def rotInsProgram (C : CoreLabels) : Program ClrStepIn CS clrStepInB cSB :=
  let x := xS
  let ri := tabAtProgram (sxT x) (sxI x)
  let l' := rotateAtProgram (ddRootProgram ri) (ddLegsProgram (tabAtProgram (sxT x) (sxV x)))
  let others := dropP (natProgram 1) l'
  let m₁ := (permCopyProgram C).comp ((sxM x).fanout ((ddLegsProgram (tabAtProgram (sxT x) (sxV x))).fanout l'))
  let m' := (insertStripProgram C).comp (m₁.fanout ((sxS x).fanout ((ddRootProgram ri).fanout ((sxSlot x 0).fanout
    ((sxSlot x 1).fanout ((sxSlot x 2).fanout ((sxE x).fanout others)))))))
  let y := xB NB
  let k : Program (ℕ × ClrStepIn) ℕ (prodBitEncoding NB clrStepInB) NB := entProgram NB
  let r := tabAtProgram (sxT y) k
  let F : Program (ℕ × ClrStepIn) DartData (prodBitEncoding NB clrStepInB) dDB :=
    mkDDP (ddHostInProgram r) (ifEqProgram k (sxV y) (consP (sxSlot y 0) (inProgram others)) (ddLegsProgram r))
      (ifEqProgram k (sxI y) (sxSlot y 0) (ddRootProgram r))
      (ifEqProgram k (sxI y) (consP ((sxSlot y 1).fanout ((sxSlot y 2).fanout ((ddRootProgram r).fanout (constant _ BB false))))
        (ddStemProgram r)) (ddStemProgram r))
      (ddFringeProgram r)
  m'.fanout (tabUpdateProgram (sxT x) idDD (consP (sxI x) (singleProgram (sxV x))) F)

/-- Running the rotate and insert program inserts a strip after permuting the copy. -/
theorem rotInsProgram_run (m : Macro) (t : DataTab) (c : DartCtx) (b kk e₀ : ℕ) (ds : List ℕ) :
    (rotInsProgram (ofTable T)).run ((m, t), (c, ((b, (kk, e₀)), ds))) =
      (T.insertStrip (T.permCopy m (tabAt t c.2.2.2.2.2).2.1 (rotLegs t c.1 c.2.2.2.2.2)) c.2.2.2.1
          (tabAt t c.1).2.2.1 (sweepName b kk 0) (sweepName b kk 1) (sweepName b kk 2) e₀
          (rotLegs t c.1 c.2.2.2.2.2).tail,
        tabUpdate t id [c.1, c.2.2.2.2.2] (insRec t c.1 c.2.2.2.2.2 b kk (rotLegs t c.1 c.2.2.2.2.2).tail)) := by
  obtain ⟨i, fi, pr, sh, nm, vi⟩ := c
  simp only [rotInsProgram, Program.fanout_run, Program.comp_run, Program.identity_run, insertStripProgram_run, permCopyProgram_run,
    sxM_run, ddLegsProgram_run, tabAtProgram_run, sxT_run, sxV_run, rotateAtProgram_run, ddRootProgram_run, sxI_run, sxS_run, sxSlot_run,
    sxE_run,
    dropP_run, natProgram_run, List.drop_one, tabUpdateProgram_run, consP_run, singleProgram_run, idDD_run]
  refine Prod.ext rfl ?_
  dsimp only
  congr 1
  funext k
  simp [insRec, rotLegs]

/-- The rotate and insert program has the core of the insertion after the rotation. -/
theorem rotInsProgram_sameCore (M : LiveMap) (m : Macro) (t : DataTab) (i b kk e₀ : ℕ) (ds : List ℕ) :
    (T.insertRootD M (T.rotateD (toClear m t) (M.vertex i) (rotateAt ((toClear m t).root i)
      ((toClear m t).legs (M.vertex i)))) i (rotateAt ((toClear m t).root i) ((toClear m t).legs (M.vertex i))).tail
        b kk e₀).SameCore (toClearS ((rotInsProgram (ofTable T)).run ((m, t), (dartCtx M i, ((b, (kk, e₀)), ds))))) := by
  rw [rotInsProgram_run]
  refine sameCore_toClear ?_ (fun k => ?_)
  · simp [ReplayTable.insertRootD, ReplayTable.rotateD, dartCtx, rotLegs]
  · rw [tabAt_tabUpdate _ _ _ _ (fun k hk => insRec_off t _ _ _ _ _ k hk)]
    exact insRec_eq T M m t i b kk e₀ k

end Ins

/-! ## The bundlings -/

section Bun

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The data after the stem of `i` is bundled into the strip `link`**, at a dart. -/
def bunRec (t : DataTab) (i : ℕ) (link : StripLink) (k : ℕ) : DartData :=
  if k = i then ((tabAt t k).1, (tabAt t k).2.1, (tabAt t k).2.2.1, [link], (tabAt t k).2.2.2.2) else tabAt t k

/-- The bundle record away from the dart is the table entry. -/
theorem bunRec_off (t : DataTab) (i : ℕ) (link : StripLink) (k : ℕ) (hk : k ∉ [i]) :
    bunRec t i link k = id (tabAt t k) := by
  simp only [List.mem_singleton] at hk
  simp [bunRec, hk]

/-- The program of the data of a bundling: the stem of the dart replaced by one strip. -/
def bunTabProgram (link : Program (ℕ × ClrStepIn) StripLink (prodBitEncoding NB clrStepInB) LinkB) :
    Program ClrStepIn DataTab clrStepInB dTB :=
  let x := xS
  let y := xB NB
  let k : Program (ℕ × ClrStepIn) ℕ (prodBitEncoding NB clrStepInB) NB := entProgram NB
  let r := tabAtProgram (sxT y) k
  tabUpdateProgram (sxT x) idDD (singleProgram (sxI x))
    (ifEqProgram k (sxI y) (mkDDP (ddHostInProgram r) (ddLegsProgram r) (ddRootProgram r) (singleProgram link) (ddFringeProgram r)) r)

/-- **The bundling of the stem of the dart read from the root** (`ReplayTable.bundleRootD`). -/
def bunRootProgram (C : CoreLabels) : Program ClrStepIn CS clrStepInB cSB :=
  let x := xS
  let ri := tabAtProgram (sxT x) (sxI x)
  let y := xB NB
  ((bundleChainStepProgram C).comp ((sxM x).fanout ((sxS x).fanout ((ddRootProgram ri).fanout ((ddStemProgram ri).fanout
    ((sxSlot x 3).fanout ((sxSlot x 4).fanout (sxE x)))))))).fanout
    (bunTabProgram ((sxSlot y 3).fanout ((sxSlot y 4).fanout ((legNameProgram (sxN y)).fanout (constant _ BB true)))))

/-- **The bundling of the stem of the dart read from the corner** (`ReplayTable.bundleCornerD`). -/
def bunCornerProgram (C : CoreLabels) : Program ClrStepIn CS clrStepInB cSB :=
  let x := xS
  let ri := tabAtProgram (sxT x) (sxI x)
  let y := xB NB
  ((bundleChainStepProgram C).comp ((sxM x).fanout ((sxS x).fanout ((legNameProgram (sxN x)).fanout
    ((revLinksProgram (ddRootProgram ri) (ddStemProgram ri)).fanout ((sxSlot x 3).fanout ((sxSlot x 4).fanout (sxE x)))))))).fanout
    (bunTabProgram ((sxSlot y 3).fanout ((sxSlot y 4).fanout ((legNameProgram (sxN y)).fanout (constant _ BB false)))))

/-- Running the root bundle program bundles the stem chain. -/
theorem bunRootProgram_run (m : Macro) (t : DataTab) (c : DartCtx) (b kk e₀ : ℕ) (ds : List ℕ) :
    (bunRootProgram (ofTable T)).run ((m, t), (c, ((b, (kk, e₀)), ds))) =
      (T.bundleChainStep m c.2.2.2.1 (tabAt t c.1).2.2.1 (tabAt t c.1).2.2.2.1 (sweepName b kk 3) (sweepName b kk 4) e₀,
        tabUpdate t id [c.1] (bunRec t c.1 (sweepName b kk 3, sweepName b kk 4, legName c.2.2.2.2.1, true))) := by
  obtain ⟨i, fi, pr, sh, nm, vi⟩ := c
  simp only [bunRootProgram, bunTabProgram, Program.fanout_run, Program.comp_run, Program.identity_run, bundleChainStepProgram_run,
    sxM_run, sxS_run, ddRootProgram_run, ddStemProgram_run, tabAtProgram_run, sxT_run, sxI_run, sxSlot_run, sxE_run, tabUpdateProgram_run,
    singleProgram_run, idDD_run]
  refine Prod.ext rfl ?_
  dsimp only
  congr 1
  funext k
  by_cases h : k = i
  · subst h
    simp [bunRec]
  · simp [bunRec, h]

/-- Running the corner bundle program bundles the reversed stem chain. -/
theorem bunCornerProgram_run (m : Macro) (t : DataTab) (c : DartCtx) (b kk e₀ : ℕ) (ds : List ℕ) :
    (bunCornerProgram (ofTable T)).run ((m, t), (c, ((b, (kk, e₀)), ds))) =
      (T.bundleChainStep m c.2.2.2.1 (legName c.2.2.2.2.1) (revLinks (tabAt t c.1).2.2.1 (tabAt t c.1).2.2.2.1)
          (sweepName b kk 3) (sweepName b kk 4) e₀,
        tabUpdate t id [c.1] (bunRec t c.1 (sweepName b kk 3, sweepName b kk 4, legName c.2.2.2.2.1, false))) := by
  obtain ⟨i, fi, pr, sh, nm, vi⟩ := c
  simp only [bunCornerProgram, bunTabProgram, Program.fanout_run, Program.comp_run, Program.identity_run, bundleChainStepProgram_run,
    sxM_run, sxS_run, legNameProgram_run, sxN_run, revLinksProgram_run, ddRootProgram_run, ddStemProgram_run, tabAtProgram_run, sxT_run, sxI_run,
    sxSlot_run, sxE_run, tabUpdateProgram_run, singleProgram_run, idDD_run]
  refine Prod.ext rfl ?_
  dsimp only
  congr 1
  funext k
  by_cases h : k = i
  · subst h
    simp [bunRec]
  · simp [bunRec, h]

/-- The root bundle program has the core of the root bundling. -/
theorem bunRootProgram_sameCore (M : LiveMap) (m : Macro) (t : DataTab) (i b kk e₀ : ℕ) (ds : List ℕ) :
    (T.bundleRootD M (toClear m t) i b kk e₀).SameCore
      (toClearS ((bunRootProgram (ofTable T)).run ((m, t), (dartCtx M i, ((b, (kk, e₀)), ds))))) := by
  rw [bunRootProgram_run]
  refine sameCore_toClear ?_ (fun k => ?_)
  · simp [ReplayTable.bundleRootD, dartCtx]
  · rw [tabAt_tabUpdate _ _ _ _ (fun k hk => bunRec_off t _ _ k hk)]
    by_cases h : k = i
    · subst h
      simp [bunRec, recOf, ReplayTable.bundleRootD, bundledStem, dartCtx]
    · simp [bunRec, recOf, ReplayTable.bundleRootD, bundledStem, dartCtx, h]

/-- The corner bundle program has the core of the corner bundling. -/
theorem bunCornerProgram_sameCore (M : LiveMap) (m : Macro) (t : DataTab) (i b kk e₀ : ℕ) (ds : List ℕ) :
    (T.bundleCornerD M (toClear m t) i b kk e₀).SameCore
      (toClearS ((bunCornerProgram (ofTable T)).run ((m, t), (dartCtx M i, ((b, (kk, e₀)), ds))))) := by
  rw [bunCornerProgram_run]
  refine sameCore_toClear ?_ (fun k => ?_)
  · simp [ReplayTable.bundleCornerD, dartCtx]
  · rw [tabAt_tabUpdate _ _ _ _ (fun k hk => bunRec_off t _ _ k hk)]
    by_cases h : k = i
    · subst h
      simp [bunRec, recOf, ReplayTable.bundleCornerD, bundledStem, dartCtx]
    · simp [bunRec, recOf, ReplayTable.bundleCornerD, bundledStem, dartCtx, h]

end Bun

end SymPlGH.Record.Direct.CoreProg
