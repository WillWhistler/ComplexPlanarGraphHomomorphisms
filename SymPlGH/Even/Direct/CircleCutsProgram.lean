module

public import SymPlGH.Even.Direct.CircleCutsFirsts
public import SymPlGH.Even.Direct.Compile.CompileProgramCircleCuts
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup
public import SymPlGH.Complexity.Structured.FramedOptionCompact
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Even.Direct.TerminalSegs

/-!
# The program of the cuts of the circles inside the owners

Lemmas 14.23 and 14.34 (a circle inside an owner is cut at its first read; the positions are never expanded,
and the computation is polynomial).

The cuts of the circles inside the owners of a state are computed by one structured program from a unary bound and the
state (`circleCutsProgram`): for every owner, the first read cap letters of the identifiers of its orbits below twice
the bound (a program of the identifiers, `OrbitIdPrograms`, from the interval calculation on the doubled ends), the
letter each identifier selects (`selectCutProgram`), sorted by ranks in the order of the read cap letters
(`rankSortProgram`, the order compared on the place of the cap word and the index, `capLtProgram`). When the owners are
typed for their circles, the rails are closed under the dual and the state has at most as many cuts as the bound, its
run is the list of the cuts (`circleCutsProgram_run`). A bound on the cuts polynomial in the input of the replay gives
the cuts of every respelled replay state (`circleCutsProgram_respell`), and composed with the program of the terminal
compilation with cuts it gives the compressed expression with the readers at the cuts of the circles
(`EvenDatumCore.routeCircleCompileProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

/-- Finding the first member with key `k` is the entry at the index of `k` among the keys. -/
theorem find?_eq_getElem?_idxOf {α : Type} (g : α → ℕ) (k : ℕ) :
    ∀ l : List α, (l.find? fun x => decide (g x = k)) = l[(l.map g).idxOf k]?
  | [] => rfl
  | a :: l => by
      rw [List.find?_cons, List.map_cons, List.idxOf_cons]
      by_cases h : g a = k
      · simp [h]
      · have hb : (g a == k) = false := by simpa using h
        simp only [h, decide_false, hb]
        exact find?_eq_getElem?_idxOf g k l

/-- The list sorted by ranks reads the element of every rank by its first index among the ranks. -/
theorem rankSort_eq_idxOf {α : Type} (lt : α → α → Bool) (l : List α) :
    rankSort lt l = (List.range l.length).filterMap fun k => l[(l.map (rankIn lt l)).idxOf k]? := by
  unfold rankSort
  congr 1
  funext k
  exact find?_eq_getElem?_idxOf (rankIn lt l) k l

namespace Expr

/-- The cap words of a recipe are read off its tokens. -/
theorem capAddrs_eq_serialize : ∀ r : SymPlGH.Record.Direct.Expr,
    capAddrs r = (r.serialize.filter fun t => t.1 = 3).map fun t => t.2.1
  | .coupon _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f g => by
      simp only [capAddrs, serialize, List.filter_append, List.map_append, capAddrs_eq_serialize f,
        capAddrs_eq_serialize g]
      simp
  | .tensor f g => by
      simp only [capAddrs, serialize, List.filter_append, List.map_append, capAddrs_eq_serialize f,
        capAddrs_eq_serialize g]
      simp

end Expr

namespace CompileProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct

/-! ## Small programs -/

/-- The bit encoding of a pair of naturals. -/
abbrev LB : BitEncoding (ℕ × ℕ) := prodBitEncoding NB NB
/-- The bit encoding of an optional pair of naturals. -/
abbrev oLB : BitEncoding (Option (ℕ × ℕ)) := optionBitEncoding LB
/-- The bit encoding of a list of cuts. -/
abbrev cutsB : BitEncoding (List (ℕ × ℕ)) := listBitEncoding LB
/-- The bit encoding of a list of pairs of optional first letters. -/
abbrev firstsB : BitEncoding (List (Option (ℕ × ℕ) × Option (ℕ × ℕ))) := listBitEncoding (prodBitEncoding oLB oLB)
/-- The bit encoding of a list of units. -/
abbrev UB : BitEncoding (List Unit) := listBitEncoding unitBitEncoding

/-- **The order of the read cap letters** as a program, input `((x, y), cap words)`. -/
def capLtProgram : Program (((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) Bool (prodBitEncoding (prodBitEncoding LB LB) LNB) BB :=
  let I := prodBitEncoding (prodBitEncoding LB LB) LNB
  let x : Program _ (ℕ × ℕ) I LB := (projectFirst LB LB).comp (projectFirst _ _)
  let y : Program _ (ℕ × ℕ) I LB := (projectSecond LB LB).comp (projectFirst _ _)
  let ca : Program _ (List ℕ) I LNB := projectSecond _ _
  let ix : Program _ ℕ I NB := (firstIndexFramedList NB).comp (((projectFirst NB NB).comp x).fanout ca)
  let iy : Program _ ℕ I NB := (firstIndexFramedList NB).comp (((projectFirst NB NB).comp y).fanout ca)
  ifProgram (lessThan.comp (ix.fanout iy)) (constant I BB true)
    (andP (equal.comp (ix.fanout iy)) (lessThan.comp (((projectSecond NB NB).comp x).fanout
      ((projectSecond NB NB).comp y))))

/-- Running the program `capLtProgram` on `((x, y), ca)` returns `capLt ca x y`. -/
theorem capLtProgram_run (x y : ℕ × ℕ) (ca : List ℕ) : capLtProgram.run ((x, y), ca) = capLt ca x y := by
  simp only [capLtProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    firstIndexFramedList_run, lessThan_run, equal_run, andP_run, constant_run, capLt]
  by_cases h : ca.idxOf x.1 < ca.idxOf y.1 <;> simp [h]

/-- **The cut selected by an identifier** as a program, input `((first of kind false, first of kind true), cap
words)`. -/
def selectCutProgram : Program ((Option (ℕ × ℕ) × Option (ℕ × ℕ)) × List ℕ) (Option (ℕ × ℕ))
    (prodBitEncoding (prodBitEncoding oLB oLB) LNB) oLB :=
  let I := prodBitEncoding (prodBitEncoding oLB oLB) LNB
  let f0 : Program _ (Option (ℕ × ℕ)) I oLB := (projectFirst oLB oLB).comp (projectFirst _ _)
  let f1 : Program _ (Option (ℕ × ℕ)) I oLB := (projectSecond oLB oLB).comp (projectFirst _ _)
  let ca : Program _ (List ℕ) I LNB := projectSecond _ _
  let I1 := prodBitEncoding LB I
  let x : Program _ (ℕ × ℕ) I1 LB := projectFirst _ _
  let I2 := prodBitEncoding LB I1
  let y : Program _ (ℕ × ℕ) I2 LB := projectFirst _ _
  let x2 : Program _ (ℕ × ℕ) I2 LB := x.comp (projectSecond _ _)
  let ca2 : Program _ (List ℕ) I2 LNB := (ca.comp (projectSecond _ _)).comp (projectSecond _ _)
  optCase f0 (0, 0)
    (optCase (f1.comp (projectSecond _ _)) (0, 0)
      (ifProgram (capLtProgram.comp ((x2.fanout y).fanout ca2)) ((optionSome LB).comp x2) (constant I2 oLB none))
      ((optionSome LB).comp x))
    (constant I oLB none)

/-- Running the program `selectCutProgram` on `(e, ca)` returns `selectCut ca e`. -/
theorem selectCutProgram_run (e : Option (ℕ × ℕ) × Option (ℕ × ℕ)) (ca : List ℕ) :
    selectCutProgram.run (e, ca) = selectCut ca e := by
  obtain ⟨f0, f1⟩ := e
  simp only [selectCutProgram]
  rw [optCase_run]
  cases f0 with
  | none => simp [selectCut, constant_run, Program.comp_run, projectFirst_run]
  | some x =>
    simp only [Program.comp_run, projectFirst_run]
    rw [optCase_run]
    cases f1 with
    | none => simp [selectCut, optionSome_run, Program.comp_run, projectFirst_run, projectSecond_run]
    | some y =>
      by_cases h : capLt ca x y = true <;>
        simp [h, selectCut, Program.comp_run, projectFirst_run, projectSecond_run, ifProgram_run, Program.fanout_run,
          capLtProgram_run, optionSome_run, constant_run]

/-- The rank of a letter in a list of read cap letters, input `(x, (list, cap words))`. -/
def rankProgram : Program ((ℕ × ℕ) × (List (ℕ × ℕ) × List ℕ)) ℕ (prodBitEncoding LB (prodBitEncoding cutsB LNB)) NB :=
  let I := prodBitEncoding LB (prodBitEncoding cutsB LNB)
  let x : Program _ (ℕ × ℕ) I LB := projectFirst _ _
  let l : Program _ (List (ℕ × ℕ)) I cutsB := (projectFirst cutsB LNB).comp (projectSecond _ _)
  let ca : Program _ (List ℕ) I LNB := (projectSecond cutsB LNB).comp (projectSecond _ _)
  let E := prodBitEncoding LB (prodBitEncoding LB LNB)
  let pred : Program ((ℕ × ℕ) × ((ℕ × ℕ) × List ℕ)) Bool E BB :=
    capLtProgram.comp (((projectFirst LB _).fanout ((projectFirst LB LNB).comp (projectSecond LB _))).fanout
      ((projectSecond LB LNB).comp (projectSecond LB _)))
  (lengthFramedList _).comp ((filterFramedList pred).comp
    ((attachRetainedToFramedList LB (prodBitEncoding LB LNB)).comp (l.fanout (x.fanout ca))))

/-- Running the program `rankProgram` on `(x, (l, ca))` returns `rankIn (capLt ca) l x`. -/
theorem rankProgram_run (x : ℕ × ℕ) (l : List (ℕ × ℕ)) (ca : List ℕ) :
    rankProgram.run (x, (l, ca)) = rankIn (capLt ca) l x := by
  simp only [rankProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    attachRetainedToFramedList_run, filterFramedList_run, lengthFramedList_run, rankIn]
  rw [List.filter_map, List.length_map]
  congr 2
  funext y
  simp [capLtProgram_run]

/-- **The list sorted by ranks in the order of the read cap letters** as a program, input `(list, cap words)`. -/
def rankSortProgram : Program (List (ℕ × ℕ) × List ℕ) (List (ℕ × ℕ)) (prodBitEncoding cutsB LNB) cutsB :=
  let I := prodBitEncoding cutsB LNB
  let l : Program _ (List (ℕ × ℕ)) I cutsB := projectFirst _ _
  let ranks : Program _ (List ℕ) I LNB :=
    (mapFramedList rankProgram).comp ((attachRetainedToFramedList LB (prodBitEncoding cutsB LNB)).comp
      (l.fanout (Program.identity I)))
  let idx : Program _ (List ℕ) I LNB :=
    (mapFramedList (projectFirst NB LB)).comp ((enumerateFramedList LB).comp l)
  let look : Program _ (List (Option (ℕ × ℕ))) I (listBitEncoding oLB) :=
    (mapFramedList (firstOptionalValueForKey NB LB)).comp
      ((attachRetainedToFramedList NB (prodBitEncoding LNB cutsB)).comp (idx.fanout (ranks.fanout l)))
  (compactOptionFramedList LB (0, 0)).comp look

/-- Running the program `rankSortProgram` on `(l, ca)` returns `rankSort (capLt ca) l`. -/
theorem rankSortProgram_run (l : List (ℕ × ℕ)) (ca : List ℕ) :
    rankSortProgram.run (l, ca) = rankSort (capLt ca) l := by
  rw [rankSort_eq_idxOf]
  simp only [rankSortProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    Program.identity_run, attachRetainedToFramedList_run, mapFramedList_run, enumerateFramedList_run,
    firstOptionalValueForKey_run, compactOptionFramedList_run, List.map_map, Function.comp_def, rankProgram_run]
  have hidx : (l.mapIdx fun i x => (i, x)).map Prod.fst = List.range l.length := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp
  have key : ∀ F : ℕ → Option (ℕ × ℕ),
      (l.mapIdx fun i x => (i, x)).map (fun x => F x.1) = (List.range l.length).map F := by
    intro F
    rw [← hidx, List.map_map]
    rfl
  have e : (l.mapIdx fun i x => (i, x)).map (fun x => l[(l.map fun y => rankIn (capLt ca) l y).idxOf x.1]?) =
      (List.range l.length).map fun k => l[(l.map (rankIn (capLt ca) l)).idxOf k]? :=
    key fun k => l[(l.map (rankIn (capLt ca) l)).idxOf k]?
  rw [e, List.filterMap_map]
  rfl

/-- **The cuts of the circles of a recipe** from the first read cap letters of its identifiers, input
`(firsts, cap words)`. -/
def ownerCutsProgram : Program (List (Option (ℕ × ℕ) × Option (ℕ × ℕ)) × List ℕ) (List (ℕ × ℕ))
    (prodBitEncoding firstsB LNB) cutsB :=
  let I := prodBitEncoding firstsB LNB
  let firsts : Program _ (List (Option (ℕ × ℕ) × Option (ℕ × ℕ))) I firstsB := projectFirst _ _
  let ca : Program _ (List ℕ) I LNB := projectSecond _ _
  let sel : Program _ (List (ℕ × ℕ)) I cutsB := (compactOptionFramedList LB (0, 0)).comp
    ((mapFramedList selectCutProgram).comp ((attachRetainedToFramedList _ LNB).comp (firsts.fanout ca)))
  rankSortProgram.comp (sel.fanout ca)

/-- Running the program `ownerCutsProgram` on `(firsts, ca)` returns `ownerCuts ca firsts`. -/
theorem ownerCutsProgram_run (firsts : List (Option (ℕ × ℕ) × Option (ℕ × ℕ))) (ca : List ℕ) :
    ownerCutsProgram.run (firsts, ca) = ownerCuts ca firsts := by
  simp only [ownerCutsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    attachRetainedToFramedList_run, mapFramedList_run, compactOptionFramedList_run, List.map_map,
    Function.comp_def, selectCutProgram_run, rankSortProgram_run, ownerCuts]
  rw [List.filterMap_map]
  rfl

/-- **The cap words of a recipe** as a program. -/
def capAddrsProgram : Program SymPlGH.Record.Direct.Expr (List ℕ) exprBits LNB :=
  let E := tokenBits
  let isCap : Program Token Bool E BB := equal.comp ((projectFirst NB _).fanout (constant E NB 3))
  let addr : Program Token ℕ E NB := (projectFirst NB _).comp (projectSecond NB _)
  (mapFramedList addr).comp ((filterFramedList isCap).comp exprTokensProgram)

/-- Running the program `capAddrsProgram` on `r` returns `Expr.capAddrs r`. -/
theorem capAddrsProgram_run (r : SymPlGH.Record.Direct.Expr) : capAddrsProgram.run r = Expr.capAddrs r := by
  rw [Expr.capAddrs_eq_serialize]
  simp only [capAddrsProgram, Program.comp_run, mapFramedList_run, filterFramedList_run, exprTokensProgram_run]
  rfl

end CompileProg

/-! ## The program of the cuts -/

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct.CompileProg

/-- The encoding of the input of the first read cap letters of a recipe: the word program, the recipe, and a unary
bound of the number of identifiers. -/
abbrev firstsInB : BitEncoding ((WordProgram × SymPlGH.Record.Direct.Expr) × List Unit) :=
  prodBitEncoding (prodBitEncoding WPB exprBits) UB

/-- **The first read cap letters of the identifiers as a program** (the interval calculation on the doubled ends):
on a recipe typed for its circles, the rails closed under the dual, with at most as many identifiers as the unary
bound, the first read cap letters of the identifiers below the bound. -/
structure OrbitIdPrograms {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
    (I : OrbitIds listOne tsrc rail) where
  firsts : Program ((WordProgram × SymPlGH.Record.Direct.Expr) × List Unit)
    (List (Option (ℕ × ℕ) × Option (ℕ × ℕ))) firstsInB firstsB
  firsts_run : ∀ ws r D, r.CircleTyped ws listOne tsrc → (∀ a, rail (dualLetter a) = rail a) →
    I.count ws r ≤ D.length → firsts.run ((ws, r), D) = capFirsts (I.idOf ws r) ws rail r D.length

/-- The encoding of the input of the cuts: a unary bound and the state. -/
abbrev circleInB : BitEncoding (List Unit × MacroState) := prodBitEncoding UB MSB

section Program

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
  {I : OrbitIds listOne tsrc rail} (O : OrbitIdPrograms I)

/-- The cuts of one node, input `(v, (ws, D))`: those of its recipe when it is an owner, none at a coupon. -/
def nodeCutsProgram : Program (MacroVertex × (WordProgram × List Unit)) (List (ℕ × ℕ))
    (prodBitEncoding macroVertexBits (prodBitEncoding WPB UB)) cutsB :=
  let I0 := prodBitEncoding macroVertexBits (prodBitEncoding WPB UB)
  let kinds : Program _ (Option ℕ × Option SymPlGH.Record.Direct.Expr) I0 _ :=
    kindProgram.comp ((projectFirst _ RB).comp (projectFirst _ _))
  let I1 := prodBitEncoding exprBits I0
  let r : Program _ SymPlGH.Record.Direct.Expr I1 exprBits := projectFirst _ _
  let ws : Program _ WordProgram I1 WPB := (projectFirst WPB UB).comp ((projectSecond _ _).comp (projectSecond _ _))
  let D : Program _ (List Unit) I1 UB := (projectSecond WPB UB).comp ((projectSecond _ _).comp (projectSecond _ _))
  optCase ((projectSecond _ _).comp kinds) (.identity 0)
    (ownerCutsProgram.comp ((O.firsts.comp ((ws.fanout r).fanout D)).fanout (capAddrsProgram.comp r)))
    (constant I0 cutsB [])

/-- Running the program `nodeCutsProgram O` on `(v, (ws, D))` returns `match v.1 with`. -/
theorem nodeCutsProgram_run (v : MacroVertex) (ws : WordProgram) (D : List Unit) :
    (nodeCutsProgram O).run (v, (ws, D)) = match v.1 with
      | .inl _ => []
      | .inr r => ownerCuts (Expr.capAddrs r) (O.firsts.run ((ws, r), D)) := by
  obtain ⟨kind, row⟩ := v
  simp only [nodeCutsProgram]
  rw [optCase_run]
  cases kind with
  | inl l =>
    simp [Program.comp_run, projectFirst_run, projectSecond_run, kindProgram, twoWaySumProgram_run_inl,
      Program.fanout_run, optionSome_run, constant_run]
  | inr recipe =>
    simp only [Program.comp_run, projectFirst_run, projectSecond_run, kindProgram, twoWaySumProgram_run_inr,
      Program.fanout_run, optionSome_run, constant_run, ownerCutsProgram_run, capAddrsProgram_run]

/-- **The program of the cuts of the circles inside the owners**, input `(B, p)`: every owner read with the first read
cap letters of its identifiers below twice the bound `B`. -/
def circleCutsProgram : Program (List Unit × MacroState) (List (ℕ × ℕ)) circleInB cutsB :=
  let I0 := circleInB
  let B : Program _ (List Unit) I0 UB := projectFirst _ _
  let p : Program _ MacroState I0 MSB := projectSecond _ _
  let ws : Program _ WordProgram I0 WPB := (projectFirst _ _).comp ((projectFirst _ _).comp p)
  let verts : Program _ (List MacroVertex) I0 (listBitEncoding vertB) :=
    (projectSecond tableB _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp p))
  let D : Program _ (List Unit) I0 UB := (appendFramedList unitBitEncoding).comp (B.fanout B)
  (flattenFramedList LB).comp ((mapFramedList (nodeCutsProgram O)).comp
    ((attachRetainedToFramedList vertB (prodBitEncoding WPB UB)).comp (verts.fanout (ws.fanout D))))

/-- The circle cuts program collects the cuts of the owner nodes of the state. -/
theorem circleCutsProgram_eq (B : List Unit) (p : MacroState) :
    (circleCutsProgram O).run (B, p) = p.1.2.2.flatMap fun v => match v.1 with
      | .inl _ => []
      | .inr r => ownerCuts (Expr.capAddrs r) (O.firsts.run ((p.1.1, r), B ++ B)) := by
  simp only [circleCutsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    appendFramedList_run, attachRetainedToFramedList_run, mapFramedList_run, flattenFramedList_run, List.map_map,
    Function.comp_def, nodeCutsProgram_run, List.flatMap_def]

/-- **The run of the program of the cuts is the list of the cuts of the circles inside the owners**
(Lemma 14.34), when the owners are typed for their circles, the rails are closed under the dual and
the state has at most
as many cuts as the bound. -/
theorem circleCutsProgram_run (hrail : ∀ a, rail (dualLetter a) = rail a) {B : List Unit} {p : MacroState}
    (hp : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped p.1.1 listOne tsrc)
    (hB : (circleCuts listOne tsrc rail p).length ≤ B.length) :
    (circleCutsProgram O).run (B, p) = circleCuts listOne tsrc rail p := by
  rw [circleCutsProgram_eq, ← stateCuts_eq I hrail hp (d := (B ++ B).length) (by simp; omega)]
  unfold stateCuts
  refine List.flatMap_congr fun v hv => ?_
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l => rfl
  | inr r =>
    have hr := hp _ hv r rfl
    have hle : (Expr.circleCutsOf p.1.1 listOne tsrc rail r).length ≤ (circleCuts listOne tsrc rail p).length :=
      length_le_length_flatMap (nodeCircleCuts listOne tsrc rail p.1.1) hv
    have hc : I.count p.1.1 r ≤ (B ++ B).length := by
      have := count_le I hrail hr
      simp only [List.length_append]
      omega
    show ownerCuts (Expr.capAddrs r) (O.firsts.run ((p.1.1, r), B ++ B)) =
      ownerCuts (Expr.capAddrs r) (capFirsts (I.idOf p.1.1 r) p.1.1 rail r (B ++ B).length)
    rw [O.firsts_run p.1.1 r (B ++ B) hr hrail hc]

end Program

/-! ## The bound from the input and the terminal states -/

/-- **A unary bound polynomial in the size of the input**: `c · (size + 1)^e` markers. -/
def budgetProgram {X : Type} (enc : BitEncoding X) (c e : ℕ) : Program X (List Unit) enc UB :=
  unaryMarkers.comp (physicalMonomialBudget enc c e)

/-- Running the program `budgetProgram enc c e` on `x` returns `List.replicate (c * (enc.size x + 1)
^ e) ()`. -/
theorem budgetProgram_run {X : Type} (enc : BitEncoding X) (c e : ℕ) (x : X) :
    (budgetProgram enc c e).run x = List.replicate (c * (enc.size x + 1) ^ e) () := by
  simp only [budgetProgram, Program.comp_run, physicalMonomialBudget_run]
  rfl

section Family

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
  {I : OrbitIds listOne tsrc rail} (O : OrbitIdPrograms I)

/-- **The cuts of the circles of the states of a family as a program of the input**: the unary bound `c · (size + 1)^e`
of the input, then the program of the cuts at the state of the input. -/
def familyCutsProgram {X : Type} (enc : BitEncoding X) (stP : Program X MacroState enc MSB) (c e : ℕ) :
    Program X (List (ℕ × ℕ)) enc cutsB :=
  (circleCutsProgram O).comp ((budgetProgram enc c e).fanout stP)

end Family

/-- **The owners of a state with the facts of its segments are typed for their circles**, when their tables read every
place once. -/
theorem circleTyped_of_segFacts {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState}
    (hF : SegFacts listOne tsrc p) (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped p.1.1 listOne tsrc := by
  intro v hv r hr
  have hnd : r.addresses.Nodup := by
    have := (List.nodup_flatMap.mp hF.nodup).1 v hv
    simpa [ownerAddrs, hr] using this
  obtain ⟨lab, hL, -, -⟩ := hF.labels v hv r hr
  exact ⟨hnd, hOnce v hv r hr, ⟨lab, hL⟩, (hF.words v hv r hr).1, hF.tables v hv r hr⟩

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct.EvenDatumCore

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct SymPlGH.Record.Direct.CompileProg
open PlanarCounting.Statement (ExactFieldPresentation)

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
  {I : OrbitIds listOne tsrc rail}

end SymPlGH.Record.Direct.EvenDatumCore
