module

public import SymPlGH.Even.Direct.TD.TDKappa
public import SymPlGH.Even.Direct.Typed.TypedDecoProgramP
public import SymPlGH.Even.Direct.TD.TDOracleTableP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryReadP
public import SymPlGH.Even.Direct.Route.RouteDomainProgram
public import SymPlGH.Even.Direct.LabelNodeLetters

/-!
# The values of the decorations of the typed program as programs

Lemma 14.37 (at a specified tuple every group word is evaluated once, and a handle is computed with
memoisation by node, orientation, finite gate data and the accumulated member, with its twists). The
decoration of the copy of a node `i` at a lift `l` is the value of its group word
read at the twist `l⁻¹ κ_i` (`typedDecoVal`): the list of the values at the addresses of the typed program is the unit,
then the values of the enumerated nodes at the lifts in their order (`typedDecoVals_eq`), computed in polynomial time
from the values of the group words and the twists `κ` (`typedDecoValsProgram`, `typedDecoValsProgram_run`). The typing table reads
the start reader of a label off the lists of the start marks, and the letter of the label in the program at a label
without a start (`envStart`, Lemmas 14.34, 14.36 and 14.37), found by one scan of the nodes (`labelNodeLetterProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB dCB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run eraseProgram
  eraseProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run permsBits ltP ltP_run appP appP_run
  singleProgram singleProgram_run gwBits gwCode gwCodeProgram gwCodeProgram_run)

/-! ## The values of the decorations of the typed program -/

section Vals

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {H : Type} [Group H] [Fintype H]

/-- **The value of the decoration of the copy of an enumerated node at a lift**: the value of its group word read at
the twist `l⁻¹ κ_i` at a decoration node, `1` elsewhere. -/
def decoValAt (vals : ℕ → RT.Perms) (act : H → RT.Perms → RT.Perms) (κ : ℕ → H) (i : ℕ) (nd : DecoNode) (l : H) :
    RT.Perms :=
  match nd with
  | .deco h _ => act (l⁻¹ * κ i) (vals h)
  | _ => 1

/-- **The values of the decorations of the typed program are the value at the empty address, then the values of the
enumerated nodes at the lifts in their order.** -/
theorem typedDecoVals_eq (vals : ℕ → RT.Perms) (P : DecoProgram) (act : H → RT.Perms → RT.Perms) (κ : ℕ → H) :
    typedDecoVals vals P act κ = decoValAt vals act κ 0 (P.node 0) (liftOfIdx 0) ::
      ((P.mapIdx fun i nd => (i, nd)).map fun x => ((List.range (Fintype.card H)).map liftOfIdx).map fun l =>
        decoValAt vals act κ x.1 x.2 l).flatten := by
  have hmap : (P.mapIdx fun i nd => (i, nd)) = (List.range P.length).map fun i => (i, P.node i) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range, Prod.mk.injEq, true_and]
      unfold DecoProgram.node
      rw [List.getD_eq_getElem _ _ (by simpa using h1)]
  have hof : typedDecoVals vals P act κ = List.ofFn fun b : Fin (1 + P.length * Fintype.card H) =>
      typedDecoVal vals P act κ b := by
    unfold typedDecoVals
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  rw [hof, List.ofFn_congr (Nat.add_comm 1 (P.length * Fintype.card H)), List.ofFn_succ, hmap, List.map_map]
  simp only [Fin.val_cast, Fin.val_zero, Fin.val_succ]
  congr 1
  · unfold typedDecoVal decoValAt
    simp only [Nat.zero_sub, Nat.zero_div, Nat.zero_mod]
    cases P.node 0 <;> rfl
  · rw [show (List.ofFn fun i : Fin (P.length * Fintype.card H) => typedDecoVal vals P act κ (i + 1)) =
        List.ofFn fun i : Fin (P.length * Fintype.card H) =>
          decoValAt vals act κ (i / Fintype.card H) (P.node (i / Fintype.card H))
            (liftOfIdx (i % Fintype.card H)) from ?_]
    · rw [ofFn_divMod (Fintype.card H) (fun i k => decoValAt vals act κ i (P.node i) (liftOfIdx k)) P.length]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, List.map_map]
      rfl
    · congr 1

variable (act : H → RT.Perms → RT.Perms)

/-- The encoding of the input of the value of a decoration: the lift, the enumerated node, the values and the twists. -/
local notation "VIB" => prodBitEncoding (liftBits H) (prodBitEncoding (prodBitEncoding NB decoNodeBits)
  (prodBitEncoding (listBitEncoding (permsBits (R := RT))) (listBitEncoding (liftBits H))))

/-- **The value of the decoration of the copy of an enumerated node at a lift** as a program, from the values of the
group words and the twists `κ` as lists. -/
def decoValAtProgram : Program (H × ((ℕ × DecoNode) × (List RT.Perms × List H))) RT.Perms VIB (permsBits (R := RT)) :=
  let lProgram : Program _ H VIB (liftBits H) := projectFirst _ _
  let iP : Program _ ℕ VIB NB := (projectFirst NB decoNodeBits).comp ((projectFirst _ _).comp (projectSecond _ _))
  let valsProgram : Program _ (List RT.Perms) VIB (listBitEncoding (permsBits (R := RT))) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let kapP : Program _ (List H) VIB (listBitEncoding (liftBits H)) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let c : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) VIB dCB :=
    decoCodeProgram.comp ((projectSecond NB decoNodeBits).comp ((projectFirst _ _).comp (projectSecond _ _)))
  let tag : Program _ ℕ VIB NB := (projectFirst NB _).comp c
  let h : Program _ ℕ VIB NB := (projectFirst NB _).comp ((projectSecond NB _).comp c)
  let val : Program _ RT.Perms VIB (permsBits (R := RT)) := getDP h valsProgram 1
  let kap : Program _ H VIB (liftBits H) := getDP iP kapP 1
  let tw : Program _ H VIB (liftBits H) :=
    (ofFiniteDomain (prodBitEncoding (liftBits H) (liftBits H)) (liftBits H) fun z : H × H => z.1⁻¹ * z.2).comp
      (lProgram.fanout kap)
  ifProgram (isNatProgram tag 4)
    ((ofFiniteDomain (prodBitEncoding (liftBits H) (permsBits (R := RT))) (permsBits (R := RT))
      fun z : H × RT.Perms => act z.1 z.2).comp (tw.fanout val))
    (constant _ (permsBits (R := RT)) 1)

/-- Running the program `decoValAtProgram act` on `(l, ((i, nd), (vals, κ)))` returns `decoValAt (fun h =>
vals.getD h 1) act (fun i => κ.getD i 1) i nd l`. -/
theorem decoValAtProgram_run (l : H) (i : ℕ) (nd : DecoNode) (vals : List RT.Perms) (κ : List H) :
    (decoValAtProgram act).run (l, ((i, nd), (vals, κ))) =
      decoValAt (fun h => vals.getD h 1) act (fun i => κ.getD i 1) i nd l := by
  rcases nd with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨j, k⟩ | j | ⟨h, j⟩ <;>
    simp [decoValAtProgram, decoValAt, decoNodeCode]

/-- **The values of the decorations of the copies of an enumerated node at every lift**, in the order of the lifts. -/
def decoValBlockProgram : Program ((ℕ × DecoNode) × (List RT.Perms × List H)) (List RT.Perms)
    (prodBitEncoding (prodBitEncoding NB decoNodeBits)
      (prodBitEncoding (listBitEncoding (permsBits (R := RT))) (listBitEncoding (liftBits H))))
    (listBitEncoding (permsBits (R := RT))) :=
  (mapFramedList (decoValAtProgram act)).comp
    ((attachRetainedToFramedList (liftBits H) _).comp
      ((constant _ (listBitEncoding (liftBits H)) (liftsList H)).fanout (Program.identity _)))

/-- **The values of the decorations of the typed program as a program** (`typedDecoVals`): the unit, then the values
of the enumerated nodes at the lifts, from the values of the group words and the twists `κ` as lists. -/
def typedDecoValsProgram : Program ((List RT.Perms × DecoProgram) × List H) (List RT.Perms)
    (prodBitEncoding (prodBitEncoding (listBitEncoding (permsBits (R := RT))) decoProgramBits)
      (listBitEncoding (liftBits H)))
    (listBitEncoding (permsBits (R := RT))) :=
  let vP : Program _ (List RT.Perms) _ (listBitEncoding (permsBits (R := RT))) :=
    (projectFirst _ _).comp (projectFirst _ _)
  let pP : Program _ DecoProgram _ decoProgramBits := (projectSecond _ _).comp (projectFirst _ _)
  let kP : Program _ (List H) _ (listBitEncoding (liftBits H)) := projectSecond _ _
  let head : Program _ RT.Perms _ (permsBits (R := RT)) :=
    (decoValAtProgram act).comp ((constant _ (liftBits H) (liftOfIdx 0)).fanout
      (((constant _ NB 0).fanout (getDP (constant _ NB 0) pP .empty)).fanout (vP.fanout kP)))
  (consFramedList (permsBits (R := RT))).comp (head.fanout
    ((flattenFramedList (permsBits (R := RT))).comp ((mapFramedList (decoValBlockProgram act)).comp
      ((attachRetainedToFramedList (prodBitEncoding NB decoNodeBits) _).comp
        (((enumerateFramedList decoNodeBits).comp pP).fanout (vP.fanout kP))))))

/-- **The program computes the values of the decorations of the typed program.** -/
theorem typedDecoValsProgram_run (vals : List RT.Perms) (P : DecoProgram) (κ : List H) :
    (typedDecoValsProgram act).run ((vals, P), κ) =
      typedDecoVals (fun h => vals.getD h 1) P act (fun i => κ.getD i 1) := by
  rw [typedDecoVals_eq]
  simp only [typedDecoValsProgram, Program.comp_run, Program.fanout_run, constant_run, consFramedList_run,
    flattenFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, enumerateFramedList_run,
    projectFirst_run, projectSecond_run, getDP_run, decoValAtProgram_run, List.map_map, List.cons.injEq]
  refine ⟨rfl, ?_⟩
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, decoValBlockProgram, liftsList, Program.comp_run, Program.fanout_run, constant_run,
    mapFramedList_run, attachRetainedToFramedList_run, Program.identity_run, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  exact decoValAtProgram_run act (liftOfIdx k) x.1 x.2 vals κ

end Vals

/-! ## The table of the twists typing the nodes -/

section Types

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H)

/-- A row of the table read at a lift: its entry at the number of the lift. -/
def rowAt (rows : List (List Bool)) (j : ℕ) (v : H) : Bool := (rows.getD j []).getD (Fintype.equivFin H v) false

/-- **Whether a lift types an enumerated node** (Lemma 14.37), from the rows of the earlier nodes and the table
of the permutations of the words: a letter compares the sorts, a concatenation reads its parts, the second at the lift
after the first, a dual reads its word at the lift before it, and a decoration composes its twist. -/
def typesAt (table : List (H × H)) (rows : List (List Bool)) (i : ℕ) (nd : DecoNode) (u : H) : Bool :=
  match nd with
  | .empty => true
  | .letter p =>
      decide (RT.letterSort (T.lo ((st p.2).1 * u⁻¹) (st p.2).2) = RT.letterSort (T.lo 1 (X.letterOf p.1)))
  | .cat j k => (if j < i then rowAt rows j u else true) &&
      (if k < i then rowAt rows k ((if j < i then (table.getD j (1, 1)).1 else 1) * u) else true)
  | .dual j => if j < i then rowAt rows j ((table.getD j (1, 1)).1⁻¹ * u) else true
  | .deco h j => if j < i then rowAt rows j (u * tw h) else true

/-- **The row of an enumerated node**: whether each lift, in the order of the lifts, types the node. -/
def typesRow (table : List (H × H)) (rows : List (List Bool)) (x : ℕ × DecoNode) : List Bool :=
  (liftsList H).map (typesAt T X st tw table rows x.1 x.2)

/-- One node of the pass of the typing table: its row appended. -/
def typesStep (table : List (H × H)) (rows : List (List Bool)) (x : ℕ × DecoNode) : List (List Bool) :=
  rows ++ [typesRow T X st tw table rows x]

/-- **The table of the twists typing the nodes** (Lemma 14.37), by one pass over the program: the row of every
node, in order. -/
def typesTab (P : DecoProgram) : List (List Bool) :=
  (P.mapIdx fun i nd => (i, nd)).foldl (typesStep T X st tw (wordPermTable T X (eraseDecorated P))) []

omit [Group H] in
/-- The row at an index of an extended table is the old row. -/
theorem rowAt_append (rows rows' : List (List Bool)) {j : ℕ} (hj : j < rows.length) (v : H) :
    rowAt (rows ++ rows') j v = rowAt rows j v := by
  unfold rowAt
  rw [List.getD_append _ _ _ _ hj]

/-- The entry of a type row is the type test at that lift. -/
theorem rowAt_typesRow (table : List (H × H)) (rows : List (List Bool)) (i : ℕ) (nd : DecoNode) (u : H) :
    ((typesRow T X st tw table rows (i, nd)).getD (Fintype.equivFin H u) false) =
      typesAt T X st tw table rows i nd u := by
  unfold typesRow liftsList
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_map, List.getElem_range,
    liftOfIdx_equivFin]

/-- **The typing table holds, at every node and every lift, whether the lift types the node.** -/
theorem typesTab_spec (P : DecoProgram) :
    ∀ i < P.length, ∀ u : H, rowAt (typesTab T X st tw P) i u = true ↔ TypesNode T X.letterOf st tw P i u := by
  have ht : ∀ j, ((wordPermTable T X (eraseDecorated P)).getD j (1, 1)).1 =
      wordPerm T.σ (((P.word j).map Prod.fst).map X.letterOf) := fun j => by
    rw [wordPermTable_getD, ← word_eraseDecorated]
    rfl
  have hmap : (P.mapIdx fun i nd => (i, nd)) = (List.range P.length).map fun i => (i, P.node i) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range, Prod.mk.injEq, true_and]
      unfold DecoProgram.node
      rw [List.getD_eq_getElem _ _ (by simpa using h1)]
  set table := wordPermTable T X (eraseDecorated P) with htable
  -- the rows after the first `n` nodes
  set rowsOf : ℕ → List (List Bool) := fun n =>
    ((List.range n).map fun i => (i, P.node i)).foldl (typesStep T X st tw table) [] with hrowsOf
  have hlen : ∀ n, (rowsOf n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [hrowsOf, List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
          List.foldl_cons, List.foldl_nil, typesStep, List.length_append, List.length_singleton]
        simp only [hrowsOf] at ih
        rw [ih]
  have key : ∀ n, n ≤ P.length → ∀ i < n, ∀ u : H,
      rowAt (rowsOf n) i u = true ↔ TypesNode T X.letterOf st tw P i u := by
    intro n
    induction n with
    | zero => intro _ i hi; omega
    | succ n ih =>
        intro hn i hi u
        have hsucc : rowsOf (n + 1) = rowsOf n ++ [typesRow T X st tw table (rowsOf n) (n, P.node n)] := by
          simp only [hrowsOf, List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
            List.foldl_cons, List.foldl_nil, typesStep]
        rw [hsucc]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rw [rowAt_append _ _ (by rw [hlen]; exact hi)]
          exact ih (by omega) i hi u
        · have hlast : rowAt (rowsOf i ++ [typesRow T X st tw table (rowsOf i) (i, P.node i)]) i u =
              typesAt T X st tw table (rowsOf i) i (P.node i) u := by
            unfold rowAt
            rw [List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self]
            simp only [List.getD_cons_zero]
            exact rowAt_typesRow T X st tw table (rowsOf i) i (P.node i) u
          rw [hlast, TypesNode]
          have IH := ih (by omega)
          rcases P.node i with _ | p | ⟨j, k⟩ | j | ⟨g, j⟩
          · simp [typesAt]
          · simp [typesAt]
          · simp only [typesAt, Bool.and_eq_true]
            by_cases hj : j < i <;> by_cases hk : k < i
            · simp only [hj, hk, ↓reduceIte, ↓reduceDIte, IH j hj, IH k hk, decoWordBefore, ht]
            · simp [hj, hk, IH j hj]
            · simp only [hj, hk, ↓reduceIte, ↓reduceDIte, IH k hk, decoWordBefore, List.map_nil, wordPerm_nil,
                true_and]
            · simp [hj, hk]
          · by_cases hj : j < i
            · simp only [typesAt, hj, ↓reduceIte, ↓reduceDIte, IH j hj, ht]
            · simp [typesAt, hj]
          · by_cases hj : j < i
            · simp only [typesAt, hj, ↓reduceIte, ↓reduceDIte, IH j hj]
            · simp [typesAt, hj]
  intro i hi u
  have e : typesTab T X st tw P = rowsOf P.length := by
    simp only [typesTab, hmap, hrowsOf, htable]
  rw [e]
  exact key P.length le_rfl i hi u

omit [Group H] in
/-- **The first lift marked in a row**, `1` when none is. -/
def firstMarked (row : List Bool) : H := ((liftsList H)[row.idxOf true]?).getD 1

omit [Fintype H] [Group H] in
/-- The first marked entry of a row comes no later than any marked entry. -/
theorem idxOf_true_le : ∀ (row : List Bool) (m : ℕ), row.getD m false = true → row.idxOf true ≤ m
  | [], m, h => by simp at h
  | false :: row, 0, h => by simp at h
  | false :: row, m + 1, h => by
      rw [List.idxOf_cons_ne row (by decide : (false : Bool) ≠ true)]
      have := idxOf_true_le row m (by simpa using h)
      omega
  | true :: row, m, _ => by
      rw [List.idxOf_cons_self]
      omega

/-- **The twists of the decorations of the nodes read off the typing table**: the first lift marked in the row of
every node. -/
def kappaList (rows : List (List Bool)) : List H := rows.map firstMarked

/-- Folding the type step adds one row per node. -/
theorem length_foldl_typesStep (table : List (H × H)) :
    ∀ (l : List (ℕ × DecoNode)) (acc : List (List Bool)),
      (l.foldl (typesStep T X st tw table) acc).length = acc.length + l.length
  | [], acc => by simp
  | x :: l, acc => by
      rw [List.foldl_cons, length_foldl_typesStep table l]
      simp [typesStep]
      omega

/-- The type table has one row per node. -/
theorem length_typesTab (P : DecoProgram) : (typesTab T X st tw P).length = P.length := by
  unfold typesTab
  rw [length_foldl_typesStep]
  simp

/-- **The twist of the decorations read off the typing table types the node whenever a twist does.** -/
theorem kappaList_types (P : DecoProgram) (i : ℕ) (u : H) (h : TypesNode T X.letterOf st tw P i u) :
    TypesNode T X.letterOf st tw P i ((kappaList (typesTab T X st tw P)).getD i 1) := by
  by_cases hi : i < P.length
  · have hlen := length_typesTab T X st tw P
    have hrowu := (typesTab_spec T X st tw P i hi u).mpr h
    unfold rowAt at hrowu
    rw [List.getD_eq_getElem (typesTab T X st tw P) [] (by rw [hlen]; exact hi)] at hrowu
    unfold kappaList
    rw [List.getD_eq_getElem _ _ (by simp [hlen, hi]), List.getElem_map]
    unfold firstMarked
    set row := (typesTab T X st tw P)[i]'(by rw [hlen]; exact hi) with hrow
    set k := row.idxOf true with hk
    have hku : k ≤ Fintype.equivFin H u := idxOf_true_le row _ hrowu
    have hkr : k < Fintype.card H := lt_of_le_of_lt hku (Fintype.equivFin H u).isLt
    have hmem : true ∈ row := by
      have h1 : (Fintype.equivFin H u : ℕ) < row.length := by
        by_contra hc
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hrowu
        simp at hrowu
      rw [List.getD_eq_getElem _ _ h1] at hrowu
      exact hrowu ▸ List.getElem_mem h1
    have hklt : k < row.length := List.idxOf_lt_length_iff.mpr hmem
    have hkt : row[k] = true := List.getElem_idxOf hklt
    have hsome : (liftsList H)[k]? = some (liftOfIdx k) := by
      unfold liftsList
      rw [List.getElem?_map, List.getElem?_range hkr]
      rfl
    rw [hsome, Option.getD_some]
    have hidx : ((Fintype.equivFin H (liftOfIdx k) : Fin _) : ℕ) = k := by
      unfold liftOfIdx
      rw [dite_eq_left hkr]
      simp
    refine (typesTab_spec T X st tw P i hi (liftOfIdx k)).mp ?_
    unfold rowAt
    rw [hidx, List.getD_eq_getElem (typesTab T X st tw P) [] (by rw [hlen]; exact hi), ← hrow,
      List.getD_eq_getElem _ _ hklt]
    exact hkt
  · have hn : P.node i = .empty := by
      unfold DecoProgram.node
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      rfl
    rw [TypesNode, hn]
    trivial

omit [Group H] in
/-- **The first lift marked in a row** as a program: the lift at the index of the first mark. -/
def firstMarkedP : Program (List Bool) H (listBitEncoding BB) (liftBits H) :=
  (ofFiniteDomain (optionBitEncoding (liftBits H)) (liftBits H) fun o : Option H => o.getD 1).comp
    ((firstOptionalValueForKey BB (liftBits H)).comp ((constant _ BB true).fanout
      ((Program.identity _).fanout (constant _ (listBitEncoding (liftBits H)) (liftsList H)))))

/-- Running the program `firstMarkedP (H := H)` on `row` returns `firstMarked row`. -/
theorem firstMarkedP_run (row : List Bool) : (firstMarkedP (H := H)).run row = firstMarked row := by
  simp [firstMarkedP, firstMarked]

omit [Group H] in
/-- **The twists of the decorations read off the typing table** as a program. -/
def kappaListProgram : Program (List (List Bool)) (List H) (listBitEncoding (listBitEncoding BB))
    (listBitEncoding (liftBits H)) :=
  mapFramedList firstMarkedP

/-- Running the program `kappaListProgram (H := H)` on `rows` returns `kappaList rows`. -/
theorem kappaListProgram_run (rows : List (List Bool)) : (kappaListProgram (H := H)).run rows = kappaList rows := by
  simp only [kappaListProgram, mapFramedList_run, kappaList]
  exact List.map_congr_left fun row _ => firstMarkedP_run row

end Types

/-! ## The letter of a label as a program -/

section LabelProgram

/-- The key of a node in the scan for the letter of a label: its tag and its label, the tag `1` marking a letter. -/
def labelScanKey (nd : DecoNode) : ℕ × (ℕ × ℕ) :=
  ((decoNodeCode nd).1, (decoNodeCode nd).2.2.1, (decoNodeCode nd).2.2.2.1)

/-- The value of a node in the scan for the letter of a label: the name of the letter of a letter node. -/
def labelScanVal (nd : DecoNode) : ℕ := (decoNodeCode nd).2.1

/-- The key of a node other than a letter node is not the key of a label. -/
theorem labelScanKey_ne (lab : ℕ × ℕ) {nd : DecoNode} (h : (decoNodeCode nd).1 ≠ 1) :
    (labelScanKey nd == (1, lab)) = false :=
  beq_eq_false_iff_ne.mpr fun e => h (congrArg Prod.fst e)

/-- **The scan at a node**: a letter node carrying the label gives its letter, any other node passes the scan on. -/
theorem labelScan_cons (lab : ℕ × ℕ) (nd : DecoNode) (P : DecoProgram) :
    ((nd :: P).map labelScanVal)[((nd :: P).map labelScanKey).idxOf (1, lab)]? =
      (nodeLetterAt lab nd).or ((P.map labelScanVal)[(P.map labelScanKey).idxOf (1, lab)]?) := by
  rw [List.map_cons, List.map_cons, List.idxOf_cons]
  rcases nd with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨j, k⟩ | j | ⟨h, j⟩
  · simp only [labelScanKey_ne lab (nd := .empty) (by simp [decoNodeCode]), Bool.false_eq_true, ↓reduceIte,
      List.getElem?_cons_succ]
    rfl
  · by_cases hl : (y, z) = lab
    · subst hl
      have h : (labelScanKey (DecoNode.letter ((x, o), (y, z))) == (1, (y, z))) = true := beq_self_eq_true _
      simp only [h, ↓reduceIte, List.getElem?_cons_zero]
      simp [nodeLetterAt, labelScanVal, decoNodeCode]
    · have h : (labelScanKey (DecoNode.letter ((x, o), (y, z))) == (1, lab)) = false :=
        beq_eq_false_iff_ne.mpr fun e => hl (congrArg Prod.snd e)
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ]
      simp [nodeLetterAt, hl]
  · simp only [labelScanKey_ne lab (nd := .cat j k) (by simp [decoNodeCode]), Bool.false_eq_true, ↓reduceIte,
      List.getElem?_cons_succ]
    rfl
  · simp only [labelScanKey_ne lab (nd := .dual j) (by simp [decoNodeCode]), Bool.false_eq_true, ↓reduceIte,
      List.getElem?_cons_succ]
    rfl
  · simp only [labelScanKey_ne lab (nd := .deco h j) (by simp [decoNodeCode]), Bool.false_eq_true, ↓reduceIte,
      List.getElem?_cons_succ]
    rfl

/-- **The scan of the nodes finds the letter of a label**: the value of the first node of key the letter tag and the
label is the letter of the first letter node carrying the label. -/
theorem getElem?_idxOf_labelScanKey (lab : ℕ × ℕ) : ∀ P : DecoProgram,
    (P.map labelScanVal)[(P.map labelScanKey).idxOf (1, lab)]? = P.findSome? (nodeLetterAt lab)
  | [] => rfl
  | nd :: P => by
      rw [labelScan_cons, getElem?_idxOf_labelScanKey lab P, List.findSome?_cons]
      cases nodeLetterAt lab nd <;> rfl

/-- The encoding of a key of the scan. -/
local notation "LKB" => prodBitEncoding NB (prodBitEncoding NB NB)

/-- **The letter of a label as a program** (`labelNodeLetter`): one scan of the nodes of the program for the first
letter node carrying the label, the name of its letter read forward. -/
def labelNodeLetterProgram : Program (DecoProgram × (ℕ × ℕ)) Letter (prodBitEncoding decoProgramBits (prodBitEncoding NB NB))
    PB :=
  let tag : Program DecoNode ℕ decoNodeBits NB := (projectFirst NB _).comp decoCodeProgram
  let a1 : Program DecoNode ℕ decoNodeBits NB := (projectFirst NB _).comp ((projectSecond NB _).comp decoCodeProgram)
  let a2 : Program DecoNode ℕ decoNodeBits NB :=
    (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp decoCodeProgram))
  let a3 : Program DecoNode ℕ decoNodeBits NB := (projectFirst NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp ((projectSecond NB _).comp decoCodeProgram)))
  let keys : Program (DecoProgram × (ℕ × ℕ)) (List (ℕ × (ℕ × ℕ))) _ (listBitEncoding LKB) :=
    (mapFramedList (tag.fanout (a2.fanout a3))).comp (projectFirst _ _)
  let vals : Program (DecoProgram × (ℕ × ℕ)) (List ℕ) _ (listBitEncoding NB) :=
    (mapFramedList a1).comp (projectFirst _ _)
  let target : Program (DecoProgram × (ℕ × ℕ)) (ℕ × (ℕ × ℕ)) _ LKB := (constant _ NB 1).fanout (projectSecond _ _)
  ((optionGetD NB 0).comp ((firstOptionalValueForKey LKB NB).comp (target.fanout (keys.fanout vals)))).fanout
    (constant _ BB false)

/-- **The program finds the letter of a label.** -/
theorem labelNodeLetterProgram_run (P : DecoProgram) (lab : ℕ × ℕ) :
    labelNodeLetterProgram.run (P, lab) = labelNodeLetter P lab := by
  simp only [labelNodeLetterProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, mapFramedList_run, firstOptionalValueForKey_run, optionGetD_run]
  rw [labelNodeLetter, ← getElem?_idxOf_labelScanKey]
  rfl

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

/-- **The default start reader of a label as a program** (`labelDefault`): the letter of the label. -/
def labelDefaultProgram : Program (DecoProgram × (ℕ × ℕ)) (Fin R₀.letters)
    (prodBitEncoding decoProgramBits (prodBitEncoding NB NB)) (finBitEncoding R₀.letters) :=
  (optionGetD (finBitEncoding R₀.letters) (X.letterOf (0, false))).comp
    ((tokenLetterProgram R₀.letters).comp (letterP.comp labelNodeLetterProgram))

include letter_run in
/-- **The program reads the default start reader of a label.** -/
theorem labelDefaultProgram_run (P : DecoProgram) (lab : ℕ × ℕ) :
    (labelDefaultProgram X letterP).run (P, lab) = labelDefault X P lab := by
  simp only [labelDefaultProgram, Program.comp_run, optionGetD_run, labelNodeLetterProgram_run]
  rw [letter_run, tokenLetterProgram_run]
  simp [tokenLetter, (X.letterOf (labelNodeLetter P lab)).isLt, labelDefault]

end LabelProgram

/-! ## The typing table as a program -/

section TypesProgram

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

variable (H R₀) in
/-- The environment of the typing table: the table of the permutations of the words, the twists of the group words,
the start readers of the labels as parallel lists of labels and readers, and the program, whose letters are the
default start readers of the labels off the lists. -/
abbrev TEnv := List (H × H) × (List H × (List (ℕ × ℕ) × (List (H × Fin R₀.letters) × DecoProgram)))

variable (H R₀) in
/-- The encoding of a start reader. -/
abbrev startBits : BitEncoding (H × Fin R₀.letters) := prodBitEncoding (liftBits H) (finBitEncoding R₀.letters)

variable (H R₀) in
/-- The encoding of the environment of the typing table. -/
abbrev tenvBits : BitEncoding (TEnv R₀ H) :=
  prodBitEncoding (liftTableBits H) (prodBitEncoding (listBitEncoding (liftBits H))
    (prodBitEncoding (listBitEncoding (prodBitEncoding NB NB))
      (prodBitEncoding (listBitEncoding (startBits R₀ H)) decoProgramBits)))

/-- The start reader of a label in the environment: the reader off the lists, the lift `1` and the letter of the label
in the program (`labelDefault`) at a label off the list. -/
def envStart (env : TEnv R₀ H) (lab : ℕ × ℕ) : H × Fin R₀.letters :=
  (env.2.2.2.1[env.2.2.1.idxOf lab]?).getD (1, labelDefault X env.2.2.2.2 lab)

/-- The twist of a group word in the environment. -/
def envTw (env : TEnv R₀ H) (h : ℕ) : H := env.2.1.getD h 1

variable (H R₀) in
/-- The state of the pass of the typing table: the environment and the rows so far. -/
abbrev TypesState := TEnv R₀ H × List (List Bool)

variable (H R₀) in
/-- The bit encoding of the type state. -/
abbrev typesStateBits : BitEncoding (TypesState R₀ H) :=
  prodBitEncoding (tenvBits R₀ H) (listBitEncoding (listBitEncoding BB))

/-- The encoding of the input of the typing of an enumerated node at a lift. -/
local notation "TAB" => prodBitEncoding (liftBits H)
  (prodBitEncoding (typesStateBits R₀ H) (prodBitEncoding NB decoNodeBits))

/-- **Whether a lift types an enumerated node** as a program (`typesAt`), from the environment and the rows so far. -/
def typesAtProgram : Program (H × (TypesState R₀ H × (ℕ × DecoNode))) Bool TAB BB :=
  let n := R₀.letters
  let uP : Program _ H TAB (liftBits H) := projectFirst _ _
  let envProgram : Program _ (TEnv R₀ H) TAB (tenvBits R₀ H) := (projectFirst _ _).comp ((projectFirst _ _).comp
    (projectSecond _ _))
  let rowsP : Program _ (List (List Bool)) TAB (listBitEncoding (listBitEncoding BB)) :=
    (projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
  let tabP : Program _ (List (H × H)) TAB (liftTableBits H) := (projectFirst _ _).comp envProgram
  let twP : Program _ (List H) TAB (listBitEncoding (liftBits H)) := (projectFirst _ _).comp ((projectSecond _ _).comp
    envProgram)
  let skP : Program _ (List (ℕ × ℕ)) TAB (listBitEncoding (prodBitEncoding NB NB)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp envProgram))
  let svP : Program _ (List (H × Fin n)) TAB (listBitEncoding (startBits R₀ H)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp envProgram)))
  let progP : Program _ DecoProgram TAB decoProgramBits :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp envProgram)))
  let iP : Program _ ℕ TAB NB := (projectFirst NB decoNodeBits).comp ((projectSecond _ _).comp (projectSecond _ _))
  let c : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) TAB dCB :=
    decoCodeProgram.comp ((projectSecond NB decoNodeBits).comp ((projectSecond _ _).comp (projectSecond _ _)))
  let tag : Program _ ℕ TAB NB := (projectFirst NB _).comp c
  let a1 : Program _ ℕ TAB NB := (projectFirst NB _).comp ((projectSecond NB _).comp c)
  let a2 : Program _ ℕ TAB NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp c))
  let a3 : Program _ ℕ TAB NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp c)))
  let o : Program _ Bool TAB BB := (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp c)))
  let tru : Program _ Bool TAB BB := constant _ BB true
  let idx (v : Program _ H TAB (liftBits H)) : Program _ ℕ TAB NB :=
    (ofFiniteDomain (liftBits H) NB fun z : H => ((Fintype.equivFin H z : Fin _) : ℕ)).comp v
  let rowAtQ (j : Program _ ℕ TAB NB) (v : Program _ H TAB (liftBits H)) : Program _ Bool TAB BB :=
    getDP (idx v) (getDP j rowsP []) false
  let mulH (x y : Program _ H TAB (liftBits H)) : Program _ H TAB (liftBits H) :=
    (ofFiniteDomain (prodBitEncoding (liftBits H) (liftBits H)) (liftBits H) fun z : H × H => z.1 * z.2).comp
      (x.fanout y)
  let invH (x : Program _ H TAB (liftBits H)) : Program _ H TAB (liftBits H) :=
    (ofFiniteDomain (liftBits H) (liftBits H) fun z : H => z⁻¹).comp x
  let andB (x y : Program _ Bool TAB BB) : Program _ Bool TAB BB :=
    (ofFiniteDomain (prodBitEncoding BB BB) BB fun z : Bool × Bool => z.1 && z.2).comp (x.fanout y)
  let permAt (j : Program _ ℕ TAB NB) : Program _ H TAB (liftBits H) :=
    (projectFirst (liftBits H) (liftBits H)).comp (getDP j tabP (1, 1))
  let dfP : Program _ (Fin n) TAB (finBitEncoding n) := (labelDefaultProgram X letterP).comp (progP.fanout (a2.fanout a3))
  let stP : Program _ (H × Fin n) TAB (startBits R₀ H) :=
    (ofFiniteDomain (prodBitEncoding (optionBitEncoding (startBits R₀ H)) (finBitEncoding n)) (startBits R₀ H)
      fun z : Option (H × Fin n) × Fin n => z.1.getD (1, z.2)).comp
      (((firstOptionalValueForKey (prodBitEncoding NB NB) (startBits R₀ H)).comp ((a2.fanout a3).fanout
        (skP.fanout svP))).fanout dfP)
  let letProgram : Program _ (Fin n) TAB (finBitEncoding n) :=
    (ofFiniteDomain (optionBitEncoding (finBitEncoding n)) (finBitEncoding n)
      fun z : Option (Fin n) => z.getD (X.letterOf (0, false))).comp
      ((tokenLetterProgram n).comp (letterP.comp (a1.fanout o)))
  let letterCase : Program _ Bool TAB BB :=
    (ofFiniteDomain (prodBitEncoding (startBits R₀ H) (prodBitEncoding (liftBits H) (finBitEncoding n))) BB
      fun z : (H × Fin n) × (H × Fin n) =>
        decide (RT.letterSort (T.lo (z.1.1 * z.2.1⁻¹) z.1.2) = RT.letterSort (T.lo 1 z.2.2))).comp
      (stP.fanout (uP.fanout letProgram))
  let catCase : Program _ Bool TAB BB :=
    andB (ifProgram (ltP a1 iP) (rowAtQ a1 uP) tru)
      (ifProgram (ltP a2 iP) (rowAtQ a2 (mulH (ifProgram (ltP a1 iP) (permAt a1) (constant _ (liftBits H) 1)) uP)) tru)
  let dualCase : Program _ Bool TAB BB := ifProgram (ltP a1 iP) (rowAtQ a1 (mulH (invH (permAt a1)) uP)) tru
  let decoCase : Program _ Bool TAB BB := ifProgram (ltP a2 iP) (rowAtQ a2 (mulH uP (getDP a1 twP 1))) tru
  ifProgram (isNatProgram tag 1) letterCase (ifProgram (isNatProgram tag 2) catCase (ifProgram (isNatProgram tag 3) dualCase
    (ifProgram (isNatProgram tag 4) decoCase tru)))

include letter_run in
/-- Running the program `typesAtProgram T X letterP` on `(u, ((env, rows), (i, nd)))` returns `typesAt T X
(envStart X env) (envTw env) env.1 rows i nd u`. -/
theorem typesAtProgram_run (u : H) (env : TEnv R₀ H) (rows : List (List Bool)) (i : ℕ) (nd : DecoNode) :
    (typesAtProgram T X letterP).run (u, ((env, rows), (i, nd))) =
      typesAt T X (envStart X env) (envTw env) env.1 rows i nd u := by
  have hlet : ∀ x : Letter, (tokenLetterProgram R₀.letters).run (letterP.run x) = some (X.letterOf x) := by
    intro x
    rw [letter_run, tokenLetterProgram_run]
    simp [tokenLetter, (X.letterOf x).isLt]
  obtain ⟨tab, tw, sk, sv, Q⟩ := env
  rcases nd with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨j, k⟩ | j | ⟨h, j⟩
  · simp [typesAtProgram, typesAt, decoNodeCode]
  · have := hlet (x, o)
    simp [typesAtProgram, typesAt, decoNodeCode, this, envStart, firstOptionalValueForKey_run,
      labelDefaultProgram_run X letterP letter_run]
    congr
  · by_cases hj : j < i <;> by_cases hk : k < i <;>
      simp [typesAtProgram, typesAt, decoNodeCode, hj, hk, rowAt]
  · by_cases hj : j < i <;> simp [typesAtProgram, typesAt, decoNodeCode, hj, rowAt]
  · by_cases hj : j < i <;> simp [typesAtProgram, typesAt, decoNodeCode, hj, rowAt, envTw]

/-- **The row of an enumerated node** as a program (`typesRow`). -/
def typesRowProgram : Program (TypesState R₀ H × (ℕ × DecoNode)) (List Bool)
    (prodBitEncoding (typesStateBits R₀ H) (prodBitEncoding NB decoNodeBits)) (listBitEncoding BB) :=
  (mapFramedList (typesAtProgram T X letterP)).comp
    ((attachRetainedToFramedList (liftBits H) _).comp
      ((constant _ (listBitEncoding (liftBits H)) (liftsList H)).fanout (Program.identity _)))

include letter_run in
/-- Running the program `typesRowProgram T X letterP` on `((env, rows), x)` returns `typesRow T X
(envStart X env) (envTw env) env.1 rows x`. -/
theorem typesRowProgram_run (env : TEnv R₀ H) (rows : List (List Bool)) (x : ℕ × DecoNode) :
    (typesRowProgram T X letterP).run ((env, rows), x) =
      typesRow T X (envStart X env) (envTw env) env.1 rows x := by
  simp only [typesRowProgram, Program.comp_run, Program.fanout_run, constant_run, mapFramedList_run,
    attachRetainedToFramedList_run, Program.identity_run, typesRow, List.map_map]
  refine List.map_congr_left fun u _ => ?_
  exact typesAtProgram_run T X letterP letter_run u env rows x.1 x.2

/-- **One node of the pass of the typing table** as a program: its row appended, the environment kept. -/
def typesStepProgram : Program (TypesState R₀ H × (ℕ × DecoNode)) (TypesState R₀ H)
    (prodBitEncoding (typesStateBits R₀ H) (prodBitEncoding NB decoNodeBits)) (typesStateBits R₀ H) :=
  ((projectFirst _ _).comp (projectFirst _ _)).fanout
    (appP ((projectSecond _ _).comp (projectFirst _ _)) (singleProgram (typesRowProgram T X letterP)))

include letter_run in
/-- Running the program `typesStepProgram T X letterP` on `((env, rows), x)` returns `(env, typesStep T X
(envStart X env) (envTw env) env.1 rows x)`. -/
theorem typesStepProgram_run (env : TEnv R₀ H) (rows : List (List Bool)) (x : ℕ × DecoNode) :
    (typesStepProgram T X letterP).run ((env, rows), x) =
      (env, typesStep T X (envStart X env) (envTw env) env.1 rows x) := by
  simp [typesStepProgram, typesStep, typesRowProgram_run T X letterP letter_run]

include letter_run in
/-- Folding the type step program is folding the type step. -/
theorem typesStepProgram_foldl (env : TEnv R₀ H) : ∀ (xs : List (ℕ × DecoNode)) (rows : List (List Bool)),
    xs.foldl (fun s x => (typesStepProgram T X letterP).run (s, x)) (env, rows) =
      (env, xs.foldl (typesStep T X (envStart X env) (envTw env) env.1) rows)
  | [], _ => rfl
  | x :: xs, rows => by
      rw [List.foldl_cons, typesStepProgram_run T X letterP letter_run]
      exact typesStepProgram_foldl env xs _

variable (H) in
/-- The bound of the encoding of a row of the typing table. -/
def rowBound : ℕ := 2 * (Fintype.card H * 2 + 1)

variable (H) in
/-- The constant of the cap of the pass of the typing table. -/
def typesCapC : ℕ := 2 * (rowBound H + 1) + 4

/-- **The pass of the typing table as a bounded fold.** -/
def typesFoldProgram : Program (TypesState R₀ H × List (ℕ × DecoNode)) (TypesState R₀ H)
    (prodBitEncoding (typesStateBits R₀ H) (listBitEncoding (prodBitEncoding NB decoNodeBits))) (typesStateBits R₀ H) :=
  EvenProg.boundedFold (typesStateBits R₀ H) (prodBitEncoding NB decoNodeBits) (typesStepProgram T X letterP)
    (([], [], [], [], []), []) (typesCapC H) 1

include letter_run in
/-- **The bounded fold is the pass of the typing table** on every input. -/
theorem typesFoldProgram_run (env : TEnv R₀ H) (xs : List (ℕ × DecoNode)) :
    (typesFoldProgram T X letterP).run ((env, []), xs) =
      (env, xs.foldl (typesStep T X (envStart X env) (envTw env) env.1) []) := by
  unfold typesFoldProgram
  rw [EvenProg.boundedFold_run]
  · exact typesStepProgram_foldl T X letterP letter_run env xs []
  intro consumed remaining hsplit
  rw [show TM2ThreadedListFold.stateAfter (typesStepProgram T X letterP).run (env, []) consumed = _ from
    typesStepProgram_foldl T X letterP letter_run env consumed []]
  set n := (prodBitEncoding (typesStateBits R₀ H) (listBitEncoding (prodBitEncoding NB decoNodeBits))).size
    ((env, []), xs) with hn
  have henv : 2 * (tenvBits R₀ H).size env ≤ n := by
    rw [hn]
    simp only [typesStateBits, prodBitEncoding_size]
    omega
  have hcons : consumed.length ≤ n := by
    have h1 := congrArg List.length hsplit
    simp only [List.length_append] at h1
    have h2 := length_le_listBitEncodingSize (prodBitEncoding NB decoNodeBits) xs
    have h3 : (listBitEncoding (prodBitEncoding NB decoNodeBits)).size xs ≤ n := by
      rw [hn]
      simp only [prodBitEncoding_size]
      omega
    omega
  set rows := consumed.foldl (typesStep T X (envStart X env) (envTw env) env.1) [] with hrows
  have hlen : rows.length = consumed.length := by
    rw [hrows, length_foldl_typesStep]
    simp
  have hrowlen : ∀ row ∈ rows, row.length = Fintype.card H := by
    have key : ∀ (ys : List (ℕ × DecoNode)) (acc : List (List Bool)), (∀ row ∈ acc, row.length = Fintype.card H) →
        ∀ row ∈ ys.foldl (typesStep T X (envStart X env) (envTw env) env.1) acc, row.length = Fintype.card H := by
      intro ys
      induction ys with
      | nil => intro acc h; simpa using h
      | cons y ys ih =>
          intro acc h
          rw [List.foldl_cons]
          refine ih _ fun row hrow => ?_
          rcases List.mem_append.mp hrow with hrow | hrow
          · exact h row hrow
          · rw [List.mem_singleton.mp hrow]
            simp [typesRow, liftsList]
    exact key consumed [] (by simp)
  have hrowsz : (listBitEncoding (listBitEncoding BB)).size rows ≤ 2 * (rows.length * (rowBound H + 1) + 1) :=
    listBitEncoding_size_le (listBitEncoding BB) rows (rowBound H) fun row hrow => by
      have := listBitEncoding_size_le BB row 1 fun b _ => le_of_eq (boolBitEncoding_size b)
      rw [hrowlen row hrow] at this
      unfold rowBound
      exact this
  have e1 := prodBitEncoding_size (tenvBits R₀ H) (listBitEncoding (listBitEncoding BB)) (env, rows)
  dsimp only at e1
  change (typesStateBits R₀ H).size (env, rows) ≤ _
  rw [e1]
  rw [hlen] at hrowsz
  have h4 : consumed.length * (rowBound H + 1) ≤ n * (rowBound H + 1) := Nat.mul_le_mul_right _ hcons
  unfold typesCapC
  rw [pow_one]
  nlinarith

variable (H R₀) in
/-- The encoding of the data of the typing table besides the program: the twists of the group words and the start
readers of the labels. -/
abbrev typesDataBits : BitEncoding (List H × (List (ℕ × ℕ) × List (H × Fin R₀.letters))) :=
  prodBitEncoding (listBitEncoding (liftBits H))
    (prodBitEncoding (listBitEncoding (prodBitEncoding NB NB)) (listBitEncoding (startBits R₀ H)))

/-- **The typing table as a program** (`typesTab`): the table of the permutations of the words of the program, then
one pass over its enumerated nodes, from the twists of the group words and the start readers of the labels. -/
def typesTabProgram : Program (DecoProgram × (List H × (List (ℕ × ℕ) × List (H × Fin R₀.letters)))) (List (List Bool))
    (prodBitEncoding decoProgramBits (typesDataBits R₀ H)) (listBitEncoding (listBitEncoding BB)) :=
  let pP : Program _ DecoProgram _ decoProgramBits := projectFirst _ _
  let twP : Program _ (List H) _ (listBitEncoding (liftBits H)) := (projectFirst _ _).comp (projectSecond _ _)
  let skP : Program _ (List (ℕ × ℕ)) _ (listBitEncoding (prodBitEncoding NB NB)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let svP : Program _ (List (H × Fin R₀.letters)) _ (listBitEncoding (startBits R₀ H)) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let envProgram : Program _ (TEnv R₀ H) _ (tenvBits R₀ H) :=
    ((wordPermTableProgram T X letterP letter_run).comp (eraseProgram.comp pP)).fanout
      (twP.fanout (skP.fanout (svP.fanout pP)))
  (projectSecond _ _).comp ((typesFoldProgram T X letterP).comp
    ((envProgram.fanout (constant _ (listBitEncoding (listBitEncoding BB)) [])).fanout
      ((enumerateFramedList decoNodeBits).comp pP)))

/-- **The program computes the typing table** at the twists and the start readers read off the lists, the letters of
the labels of the program off the lists. -/
theorem typesTabProgram_run (P : DecoProgram) (tw : List H) (sk : List (ℕ × ℕ)) (sv : List (H × Fin R₀.letters)) :
    (typesTabProgram T X letterP letter_run).run (P, (tw, (sk, sv))) =
      typesTab T X (envStart X (wordPermTable T X (eraseDecorated P), (tw, (sk, (sv, P)))))
        (envTw (wordPermTable T X (eraseDecorated P), (tw, (sk, (sv, P))))) P := by
  simp only [typesTabProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    wordPermTableProgram_run, eraseProgram_run, enumerateFramedList_run]
  rw [typesFoldProgram_run T X letterP letter_run]
  rfl

/-- **The twists of the decorations as a program**: the first lift marked in every row of the typing table. -/
def kappaTabProgram : Program (DecoProgram × (List H × (List (ℕ × ℕ) × List (H × Fin R₀.letters)))) (List H)
    (prodBitEncoding decoProgramBits (typesDataBits R₀ H)) (listBitEncoding (liftBits H)) :=
  kappaListProgram.comp (typesTabProgram T X letterP letter_run)

/-- Running the program `kappaTabProgram T X letterP letter_run` on `(P, (tw, (sk, sv)))` returns the
value of `kappaList` given in the statement. -/
theorem kappaTabProgram_run (P : DecoProgram) (tw : List H) (sk : List (ℕ × ℕ)) (sv : List (H × Fin R₀.letters)) :
    (kappaTabProgram T X letterP letter_run).run (P, (tw, (sk, sv))) =
      kappaList (typesTab T X (envStart X (wordPermTable T X (eraseDecorated P), (tw, (sk, (sv, P)))))
        (envTw (wordPermTable T X (eraseDecorated P), (tw, (sk, (sv, P))))) P) := by
  simp only [kappaTabProgram, Program.comp_run, typesTabProgram_run, kappaListProgram_run]

end TypesProgram

/-! ## The values of the group words at the lifts as a program -/

section PairVals

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {H : Type} [Group H]
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)

variable (act) in
/-- **The product of two lists at the lifts**, as pairs: `(g, t) (g', t') = (g · t g', t t')`. -/
def pairMul (a b : RT.Perms × H) : RT.Perms × H := (a.1 * act a.2 b.1, a.2 * b.2)

variable (act) in
/-- **The inverse of a list at the lifts**, as a pair: `(g, t)⁻¹ = (t⁻¹ g⁻¹, t⁻¹)`. -/
def pairInv (a : RT.Perms × H) : RT.Perms × H := (act a.2⁻¹ a.1⁻¹, a.2⁻¹)

variable (act) in
/-- The value of a node of group words at pairs, from the values of the earlier nodes. -/
def readPair (leaf : ℕ → RT.Perms × H) (acc : List (RT.Perms × H)) : GroupWordNode → RT.Perms × H
  | .leaf f => leaf f
  | .one => (1, 1)
  | .mul a b => pairMul act (acc.getD a (1, 1)) (acc.getD b (1, 1))
  | .inv a => pairInv act (acc.getD a (1, 1))

variable (act) in
/-- **The values of the group words at pairs**, after an evaluated prefix. -/
def pairValuesFrom (leaf : ℕ → RT.Perms × H) : List (RT.Perms × H) → List GroupWordNode → List (RT.Perms × H)
  | acc, [] => acc
  | acc, n :: rest => pairValuesFrom leaf (acc ++ [readPair act leaf acc n]) rest

/-- The pair of an element of `G ⋊ H`. -/
def liftToPair (x : RT.Perms ⋊[actHom hact hmul] H) : RT.Perms × H := (x.left, x.right)

/-- Reading the pairs at an index is the pair of the entry. -/
theorem getD_map_liftToPair (acc : List (RT.Perms ⋊[actHom hact hmul] H)) (a : ℕ) :
    (acc.map (liftToPair hact hmul)).getD a (1, 1) = liftToPair hact hmul (acc.getD a 1) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases acc[a]? <;> rfl

/-- **The pairs read the nodes in `G ⋊ H`.** -/
theorem readPair_liftToPair (leaf : ℕ → RT.Perms × H) (acc : List (RT.Perms ⋊[actHom hact hmul] H))
    (n : GroupWordNode) :
    readPair act leaf (acc.map (liftToPair hact hmul)) n =
      liftToPair hact hmul (n.read (fun j => (⟨(leaf j).1, (leaf j).2⟩ : RT.Perms ⋊[actHom hact hmul] H)) acc) := by
  cases n with
  | leaf f => rfl
  | one => rfl
  | mul a b =>
      simp only [readPair, GroupWordNode.read, getD_map_liftToPair, liftToPair, pairMul, SemidirectProduct.mul_left,
        SemidirectProduct.mul_right, actHom_apply]
  | inv a =>
      simp only [readPair, GroupWordNode.read, getD_map_liftToPair, liftToPair, pairInv, SemidirectProduct.inv_left,
        SemidirectProduct.inv_right, actHom_apply]

/-- **The values of the group words at pairs are the pairs of their values in `G ⋊ H`.** -/
theorem pairValuesFrom_liftToPair (leaf : ℕ → RT.Perms × H) :
    ∀ (ws : List GroupWordNode) (acc : List (RT.Perms ⋊[actHom hact hmul] H)),
      pairValuesFrom act leaf (acc.map (liftToPair hact hmul)) ws =
        (groupWordValuesFrom (fun j => (⟨(leaf j).1, (leaf j).2⟩ : RT.Perms ⋊[actHom hact hmul] H)) acc ws).map
          (liftToPair hact hmul)
  | [], _ => rfl
  | n :: ws, acc => by
      simp only [pairValuesFrom, groupWordValuesFrom]
      rw [← pairValuesFrom_liftToPair leaf ws, List.map_append, List.map_singleton, readPair_liftToPair]

/-- **The value at the lifts of a group word, as a pair**, read off the values at pairs. -/
theorem pairValuesFrom_getD (leaf : ℕ → RT.Perms × H) (words : List GroupWordNode) (i : ℕ) :
    (pairValuesFrom act leaf [] words).getD i (1, 1) =
      ((pairValue hact hmul words leaf i).left, (pairValue hact hmul words leaf i).right) := by
  have h := pairValuesFrom_liftToPair hact hmul leaf words []
  rw [List.map_nil] at h
  rw [h, getD_map_liftToPair]
  rfl

variable [Fintype H]

variable (RT H) in
/-- The encoding of a pair of a slot permutation and a lift. -/
abbrev tdPairBits : BitEncoding (RT.Perms × H) := prodBitEncoding (permsBits (R := RT)) (liftBits H)

variable (RT H) in
/-- The state of the pass of the values at pairs: the leaves and the values so far. -/
abbrev PState := List (RT.Perms × H) × List (RT.Perms × H)

variable (RT H) in
/-- The bit encoding of the pair state. -/
abbrev pstateBits : BitEncoding (PState RT H) :=
  prodBitEncoding (listBitEncoding (tdPairBits RT H)) (listBitEncoding (tdPairBits RT H))

local notation "PVB" => prodBitEncoding (pstateBits RT H) gwBits

variable (act) in
/-- **The value of a node at pairs** as a program, from the leaves and the values so far. -/
def readPairProgram : Program (PState RT H × GroupWordNode) (RT.Perms × H) PVB (tdPairBits RT H) :=
  let cd := EvenProg.gwCodeProgram.comp (projectSecond (pstateBits RT H) gwBits)
  let tg : Program _ ℕ PVB NB := (projectFirst _ _).comp cd
  let a1 : Program _ ℕ PVB NB := (projectFirst _ _).comp ((projectSecond _ _).comp cd)
  let a2 : Program _ ℕ PVB NB := (projectSecond _ _).comp ((projectSecond _ _).comp cd)
  let leaves : Program _ (List (RT.Perms × H)) PVB (listBitEncoding (tdPairBits RT H)) :=
    (projectFirst _ _).comp (projectFirst _ _)
  let accP : Program _ (List (RT.Perms × H)) PVB (listBitEncoding (tdPairBits RT H)) :=
    (projectSecond _ _).comp (projectFirst _ _)
  let valAt (j : Program _ ℕ PVB NB) : Program _ (RT.Perms × H) PVB (tdPairBits RT H) := getDP j accP (1, 1)
  ifProgram (isNatProgram tg 0) (getDP a1 leaves (1, 1))
    (ifProgram (isNatProgram tg 1) (constant _ (tdPairBits RT H) (1, 1))
      (ifProgram (isNatProgram tg 2)
        ((ofFiniteDomain (prodBitEncoding (tdPairBits RT H) (tdPairBits RT H)) (tdPairBits RT H)
          fun z : (RT.Perms × H) × (RT.Perms × H) => pairMul act z.1 z.2).comp ((valAt a1).fanout (valAt a2)))
        ((ofFiniteDomain (tdPairBits RT H) (tdPairBits RT H) fun z : RT.Perms × H => pairInv act z).comp
          (valAt a1))))

/-- Running the program `readPairProgram act` on `((leaves, acc), n)` returns `readPair act (fun j =>
leaves.getD j (1, 1)) acc n`. -/
theorem readPairProgram_run (leaves acc : List (RT.Perms × H)) (n : GroupWordNode) :
    (readPairProgram act).run ((leaves, acc), n) = readPair act (fun j => leaves.getD j (1, 1)) acc n := by
  cases n with
  | leaf f => simp [readPairProgram, EvenProg.gwCode, readPair]
  | one => simp [readPairProgram, EvenProg.gwCode, readPair]
  | mul a b => simp [readPairProgram, EvenProg.gwCode, readPair]
  | inv a => simp [readPairProgram, EvenProg.gwCode, readPair]

variable (act) in
/-- One node of the pass of the values at pairs: its value appended, the leaves kept. -/
def pairStepP : Program (PState RT H × GroupWordNode) (PState RT H) PVB (pstateBits RT H) :=
  ((projectFirst _ _).comp (projectFirst _ _)).fanout
    (appP ((projectSecond _ _).comp (projectFirst _ _)) (singleProgram (readPairProgram act)))

/-- Folding the pair step program computes the pair values. -/
theorem pairStepProgram_foldl (leaves : List (RT.Perms × H)) :
    ∀ (ws : List GroupWordNode) (acc : List (RT.Perms × H)),
      ws.foldl (fun s n => (pairStepP act).run (s, n)) (leaves, acc) =
        (leaves, pairValuesFrom act (fun j => leaves.getD j (1, 1)) acc ws)
  | [], _ => rfl
  | n :: ws, acc => by
      rw [List.foldl_cons]
      have h1 : (pairStepP act).run ((leaves, acc), n) =
          (leaves, acc ++ [readPair act (fun j => leaves.getD j (1, 1)) acc n]) := by
        simp [pairStepP, readPairProgram_run]
      rw [h1, pairStepProgram_foldl leaves ws]
      rfl

variable (RT H) in
/-- The bound of the encoding of a pair. -/
def pairBound : ℕ := 2 * EvenProg.permsSize RT + 1 + liftBitBound H

omit [Group H] in
/-- The bit size of a pair is at most the pair bound. -/
theorem tdPairBits_size_le (x : RT.Perms × H) : (tdPairBits RT H).size x ≤ pairBound RT H := by
  have h1 := EvenProg.permsBits_size_le (R := RT) x.1
  have h2 := liftBits_size_le x.2
  have e : (tdPairBits RT H).size x = 2 * (permsBits (R := RT)).size x.1 + 1 + (liftBits H).size x.2 :=
    prodBitEncoding_size _ _ _
  unfold pairBound
  omega

omit [Fintype H] in
/-- The pair values add one entry per node. -/
theorem length_pairValuesFrom (leaf : ℕ → RT.Perms × H) :
    ∀ (ws : List GroupWordNode) (acc : List (RT.Perms × H)),
      (pairValuesFrom act leaf acc ws).length = acc.length + ws.length
  | [], acc => by simp [pairValuesFrom]
  | n :: ws, acc => by
      rw [pairValuesFrom, length_pairValuesFrom leaf ws]
      simp
      omega

variable (RT H) in
/-- The constant of the cap of the pass of the values at pairs. -/
def pairCapC : ℕ := 2 * (pairBound RT H + 1) + 4

variable (act) in
/-- **The pass of the values at pairs as a bounded fold.** -/
def pairFoldProgram : Program (PState RT H × List GroupWordNode) (PState RT H)
    (prodBitEncoding (pstateBits RT H) (listBitEncoding gwBits)) (pstateBits RT H) :=
  EvenProg.boundedFold (pstateBits RT H) gwBits (pairStepP act) ([], []) (pairCapC RT H) 1

/-- **The bounded fold is the pass of the values at pairs** on every input. -/
theorem pairFoldProgram_run (leaves : List (RT.Perms × H)) (ws : List GroupWordNode) :
    (pairFoldProgram act).run ((leaves, []), ws) = (leaves, pairValuesFrom act (fun j => leaves.getD j (1, 1)) [] ws) := by
  unfold pairFoldProgram
  rw [EvenProg.boundedFold_run]
  · exact pairStepProgram_foldl leaves ws []
  intro consumed remaining hsplit
  rw [show TM2ThreadedListFold.stateAfter (pairStepP act).run (leaves, []) consumed = _ from
    pairStepProgram_foldl leaves consumed []]
  set n := (prodBitEncoding (pstateBits RT H) (listBitEncoding gwBits)).size ((leaves, []), ws) with hn
  have hleaves : 2 * (listBitEncoding (tdPairBits RT H)).size leaves ≤ n := by
    rw [hn]
    simp only [pstateBits, prodBitEncoding_size]
    omega
  have hcons : consumed.length ≤ n := by
    have h1 := congrArg List.length hsplit
    simp only [List.length_append] at h1
    have h2 := length_le_listBitEncodingSize gwBits ws
    have h3 : (listBitEncoding gwBits).size ws ≤ n := by
      rw [hn]
      simp only [prodBitEncoding_size]
      omega
    omega
  set vals := pairValuesFrom act (fun j => leaves.getD j (1, 1)) [] consumed with hvals
  have hlen : vals.length = consumed.length := by
    rw [hvals, length_pairValuesFrom]
    simp
  have hsz := listBitEncoding_size_le (tdPairBits RT H) vals (pairBound RT H) fun x _ => tdPairBits_size_le x
  have e1 := prodBitEncoding_size (listBitEncoding (tdPairBits RT H)) (listBitEncoding (tdPairBits RT H))
    (leaves, vals)
  dsimp only at e1
  change (pstateBits RT H).size (leaves, vals) ≤ _
  rw [e1]
  rw [hlen] at hsz
  have h4 : consumed.length * (pairBound RT H + 1) ≤ n * (pairBound RT H + 1) := Nat.mul_le_mul_right _ hcons
  unfold pairCapC
  rw [pow_one]
  nlinarith

variable (act) in
/-- **The values of the group words at pairs as a program** (`pairValuesFrom`), from the leaves as a list. -/
def pairValsProgram : Program (List (RT.Perms × H) × List GroupWordNode) (List (RT.Perms × H))
    (prodBitEncoding (listBitEncoding (tdPairBits RT H)) (listBitEncoding gwBits))
    (listBitEncoding (tdPairBits RT H)) :=
  (projectSecond _ _).comp ((pairFoldProgram act).comp
    (((projectFirst _ _).fanout (constant _ (listBitEncoding (tdPairBits RT H)) [])).fanout (projectSecond _ _)))

/-- Running the program `pairValsProgram act` on `(leaves, ws)` returns `pairValuesFrom act (fun j =>
leaves.getD j (1, 1)) [] ws`. -/
theorem pairValsProgram_run (leaves : List (RT.Perms × H)) (ws : List GroupWordNode) :
    (pairValsProgram act).run (leaves, ws) = pairValuesFrom act (fun j => leaves.getD j (1, 1)) [] ws := by
  simp only [pairValsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run]
  rw [pairFoldProgram_run]

end PairVals

/-! ## The leaves at the lifts as a program -/

section LeafList

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d)

/-- **The leaf of a variable from its occurrence and its label**: at an occurrence, the list decoded from the label and
the twist of the occurrence at its right lift; `(1, 1)` at the other variables. -/
def leafOfOcc (e : Option (Fin R₀.signature.coupons × H) × Option (Fin d)) : RT.Perms × H :=
  match e.1 with
  | some (k, ρ) => ((e.2.bind (Expr.decodePerm code)).getD 1,
      nodeTwist T.σ (R₀.signature.input k) (R₀.signature.output k) ρ)
  | none => (1, 1)

/-- **The leaves of the variables at the lifts**, from the occurrences of the variables with their right lifts and the
tuple. -/
def leafList (occs : List (Option (Fin R₀.signature.coupons × H))) (y : List (Fin d)) : List (RT.Perms × H) :=
  occs.mapIdx fun j o => leafOfOcc T code (o, y[j]?)

/-- **The list of the leaves reads the leaf of every variable at the lifts** (`liftLeaf`). -/
theorem leafList_getD (outP : CExpr R₀.signature → H) (c : CExpr R₀.signature) (y : List (Fin d)) (j : ℕ) :
    (leafList T code (CExpr.occLifts outP 1 c) y).getD j (1, 1) = liftLeaf T code outP c y j := by
  unfold leafList liftLeaf
  rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  rcases h : (CExpr.occLifts outP 1 c)[j]? with _ | _ | ⟨k, ρ⟩ <;> rfl

variable [Fintype H] (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

/-- The encoding of an occurrence with its label. -/
local notation "OYB" => prodBitEncoding (occLiftBits R₀.signature.coupons H) (optionBitEncoding (finBitEncoding d))

/-- **The leaves of the variables at the lifts as a program** (`leafList`), from the tokens and the word program of the
expression and the tuple: the occurrences with their right lifts (`occsProgram`), each with its label. -/
def leafListProgram : Program ((List CToken × WordProgram) × List (Fin d)) (List (RT.Perms × H))
    (prodBitEncoding (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits))
      (listBitEncoding (finBitEncoding d))) (listBitEncoding (tdPairBits RT H)) :=
  (mapFramedList (ofFiniteDomain OYB (tdPairBits RT H) (leafOfOcc T code))).comp
    ((zipFramedListsWithDefault (occLiftBits R₀.signature.coupons H) (optionBitEncoding (finBitEncoding d)) none).comp
      (((occsProgram T X letterP letter_run).comp (projectFirst _ _)).fanout
        ((mapFramedList (ofFiniteDomain (finBitEncoding d) (optionBitEncoding (finBitEncoding d)) some)).comp
          (projectSecond _ _))))

/-- **The program lists the leaves of the variables at the lifts.** -/
theorem leafListProgram_run (c : CExpr R₀.signature) (ws : WordProgram) (y : List (Fin d)) :
    (leafListProgram T code X letterP letter_run).run ((c.tokens, ws), y) =
      leafList T code (CExpr.occLifts (EvenProg.outPC T X ws) 1 c) y := by
  simp only [leafListProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, zipFramedListsWithDefault_run, occsProgram_run]
  unfold leafList
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
  show _ = Option.map (fun o => leafOfOcc T code (o, y[j]?))
    (CExpr.occLifts (fun g => wordPerm T.σ (outLettersC X ws g)) 1 c)[j]?
  rcases (CExpr.occLifts (fun g => wordPerm T.σ (outLettersC X ws g)) 1 c)[j]? with _ | o
  · rfl
  · rcases y[j]? with _ | a <;> rfl

end LeafList

/-! ## The start readers of the labels as a program -/

section Starts

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]

/-- **The start reader of a variable from its offset**: its lift offset and its letter; the lift `1` and the letter
`d` at a variable without a letter. -/
def startOfOffset (d : Fin R₀.letters) (z : Option (Fin R₀.letters) × H) : H × Fin R₀.letters :=
  match z.1 with
  | some a => (z.2, a)
  | none => (1, d)

/-- **The start readers of the start marks**, from the offsets of the variables: the reader of the variable of every
mark, the lift `1` and the default letter `dflt` of its label at a variable without a letter. -/
def startReaders (dflt : ℕ × ℕ → Fin R₀.letters) (offs : List (Option (Fin R₀.letters) × H))
    (marks : List ((ℕ × ℕ) × ℕ)) : List (H × Fin R₀.letters) :=
  marks.map fun s => startOfOffset (dflt s.1) (offs.getD s.2 (none, 1))

/-- **The start reader of a label read off the lists of the marks** is the reader of the variable of its first mark,
the lift `1` and the default letter `dflt lab` of the label at a label without a mark. -/
theorem startReaders_lookup (dflt : ℕ × ℕ → Fin R₀.letters) (offs : List (Option (Fin R₀.letters) × H))
    (lab : ℕ × ℕ) : ∀ marks : List ((ℕ × ℕ) × ℕ),
      ((startReaders dflt offs marks)[(marks.map Prod.fst).idxOf lab]?).getD (1, dflt lab) =
        match marks.find? (fun s => s.1 == lab) with
        | some s =>
            match offs[s.2]? with
            | some (some a, π) => (π, a)
            | _ => (1, dflt lab)
        | none => (1, dflt lab)
  | [] => rfl
  | s :: rest => by
      by_cases h : (s.1 == lab) = true
      · have hidx : ((s :: rest).map Prod.fst).idxOf lab = 0 := by
          rw [List.map_cons, List.idxOf_cons, h]
          rfl
        rw [hidx, List.find?_cons_of_pos (p := fun s : (ℕ × ℕ) × ℕ => s.1 == lab) h]
        simp only [startReaders, List.map_cons, List.getElem?_cons_zero, Option.getD_some]
        unfold startOfOffset
        rw [List.getD_eq_getElem?_getD, beq_iff_eq.mp h]
        rcases offs[s.2]? with _ | ⟨_ | a, π⟩ <;> rfl
      · have hidx : ((s :: rest).map Prod.fst).idxOf lab = (rest.map Prod.fst).idxOf lab + 1 := by
          rw [List.map_cons, List.idxOf_cons]
          simp [h]
        rw [hidx, List.find?_cons_of_neg (p := fun s : (ℕ × ℕ) × ℕ => s.1 == lab) h]
        simp only [startReaders, List.map_cons, List.getElem?_cons_succ]
        exact startReaders_lookup dflt offs lab rest

variable [Fintype H] (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

/-- The encoding of a start mark. -/
local notation "MKB" => prodBitEncoding (prodBitEncoding NB NB) NB

/-- **The start readers of the start marks as a program** (`startReaders` at the letters of the labels of the
program), from the offsets of the variables, the marks and the program. -/
def startReadersProgram : Program (List (Option (Fin R₀.letters) × H) × (List ((ℕ × ℕ) × ℕ) × DecoProgram))
    (List (H × Fin R₀.letters))
    (prodBitEncoding (offsetListBits R₀.letters H) (prodBitEncoding (listBitEncoding MKB) decoProgramBits))
    (listBitEncoding (startBits R₀ H)) :=
  let entry : Program (((ℕ × ℕ) × ℕ) × (List (Option (Fin R₀.letters) × H) × DecoProgram)) (H × Fin R₀.letters)
      (prodBitEncoding MKB (prodBitEncoding (offsetListBits R₀.letters H) decoProgramBits)) (startBits R₀ H) :=
    (ofFiniteDomain (prodBitEncoding (offsetBits R₀.letters H) (finBitEncoding R₀.letters)) (startBits R₀ H)
      fun z : (Option (Fin R₀.letters) × H) × Fin R₀.letters => startOfOffset z.2 z.1).comp
      ((getDP ((projectSecond (prodBitEncoding NB NB) NB).comp (projectFirst _ _))
        ((projectFirst _ _).comp (projectSecond _ _)) (none, 1)).fanout
        ((labelDefaultProgram X letterP).comp (((projectSecond _ _).comp (projectSecond _ _)).fanout
          ((projectFirst (prodBitEncoding NB NB) NB).comp (projectFirst _ _)))))
  (mapFramedList entry).comp ((attachRetainedToFramedList MKB
    (prodBitEncoding (offsetListBits R₀.letters H) decoProgramBits)).comp
    (((projectFirst _ _).comp (projectSecond _ _)).fanout
      ((projectFirst _ _).fanout ((projectSecond _ _).comp (projectSecond _ _)))))

include letter_run in
/-- **The program lists the start readers of the start marks.** -/
theorem startReadersProgram_run (offs : List (Option (Fin R₀.letters) × H)) (marks : List ((ℕ × ℕ) × ℕ))
    (P : DecoProgram) :
    (startReadersProgram X letterP).run (offs, (marks, P)) = startReaders (labelDefault X P) offs marks := by
  simp only [startReadersProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  unfold startReaders
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, Program.comp_run, Program.fanout_run, getDP_run, projectFirst_run,
    projectSecond_run, ofFiniteDomain_run, labelDefaultProgram_run X letterP letter_run]

end Starts

/-! ## The values of the decorations at the twists of the typing table as one program -/

section Env

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (act : H → RT.Perms → RT.Perms)

/-- **The twists of the values at pairs are the values of the group words at the twists of the leaves.** -/
theorem map_snd_pairValuesFrom (leaf : ℕ → RT.Perms × H) :
    ∀ (ws : List GroupWordNode) (acc : List (RT.Perms × H)),
      (pairValuesFrom act leaf acc ws).map Prod.snd =
        groupWordValuesFrom (fun j => (leaf j).2) (acc.map Prod.snd) ws
  | [], _ => rfl
  | n :: ws, acc => by
      have g : ∀ a, (acc.getD a (1, 1)).2 = (acc.map Prod.snd).getD a 1 := fun a => by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases acc[a]? <;> rfl
      have hn : (readPair act leaf acc n).2 = n.read (fun j => (leaf j).2) (acc.map Prod.snd) := by
        cases n with
        | leaf f => rfl
        | one => rfl
        | mul a b => simp only [readPair, pairMul, GroupWordNode.read, g]
        | inv a => simp only [readPair, pairInv, GroupWordNode.read, g]
      simp only [pairValuesFrom, groupWordValuesFrom]
      rw [map_snd_pairValuesFrom leaf ws, List.map_append, List.map_singleton, hn]

variable [Fintype H] (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
  {d : ℕ} (code : RT.Perms ↪ Fin d)

/-- **The values at pairs of the group words `words` at the leaves of the tuple `y`.** -/
def tdPairs (ws : WordProgram) (c : CExpr R₀.signature) (y : List (Fin d)) (words : List GroupWordNode) :
    List (RT.Perms × H) :=
  pairValuesFrom act (fun j => (leafList T code (CExpr.occLifts (EvenProg.outPC T X ws) 1 c) y).getD j (1, 1)) []
    words

/-- **The environment of the typing table at a tuple**: the table of the permutations of the words of the program, the
twists of the group words at the leaves of the tuple, the start readers of the marks, and the program. -/
def tdTEnv (ws : WordProgram) (c : CExpr R₀.signature) (y : List (Fin d)) (words : List GroupWordNode)
    (P : DecoProgram) (marks : List ((ℕ × ℕ) × ℕ)) : TEnv R₀ H :=
  (wordPermTable T X (eraseDecorated P), ((tdPairs act T X code ws c y words).map Prod.snd,
    (marks.map Prod.fst, (startReaders (labelDefault X P) (CExpr.liftOffsets T X ws c) marks, P))))

/-- The input of the values of the decorations: the tokens and the word program of the expression, the tuple, the group
words, the decorated program and the start marks. -/
local notation "KIN" => (((List CToken × WordProgram) × List (Fin d)) × List GroupWordNode) ×
  (DecoProgram × List ((ℕ × ℕ) × ℕ))

/-- The encoding of the input of the values of the decorations. -/
local notation "KIB" => prodBitEncoding (prodBitEncoding (prodBitEncoding (prodBitEncoding
  (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)) (listBitEncoding (finBitEncoding d)))
  (listBitEncoding gwBits))
  (prodBitEncoding decoProgramBits (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))

/-- **The values of the decorations of the typed program at the twists of the typing table, as one program**
(Lemma 14.37): the leaves at the lifts of the tuple, the values of the group words at pairs, the
typing table at their twists and at the start readers of the marks, its first marked lifts `κ`, and the values of the
decorations read at the twists `l⁻¹ κ_i`. -/
def tdDecoValsP : Program KIN (List RT.Perms) KIB (listBitEncoding (permsBits (R := RT))) :=
  let twP : Program KIN (List CToken × WordProgram) KIB
      (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)) :=
    (projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let yP : Program KIN (List (Fin d)) KIB (listBitEncoding (finBitEncoding d)) :=
    (projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let wordsP : Program KIN (List GroupWordNode) KIB (listBitEncoding gwBits) :=
    (projectSecond _ _).comp (projectFirst _ _)
  let pP : Program KIN DecoProgram KIB decoProgramBits := (projectFirst _ _).comp (projectSecond _ _)
  let mkP : Program KIN (List ((ℕ × ℕ) × ℕ)) KIB (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)) :=
    (projectSecond _ _).comp (projectSecond _ _)
  let pairs : Program KIN (List (RT.Perms × H)) KIB (listBitEncoding (tdPairBits RT H)) :=
    (pairValsProgram act).comp (((leafListProgram T code X letterP letter_run).comp (twP.fanout yP)).fanout wordsP)
  let vals : Program KIN (List RT.Perms) KIB (listBitEncoding (permsBits (R := RT))) :=
    (mapFramedList (projectFirst _ _)).comp pairs
  let tws : Program KIN (List H) KIB (listBitEncoding (liftBits H)) := (mapFramedList (projectSecond _ _)).comp pairs
  let sk : Program KIN (List (ℕ × ℕ)) KIB (listBitEncoding (prodBitEncoding NB NB)) :=
    (mapFramedList (projectFirst _ _)).comp mkP
  let sv : Program KIN (List (H × Fin R₀.letters)) KIB (listBitEncoding (startBits R₀ H)) :=
    (startReadersProgram X letterP).comp (((liftOffsetsProgram T X letterP letter_run).comp twP).fanout (mkP.fanout pP))
  let kap : Program KIN (List H) KIB (listBitEncoding (liftBits H)) :=
    (kappaTabProgram T X letterP letter_run).comp (pP.fanout (tws.fanout (sk.fanout sv)))
  (typedDecoValsProgram act).comp ((vals.fanout pP).fanout kap)

/-- **The program computes the values of the decorations at the twists of the typing table** of the tuple. -/
theorem tdDecoValsProgram_run (c : CExpr R₀.signature) (ws : WordProgram) (y : List (Fin d)) (words : List GroupWordNode)
    (P : DecoProgram) (marks : List ((ℕ × ℕ) × ℕ)) :
    (tdDecoValsP act T X letterP letter_run code).run ((((c.tokens, ws), y), words), (P, marks)) =
      typedDecoVals (fun h => ((tdPairs act T X code ws c y words).map Prod.fst).getD h 1) P act
        (fun i => (kappaList (typesTab T X (envStart X (tdTEnv act T X code ws c y words P marks))
          (envTw (tdTEnv act T X code ws c y words P marks)) P)).getD i 1) := by
  simp only [tdDecoValsP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    leafListProgram_run, pairValsProgram_run, mapFramedList_run, liftOffsetsProgram_run, startReadersProgram_run X letterP letter_run,
    kappaTabProgram_run, typedDecoValsProgram_run]
  rfl

end Env

end SymPlGH.Record.Direct
