module

public import SymPlGH.Even.Direct.TD.TDKappaP

/-!
# The sorts of the letters of the typed words of the nodes

See Lemma 14.36, at the typed datum, read in the labelled frame of Lemmas 13.25 and 14.37: the check of
the sorts does not depend on the assignment; at a letter the sorts are compared, at a concatenation the two children
are checked with their forced lifts, at a turn the order is reversed and the type change inverted, and at a
decoration the known sort actions are composed.

Whether a member agrees with another at the sorts of the letters of the typed word of a node at a lift (`SortsAgree`)
depends only on the set of those sorts. The sets are computed by one pass over the program, as the typing table of
`TDKappaP`: for every node and every pair of a lift and a sort, whether the sort is the sort of a letter of the typed
word
of the node at the lift (`sortsTab`, `sortsTab_spec`): a letter has the sort of its typed letter, a concatenation the
sorts of its two parts, the second at the lift after the first, a dual the sorts of its word at the lift before it (the
dual letters have the sorts of the letters), a decoration the sorts of its child.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB dCB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run appP appP_run singleProgram
  singleProgram_run)

section Sorts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  [DecidableEq RT.sorts] [Fintype RT.sorts]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters)

variable (RT H) in
/-- The pairs of a lift and a sort, in a fixed order. -/
def sqList : List (H × RT.sorts) := (List.finRange (Fintype.card (H × RT.sorts))).map (Fintype.equivFin _).symm

/-- A row of the table of the sorts read at a lift and a sort: its entry at the number of the pair. -/
def rowSQ (rows : List (List Bool)) (j : ℕ) (q : H × RT.sorts) : Bool :=
  (rows.getD j []).getD (Fintype.equivFin (H × RT.sorts) q) false

/-- **Whether a sort is the sort of a letter of the typed word of an enumerated node at a lift**, from the rows of the
earlier nodes and the table of the permutations of the words. -/
def sortsAt (table : List (H × H)) (rows : List (List Bool)) (i : ℕ) (nd : DecoNode) (q : H × RT.sorts) : Bool :=
  match nd with
  | .empty => false
  | .letter p => decide (RT.letterSort (T.lo q.1 (lo p.1)) = q.2)
  | .cat j k => (if j < i then rowSQ rows j q else false) ||
      (if k < i then rowSQ rows k ((if j < i then (table.getD j (1, 1)).1 else 1) * q.1, q.2) else false)
  | .dual j => if j < i then rowSQ rows j ((table.getD j (1, 1)).1⁻¹ * q.1, q.2) else false
  | .deco _ j => if j < i then rowSQ rows j q else false

/-- **The row of an enumerated node**: for every pair of a lift and a sort, whether the sort occurs. -/
def sortsRow (table : List (H × H)) (rows : List (List Bool)) (x : ℕ × DecoNode) : List Bool :=
  (sqList RT H).map (sortsAt T lo table rows x.1 x.2)

/-- One node of the pass of the table of the sorts: its row appended. -/
def sortsStep (table : List (H × H)) (rows : List (List Bool)) (x : ℕ × DecoNode) : List (List Bool) :=
  rows ++ [sortsRow T lo table rows x]

/-- **The table of the sorts of the typed words of the nodes**, by one pass over the program. -/
def sortsTab (table : List (H × H)) (P : DecoProgram) : List (List Bool) :=
  (P.mapIdx fun i nd => (i, nd)).foldl (sortsStep T lo table) []

omit [Group H] [DecidableEq RT.sorts] in
/-- The row test at an earlier row of an extended table is unchanged. -/
theorem rowSQ_append (rows rows' : List (List Bool)) {j : ℕ} (hj : j < rows.length) (q : H × RT.sorts) :
    rowSQ (rows ++ rows') j q = rowSQ rows j q := by
  unfold rowSQ
  rw [List.getD_append _ _ _ _ hj]

/-- The entry of a sort row is the sort test at that index. -/
theorem rowSQ_sortsRow (table : List (H × H)) (rows : List (List Bool)) (i : ℕ) (nd : DecoNode)
    (q : H × RT.sorts) :
    (sortsRow T lo table rows (i, nd)).getD (Fintype.equivFin (H × RT.sorts) q) false =
      sortsAt T lo table rows i nd q := by
  unfold sortsRow sqList
  have hq : (Fintype.equivFin (H × RT.sorts) q : ℕ) <
      ((List.finRange (Fintype.card (H × RT.sorts))).map (Fintype.equivFin (H × RT.sorts)).symm).length := by
    rw [List.length_map, List.length_finRange]
    exact (Fintype.equivFin _ q).isLt
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hq), List.getElem_map, List.getElem_map,
    List.getElem_finRange]
  simp

/-- **The sorts of the letters of the typed word of a node at a lift.** -/
def SortIn (P : DecoProgram) (i : ℕ) (u : H) (s : RT.sorts) : Prop :=
  ∃ t ∈ typedDecoWord T lo tl P i u, RT.letterSort (loT t.1) = s

variable (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))

include hlo hsd in
/-- **The table of the sorts holds, at every node, lift and sort, whether the sort occurs in the typed word**, when the
table of the words holds the permutations of the words of the nodes. -/
theorem sortsTab_spec (table : List (H × H)) (P : DecoProgram)
    (ht : ∀ j < P.length, (table.getD j (1, 1)).1 = wordPerm T.σ (((P.word j).map Prod.fst).map lo)) :
    ∀ i < P.length, ∀ (u : H) (s : RT.sorts),
      rowSQ (sortsTab T lo table P) i (u, s) = true ↔ SortIn T lo tl loT P i u s := by
  have hmap : (P.mapIdx fun i nd => (i, nd)) = (List.range P.length).map fun i => (i, P.node i) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range, Prod.mk.injEq, true_and]
      unfold DecoProgram.node
      rw [List.getD_eq_getElem _ _ (by simpa using h1)]
  set rowsOf : ℕ → List (List Bool) := fun n =>
    ((List.range n).map fun i => (i, P.node i)).foldl (sortsStep T lo table) [] with hrowsOf
  have hlen : ∀ n, (rowsOf n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [hrowsOf, List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
          List.foldl_cons, List.foldl_nil, sortsStep, List.length_append, List.length_singleton]
        simp only [hrowsOf] at ih
        rw [ih]
  have key : ∀ n, n ≤ P.length → ∀ i < n, ∀ (u : H) (s : RT.sorts),
      rowSQ (rowsOf n) i (u, s) = true ↔ SortIn T lo tl loT P i u s := by
    intro n
    induction n with
    | zero => intro _ i hi; omega
    | succ n ih =>
        intro hn i hi u s
        have hsucc : rowsOf (n + 1) = rowsOf n ++ [sortsRow T lo table (rowsOf n) (n, P.node n)] := by
          simp only [hrowsOf, List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
            List.foldl_cons, List.foldl_nil, sortsStep]
        rw [hsucc]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rw [rowSQ_append _ _ (by rw [hlen]; exact hi)]
          exact ih (by omega) i hi u s
        · have hlast : rowSQ (rowsOf i ++ [sortsRow T lo table (rowsOf i) (i, P.node i)]) i (u, s) =
              sortsAt T lo table (rowsOf i) i (P.node i) (u, s) := by
            unfold rowSQ
            rw [List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self]
            simp only [List.getD_cons_zero]
            exact rowSQ_sortsRow T lo table (rowsOf i) i (P.node i) (u, s)
          rw [hlast, SortIn, typedDecoWord]
          have IH := ih (by omega)
          rcases P.node i with _ | p | ⟨j, k⟩ | j | ⟨g, j⟩
          · simp [sortsAt]
          · simp [sortsAt, hlo]
          · simp only [sortsAt, Bool.or_eq_true, List.mem_append]
            by_cases hj : j < i <;> by_cases hk : k < i
            · simp only [hj, hk, ↓reduceIte, ↓reduceDIte, IH j hj, IH k hk, decoWordBefore, ht j (by omega), SortIn]
              constructor
              · rintro (⟨t, ht', he⟩ | ⟨t, ht', he⟩)
                · exact ⟨t, Or.inl ht', he⟩
                · exact ⟨t, Or.inr ht', he⟩
              · rintro ⟨t, ht' | ht', he⟩
                · exact Or.inl ⟨t, ht', he⟩
                · exact Or.inr ⟨t, ht', he⟩
            · simp [hj, hk, IH j hj, SortIn]
            · simp [hj, hk, IH k hk, decoWordBefore, SortIn]
            · simp [hj, hk]
          · by_cases hj : j < i
            · simp only [sortsAt, hj, ↓reduceIte, ↓reduceDIte, IH j hj, ht j (by omega), SortIn, List.mem_map,
                List.mem_reverse]
              constructor
              · rintro ⟨t, ht', he⟩
                exact ⟨_, ⟨t, ht', rfl⟩, by rw [← he]; exact hsd t.1⟩
              · rintro ⟨_, ⟨t, ht', rfl⟩, he⟩
                exact ⟨t, ht', by rw [← he]; exact (hsd t.1).symm⟩
            · simp [sortsAt, hj]
          · by_cases hj : j < i
            · simp only [sortsAt, hj, ↓reduceIte, ↓reduceDIte, IH j hj, SortIn, List.mem_map]
              constructor
              · rintro ⟨t, ht', he⟩
                exact ⟨_, ⟨t, ht', rfl⟩, he⟩
              · rintro ⟨_, ⟨t, ht', rfl⟩, he⟩
                exact ⟨t, ht', he⟩
            · simp [sortsAt, hj]
  intro i hi u s
  have e : sortsTab T lo table P = rowsOf P.length := by
    simp only [sortsTab, hmap, hrowsOf]
  rw [e]
  exact key P.length le_rfl i hi u s

/-- Folding the sort step adds one row per node. -/
theorem length_foldl_sortsStep (table : List (H × H)) :
    ∀ (l : List (ℕ × DecoNode)) (acc : List (List Bool)),
      (l.foldl (sortsStep T lo table) acc).length = acc.length + l.length
  | [], acc => by simp
  | x :: l, acc => by
      rw [List.foldl_cons, length_foldl_sortsStep table l]
      simp [sortsStep]
      omega

end Sorts

/-! ## The table of the sorts as a program -/

section SortsProgram

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  [DecidableEq RT.sorts] [Fintype RT.sorts]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (letterP : Program Letter (Fin R₀.letters) PB (finBitEncoding R₀.letters)) (hletter : ∀ x, letterP.run x = lo x)

variable (H) in
/-- The state of the pass of the table of the sorts: the table of the words and the rows so far. -/
abbrev SortsState := List (H × H) × List (List Bool)

variable (H) in
/-- The bit encoding of the sort state. -/
abbrev sortsStateBits : BitEncoding (SortsState H) := prodBitEncoding (liftTableBits H) (listBitEncoding
    (listBitEncoding BB))

variable (RT H) in
/-- The encoding of a pair of a lift and a sort. -/
abbrev sortPairBits : BitEncoding (H × RT.sorts) := finTypeBits (H × RT.sorts)

/-- The encoding of the input of the sorts of an enumerated node at a pair. -/
local notation "SAB" => prodBitEncoding (sortPairBits RT H) (prodBitEncoding (sortsStateBits H) (prodBitEncoding NB
    decoNodeBits))

/-- **Whether a sort occurs in the typed word of an enumerated node at a lift** as a program (`sortsAt`). -/
def sortsAtProgram : Program ((H × RT.sorts) × (SortsState H × (ℕ × DecoNode))) Bool SAB BB :=
  let qP : Program _ (H × RT.sorts) SAB (sortPairBits RT H) := projectFirst _ _
  let tabP : Program _ (List (H × H)) SAB (liftTableBits H) := (projectFirst _ _).comp ((projectFirst _ _).comp
    (projectSecond _ _))
  let rowsP : Program _ (List (List Bool)) SAB (listBitEncoding (listBitEncoding BB)) :=
    (projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
  let iP : Program _ ℕ SAB NB := (projectFirst NB decoNodeBits).comp ((projectSecond _ _).comp (projectSecond _ _))
  let c : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) SAB dCB :=
    decoCodeProgram.comp ((projectSecond NB decoNodeBits).comp ((projectSecond _ _).comp (projectSecond _ _)))
  let tag : Program _ ℕ SAB NB := (projectFirst NB _).comp c
  let a1 : Program _ ℕ SAB NB := (projectFirst NB _).comp ((projectSecond NB _).comp c)
  let a2 : Program _ ℕ SAB NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp c))
  let o : Program _ Bool SAB BB := (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp c)))
  let fls : Program _ Bool SAB BB := constant _ BB false
  let rowQ (j : Program _ ℕ SAB NB) (v : Program _ (H × RT.sorts) SAB (sortPairBits RT H)) : Program _ Bool SAB BB :=
    getDP ((ofFiniteDomain (sortPairBits RT H) NB fun z : H × RT.sorts => ((Fintype.equivFin _ z : Fin _) : ℕ)).comp v)
      (getDP j rowsP []) false
  let permAt (j : Program _ ℕ SAB NB) : Program _ H SAB (liftBits H) :=
    (projectFirst (liftBits H) (liftBits H)).comp (getDP j tabP (1, 1))
  let shift (h : Program _ H SAB (liftBits H)) : Program _ (H × RT.sorts) SAB (sortPairBits RT H) :=
    (ofFiniteDomain (prodBitEncoding (liftBits H) (sortPairBits RT H)) (sortPairBits RT H)
      fun z : H × (H × RT.sorts) => (z.1 * z.2.1, z.2.2)).comp (h.fanout qP)
  let invH (x : Program _ H SAB (liftBits H)) : Program _ H SAB (liftBits H) :=
    (ofFiniteDomain (liftBits H) (liftBits H) fun z : H => z⁻¹).comp x
  let orB (x y : Program _ Bool SAB BB) : Program _ Bool SAB BB :=
    (ofFiniteDomain (prodBitEncoding BB BB) BB fun z : Bool × Bool => z.1 || z.2).comp (x.fanout y)
  let letProgram : Program _ (Fin R₀.letters) SAB (finBitEncoding R₀.letters) := letterP.comp (a1.fanout o)
  let letterCase : Program _ Bool SAB BB :=
    (ofFiniteDomain (prodBitEncoding (sortPairBits RT H) (finBitEncoding R₀.letters)) BB
      fun z : (H × RT.sorts) × Fin R₀.letters => decide (RT.letterSort (T.lo z.1.1 z.2) = z.1.2)).comp
      (qP.fanout letProgram)
  let catCase : Program _ Bool SAB BB :=
    orB (ifProgram (ltP a1 iP) (rowQ a1 qP) fls)
      (ifProgram (ltP a2 iP) (rowQ a2 (shift (ifProgram (ltP a1 iP) (permAt a1) (constant _ (liftBits H) 1)))) fls)
  let dualCase : Program _ Bool SAB BB := ifProgram (ltP a1 iP) (rowQ a1 (shift (invH (permAt a1)))) fls
  let decoCase : Program _ Bool SAB BB := ifProgram (ltP a2 iP) (rowQ a2 qP) fls
  ifProgram (isNatProgram tag 1) letterCase (ifProgram (isNatProgram tag 2) catCase (ifProgram (isNatProgram tag 3) dualCase
    (ifProgram (isNatProgram tag 4) decoCase fls)))

include hletter in
/-- Running the program `sortsAtProgram T letterP` on `(q, ((table, rows), (i, nd)))` returns `sortsAt T
lo table rows i nd q`. -/
theorem sortsAtProgram_run (q : H × RT.sorts) (table : List (H × H)) (rows : List (List Bool)) (i : ℕ) (nd : DecoNode) :
    (sortsAtProgram T letterP).run (q, ((table, rows), (i, nd))) = sortsAt T lo table rows i nd q := by
  rcases nd with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨j, k⟩ | j | ⟨h, j⟩
  · simp [sortsAtProgram, sortsAt, decoNodeCode]
  · simp [sortsAtProgram, sortsAt, decoNodeCode, hletter]
  · by_cases hj : j < i <;> by_cases hk : k < i <;>
      simp [sortsAtProgram, sortsAt, decoNodeCode, hj, hk, rowSQ]
  · by_cases hj : j < i <;> simp [sortsAtProgram, sortsAt, decoNodeCode, hj, rowSQ]
  · by_cases hj : j < i <;> simp [sortsAtProgram, sortsAt, decoNodeCode, hj, rowSQ]

/-- **The row of an enumerated node** as a program (`sortsRow`). -/
def sortsRowProgram : Program (SortsState H × (ℕ × DecoNode)) (List Bool)
    (prodBitEncoding (sortsStateBits H) (prodBitEncoding NB decoNodeBits)) (listBitEncoding BB) :=
  (mapFramedList (sortsAtProgram T letterP)).comp
    ((attachRetainedToFramedList (sortPairBits RT H) _).comp
      ((constant _ (listBitEncoding (sortPairBits RT H)) (sqList RT H)).fanout (Program.identity _)))

include hletter in
/-- Running the program `sortsRowProgram T letterP` on `((table, rows), x)` returns `sortsRow T lo table
rows x`. -/
theorem sortsRowProgram_run (table : List (H × H)) (rows : List (List Bool)) (x : ℕ × DecoNode) :
    (sortsRowProgram T letterP).run ((table, rows), x) = sortsRow T lo table rows x := by
  simp only [sortsRowProgram, Program.comp_run, Program.fanout_run, constant_run, mapFramedList_run,
    attachRetainedToFramedList_run, Program.identity_run, sortsRow, List.map_map]
  refine List.map_congr_left fun q _ => ?_
  exact sortsAtProgram_run T lo letterP hletter q table rows x.1 x.2

/-- **One node of the pass of the table of the sorts** as a program: its row appended, the table kept. -/
def sortsStepProgram : Program (SortsState H × (ℕ × DecoNode)) (SortsState H)
    (prodBitEncoding (sortsStateBits H) (prodBitEncoding NB decoNodeBits)) (sortsStateBits H) :=
  ((projectFirst _ _).comp (projectFirst _ _)).fanout
    (appP ((projectSecond _ _).comp (projectFirst _ _)) (singleProgram (sortsRowProgram T letterP)))

include hletter in
/-- Folding the sort step program is folding the sort step. -/
theorem sortsStepProgram_foldl (table : List (H × H)) : ∀ (xs : List (ℕ × DecoNode)) (rows : List (List Bool)),
    xs.foldl (fun s x => (sortsStepProgram T letterP).run (s, x)) (table, rows) =
      (table, xs.foldl (sortsStep T lo table) rows)
  | [], _ => rfl
  | x :: xs, rows => by
      rw [List.foldl_cons]
      have e : (sortsStepProgram T letterP).run ((table, rows), x) = (table, sortsStep T lo table rows x) := by
        simp [sortsStepProgram, sortsStep, sortsRowProgram_run T lo letterP hletter]
      rw [e]
      exact sortsStepProgram_foldl table xs _

variable (RT H) in
/-- The bound of the encoding of a row of the table of the sorts. -/
def sortsRowBound : ℕ := 2 * (Fintype.card (H × RT.sorts) * 2 + 1)

variable (RT H) in
/-- The constant of the cap of the pass of the table of the sorts. -/
def sortsCapC : ℕ := 2 * (sortsRowBound RT H + 1) + 4

/-- **The pass of the table of the sorts as a bounded fold.** -/
def sortsFoldProgram : Program (SortsState H × List (ℕ × DecoNode)) (SortsState H)
    (prodBitEncoding (sortsStateBits H) (listBitEncoding (prodBitEncoding NB decoNodeBits))) (sortsStateBits H) :=
  EvenProg.boundedFold (sortsStateBits H) (prodBitEncoding NB decoNodeBits) (sortsStepProgram T letterP)
    ([], []) (sortsCapC RT H) 1

include hletter in
/-- **The bounded fold is the pass of the table of the sorts** on every input. -/
theorem sortsFoldProgram_run (table : List (H × H)) (xs : List (ℕ × DecoNode)) :
    (sortsFoldProgram T letterP).run ((table, []), xs) = (table, xs.foldl (sortsStep T lo table) []) := by
  unfold sortsFoldProgram
  rw [EvenProg.boundedFold_run]
  · exact sortsStepProgram_foldl T lo letterP hletter table xs []
  intro consumed remaining hsplit
  rw [show TM2ThreadedListFold.stateAfter (sortsStepProgram T letterP).run (table, []) consumed = _ from
    sortsStepProgram_foldl T lo letterP hletter table consumed []]
  set n := (prodBitEncoding (sortsStateBits H) (listBitEncoding (prodBitEncoding NB decoNodeBits))).size
    ((table, []), xs) with hn
  have henv : 2 * (liftTableBits H).size table ≤ n := by
    rw [hn]
    simp only [sortsStateBits, prodBitEncoding_size]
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
  set rows := consumed.foldl (sortsStep T lo table) [] with hrows
  have hlen : rows.length = consumed.length := by
    rw [hrows, length_foldl_sortsStep]
    simp
  have hrowlen : ∀ row ∈ rows, row.length = Fintype.card (H × RT.sorts) := by
    have key : ∀ (ys : List (ℕ × DecoNode)) (acc : List (List Bool)),
        (∀ row ∈ acc, row.length = Fintype.card (H × RT.sorts)) →
        ∀ row ∈ ys.foldl (sortsStep T lo table) acc, row.length = Fintype.card (H × RT.sorts) := by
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
            simp [sortsRow, sqList]
    exact key consumed [] (by simp)
  have hrowsz : (listBitEncoding (listBitEncoding BB)).size rows ≤
      2 * (rows.length * (sortsRowBound RT H + 1) + 1) :=
    listBitEncoding_size_le (listBitEncoding BB) rows (sortsRowBound RT H) fun row hrow => by
      have := listBitEncoding_size_le BB row 1 fun b _ => le_of_eq (boolBitEncoding_size b)
      rw [hrowlen row hrow] at this
      unfold sortsRowBound
      exact this
  have e1 := prodBitEncoding_size (liftTableBits H) (listBitEncoding (listBitEncoding BB)) (table, rows)
  dsimp only at e1
  change (sortsStateBits H).size (table, rows) ≤ _
  rw [e1]
  rw [hlen] at hrowsz
  have h4 : consumed.length * (sortsRowBound RT H + 1) ≤ n * (sortsRowBound RT H + 1) := Nat.mul_le_mul_right _ hcons
  unfold sortsCapC
  rw [pow_one]
  nlinarith

/-- **The table of the sorts as a program** (`sortsTab`): one pass over the enumerated nodes of the program, from the
table of the permutations of the words. -/
def sortsTabProgram : Program (List (H × H) × DecoProgram) (List (List Bool))
    (prodBitEncoding (liftTableBits H) decoProgramBits) (listBitEncoding (listBitEncoding BB)) :=
  (projectSecond _ _).comp ((sortsFoldProgram T letterP).comp
    ((((projectFirst _ _).fanout (constant _ (listBitEncoding (listBitEncoding BB)) []))).fanout
      ((enumerateFramedList decoNodeBits).comp (projectSecond _ _))))

include hletter in
/-- **The program computes the table of the sorts.** -/
theorem sortsTabProgram_run (table : List (H × H)) (P : DecoProgram) :
    (sortsTabProgram T letterP).run (table, P) = sortsTab T lo table P := by
  simp only [sortsTabProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    enumerateFramedList_run]
  rw [sortsFoldProgram_run T lo letterP hletter]
  rfl

end SortsProgram

end SymPlGH.Record.Direct
