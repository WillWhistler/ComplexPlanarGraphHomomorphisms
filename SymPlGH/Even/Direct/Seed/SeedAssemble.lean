module

public import SymPlGH.Even.Direct.Seed.SeedGadgetProgram
public import SymPlGH.Complexity.Structured.FramedListLookup

/-!
# The seed state from the records of its vertices

Lemma 14.23: the seed state of
a plan is written from the records of its vertices (shore, normalized state, black darts with the
host ribbons their corners read) and from the dropped letters of its edges: the word program of the
seed, the ribbons of the gadgets with the addresses of their words, the nodes (gadgets, further
corners, edge coupons), and the entrance continuation of every ribbon (`seedStateProgram`,
`seedStateProgram_run`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Record.Direct.SeedKit

noncomputable section

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field)

/-! ### The codes stay in the seed word list -/

/-- The seed word list has three physical words, two per grade and the field words. -/
theorem seedWordList_length : (seedWordList T E).length = 3 + 2 * E.N + E.fieldCount false + E.fieldCount true := by
  rw [seedWordList_eq]
  simp
  ring

/-- The strand codes of grades in range are addresses of the seed words. -/
theorem strCode_lt (s : Bool) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ E.N) : strCode T E s j < (seedWordList T E).length := by
  rw [seedWordList_length]; unfold strCode; split_ifs <;> omega

/-- The gadget codes of a field are addresses of the seed words. -/
theorem gadgetCodes_lt (s : Bool) (n f : ℕ) (rest : List ℕ) (hn : n < E.fieldCount s) :
    ∀ p ∈ gadgetCodes T E seedName s n f rest, p.2 < (seedWordList T E).length := by
  have hl := seedWordList_length T E
  have str := strCode_lt T E s
  intro p hp
  simp only [gadgetCodes,List.mem_append,List.mem_map,List.mem_cons,List.mem_flatMap,List.not_mem_nil,or_false] at hp
  rw [tailTriples_closed E.N E.N_pos] at hp
  rcases hp with ((((⟨d,_,rfl⟩ | ⟨d,_,rfl⟩) | (rfl | rfl | rfl)) | ⟨d,_,rfl⟩) | (⟨t,ht,hp⟩ | rfl))
  · simp only [strandCode]; split_ifs <;> omega
  · simp only [hostCode]; omega
  · simp only [hostCode]; omega
  · simp only [strandCode]; split_ifs <;> omega
  · simp only [zCode]; cases s <;> simp at hn ⊢ <;> omega
  · simp only [strandCode]; split_ifs <;> omega
  · obtain ⟨i,hi,rfl⟩ := List.mem_mapIdx.mp ht
    simp only [tailVisitCodes,List.mem_cons,List.not_mem_nil,or_false] at hp
    have g1 := gradeOf_pos E.N (rest.length + 1 - i)
    have g2 := gradeOf_le E.N (rest.length + 1 - i) E.N_pos
    rcases hp with rfl | rfl | rfl
    · exact str _ g1 g2
    · exact str 1 le_rfl E.N_pos
    · exact str _ (predGrade_pos _ _ E.N_pos g1) (predGrade_le _ _ g2)
  · exact str 1 le_rfl E.N_pos

/-! ### Word tables -/

/-- The address of the word of a code in the seed word program. -/
def seedAddrTable : Program ℕ ℕ natBitEncoding natBitEncoding :=
  fixedFiniteValueTableProgram natBitEncoding natBitEncoding (List.range (seedWordList T E).length)
    (fun c => seedAddr T E (wordOf T E c)) 0

/-- The length of the word of a code. -/
def seedLenTable : Program ℕ ℕ natBitEncoding natBitEncoding :=
  fixedFiniteValueTableProgram natBitEncoding natBitEncoding (List.range (seedWordList T E).length)
    (fun c => (wordOf T E c).length) 0

/-- Under `hc`, running the program `seedAddrTable T E` on `c` returns `seedAddr T E (wordOf T E
c)`. -/
theorem seedAddrTable_run (c : ℕ) (hc : c < (seedWordList T E).length) :
    (seedAddrTable T E).run c = seedAddr T E (wordOf T E c) :=
  fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (List.mem_range.mpr hc)

/-- Under `hc`, running the program `seedLenTable T E` on `c` returns `(wordOf T E c).length`. -/
theorem seedLenTable_run (c : ℕ) (hc : c < (seedWordList T E).length) :
    (seedLenTable T E).run c = (wordOf T E c).length :=
  fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (List.mem_range.mpr hc)

/-- A ribbon with the address of its word. -/
def ribbonEntry : Program (ℕ × ℕ) (ℕ × ℕ) pairBits pairBits :=
  (projectFirst natBitEncoding natBitEncoding).fanout ((seedAddrTable T E).comp (projectSecond natBitEncoding natBitEncoding))

/-- The bit encoding of a wiring interval. -/
abbrev intervalBits : BitEncoding WiringInterval :=
  prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)

/-- A ribbon with its code, and the table of the strips of the tails. -/
abbrev codeTableBits : BitEncoding ((ℕ × ℕ) × List (ℕ × ℕ)) := prodBitEncoding pairBits (listBitEncoding pairBits)

/-- **The source of a ribbon in the table of the strips**: the input of the strip whose output it is, or the ribbon
itself (the first key of the table followed by the ribbon onto itself). -/
def stripSourceEntry : Program ((ℕ × ℕ) × List (ℕ × ℕ)) ℕ codeTableBits natBitEncoding :=
  let name := (projectFirst natBitEncoding natBitEncoding).comp (projectFirst pairBits (listBitEncoding pairBits))
  let tbl := projectSecond pairBits (listBitEncoding pairBits)
  let keys := appendBoth ((mapFramedList (projectFirst natBitEncoding natBitEncoding)).comp tbl) (list1 name)
  let vals := appendBoth ((mapFramedList (projectSecond natBitEncoding natBitEncoding)).comp tbl) (list1 name)
  (firstValueForKey natBitEncoding natBitEncoding 0).comp (name.fanout (keys.fanout vals))

/-- The first value of a key in a table followed by the key onto itself is its value in the table, or the key. -/
theorem getD_idxOf_append_self (tbl : List (ℕ × ℕ)) (k : ℕ) :
    (tbl.map Prod.snd ++ [k])[(tbl.map Prod.fst ++ [k]).idxOf k]?.getD 0 = (tbl.lookup k).getD k := by
  induction tbl with
  | nil => simp
  | cons p tbl ih =>
      obtain ⟨a, b⟩ := p
      by_cases h : a = k
      · subst h
        simp
      · have h' : (k == a) = false := beq_false_of_ne (Ne.symm h)
        simp only [List.map_cons, List.cons_append, List.idxOf_cons, List.lookup_cons, h', beq_iff_eq, h,
          ↓reduceIte, List.getElem?_cons_succ]
        exact ih

/-- Running the program `stripSourceEntry` on `((a, c), tbl)` returns `(tbl.lookup a).getD a`. -/
theorem stripSourceEntry_run (a c : ℕ) (tbl : List (ℕ × ℕ)) :
    stripSourceEntry.run ((a, c), tbl) = (tbl.lookup a).getD a := by
  simp only [stripSourceEntry, Program.comp_run, Program.fanout_run, appendBoth_run, mapFramedList_run, list1_run,
    projectFirst_run, projectSecond_run, firstValueForKey_run]
  exact getD_idxOf_append_self tbl a

/-- **The entrance continuation of a ribbon**: from its source in the table of the strips onto the ribbon. -/
def continuationEntry : Program ((ℕ × ℕ) × List (ℕ × ℕ)) WiringEvent codeTableBits wiringEventBits :=
  let len := (seedLenTable T E).comp
    ((projectSecond natBitEncoding natBitEncoding).comp (projectFirst pairBits (listBitEncoding pairBits)))
  let name := (projectFirst natBitEncoding natBitEncoding).comp (projectFirst pairBits (listBitEncoding pairBits))
  let source : Program ((ℕ × ℕ) × List (ℕ × ℕ)) WiringInterval codeTableBits intervalBits :=
    stripSourceEntry.fanout ((constant codeTableBits natBitEncoding 0).fanout len)
  let target : Program ((ℕ × ℕ) × List (ℕ × ℕ)) WiringInterval codeTableBits intervalBits :=
    name.fanout ((constant codeTableBits natBitEncoding 0).fanout len)
  (constant codeTableBits natBitEncoding WiringEvent.continuation).fanout (consP source (list1 target))

/-- Running the continuation entry program returns the continuation of the looked-up interval. -/
theorem continuationEntry_run (a c : ℕ) (tbl : List (ℕ × ℕ)) (hc : c < (seedWordList T E).length) :
    (continuationEntry T E).run ((a, c), tbl) = (WiringEvent.continuation,
      [((tbl.lookup a).getD a, 0, (wordOf T E c).length), (a, 0, (wordOf T E c).length)]) := by
  simp [continuationEntry, stripSourceEntry_run, seedLenTable_run T E c hc]

/-- **The strips of the tail of a vertex**: the output and the input of the strip on the stem of every dart after the
first. -/
def stripPairsProgram : Program VertexRecord (List (ℕ × ℕ)) vertexRecordBits (listBitEncoding pairBits) :=
  (mapFramedList ((nameProgram 0 (Program.identity natBitEncoding)).fanout
    (nameProgram 2 (Program.identity natBitEncoding)))).comp pRest

/-- Running the program `stripPairsProgram` on `(s, n, (f, h) :: rest)` returns `(rest.map
Prod.fst).map fun d => (seedName 0 d, seedName 2 d)`. -/
theorem stripPairsProgram_run (s : Bool) (n f h : ℕ) (rest : List (ℕ × ℕ)) :
    stripPairsProgram.run (s, n, (f, h) :: rest) = (rest.map Prod.fst).map fun d => (seedName 0 d, seedName 2 d) := by
  simp [stripPairsProgram]

/-- The letter positions of the word of a code. -/
def seedPositionsTable : Program ℕ (List ℕ) natBitEncoding (listBitEncoding natBitEncoding) :=
  fixedFiniteValueTableProgram natBitEncoding (listBitEncoding natBitEncoding) (List.range (seedWordList T E).length)
    (fun c => List.range (wordOf T E c).length) []

/-- Under `hc`, running the program `seedPositionsTable T E` on `c` returns `List.range (wordOf T E
c).length`. -/
theorem seedPositionsTable_run (c : ℕ) (hc : c < (seedWordList T E).length) :
    (seedPositionsTable T E).run c = List.range (wordOf T E c).length :=
  fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (List.mem_range.mpr hc)

/-- The strand starts of a ribbon: a start at every letter position. -/
def startsEntry : Program (ℕ × ℕ) (List (ℕ × ℕ)) pairBits (listBitEncoding pairBits) :=
  (mapWith ((projectSecond natBitEncoding natBitEncoding).fanout (projectFirst natBitEncoding natBitEncoding))).comp
    (((seedPositionsTable T E).comp (projectSecond natBitEncoding natBitEncoding)).fanout
      (projectFirst natBitEncoding natBitEncoding))

/-- Under `hc`, running the program `startsEntry T E` on `(a,c)` returns `(List.range (wordOf T E
c).length).map fun j => (a,j)`. -/
theorem startsEntry_run (a c : ℕ) (hc : c < (seedWordList T E).length) :
    (startsEntry T E).run (a,c) = (List.range (wordOf T E c).length).map fun j => (a,j) := by
  simp [startsEntry,seedPositionsTable_run T E c hc]

/-- The edge coupon on two dropped letters. -/
def edgeNodeProgram : Program (ℕ × ℕ) MacroVertex pairBits macroVertexBits :=
  recipeNode (constant pairBits exprBits E.edge)
    (consP (portProgram false (projectFirst natBitEncoding natBitEncoding))
      (list1 (portProgram false (projectSecond natBitEncoding natBitEncoding))))

/-- Running the program `edgeNodeProgram T E` on `(a,b)` returns `SeedPlan.edgeNode T E (a,b)`. -/
theorem edgeNodeProgram_run (a b : ℕ) : (edgeNodeProgram T E).run (a,b) = SeedPlan.edgeNode T E (a,b) := by
  simp [edgeNodeProgram,SeedPlan.edgeNode]

/-- The bit encoding of the vertex records with their table. -/
abbrev recordsBits : BitEncoding (List VertexRecord × List (ℕ × ℕ)) :=
  prodBitEncoding (listBitEncoding vertexRecordBits) (listBitEncoding pairBits)

/-- The bit encoding of the rest of the seed state. -/
abbrev restBits : BitEncoding (List WiringEvent × (List StrandStart × (List Expr × List NestingEntry))) :=
  prodBitEncoding (listBitEncoding wiringEventBits)
    (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
      (prodBitEncoding (listBitEncoding exprBits)
        (listBitEncoding (prodBitEncoding natBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))))))

/-- **The seed state from the records of its vertices and the drops of its edges.** -/
def seedStateProgram : Program (List VertexRecord × List (ℕ × ℕ)) MacroState recordsBits macroStateBits :=
  let recs := projectFirst (listBitEncoding vertexRecordBits) (listBitEncoding pairBits)
  let drops := projectSecond (listBitEncoding vertexRecordBits) (listBitEncoding pairBits)
  let codes := (flatMapList (gadgetCodesProgram T E)).comp recs
  let ribbons := (mapFramedList (ribbonEntry T E)).comp codes
  let pairs := (flatMapList stripPairsProgram).comp recs
  let wiring := (mapWith (continuationEntry T E)).comp (codes.fanout pairs)
  let nodes := appendBoth ((flatMapList (gadgetNodesProgram T E)).comp recs)
    (appendBoth ((flatMapList (otherCornersProgram T)).comp recs) ((mapFramedList (edgeNodeProgram T E)).comp drops))
  let drawing := (constant recordsBits (listBitEncoding wordNodeBits) (seedProgram T E)).fanout (ribbons.fanout nodes)
  let starts := (flatMapList (startsEntry T E)).comp codes
  let others := starts.fanout (constant recordsBits (prodBitEncoding (listBitEncoding exprBits)
      (listBitEncoding (prodBitEncoding natBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)))))
    ([],[(0,none)]))
  drawing.fanout (wiring.fanout others)

/-- The record of a vertex of a plan. -/
def SeedPlan.recordOf (S : SeedPlan) (v : SeedVertex) : VertexRecord :=
  (v.shore,v.state,v.darts.map fun d => (d,S.hin d))

/-- **The seed program writes the seed state** of a plan from the records of its vertices and the
drops of its edges. -/
theorem seedStateProgram_run (S : SeedPlan) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) :
    (seedStateProgram T E).run (S.verts.map (S.recordOf),
      S.edges.map fun e => (S.dropOf seedName e.1,S.dropOf seedName e.2)) = S.state T E seedName := by
  have codesV : ∀ v ∈ S.verts, (gadgetCodesProgram T E).run (S.recordOf v) =
      gadgetCodes T E seedName v.shore v.state v.first v.rest := fun v _ => by
    simp only [SeedPlan.recordOf,SeedVertex.darts,List.map_cons]
    rw [gadgetCodesProgram_run]
    simp [List.map_map,Function.comp_def]
  have nodesV : ∀ v ∈ S.verts, (gadgetNodesProgram T E).run (S.recordOf v) =
      gadgetNodes T E seedName v.shore v.state v.first v.rest (S.hin v.first) := fun v hv => by
    simp only [SeedPlan.recordOf,SeedVertex.darts,List.map_cons]
    rw [gadgetNodesProgram_run T E _ _ _ _ _ (states v hv)]
    simp [List.map_map,Function.comp_def]
  have othersV : ∀ v ∈ S.verts, (otherCornersProgram T).run (S.recordOf v) =
      v.rest.map (S.otherCorner T seedName v.shore) := fun v _ => by
    simp only [SeedPlan.recordOf,SeedVertex.darts,List.map_cons]
    rw [otherCornersProgram_run]
    simp [List.map_map,Function.comp_def,SeedPlan.otherCorner]
  have pairsV : ∀ v ∈ S.verts, stripPairsProgram.run (S.recordOf v) =
      v.rest.map fun d => (seedName 0 d, seedName 2 d) := fun v _ => by
    simp only [SeedPlan.recordOf, SeedVertex.darts, List.map_cons]
    rw [stripPairsProgram_run]
    simp [List.map_map, Function.comp_def]
  have ribbonWords : S.ribbonWords T E seedName = S.verts.flatMap fun v =>
      (gadgetCodes T E seedName v.shore v.state v.first v.rest).map fun p => (p.1,wordOf T E p.2) := by
    unfold SeedPlan.ribbonWords
    exact List.flatMap_congr fun v hv => gadgetRibbons_codes T E seedName v (states v hv)
  have lt : ∀ v ∈ S.verts, ∀ p ∈ gadgetCodes T E seedName v.shore v.state v.first v.rest,
      p.2 < (seedWordList T E).length := fun v hv => gadgetCodes_lt T E _ _ _ _ (states v hv)
  simp only [seedStateProgram,Program.fanout_run,Program.comp_run,constant_run,projectFirst_run,projectSecond_run,
    flatMapList_run,mapFramedList_run,appendBoth_run,List.flatMap_map]
  rw [List.flatMap_congr codesV,List.flatMap_congr nodesV,List.flatMap_congr othersV]
  simp only [SeedPlan.state,SeedPlan.macro,SeedPlan.nodes,SeedPlan.gadgets,SeedPlan.others,SeedPlan.edgeNodes,ribbonWords,
    List.map_flatMap,List.map_map,Function.comp_def]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ rfl))
  · refine List.flatMap_congr fun v hv => List.map_congr_left fun p hp => ?_
    simp [ribbonEntry,seedAddrTable_run T E p.2 (lt v hv p hp)]
  · simp [edgeNodeProgram_run]
  · dsimp only
    rw [mapWith_run, List.flatMap_congr pairsV, List.map_flatMap]
    refine List.flatMap_congr fun v hv => List.map_congr_left fun p hp => ?_
    obtain ⟨a, c⟩ := p
    rw [continuationEntry_run T E a c _ (lt v hv (a, c) hp)]
    rfl
  · simp only [seedStarts,List.flatMap_assoc,List.flatMap_map]
    refine List.flatMap_congr fun v hv => List.flatMap_congr fun p hp => ?_
    exact startsEntry_run T E p.1 p.2 (lt v hv p hp)

end

end SymPlGH.Record.Direct
