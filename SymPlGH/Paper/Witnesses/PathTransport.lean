module

public import SymPlGH.Paper.Witnesses.PathPairing
public import SymPlGH.Paper.Witnesses.MixedRadixProgram

/-!
# The native path witnesses from the leaves

A leaf with a rank of the tree of the path convention gives a native path
witness: the colours and the indices it decodes to, and the mixed-radix digits
of the rank in the absolute factors of the weight. Conversely a witness gives
its leaf and the mixed-radix value of its residues. Both directions are
polynomial-time programs, inverse on the witnesses.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.GHStatement.CountingEvaluation
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.GraphMatrix

variable {q : ℕ} (P : Presentation q) (j : Fin P.field.dimension)

/-! ### Factors -/

/-- The tables of the edges at colours given in vertex order. -/
def colTables (G : PlaneGraphInput) (cols : List ℕ) : List (ℕ → ℕ → ℤ) :=
  List.ofFn fun t : Fin G.val.edges.length => tableN P (cols.getD (inputSrc G t) 0)
      (cols.getD (inputDst G t) 0)

theorem colTables_colourList (G : PlaneGraphInput) (σ : Fin G.val.vertices → Fin q) :
    colTables P G (colourList σ) = edgeTables P (inputSrc G) (inputDst G) σ := by
  simp only [colTables, edgeTables]
  congr 1
  funext t
  simp [colourList, List.getD_eq_getElem?_getD, tableN_fin]

theorem colTables_getElem (G : PlaneGraphInput) (cols : List ℕ)
    (t : Fin (colTables P G cols).length) :
    (colTables P G cols)[t] = tableN P (cols.getD
        (inputSrc G ⟨t.1, by simpa [colTables] using t.2⟩) 0)
      (cols.getD (inputDst G ⟨t.1, by simpa [colTables] using t.2⟩) 0) := by
  rw [Fin.getElem_fin]
  simp [colTables]

theorem listPathFactors_eq (U : ℕ → ℤ) :
    ∀ (L : List (ℕ → ℕ → ℤ)) (i : ℕ) (p : List ℕ), p.length = L.length →
      listPathFactors U L i p =
        (List.ofFn fun t : Fin L.length => L[t] ((i :: p).getD t 0) ((i :: p).getD (t + 1) 0)) ++
          [U ((i :: p).getD L.length 0)]
  | [], i, [], _ => by simp [listPathFactors]
  | A :: L, i, c :: p, h => by
      rw [listPathFactors, listPathFactors_eq U L c p (by simpa using h)]
      simp only [List.length_cons, List.ofFn_succ, Fin.val_zero, List.getD_cons_zero,
          Fin.getElem_fin,
        Fin.val_succ, List.getElem_cons_succ, List.cons_append]
      simp [List.getD_eq_getElem?_getD]
      rfl
  | [], _, _ :: _, h => by simp at h
  | _ :: _, _, [], h => by simp at h

/-- The quadruples of colours and indices. -/
def tableKeys (q d : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (colourPairs q).flatMap fun ab => (colourPairs d).map fun ik => (ab, ik)

theorem mem_tableKeys {k : (ℕ × ℕ) × (ℕ × ℕ)} :
    k ∈ tableKeys q P.field.dimension ↔ (k.1.1 < q ∧ k.1.2 < q) ∧
        (k.2.1 < P.field.dimension ∧ k.2.2 < P.field.dimension) := by
  rcases k with ⟨⟨a, b⟩, ⟨i, c⟩⟩
  simp [tableKeys, mem_colourPairs]

/-- A table entry at two colours and two indices, in polynomial time. -/
noncomputable def table4Program :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) ℤ
      (prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
          (prodBitEncoding natBitEncoding natBitEncoding))
      intBitEncoding :=
  fixedFiniteValueTableProgram _ intBitEncoding (tableKeys q P.field.dimension)
    (fun k => tableN P k.1.1 k.1.2 k.2.1 k.2.2) 0

theorem table4Program_run (a b i c : ℕ) : (table4Program P).run ((a, b), (i, c)) =
    tableN P a b i c := by
  rw [table4Program, fixedFiniteValueTableProgram_run]
  apply lookup_eq
  intro h
  rw [mem_tableKeys] at h
  by_cases hab : a < q ∧ b < q
  · have hic : ¬ (i < P.field.dimension ∧ c < P.field.dimension) := fun hic => h ⟨hab, hic⟩
    simp only [tableN, hab, and_self, ↓reduceDIte, natTableOf, hic]
  · simp [tableN, hab]

/-- The unit coordinate at an index, in polynomial time. -/
noncomputable def unitProgram : Program ℕ ℤ natBitEncoding intBitEncoding :=
  fixedFiniteValueTableProgram _ intBitEncoding (List.range P.field.dimension) (natUnitOf P) 0

theorem unitProgram_run (i : ℕ) : (unitProgram P).run i = natUnitOf P i := by
  rw [unitProgram, fixedFiniteValueTableProgram_run]
  apply lookup_eq
  intro h
  simp only [List.mem_range] at h
  simp [natUnitOf, h]

/-- The bits of the colours and the indices. -/
abbrev colIdxBits : BitEncoding (List ℕ × List ℕ) :=
  prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)

/-- **The factors of the weight** of colours and indices, in polynomial time. -/
noncomputable def factorsProgram :
    Program (PlaneGraphInput × (List ℕ × List ℕ)) (List ℤ) (prodBitEncoding graphBits colIdxBits)
      (listBitEncoding intBitEncoding) := by
  let NL := listBitEncoding natBitEncoding
  let G := projectFirst graphBits colIdxBits
  let cols := (projectFirst NL NL).comp (projectSecond graphBits colIdxBits)
  let idx := (projectSecond NL NL).comp (projectSecond graphBits colIdxBits)
  let idx' := (consFramedList natBitEncoding).comp
    ((constant (prodBitEncoding graphBits colIdxBits) natBitEncoding (j : ℕ)).fanout idx)
  let code := localCodeProgram.comp G
  let srcs := (endpointRowProgram 0).comp code
  let dsts := (endpointRowProgram 1).comp code
  let ctxBits := prodBitEncoding NL (prodBitEncoding NL NL)
  let pairs := (attachRetainedToFramedList
      (prodBitEncoding natBitEncoding natBitEncoding) ctxBits).comp
    (((enumerateFramedList natBitEncoding).comp srcs).fanout (cols.fanout (dsts.fanout idx')))
  let J := prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding) ctxBits
  let t := (projectFirst natBitEncoding natBitEncoding).comp
      (projectFirst (prodBitEncoding natBitEncoding natBitEncoding) ctxBits)
  let s := (projectSecond natBitEncoding natBitEncoding).comp
      (projectFirst (prodBitEncoding natBitEncoding natBitEncoding) ctxBits)
  let ctx := projectSecond (prodBitEncoding natBitEncoding natBitEncoding) ctxBits
  let cs := (projectFirst NL _).comp ctx
  let ds := (projectFirst NL NL).comp ((projectSecond NL _).comp ctx)
  let ix := (projectSecond NL NL).comp ((projectSecond NL _).comp ctx)
  let ca := (selectFramedListGetD natBitEncoding 0).comp (s.fanout cs)
  let cb := (selectFramedListGetD natBitEncoding 0).comp
      (((selectFramedListGetD natBitEncoding 0).comp (t.fanout ds)).fanout cs)
  let i0 := (selectFramedListGetD natBitEncoding 0).comp (t.fanout ix)
  let i1 := (selectFramedListGetD natBitEncoding 0).comp ((successor.comp t).fanout ix)
  let client := (table4Program P).comp ((ca.fanout cb).fanout (i0.fanout i1))
  let body := (mapFramedList client).comp pairs
  let last := (unitProgram P).comp ((selectFramedListGetD natBitEncoding 0).comp
    (((lengthFramedList natBitEncoding).comp srcs).fanout idx'))
  exact (appendFramedList intBitEncoding).comp
      (body.fanout ((singletonFramedList intBitEncoding).comp last))

theorem factorsProgram_run (G : PlaneGraphInput) (cols idx : List ℕ)
    (h : idx.length = G.val.edges.length) :
    (factorsProgram P j).run (G, (cols, idx)) = listPathFactors (natUnitOf P)
        (colTables P G cols) j idx := by
  rw [listPathFactors_eq _ _ _ _ (by simp [colTables, h])]
  simp only [factorsProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    appendFramedList_run, singletonFramedList_run, mapFramedList_run,
        attachRetainedToFramedList_run,
    enumerateFramedList_run, localCodeProgram_run, endpointRow_zero_local, endpointRow_one_local,
    consFramedList_run, constant_run, selectFramedListGetD_run, lengthFramedList_run,
        unitProgram_run,
    List.length_ofFn]
  congr 1
  · apply List.ext_getElem (by simp [colTables])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_ofFn,
      Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
          selectFramedListGetD_run,
      successor_run, table4Program_run]
    rw [colTables_getElem]
    have hi : i < G.val.edges.length := by simpa using h1
    simp [List.getD_eq_getElem?_getD, hi]
  · simp [colTables, List.getD_eq_getElem?_getD]

/-! ### Indices and absolute factors -/

/-- The blocks of an index path, in polynomial time. -/
noncomputable def indexCodeProgram (d : ℕ) : Program (List ℕ) (List Bool)
    (listBitEncoding natBitEncoding) pathBits :=
  (flattenFramedList boolBitEncoding).comp (mapFramedList (colourCodeProgram (Nat.size d)))

theorem indexCodeProgram_run (d : ℕ) (idx : List ℕ) : (indexCodeProgram d).run idx =
    indexCode d idx := by
  simp only [indexCodeProgram, Program.comp_run, flattenFramedList_run, mapFramedList_run,
      indexCode,
    List.flatMap]
  congr 1
  apply List.map_congr_left
  intro c _
  exact colourCodeProgram_run _ c

/-- The indices of the bits `v` for `m` edges, in polynomial time; `m` in unary. -/
noncomputable def decodeIndicesProgram (d : ℕ) :
    Program (ℕ × List Bool) (List ℕ) (prodBitEncoding unaryNatBitEncoding pathBits)
        (listBitEncoding natBitEncoding) := by
  let I := prodBitEncoding unaryNatBitEncoding pathBits
  let ts := unaryRange.comp (projectFirst unaryNatBitEncoding pathBits)
  let v := projectSecond unaryNatBitEncoding pathBits
  let pairs := (attachRetainedToFramedList natBitEncoding pathBits).comp (ts.fanout v)
  let J := prodBitEncoding natBitEncoding pathBits
  let blk := (takeFramedList boolBitEncoding).comp ((constant J natBitEncoding (Nat.size d)).fanout
    ((dropVariableFramedList boolBitEncoding).comp
      (((mulConstProgram (Nat.size d)).comp (projectFirst natBitEncoding pathBits)).fanout
        (projectSecond natBitEncoding pathBits))))
  exact (mapFramedList ((hornerProgram (Nat.size d)).comp blk)).comp pairs

theorem decodeIndicesProgram_run (d m : ℕ) (v : List Bool) (hv : v.length = m * Nat.size d) :
    (decodeIndicesProgram d).run (m, v) = decodeIndices d m v := by
  simp only [decodeIndicesProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    mapFramedList_run, attachRetainedToFramedList_run, unaryRange_run, decodeIndices]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, mulConstProgram_run,
    takeFramedList_run, dropVariableFramedList_run, constant_run, chunk]
  have hi : i < m := by simpa using h1
  have hlen : Nat.size d ≤ (List.take (Nat.size d) (List.drop (i * Nat.size d) v)).length := by
    rw [List.length_take, List.length_drop, hv]
    have : i * Nat.size d + Nat.size d ≤ m * Nat.size
        d := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    omega
  rw [hornerProgram_run _ _ hlen, List.take_take, min_self]

/-- The absolute values of a list of integers, in polynomial time. -/
noncomputable def natAbsListProgram : Program (List ℤ) (List ℕ) (listBitEncoding intBitEncoding)
    (listBitEncoding natBitEncoding) :=
  mapFramedList ((projectSecond boolBitEncoding natBitEncoding).comp integerSignedMagnitudeProgram)

theorem natAbsListProgram_run (l : List ℤ) : natAbsListProgram.run l = l.map Int.natAbs := by
  simp only [natAbsListProgram, mapFramedList_run]
  apply List.map_congr_left
  intro z _
  simp [integerSignedMagnitude_eq]

end SymPlGH.Paper.Witnesses
