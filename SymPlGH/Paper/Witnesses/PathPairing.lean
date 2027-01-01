module

public import SymPlGH.Paper.Witnesses.PathPrefixProgram

/-!
# The direct pairing of the native path witnesses

The prefix sums of the path convention in polynomial time, the depth of its
tree, and the transport of the prefix-lemma pairing to the native path
witnesses: the leaf of a witness is its colour blocks in the reading order and
its index blocks in edge order, and its rank is the mixed-radix value of its
residues in the absolute factors.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.GHStatement.CountingEvaluation
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.GraphMatrix

variable {q : ℕ} {P : Presentation q} {j : Fin P.field.dimension} (C : ColourPrefixProgram P j)

/-- **The prefix sums of the path convention** in polynomial time. -/
noncomputable def pathPrefixProgram :
    Program (PlaneGraphInput × List Bool) ℤ (prodBitEncoding graphBits pathBits)
        intBitEncoding := by
  let I := prodBitEncoding graphBits pathBits
  let G := projectFirst graphBits pathBits
  let u := projectSecond graphBits pathBits
  let nb := (mulConstProgram (colourBits q)).comp (unaryToBinary.comp (vertexCountProgram.comp G))
  let isLong := lessThan.comp (nb.fanout ((lengthFramedList boolBitEncoding).comp u))
  let shortVal := C.prefixSum.comp (G.fanout u)
  let R := (takeFramedList boolBitEncoding).comp (nb.fanout u)
  let v := (dropVariableFramedList boolBitEncoding).comp (nb.fanout u)
  let cols := (projectFirst (listBitEncoding natBitEncoding) natBitEncoding).comp
    ((decodeWitnessProgram C).comp (G.fanout (R.fanout (constant I natBitEncoding 0))))
  let enc := (projectFirst pathBits natBitEncoding).comp
    ((encodeWitnessProgram C).comp (G.fanout (cols.fanout (constant I natBitEncoding 0))))
  let eqOK := (equalFramedLists boolBitEncoding).comp (enc.fanout R)
  let allOK := allBoolFramedListProgram.comp ((mapFramedList (lessThan.comp
    ((Program.identity natBitEncoding).fanout (constant natBitEncoding natBitEncoding q)))).comp
        cols)
  let valid := andBoolProgram.comp (eqOK.fanout allOK)
  let vec := (vectorProgram P P.field.dimension (natUnitOf P)).comp
    ((entriesProgram q P.field.dimension).comp (G.fanout (cols.fanout v)))
  let jv := (selectFramedListGetD intBitEncoding 0).comp
      ((constant I natBitEncoding (j : ℕ)).fanout vec)
  let longVal := (selectByBool intBitEncoding).comp
      (valid.fanout (jv.fanout (constant I intBitEncoding 0)))
  exact (selectByBool intBitEncoding).comp (isLong.fanout (longVal.fanout shortVal))

theorem edgeEntries_tables (G : PlaneGraphInput) (σ : Fin G.val.vertices → Fin q) (v : List Bool) :
    (edgeEntries q P.field.dimension G (colourList σ) v).map (fun e => tableN P e.1.1 e.1.2) =
      edgeTables P (inputSrc G) (inputDst G) σ := by
  simp only [edgeEntries, edgeTables, List.map_ofFn]
  congr 1
  funext t
  simp only [Function.comp_apply, colourList, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    (inputSrc G t).isLt, (inputDst G t).isLt]
  simp [tableN_fin]

theorem pathPrefixProgram_run (G : PlaneGraphInput) (u : List Bool)
    (hu : u.length ≤ pathDepth P G) :
    (pathPrefixProgram C).run (G, u) = pathSum P j G (C.order.run G) u := by
  classical
  have ho := C.order_isReadingOrder G
  simp only [pathPrefixProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    selectByBool_run, lessThan_run, lengthFramedList_run, mulConstProgram_run, unaryToBinary_run,
    vertexCountProgram_run]
  by_cases hl : G.val.vertices * colourBits q < u.length
  · simp only [hl, decide_true, ite_true]
    rw [pathSum_long P j G ho u hl.le hu]
    have hR : (u.take (G.val.vertices * colourBits q)).length = G.val.vertices * colourBits q := by
      simp; omega
    simp only [takeFramedList_run, dropVariableFramedList_run]
    simp only [decodeWitnessProgram_run C G _ _ hR]
    simp only [encodeWitnessProgram_run, equalFramedLists_run, andBoolProgram_run,
        mapFramedList_run,
      constant_run, selectFramedListGetD_run, vectorProgram_run, entriesProgram_run]
    have hd : (j : ℕ) < P.field.dimension := j.isLt
    by_cases hex : ∃ σ : Fin G.val.vertices → Fin q, u.take (G.val.vertices * colourBits q) =
        readCode G.val.vertices (C.order.run G) σ
    · obtain ⟨σ, hσ⟩ := hex
      rw [Finset.sum_eq_single σ]
      · simp only [hσ, decodeColours_readCode ho, ite_true]
        have hcl : (List.ofFn fun v => (σ v : ℕ)) = colourList σ := rfl
        simp only [hcl, show encodeColours q G.val.vertices (C.order.run G) (colourList σ) =
          readCode G.val.vertices (C.order.run G) σ from encodeColours_ofFn ho σ]
        have hall : allBoolFramedListProgram.run ((colourList σ).map
            (lessThan.comp ((Program.identity natBitEncoding).fanout
              (constant natBitEncoding natBitEncoding q))).run) = true := by
          rw [allBoolFramedListProgram_eq_true_iff]
          intro b hb
          simp only [colourList, List.mem_map, List.mem_ofFn] at hb
          obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := hb
          simp
        simp only [hall, beq_self_eq_true, Bool.and_self, ite_true]
        rw [← List.getD_eq_getElem?_getD, maskedVector_getD P _ _ _ _ hd, edgeEntries_tables]
        apply maskedSum_congr
        · simp [edgeEntries, masksOf]
        · intro t h1 h2 c hc
          have ht : t < G.val.edges.length := by simpa [masksOf] using h2
          have e1 : (edgeEntries q P.field.dimension G (colourList σ)
              (u.drop (G.val.vertices * colourBits q))).map (fun e c => e.2.getD c false) =
              List.ofFn fun t : Fin G.val.edges.length => fun c =>
                ((List.range P.field.dimension).map fun c => decide
                    (chunk (Nat.size P.field.dimension) t
                  (u.drop (G.val.vertices * colourBits q)) <+: colourCode
                      (Nat.size P.field.dimension) c)).getD c false := by
            simp [edgeEntries, List.map_ofFn, Function.comp_def]
          have e2 : ∀ (L : List (ℕ → Bool)) (L' : List (ℕ → Bool)) (h : L = L') (h1 : t < L.length)
              (h2 : t < L'.length),
              L[t] c = L'[t] c := by intro L L' h h1 h2; subst h; rfl
          have e3 : masksOf P.field.dimension G.val.edges.length
              (u.drop (G.val.vertices * colourBits q)) =
              List.ofFn fun t : Fin G.val.edges.length => fun c =>
                decide (chunk (Nat.size P.field.dimension) t
                    (u.drop (G.val.vertices * colourBits q)) <+:
                  colourCode (Nat.size P.field.dimension) c) := by
            apply List.ext_getElem (by simp [masksOf])
            intro i a b
            simp [masksOf]
          rw [e2 _ _ e1 h1 (by simpa using ht), e2 _ _ e3 h2 (by simpa using ht)]
          simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hc,
            Option.map_some, Option.getD_some]
      · intro τ _ hτ
        have : ¬ u.take (G.val.vertices * colourBits q) = readCode G.val.vertices
            (C.order.run G) τ := by
          intro h; exact hτ (readCode_injective ho (h.symm.trans hσ))
        simp [this]
      · simp
    · simp only [not_exists] at hex
      rw [Finset.sum_eq_zero (fun σ _ => by simp [hex σ])]
      set cols := decodeColours q G.val.vertices (C.order.run G)
          (u.take (G.val.vertices * colourBits q)) with hcols
      have hlen : cols.length = G.val.vertices := by simp [hcols, decodeColours]
      have hvalid : ((encodeColours q G.val.vertices (C.order.run G) cols == u.take
          (G.val.vertices * colourBits q)) &&
          allBoolFramedListProgram.run (cols.map (lessThan.comp
              ((Program.identity natBitEncoding).fanout
            (constant natBitEncoding natBitEncoding q))).run)) = false := by
        by_contra hne
        simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hne
        obtain ⟨heq, hall⟩ := hne
        rw [allBoolFramedListProgram_eq_true_iff] at hall
        have hlt : ∀ v : Fin G.val.vertices, cols[v.val]'(by rw [hlen]; exact v.isLt) < q := by
          intro v
          have := hall _ (List.mem_map_of_mem (List.getElem_mem (by rw [hlen]; exact v.isLt)))
          simpa using this
        let σ : Fin G.val.vertices → Fin q := fun v =>
            ⟨cols[v.val]'(by rw [hlen]; exact v.isLt), hlt v⟩
        have hσ : colourList σ = cols := by
          apply List.ext_getElem (by simp [colourList, hlen])
          intro i h1 h2
          simp [colourList, σ]
        apply hex σ
        rw [← heq, ← hσ, colourList, encodeColours_ofFn ho σ]
      simp only [hvalid]
      simp
  · simp only [hl, decide_false, Bool.false_eq_true, ite_false]
    simp only [not_lt] at hl
    rw [C.prefixSum_spec G u hl, pathSum_short P j G ho u hl]

end SymPlGH.Paper.Witnesses
