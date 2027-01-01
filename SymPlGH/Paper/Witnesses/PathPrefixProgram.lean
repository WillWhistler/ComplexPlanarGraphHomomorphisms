module

public import SymPlGH.Paper.Witnesses.PathTables
public import SymPlGH.Complexity.Structured.FramedListPrefixEqual
public import SymPlGH.Paper.Witnesses.ColourReorder

/-!
# The prefix sums of the path convention in polynomial time

While colours are read the prefix sum is the colour prefix sum. Afterwards the
colours read are decoded and checked, the masks of the index bits read are
formed edge by edge, and the masked product of the tables is applied to the
unit vector; its coordinate `j` is the prefix sum.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.GHStatement.CountingEvaluation
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.GraphMatrix

theorem maskedSum_congr (d : ℕ) (U : ℕ → ℤ) :
    ∀ (L : List (ℕ → ℕ → ℤ)) (Ss Ss' : List (ℕ → Bool)) (i : ℕ), Ss.length = Ss'.length →
      (∀ t (h1 : t < Ss.length) (h2 : t < Ss'.length) c, c < d → Ss[t] c = Ss'[t] c) →
      maskedSum d U L Ss i = maskedSum d U L Ss' i
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], [], _, _, _ => rfl
  | _ :: _, [], _ :: _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _ => by simp at h
  | A :: L, S :: Ss, S' :: Ss', i, h, hS => by
      simp only [maskedSum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := Finset.mem_range.mp hc
      have h0 : S c = S' c := hS 0 (by simp) (by simp) c hc'
      rw [h0, maskedSum_congr d U L Ss Ss' c (by simpa using h)
        (fun t h1 h2 c hc => hS (t + 1) (by simpa using h1) (by simpa using h2) c hc)]

variable {q : ℕ} {P : Presentation q} {j : Fin P.field.dimension} (C : ColourPrefixProgram P j)

/-! ### The entries of the edges -/

/-- The local graph code of a plane graph, read from its bit word. -/
noncomputable def localCodeProgram : Program PlaneGraphInput Code graphBits bitEncoding :=
  publicLocalGraphCodeProgram

theorem localCodeProgram_run (G : PlaneGraphInput) :
    localCodeProgram.run G = PlaneGraphInput.toLocalGraphCode G := rfl

/-- The bits of the colours in vertex order and the index bits. -/
abbrev colsVBits : BitEncoding (List ℕ × List Bool) := prodBitEncoding
    (listBitEncoding natBitEncoding) pathBits

/-- From a plane graph, colours in vertex order and index bits, the entries of
the edges in edge order: the colours of the two ends and the mask of the
chunk of the bits for that edge. -/
noncomputable def entriesProgram (_q d : ℕ) :
    Program (PlaneGraphInput × (List ℕ × List Bool)) (List ((ℕ × ℕ) × List Bool))
      (prodBitEncoding graphBits colsVBits) (listBitEncoding entryBits) := by
  let I := prodBitEncoding graphBits colsVBits
  let G := projectFirst graphBits colsVBits
  let cols := (projectFirst (listBitEncoding natBitEncoding) pathBits).comp
      (projectSecond graphBits colsVBits)
  let v := (projectSecond (listBitEncoding natBitEncoding) pathBits).comp
      (projectSecond graphBits colsVBits)
  let code := localCodeProgram.comp G
  let srcs := (endpointRowProgram 0).comp code
  let dsts := (endpointRowProgram 1).comp code
  let ctxBits := prodBitEncoding (listBitEncoding natBitEncoding)
      (prodBitEncoding (listBitEncoding natBitEncoding) pathBits)
  let pairs := (attachRetainedToFramedList
      (prodBitEncoding natBitEncoding natBitEncoding) ctxBits).comp
    (((enumerateFramedList natBitEncoding).comp srcs).fanout (cols.fanout (dsts.fanout v)))
  let J := prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding) ctxBits
  let t := (projectFirst natBitEncoding natBitEncoding).comp
      (projectFirst (prodBitEncoding natBitEncoding natBitEncoding) ctxBits)
  let s := (projectSecond natBitEncoding natBitEncoding).comp
      (projectFirst (prodBitEncoding natBitEncoding natBitEncoding) ctxBits)
  let ctx := projectSecond (prodBitEncoding natBitEncoding natBitEncoding) ctxBits
  let cs := (projectFirst (listBitEncoding natBitEncoding) _).comp ctx
  let ds := (projectFirst (listBitEncoding natBitEncoding) pathBits).comp
      ((projectSecond (listBitEncoding natBitEncoding) _).comp ctx)
  let vv := (projectSecond (listBitEncoding natBitEncoding) pathBits).comp
      ((projectSecond (listBitEncoding natBitEncoding) _).comp ctx)
  let ca := (selectFramedListGetD natBitEncoding 0).comp (s.fanout cs)
  let cb := (selectFramedListGetD natBitEncoding 0).comp
      (((selectFramedListGetD natBitEncoding 0).comp (t.fanout ds)).fanout cs)
  let ch := (takeFramedList boolBitEncoding).comp ((constant J natBitEncoding (Nat.size d)).fanout
    ((dropVariableFramedList boolBitEncoding).comp
        (((mulConstProgram (Nat.size d)).comp t).fanout vv)))
  let maskAt (c : ℕ) : Program _ Bool J boolBitEncoding :=
    (equalFramedPrefixes boolBitEncoding).comp (((lengthFramedList boolBitEncoding).comp ch).fanout
      (ch.fanout (constant J pathBits (colourCode (Nat.size d) c))))
  let masks := listPrograms ((List.range d).map maskAt)
  exact (mapFramedList ((ca.fanout cb).fanout masks)).comp pairs

/-- The entries of a colouring and index bits. -/
def edgeEntries (_q d : ℕ) (G : PlaneGraphInput) (cols : List ℕ) (v : List Bool) : List
    ((ℕ × ℕ) × List Bool) :=
  List.ofFn fun t : Fin G.val.edges.length =>
    ((cols.getD (inputSrc G t) 0, cols.getD (inputDst G t) 0),
      (List.range d).map fun c => decide (chunk (Nat.size d) t v <+: colourCode (Nat.size d) c))

theorem entriesProgram_run (q d : ℕ) (G : PlaneGraphInput) (cols : List ℕ) (v : List Bool) :
    (entriesProgram q d).run (G, (cols, v)) = edgeEntries q d G cols v := by
  simp +zetaDelta only [entriesProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    mapFramedList_run, attachRetainedToFramedList_run, enumerateFramedList_run,
        localCodeProgram_run,
    endpointRow_zero_local, endpointRow_one_local, edgeEntries]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_ofFn, Function.comp_apply,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
        selectFramedListGetD_run,
    listPrograms_run, List.map_map]
  have hi : i < G.val.edges.length := by simpa using h1
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [List.getD_eq_getElem?_getD]
  · simp [List.getD_eq_getElem?_getD, hi]
  · apply List.map_congr_left
    intro c _
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [Function.comp_apply, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, takeFramedList_run, dropVariableFramedList_run, mulConstProgram_run,
          constant_run,
      lengthFramedList_run, equalFramedPrefixes_run, List.take_length, beq_iff_eq]
    exact List.prefix_iff_eq_take.symm

end SymPlGH.Paper.Witnesses
