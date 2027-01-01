module

public import SymPlGH.Paper.RealHadamard.PrefixSumsIndexProgramParts
public import SymPlGH.Paper.Witnesses.PathTables

/-!
# The index stage as a program

For Lemma 49.4: the index stage. The closed form of the index stage (`indexValue`) is computed
by a structured program on the plane input and the node (`indexProgram`, `indexProgram_run`). The
program reads the two orders, the shore count, the flat edges and their endpoints; every flat
vertex reads its word bits, its label block and its index block, and every flat edge looks up the
label factor of the keys read at its ends in a fixed table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Bridge
open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Witnesses SymPlGH.Paper.Example
open scoped BigOperators

abbrev N_prefixSumsIndexProgram := natBitEncoding
abbrev B_prefixSumsIndexProgram := boolBitEncoding
abbrev L_prefixSumsIndexProgram {α : Type} (e : BitEncoding α) := listBitEncoding e
abbrev P_prefixSumsIndexProgram {α β : Type} (a : BitEncoding α) (b : BitEncoding β) := prodBitEncoding a b

/-- The context of the index stage: the node, the two orders, the left shore count, the number of
flat vertices and the endpoints of the flat edges. -/
abbrev IndexContext := List Bool × (List ℕ × (List ℕ × (ℕ × (ℕ × List ℕ))))

/-- The encoding of the context. -/
abbrev indexContextBits : BitEncoding IndexContext := P_prefixSumsIndexProgram (L_prefixSumsIndexProgram B_prefixSumsIndexProgram) (P_prefixSumsIndexProgram (L_prefixSumsIndexProgram N_prefixSumsIndexProgram) (P_prefixSumsIndexProgram (L_prefixSumsIndexProgram N_prefixSumsIndexProgram) (P_prefixSumsIndexProgram N_prefixSumsIndexProgram (P_prefixSumsIndexProgram N_prefixSumsIndexProgram (L_prefixSumsIndexProgram N_prefixSumsIndexProgram)))))

/-- The encoding of a vertex with the context. -/
abbrev indexVertexBits : BitEncoding (ℕ × IndexContext) := P_prefixSumsIndexProgram N_prefixSumsIndexProgram indexContextBits

/-! ### What a vertex reads -/

section Vertex

abbrev ixVP : Program (ℕ × IndexContext) ℕ indexVertexBits N_prefixSumsIndexProgram :=
  projectFirst N_prefixSumsIndexProgram indexContextBits
abbrev ixXP : Program (ℕ × IndexContext) IndexContext indexVertexBits indexContextBits :=
  projectSecond N_prefixSumsIndexProgram indexContextBits
abbrev ixUP : Program (ℕ × IndexContext) (List Bool) indexVertexBits (L_prefixSumsIndexProgram B_prefixSumsIndexProgram) :=
  (projectFirst (L_prefixSumsIndexProgram B_prefixSumsIndexProgram) _).comp ixXP
abbrev ixOWP : Program (ℕ × IndexContext) (List ℕ) indexVertexBits (L_prefixSumsIndexProgram N_prefixSumsIndexProgram) :=
  (projectFirst (L_prefixSumsIndexProgram N_prefixSumsIndexProgram) _).comp ((projectSecond (L_prefixSumsIndexProgram B_prefixSumsIndexProgram) _).comp ixXP)
abbrev ixOCP : Program (ℕ × IndexContext) (List ℕ) indexVertexBits (L_prefixSumsIndexProgram N_prefixSumsIndexProgram) :=
  (projectFirst (L_prefixSumsIndexProgram N_prefixSumsIndexProgram) _).comp ((projectSecond (L_prefixSumsIndexProgram N_prefixSumsIndexProgram) _).comp ((projectSecond (L_prefixSumsIndexProgram B_prefixSumsIndexProgram) _).comp ixXP))
abbrev ixNLP : Program (ℕ × IndexContext) ℕ indexVertexBits N_prefixSumsIndexProgram :=
  (projectFirst N_prefixSumsIndexProgram _).comp ((projectSecond (L_prefixSumsIndexProgram N_prefixSumsIndexProgram) _).comp ((projectSecond (L_prefixSumsIndexProgram N_prefixSumsIndexProgram) _).comp
    ((projectSecond (L_prefixSumsIndexProgram B_prefixSumsIndexProgram) _).comp ixXP)))
abbrev ixNP : Program (ℕ × IndexContext) ℕ indexVertexBits N_prefixSumsIndexProgram :=
  (projectFirst N_prefixSumsIndexProgram (L_prefixSumsIndexProgram N_prefixSumsIndexProgram)).comp ((projectSecond N_prefixSumsIndexProgram _).comp ((projectSecond (L_prefixSumsIndexProgram N_prefixSumsIndexProgram) _).comp
    ((projectSecond (L_prefixSumsIndexProgram N_prefixSumsIndexProgram) _).comp ((projectSecond (L_prefixSumsIndexProgram B_prefixSumsIndexProgram) _).comp ixXP))))
abbrev ixEndsP : Program (ℕ × IndexContext) (List ℕ) indexVertexBits (L_prefixSumsIndexProgram N_prefixSumsIndexProgram) :=
  (projectSecond N_prefixSumsIndexProgram (L_prefixSumsIndexProgram N_prefixSumsIndexProgram)).comp ((projectSecond N_prefixSumsIndexProgram _).comp ((projectSecond (L_prefixSumsIndexProgram N_prefixSumsIndexProgram) _).comp
    ((projectSecond (L_prefixSumsIndexProgram N_prefixSumsIndexProgram) _).comp ((projectSecond (L_prefixSumsIndexProgram B_prefixSumsIndexProgram) _).comp ixXP))))

/-- The word bits read at a vertex. -/
def wordListProgram (e : ℕ) : Program (ℕ × IndexContext) (List Bool) indexVertexBits (L_prefixSumsIndexProgram B_prefixSumsIndexProgram) :=
  listPrograms ((List.finRange e).map fun ν =>
    (selectFramedListGetD B_prefixSumsIndexProgram false).comp
      ((add.comp ((multiplication.comp ((constant indexVertexBits N_prefixSumsIndexProgram ν.val).fanout ixNP)).fanout
        ((firstIndexFramedList N_prefixSumsIndexProgram).comp (ixVP.fanout ixOWP)))).fanout ixUP))

theorem wordListProgram_run (e : ℕ) (v : ℕ) (x : IndexContext) :
    (wordListProgram e).run (v, x) = wordList e x.1 x.2.1 x.2.2.2.2.1 v := by
  unfold wordListProgram wordList
  rw [listPrograms_run, List.map_map, List.ofFn_eq_map]
  refine List.map_congr_left fun ν _ => ?_
  simp [List.getD_eq_getElem?_getD]

/-- The label block read at a vertex. -/
def labelChunkProgram (e q : ℕ) : Program (ℕ × IndexContext) (List Bool) indexVertexBits (L_prefixSumsIndexProgram B_prefixSumsIndexProgram) :=
  (chunkProgram (q + 1)).comp (((firstIndexFramedList N_prefixSumsIndexProgram).comp (ixVP.fanout ixOCP)).fanout
    ((dropVariableFramedList B_prefixSumsIndexProgram).comp ((multiplication.comp
        ((constant indexVertexBits N_prefixSumsIndexProgram e).fanout ixNP)).fanout ixUP)))

theorem labelChunkProgram_run (e q : ℕ) (v : ℕ) (x : IndexContext) :
    (labelChunkProgram e q).run (v, x) = labelChunk e q x.1 x.2.2.1 x.2.2.2.2.1 v := by
  simp [labelChunkProgram, labelChunk]

/-- The index block read at a vertex. -/
def indexChunkProgram (e q b : ℕ) : Program (ℕ × IndexContext) (List Bool) indexVertexBits (L_prefixSumsIndexProgram B_prefixSumsIndexProgram) :=
  (chunkProgram b).comp (ixVP.fanout ((dropVariableFramedList B_prefixSumsIndexProgram).comp
    ((add.comp ((multiplication.comp ((constant indexVertexBits N_prefixSumsIndexProgram e).fanout ixNP)).fanout
      (multiplication.comp (ixNP.fanout (constant indexVertexBits N_prefixSumsIndexProgram (q + 1)))))).fanout ixUP)))

theorem indexChunkProgram_run (e q b : ℕ) (v : ℕ) (x : IndexContext) :
    (indexChunkProgram e q b).run (v, x) = indexChunk e q b x.1 x.2.2.2.2.1 v := by
  simp [indexChunkProgram, indexChunk]

/-- The endpoints at a vertex: as many as its degree. -/
def degreeMarksProgram : Program (ℕ × IndexContext) (List ℕ) indexVertexBits (L_prefixSumsIndexProgram N_prefixSumsIndexProgram) :=
  retainedFramedFilter indexVertexBits N_prefixSumsIndexProgram ixEndsP
      (eqProgram (projectSecond indexVertexBits N_prefixSumsIndexProgram) (ixVP.comp (projectFirst indexVertexBits N_prefixSumsIndexProgram)))

theorem degreeMarksProgram_run (v : ℕ) (x : IndexContext) :
    degreeMarksProgram.run (v, x) = x.2.2.2.2.2.filter fun y => decide (y = v) := by
  simp only [degreeMarksProgram, retainedFramedFilter_run, eqProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run]
  exact List.filter_congr fun y _ => decide_eq_decide.mpr Iff.rfl

variable (F : ExactFieldPresentation)


/-- The sum at a vertex over the colours of a shore agreeing with the blocks read. -/
def shoreTermProgram {n e : ℕ} (q b : ℕ) (Lb : ShoreLabels n e q) (ph : Fin n → F.K) :
    Program (ℕ × IndexContext) F.K indexVertexBits
        (valueBitEncoding F.toValueCodecPresentation) := by
  let wl := wordListProgram e
  let ch := labelChunkProgram e q
  let ich := indexChunkProgram e q b
  let term : Fin n → Program (ℕ × IndexContext) F.K indexVertexBits
      (valueBitEncoding F.toValueCodecPresentation) := fun x =>
    let c1 := (equalFramedLists B_prefixSumsIndexProgram).comp (wl.fanout
        (constant indexVertexBits (L_prefixSumsIndexProgram B_prefixSumsIndexProgram) (List.ofFn (Lb.word x))))
    let c2 := (equalFramedLists B_prefixSumsIndexProgram).comp (ch.fanout
        (constant indexVertexBits (L_prefixSumsIndexProgram B_prefixSumsIndexProgram) (digits (q + 1) (Lb.label x))))
    let c3 := (equalFramedLists B_prefixSumsIndexProgram).comp (((takeFramedList B_prefixSumsIndexProgram).comp
        (((lengthFramedList B_prefixSumsIndexProgram).comp ich).fanout
      (constant indexVertexBits (L_prefixSumsIndexProgram B_prefixSumsIndexProgram) (digits b (Lb.index x))))).fanout ich)
    let pow := (bitizedFieldListProductProgram F.toValueCodecPresentation).comp
      ((mapFramedList (constant N_prefixSumsIndexProgram (valueBitEncoding F.toValueCodecPresentation) (ph x))).comp
          degreeMarksProgram)
    (selectByBool (valueBitEncoding F.toValueCodecPresentation)).comp
        ((andProgram (andProgram c1 c2) c3).fanout
        (pow.fanout (constant indexVertexBits (valueBitEncoding F.toValueCodecPresentation) 0)))
  exact (bitizedFieldListSumProgram F.toValueCodecPresentation).comp
    (listPrograms ((List.finRange n).map term))

theorem shoreTermProgram_run {n e : ℕ} (q b : ℕ) (Lb : ShoreLabels n e q) (ph : Fin n → F.K)
    (v : ℕ) (x : IndexContext) :
    (shoreTermProgram F q b Lb ph).run (v, x) =
      shoreTerm Lb ph b (wordList e x.1 x.2.1 x.2.2.2.2.1 v)
          (labelChunk e q x.1 x.2.2.1 x.2.2.2.2.1 v)
        (indexChunk e q b x.1 x.2.2.2.2.1 v) (x.2.2.2.2.2.filter fun y => decide
            (y = v)).length := by
  unfold shoreTermProgram shoreTerm
  simp only [Program.comp_run, bitizedFieldListSumProgram_run, listPrograms_run, List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, Program.comp_run, Program.fanout_run, selectByBool_run,
      andProgram_run,
    equalFramedLists_run, constant_run, takeFramedList_run, lengthFramedList_run,
    bitizedFieldListProductProgram_run, mapFramedList_run, wordListProgram_run,
    labelChunkProgram_run, indexChunkProgram_run, degreeMarksProgram_run, agrees]
  refine ite_congr_iff Iff.rfl (fun _ => ?_) (fun _ => rfl)
  change ((List.filter _ _).map fun _ => ph c).prod = _
  rw [List.map_const', List.prod_replicate]

end Vertex

variable {F : ExactFieldPresentation} {l r l' r' e q : ℕ} {A : Fin l → Fin r → F.K}
  {D : TwinPhaseCompletionData F l' r' q q} (S : SortedLiftData F A D e)


/-- The term of a flat vertex. -/
def vertexTermProgram : Program (ℕ × IndexContext) F.K indexVertexBits
    ((valueBitEncoding F.toValueCodecPresentation)) :=
  (selectByBool ((valueBitEncoding F.toValueCodecPresentation))).comp ((ltProgram ixVP ixNLP).fanout
    ((shoreTermProgram F q (l + r + 1) S.left S.leftPhase).fanout
      (shoreTermProgram F q (l + r + 1) S.right S.rightPhase)))

set_option backward.isDefEq.respectTransparency false in
theorem vertexTermProgram_run (v : ℕ) (x : IndexContext) :
    (vertexTermProgram S).run (v, x) =
      vertexTerm S x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 v := by
  simp only [vertexTermProgram, Program.comp_run, Program.fanout_run, selectByBool_run,
      ltProgram_run,
    shoreTermProgram_run, vertexTerm, projectFirst_run, projectSecond_run]
  by_cases h : v < x.2.2.2.1 <;> simp [h]

/-! ### The edges -/

/-- The keys that a vertex may read: word bits and a label block of at most `q + 1` digits. -/
def keyDomain (e q : ℕ) : List (List Bool × List Bool) :=
  List.product (allBits e) ((List.range (q + 2)).flatMap allBits)

theorem mem_keyDomain (u : List Bool) (oW oC : List ℕ) (N v : ℕ) :
    (wordList e u oW N v, labelChunk e q u oC N v) ∈ keyDomain e q := by
  refine List.mem_product.mpr ⟨mem_allBits _ _ (by simp [wordList]), ?_⟩
  refine List.mem_flatMap.mpr ⟨(labelChunk e q u oC N v).length, List.mem_range.mpr ?_,
    mem_allBits _ _ rfl⟩
  have : (labelChunk e q u oC N v).length ≤ q + 1 := by
    unfold labelChunk chunkOf
    exact List.length_take_le _ _
  omega

abbrev PrefixSumsIndexProgram.KE := P_prefixSumsIndexProgram (L_prefixSumsIndexProgram B_prefixSumsIndexProgram) (L_prefixSumsIndexProgram B_prefixSumsIndexProgram)
open PrefixSumsIndexProgram
/-- The encoding of an edge with the context. -/
abbrev indexEdgeBits : BitEncoding ((ℕ × ℕ) × IndexContext) := P_prefixSumsIndexProgram (P_prefixSumsIndexProgram N_prefixSumsIndexProgram N_prefixSumsIndexProgram) indexContextBits

/-- The key read at a vertex. -/
def keyProgram (e q : ℕ) : Program (ℕ × IndexContext) (List Bool × List Bool) indexVertexBits KE :=
  (wordListProgram e).fanout (labelChunkProgram e q)

/-- The term of a flat edge: the label factor of the keys read at its ends, from a fixed table. -/
def edgeTermProgram (c₀ : Fin q) : Program ((ℕ × ℕ) × IndexContext) F.K indexEdgeBits
    ((valueBitEncoding F.toValueCodecPresentation)) :=
  let x := projectSecond (P_prefixSumsIndexProgram N_prefixSumsIndexProgram N_prefixSumsIndexProgram) indexContextBits
  let pa := ((projectFirst N_prefixSumsIndexProgram N_prefixSumsIndexProgram).comp (projectFirst (P_prefixSumsIndexProgram N_prefixSumsIndexProgram N_prefixSumsIndexProgram) indexContextBits)).fanout x
  let pb := ((projectSecond N_prefixSumsIndexProgram N_prefixSumsIndexProgram).comp (projectFirst (P_prefixSumsIndexProgram N_prefixSumsIndexProgram N_prefixSumsIndexProgram) indexContextBits)).fanout x
  (fixedFiniteValueTableProgram (P_prefixSumsIndexProgram KE KE) ((valueBitEncoding F.toValueCodecPresentation))
      (List.product (keyDomain e q) (keyDomain e q))
    (fun k => keyFactor S (keyOf c₀ k.1.1 k.1.2) (keyOf c₀ k.2.1 k.2.2)) 0).comp
    (((keyProgram e q).comp pa).fanout ((keyProgram e q).comp pb))

set_option backward.isDefEq.respectTransparency false in
theorem edgeTermProgram_run (c₀ : Fin q) (p : ℕ × ℕ) (x : IndexContext) :
    (edgeTermProgram S c₀).run (p, x) = edgeTerm S c₀ x.1 x.2.1 x.2.2.1 x.2.2.2.2.1 p := by
  simp only [edgeTermProgram, Program.comp_run, Program.fanout_run, keyProgram, projectFirst_run,
    projectSecond_run, wordListProgram_run, labelChunkProgram_run]
  exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _
    (List.mem_product.mpr ⟨mem_keyDomain _ _ _ _ _, mem_keyDomain _ _ _ _ _⟩)

/-! ### The program -/


/-- The context of the index stage, from the plane input and the node. -/
def indexContextProgram : Program (PlaneInput × List Bool) IndexContext
    (prodBitEncoding SymPlGH.TwoSorted.publicInputBits pathBits) indexContextBits := by
  let g := projectFirst SymPlGH.TwoSorted.publicInputBits (L_prefixSumsIndexProgram B_prefixSumsIndexProgram)
  let u := projectSecond SymPlGH.TwoSorted.publicInputBits (L_prefixSumsIndexProgram B_prefixSumsIndexProgram)
  let num := graphNumericProgram.comp (flatPlaneProgram.comp g)
  let n := unaryToBinary.comp ((projectFirst unaryNatBitEncoding (L_prefixSumsIndexProgram (P_prefixSumsIndexProgram N_prefixSumsIndexProgram N_prefixSumsIndexProgram))).comp num)
  let nl := unaryToBinary.comp (GraphCode.leftCountProgram.comp
      (PlaneInput.publicToNumericProgram.comp g))
  let edges := (projectSecond unaryNatBitEncoding (L_prefixSumsIndexProgram (P_prefixSumsIndexProgram N_prefixSumsIndexProgram N_prefixSumsIndexProgram))).comp num
  let ends := (flattenFramedList N_prefixSumsIndexProgram).comp ((mapFramedList
    (listPrograms [projectFirst N_prefixSumsIndexProgram N_prefixSumsIndexProgram, projectSecond N_prefixSumsIndexProgram N_prefixSumsIndexProgram])).comp edges)
  exact u.fanout ((orderWProgram.comp g).fanout ((orderCProgram.comp g).fanout
    (nl.fanout (n.fanout ends))))

theorem indexContextProgram_run (g : PlaneInput) (u : List Bool) :
    indexContextProgram.run (g, u) = (u, (orderW g, (orderC g, (g.val.leftVertices,
      (g.val.leftVertices + g.val.rightVertices, endsOf (flatCode g.val).edges))))) := by
  simp only [indexContextProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, orderWProgram_run, orderCProgram_run, unaryToBinary_run,
    GraphCode.leftCountProgram_run, flatPlaneProgram_run, graphNumericProgram_run,
    flattenFramedList_run, mapFramedList_run]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
  simp only [endsOf, List.flatMap, flatPlane, List.map_map]
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- **The index stage as a program** (for Lemma 49.4, the index stage): on a plane input and a
node, the product over the flat edges of the label factors of the keys read at their ends, times
one sum per vertex over the colours of its shore agreeing with the node. -/
def indexProgram (c₀ : Fin q) :
    Program (PlaneInput × List Bool) F.K (prodBitEncoding SymPlGH.TwoSorted.publicInputBits
        pathBits) ((valueBitEncoding F.toValueCodecPresentation)) := by
  let x := indexContextProgram
  let g := projectFirst SymPlGH.TwoSorted.publicInputBits (L_prefixSumsIndexProgram B_prefixSumsIndexProgram)
  let num := graphNumericProgram.comp (flatPlaneProgram.comp g)
  let edges := (projectSecond unaryNatBitEncoding (L_prefixSumsIndexProgram (P_prefixSumsIndexProgram N_prefixSumsIndexProgram N_prefixSumsIndexProgram))).comp num
  let vertices := unaryRange.comp ((projectFirst unaryNatBitEncoding (L_prefixSumsIndexProgram (P_prefixSumsIndexProgram N_prefixSumsIndexProgram N_prefixSumsIndexProgram))).comp num)
  let eprod := (bitizedFieldListProductProgram F.toValueCodecPresentation).comp
    ((mapFramedList (edgeTermProgram S c₀)).comp
      ((attachRetainedToFramedList (P_prefixSumsIndexProgram N_prefixSumsIndexProgram N_prefixSumsIndexProgram) indexContextBits).comp (edges.fanout x)))
  let vprod := (bitizedFieldListProductProgram F.toValueCodecPresentation).comp
    ((mapFramedList (vertexTermProgram S)).comp
      ((attachRetainedToFramedList N_prefixSumsIndexProgram indexContextBits).comp (vertices.fanout x)))
  exact ((bitizedFieldMultiplicationProgram F.toValueCodecPresentation).comp
    (eprod.fanout vprod)).transport (fun z => indexValue S z.1 (e := e) c₀ z.2) (by
      rintro ⟨g, u⟩
      rw [indexValue_eq_indexList]
      simp +zetaDelta only [Program.comp_run, Program.fanout_run,
          bitizedFieldMultiplicationProgram_run,
        bitizedFieldListProductProgram_run, mapFramedList_run, attachRetainedToFramedList_run,
        indexContextProgram_run, projectFirst_run, projectSecond_run, flatPlaneProgram_run,
        graphNumericProgram_run, unaryRange_run, List.map_map]
      unfold indexList
      congr 2
      · exact List.map_congr_left fun p _ => edgeTermProgram_run S c₀ p _
      · exact List.map_congr_left fun v _ => vertexTermProgram_run S v _)

/-- **The run of the index program** is the closed form of the index stage. -/
theorem indexProgram_run (c₀ : Fin q) (g : PlaneInput) (u : List Bool) :
    (indexProgram S c₀).run (g, u) = indexValue S g (e := e) c₀ u := rfl

end SymPlGH.Paper.RealHadamard
