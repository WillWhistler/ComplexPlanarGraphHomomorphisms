module

public import SymPlGH.Even.Direct.Cut.CutSysPrograms4

/-!
# The pieces across the ribbons as programs

Lemma 14.23 (the interval calculation from numbers). After the pass over the vertices (`vrecsProgram`) the
kinds, numbers and offsets of the vertices and the runs of their ports are tables (`vrecs_getD`), and the pieces across
the ribbon of a port are computed from them (`ribbonP`, `ribbonProgram_run`): the vertex of the other end of the ribbon by a
search over the ports (`portVertexProgram`), the runs of the partners read backwards, the read intervals, the pairing,
normalized, cut and refined, and the codes from the end bits read off the table of the vertices and the prefixes at the
caps of the ribbons (`bitT`, `capPrefixCP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands SymPlGH.Evaluation.Odd.Record
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB WPB MSB tableB ifProgram ifProgram_run optCase optCase_run CPB cPsB mkCP
  mkCP_run cpD cpI cpL cpR cpD_run cpI_run cpL_run cpR_run cutAllIvProgram cutAllIvProgram_run refineAllProgram refineAllProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run sumNP sumNP_run
  enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run filterWithProgram filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run leP leP_run)
open SymPlGH.Record.Direct.JoinProg (runB PieceB normalizeProgram normalizeProgram_run pairRunsProgram
  pairRunsProgram_run)

/-! ## Enumerations -/

/-- Pairing entries with their indices is a map over the range of the length. -/
theorem mapIdx_pair_eq_range {α : Type} (l : List α) (d : α) :
    (l.mapIdx fun k a => (k, a)) = (List.range l.length).map fun k => (k, l.getD k d) :=
  List.ext_getElem (by simp) fun i h1 h2 => by
    simp only [List.length_mapIdx] at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-! ## The table of the vertices -/

section Recs

variable (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
  (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB)) (listBitEncoding PieceB))
  (listOneP : Program ℕ Bool NB BB)

/-- The data with the table of the vertices. -/
abbrev SC := List VRec × SB
/-- The encoding of the data with the table of the vertices. -/
abbrev SCB : BitEncoding SC := prodBitEncoding (listBitEncoding vRecB) sBB

/-- **The table of the vertices**, with the data. -/
def vrecsProgram : Program SB SC sBB SCB :=
  let y : Program SB SB sBB sBB := Program.identity _
  (mapWithProgram (enumProgram (xVerts (sndK y))) ((vrecProgram railP piecesP listOneP).comp
    ((entProgram (prodBitEncoding NB macroVertexBits)).fanout (inProgram y)))).fanout y

/-- Running the vertex records program returns the records of all vertices. -/
theorem vrecsProgram_run {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
    (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = listOne l) (x : CSIn) :
    (vrecsProgram railP piecesP listOneP).run ((sizesC railP.run x.1, (cntsS railP.run x.1, lensS x.1)), x) =
      ((List.range x.1.1.2.2.length).map (vrecC railP.run x.1 TP x.2.1 x.2.2.1),
        ((sizesC railP.run x.1, (cntsS railP.run x.1, lensS x.1)), x)) := by
  simp only [vrecsProgram, Program.fanout_run, mapWithProgram_run, enumProgram_run, Program.comp_run, entProgram_run, inProgram_run,
    Program.identity_run, sndK_run, xVerts_run]
  congr 1
  rw [mapIdx_pair_eq_range _ (.inl 0, []), List.map_map]
  refine List.map_congr_left fun v _ => ?_
  exact vrecProgram_run railP piecesP listOneP TP hrail hP hL x v

end Recs

section Facts

variable {rail : Letter → Bool} {p : MacroState} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
  {TP : TablePieces listOne tsrc} {lt : LTT} {voff : List (ℕ × ℕ)}

/-- The default data of a vertex. -/
def dVRec : VRec := ((false, 0, 0), ([], ([], ([], []))))

/-- The record read at a vertex index is the record of that vertex. -/
theorem vrecs_getD {v : ℕ} (hv : v < p.1.2.2.length) :
    ((List.range p.1.2.2.length).map (vrecC rail p TP lt voff)).getD v dVRec = vrecC rail p TP lt voff v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
  rfl

/-- The runs of a vertex record at a port are the port runs. -/
theorem vrecC_runs (v k : ℕ) (hk : k < (vertexAt p v).2.length) :
    (vrecC rail p TP lt voff v).2.1.getD k [] = portRunsC rail p v k := by
  unfold vrecC
  cases (vertexAt p v).1 <;>
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]

/-- **The end bit at a coordinate from the kind, the number and the offset of the vertex.** -/
def bitT (t : Bool × ℕ × ℕ) (y : ℕ) : Bool := if t.1 then decide (t.2.1 ≤ y - t.2.2) else true

/-- The bit of a vertex record at a coordinate is the bit of the vertex there. -/
theorem vrecC_bit (v y : ℕ) : bitT (vrecC rail p TP lt voff v).1 y = bitAtC rail p v y := by
  unfold vrecC bitAtC bitT
  cases (vertexAt p v).1 <;> rfl

/-- The block bounds of the vertex records are the block bounds of the state. -/
theorem vrecs_blockBounds :
    ((List.range p.1.2.2.length).map (vrecC rail p TP lt voff)).flatMap (fun d => d.2.2.2.2) = blockBoundsC rail p := by
  unfold blockBoundsC
  rw [List.flatMap_map]
  refine List.flatMap_congr fun v _ => ?_
  unfold vrecC
  cases (vertexAt p v).1 <;> rfl

/-- The joins of the vertex records are the owner joins of the vertices. -/
theorem vrecs_joins :
    ((List.range p.1.2.2.length).map (vrecC rail p TP lt voff)).flatMap (fun d => d.2.2.1) =
      (List.range p.1.2.2.length).flatMap (ownerJoinsC rail p TP lt voff) := by
  rw [List.flatMap_map]
  refine List.flatMap_congr fun v _ => ?_
  unfold vrecC ownerJoinsC
  cases (vertexAt p v).1 <;> rfl

/-- The swaps of the vertex records are the swap pieces of the state. -/
theorem vrecs_swaps :
    ((List.range p.1.2.2.length).map (vrecC rail p TP lt voff)).flatMap (fun d => d.2.2.2.1) = swapPiecesC rail p := by
  unfold swapPiecesC
  rw [List.flatMap_map]
  refine List.flatMap_congr fun v _ => ?_
  unfold vrecC swapAtC
  cases (vertexAt p v).1 <;> rfl

end Facts

/-! ## The vertex at the other end of a ribbon -/

section PortVertex

variable {I : Type} {eI : BitEncoding I}

/-- **The vertex and the index of a port**, the first port equal to it, as a program (`portVertex`). -/
def portVertexProgram (verts : Program I (List MacroVertex) eI (listBitEncoding macroVertexBits))
    (q : Program I (ℕ × Bool) eI PB) : Program I (Option (ℕ × ℕ)) eI (optionBitEncoding (prodBitEncoding NB NB)) :=
  let eV := prodBitEncoding (prodBitEncoding NB macroVertexBits) eI
  let vv : Program _ (ℕ × MacroVertex) eV _ := entProgram _
  let eK := prodBitEncoding (prodBitEncoding NB PB) eV
  let kq : Program _ (ℕ × (ℕ × Bool)) eK _ := entProgram _
  (selectOptionalFramedList (prodBitEncoding NB NB)).comp ((natProgram 0).fanout (flatMapWithProgram (enumProgram verts)
    (mapWithProgram (filterWithProgram (enumProgram (sndK (sndK vv))) (portEqProgram (sndK kq) (inProgram (inProgram q))))
      ((fstK (inProgram vv)).fanout (fstK kq)))))

/-- Under `hv`, running the program `portVertexProgram verts q` on `i` returns `portVertex p (q.run i)`. -/
theorem portVertexProgram_run (verts : Program I (List MacroVertex) eI (listBitEncoding macroVertexBits))
    (q : Program I (ℕ × Bool) eI PB) (p : MacroState) (i : I) (hv : verts.run i = p.1.2.2) :
    (portVertexProgram verts q).run i = portVertex p (q.run i) := by
  simp only [portVertexProgram, Program.comp_run, Program.fanout_run, natProgram_run, selectOptionalFramedList_run,
    flatMapWithProgram_run, enumProgram_run, mapWithProgram_run, filterWithProgram_run, portEqProgram_run, sndK_run, fstK_run, entProgram_run, inProgram_run,
    ← List.head?_eq_getElem?, hv]
  unfold portVertex
  congr 1
  rw [mapIdx_pair_eq_range _ (.inl 0, []), List.flatMap_map]
  refine List.flatMap_congr fun v hv' => ?_
  have hva : p.1.2.2.getD v (.inl 0, []) = vertexAt p v := rfl
  simp only [hva]
  rw [mapIdx_pair_eq_range _ (0, false), List.filter_map, List.map_map]
  rfl

end PortVertex

end SymPlGH.Record.Direct.CutGraph
