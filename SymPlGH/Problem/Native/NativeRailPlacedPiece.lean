module

public import SymPlGH.Problem.Native.NativeRailRows

/-!
# Address an actual marked piece

The source begins with the piece's own fielded graph and a final
vertex address on each shore. Its public record supplies every old
edge occurrence and every original mark word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPiece

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_nativeRailPlacedPiece := natBitEncoding
abbrev Ns_nativeRailPlacedPiece := listBitEncoding N_nativeRailPlacedPiece
abbrev M_nativeRailPlacedPiece := listBitEncoding Ns_nativeRailPlacedPiece
abbrev Addr_nativeRailPlacedPiece := prodBitEncoding Ns_nativeRailPlacedPiece Ns_nativeRailPlacedPiece

variable {l r : ℕ} (P : Presentation l r)

/-- The rail piece of a fielded input with addresses. -/
def ofFielded (input : (List ℕ × List ℕ) × FieldedInput P) : NativeRailPiece :=
  (input.1,input.2.graph.val,input.2.publicRecord.2)

/-- Costed extraction of the actual residue piece at its supplied
rail address words. -/
def ofFieldedProgram : Program ((List ℕ × List ℕ) × FieldedInput P) NativeRailPiece
    (prodBitEncoding Addr_nativeRailPlacedPiece (fieldedInputBits P)) nativeRailPieceBits :=
  (((PlaneInput.publicToNumericProgram.mapFirst (prodBitEncoding M_nativeRailPlacedPiece M_nativeRailPlacedPiece)).comp
    (fieldedCanonicalRecordProgram P)).mapSecond Addr_nativeRailPlacedPiece).transport (ofFielded P) (by
      intro source
      let record := (fieldedCanonicalRecordProgram P).run source.2
      change (source.1,record.1.val,record.2) = _
      exact congrArg (fun data : PlaneInput × (MarkRows × MarkRows) => (source.1,data.1.val,data.2))
        (fieldedCanonicalRecordProgram_run P source.2))

/-- The placed piece program computes the placed piece of a fielded input with its addresses. -/
@[simp] theorem ofFieldedProgram_run (input : (List ℕ × List ℕ) × FieldedInput P) :
    (ofFieldedProgram P).run input = ofFielded P input := rfl

variable (input : FieldedInput P)
variable (left : Fin input.graph.val.leftVertices → ℕ) (right : Fin input.graph.val.rightVertices → ℕ)

abbrev addressed :=
  ofFielded P ((List.ofFn left,List.ofFn right),input)

private theorem read_ofFn {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    (List.ofFn f)[i.val]?.getD 0 = f i := by
  rw [List.getElem?_ofFn,dite_eq_left i.isLt]
  rfl

/-- The occurrence at a local edge has exactly its two named
global endpoints. Parallel copies are untouched in the list. -/
theorem edgeRows_ofFielded :
    (addressed P input left right).edgeRows =
      List.ofFn (fun e : Fin input.graph.val.edges.length =>
        let valid := Classical.choose input.graph.property
        (left ⟨(input.graph.val.edges.get e).1,(valid e).1⟩,
         right ⟨(input.graph.val.edges.get e).2,(valid e).2⟩)) := by
  let valid := Classical.choose input.graph.property
  unfold edgeRows
  change (input.graph.val.edges.map fun e => ((List.ofFn left)[e.1]?.getD 0,(List.ofFn right)[e.2]?.getD 0)) = _
  apply List.ext_getElem (by simp only [List.length_map,List.length_ofFn])
  intro i hi hj
  simp only [List.getElem_map,List.getElem_ofFn]
  have inside : i < input.graph.val.edges.length := by simpa only [List.length_map] using hi
  exact congrArg₂ Prod.mk
    (read_ofFn left ⟨input.graph.val.edges[i].1,(valid ⟨i,inside⟩).1⟩)
    (read_ofFn right ⟨input.graph.val.edges[i].2,(valid ⟨i,inside⟩).2⟩)

private theorem markAddresses_ofFn {n : ℕ} (a : Fin n → ℕ) (word : Fin n → List ℕ) :
    markAddresses (List.ofFn a) (List.ofFn word) = List.ofFn (fun i => (a i,word i)) := by
  rw [markAddresses_eq_zip _ _ (by simp only [List.length_ofFn])]
  apply List.ext_getElem (by simp only [List.length_zip,List.length_ofFn,min_self])
  intro i hi hj
  simp only [List.getElem_zip,List.getElem_ofFn]

/-- The left mark addresses of an addressed fielded piece list, for each left vertex `i`, its
    address together with the numbers of its left marks. -/
theorem markAddresses_left_ofFielded :
    markAddresses (addressed P input left right).1.1 (addressed P input left right).2.2.1 =
      List.ofFn (fun i => (left i,(input.leftMarks i).map Fin.val)) :=
  markAddresses_ofFn left (fun i => (input.leftMarks i).map Fin.val)

/-- The right mark addresses of an addressed fielded piece list, for each right vertex `i`, its
    address together with the numbers of its right marks. -/
theorem markAddresses_right_ofFielded :
    markAddresses (addressed P input left right).1.2 (addressed P input left right).2.2.2 =
      List.ofFn (fun i => (right i,(input.rightMarks i).map Fin.val)) :=
  markAddresses_ofFn right (fun i => (input.rightMarks i).map Fin.val)

end SymPlGH.TwoSorted.NativeRailPiece
