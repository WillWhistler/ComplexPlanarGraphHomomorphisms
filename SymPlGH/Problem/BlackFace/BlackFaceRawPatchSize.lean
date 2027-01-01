module

public import SymPlGH.Problem.BlackFace.BlackFaceRawPatchStep
public import SymPlGH.Diagram.RawGlueFoldSize
public import SymPlGH.Diagram.RawSize

/-!
# Size bounds for the raw face comb

Each product step adds four flags and at most one free circle.
The three ordered ports of a product are included in the bound.
All numeric entries remain bounded by the corresponding table sizes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget

/-- Exact flag growth in the literal open product comb. -/
theorem blackFaceOpenHostPatch_flagCount {K : Type} {d : ℕ}
    (product : (Fin 3 → Domain d) → K) (n : ℕ) :
    (blackFaceOpenHostPatch product n).shape.flag_count = 4*n+2 := by
  induction n with
  | zero => rfl
  | succ n prior =>
    have step := congrArg RawShapeCode.flag_count (blackFaceOpenHostPatch_raw_succ product n)
    simp only [rawFaceCombJoinProgram_run,RawShapeCode.gluePair_flagCount,
      RawShapeCode.disjointUnion_flagCount,RawShapeCode.ofShapeCode_flagCount,prior] at step
    change _ = 6 + (4*n+2) - 2 at step
    omega

/-- The open host patch with `n` steps has at most `n` circles. -/
theorem blackFaceOpenHostPatch_circles_le {K : Type} {d : ℕ}
    (product : (Fin 3 → Domain d) → K) (n : ℕ) :
    (blackFaceOpenHostPatch product n).shape.circles ≤ n := by
  induction n with
  | zero => rfl
  | succ n prior =>
    let cell := RawShapeCode.ofShapeCode (corolla d 3 product).shape
    let tail := RawShapeCode.ofShapeCode (blackFaceOpenHostPatch product n).shape
    have step := congrArg RawShapeCode.circles (blackFaceOpenHostPatch_raw_succ product n)
    simp only [rawFaceCombJoinProgram_run] at step
    have growth := RawShapeCode.gluePair_circles_le (cell.disjointUnion tail) 2 3
    change _ = ((cell.disjointUnion tail).gluePair 2 3).circles at step
    rw [← step,RawShapeCode.disjointUnion_circles] at growth
    change (blackFaceOpenHostPatch product (n+1)).shape.circles ≤
      0 + (blackFaceOpenHostPatch product n).shape.circles + 1 at growth
    omega

private theorem rawShape_numericEntry_le (shape : ShapeCode) (row : List ℕ)
    (member : row ∈ (RawShapeCode.ofShapeCode shape).serialise) (x : ℕ) (entry : x ∈ row) :
    x ≤ 2 * (shape.itemCount + 1) := by
  have arityBound (v : Fin shape.vertexCount) : shape.arity v ≤ shape.portCount := by
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  simp only [RawShapeCode.serialise,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | portRow
  · simp only [List.mem_singleton] at entry
    subst x
    simp only [RawShapeCode.ofShapeCode,ShapeCode.itemCount]
    omega
  · simp only [List.mem_singleton] at entry
    subst x
    simp only [RawShapeCode.ofShapeCode,ShapeCode.itemCount]
    omega
  · simp only [List.mem_singleton] at entry
    subst x
    simp only [RawShapeCode.ofShapeCode,ShapeCode.itemCount]
    omega
  · simp only [List.mem_singleton] at entry
    subst x
    simp only [RawShapeCode.ofShapeCode,ShapeCode.itemCount]
    omega
  · change x ∈ (List.ofFn shape.attach).map RawShapeCode.attachmentCode at entry
    obtain ⟨tag,_,rfl⟩ := List.mem_map.mp entry
    cases tag with
    | inl v => simp only [RawShapeCode.attachmentCode,ShapeCode.itemCount]; have := v.isLt; omega
    | inr b => simp only [RawShapeCode.attachmentCode,ShapeCode.itemCount]; have := b.isLt; omega
  · change x ∈ (List.ofFn shape.pairing).map Fin.val at entry
    obtain ⟨flag,_,rfl⟩ := List.mem_map.mp entry
    have := flag.isLt
    simp only [ShapeCode.itemCount]
    omega
  · change x ∈ List.ofFn shape.arity at entry
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp entry
    have := arityBound v
    simp only [ShapeCode.itemCount]
    omega
  · change x ∈ (List.ofFn shape.boundaryFlag).map Fin.val at entry
    obtain ⟨flag,_,rfl⟩ := List.mem_map.mp entry
    have := flag.isLt
    simp only [ShapeCode.itemCount]
    omega
  · change row ∈ List.ofFn (fun v => (List.ofFn (shape.portFlag v)).map Fin.val) at portRow
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp portRow
    obtain ⟨flag,_,rfl⟩ := List.mem_map.mp entry
    have := flag.isLt
    simp only [ShapeCode.itemCount]
    omega

private theorem rawShape_size_le (shape : ShapeCode) :
    RawShapeCode.bitEncoding.size (RawShapeCode.ofShapeCode shape) ≤ 1000 * (shape.itemCount + 1)^3 := by
  let raw := RawShapeCode.ofShapeCode shape
  let budget := shape.itemCount+1
  have positive : 1 ≤ budget := by dsimp [budget]; omega
  have items : raw.itemCount = 4 + 2*shape.flag_count + shape.vertexCount + shape.boundaryCount + shape.portCount := by
    simp [raw,RawShapeCode.itemCount,RawShapeCode.ofShapeCode,ShapeCode.portCount,List.map_ofFn,Fin.sum_ofFn]
    omega
  have itemBound : raw.itemCount ≤ 5*budget := by
    rw [items]
    dsimp only [budget,ShapeCode.itemCount]
    omega
  have rowBound : raw.serialise.length ≤ 8*budget := by
    simp only [raw,RawShapeCode.serialise,List.length_append,List.length_cons,List.length_nil,
      RawShapeCode.ofShapeCode,List.length_ofFn,budget,ShapeCode.itemCount]
    omega
  have lengths (row : List ℕ) (member : row ∈ raw.serialise) (x : ℕ) (entry : x ∈ row) :
      natBitEncoding.size x ≤ 2*budget := by
    rw [natBitEncoding_size_eq_natSize]
    have bounded := rawShape_numericEntry_le shape row member x entry
    exact (natSize_le_self x).trans (by omega)
  have one : 1 ≤ budget^2 := by nlinarith
  have inner : 2 * (raw.itemCount * (2*budget + 1) + 1) + 1 ≤ 33*budget^2 := by
    have mul : raw.itemCount * (2*budget+1) ≤ (5*budget) * (3*budget) := Nat.mul_le_mul itemBound (by omega)
    nlinarith
  have outer : raw.serialise.length * (2 * (raw.itemCount * (2*budget + 1) + 1) + 1) ≤
      (8*budget) * (33*budget^2) := by gcongr
  have three : 1 ≤ budget^3 := Nat.one_le_pow 3 budget (by omega)
  calc
    _ ≤ 2 * (raw.serialise.length * (2 * (raw.itemCount * (2*budget+1) + 1) + 1) + 1) :=
      raw.bitEncoding_size_le_of_entryBound _ lengths
    _ ≤ 1000 * budget^3 := by nlinarith

/-- A single cubic bound applies to every prefix of a product comb. -/
theorem blackFaceOpenHostPatch_bitSize {K : Type} {d : ℕ}
    (product : (Fin 3 → Domain d) → K) (n : ℕ) :
    RawShapeCode.bitEncoding.size (RawShapeCode.ofShapeCode (blackFaceOpenHostPatch product n).shape) ≤
      1000000 * (n+1)^3 := by
  let comb := blackFaceOpenHostPatch product n
  have flags : comb.shape.flag_count = 4*n+2 := blackFaceOpenHostPatch_flagCount product n
  have vertices : comb.shape.vertexCount = n := blackFaceOpenHostPatch_couponCount product n
  have circles : comb.shape.circles ≤ n := blackFaceOpenHostPatch_circles_le product n
  have boundary : comb.shape.boundaryCount = n+2 := comb.boundaryCount_eq
  have ports := comb.shape.portCount_add_boundaryCount_eq_flagCount comb.wellFormed
  have budget : comb.shape.itemCount+1 ≤ 10*(n+1) := by
    unfold ShapeCode.itemCount
    omega
  calc
    _ ≤ 1000 * (comb.shape.itemCount+1)^3 := rawShape_size_le comb.shape
    _ ≤ 1000 * (10*(n+1))^3 := by gcongr
    _ = _ := by ring

end SymPlGH.Record
