module

public import SymPlGH.Problem.BlackFace.BlackFaceWireChart
public import SymPlGH.Problem.BlackFace.BlackFaceExteriorContourCoverage

/-!
# The public checker's exact raw flag numbers

The left arms use the first signed roster, the right arms use the
second copy, and the spokes are indexed by the original edges.
The selected face and unopened contours together pay exactly for
that spoke roster.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Diagram
open SymPlGH.TwoSorted PlanarHom.RadialPotts.Assembly

variable (input : PlaneInput)
abbrev BlackFaceRawFlagIndex.map := publicBlockFaceMap input
open BlackFaceRawFlagIndex
abbrev BlackFaceRawFlagIndex.count := (publicNegativeRoster input).length
abbrev BlackFaceRawFlagIndex.wireCount := 2*count input + input.val.edges.length
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)

/-- The actual checkerboard wire index in the original signed
and black occurrence rosters. -/
def publicCheckerboardWireNumber : PublicCheckerboardWire input success ≃ Fin (wireCount input) :=
  (Equiv.sumCongr
    (((publicNegativeEdgeRank input success).prodCongr (Equiv.refl Bool)).trans
      (Equiv.trans
        { toFun := fun (rank,left) => if left then .inl rank else .inr rank
          invFun := fun r => r.elim (fun i => (i,true)) (fun i => (i,false))
          left_inv := by rintro ⟨rank,left⟩; cases left <;> rfl
          right_inv := by rintro (rank | rank) <;> rfl }
        finSumFinEquiv))
    (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by
      change count input + count input + input.val.edges.length =
        2*count input + input.val.edges.length
      omega)))

/-- The arm of a negative edge on the left has wire number the rank of the edge; on the right, the
    count plus that rank. -/
@[simp] theorem publicCheckerboardWireNumber_arm (e : PublicNegativeEdge input success) (left : Bool) :
    (publicCheckerboardWireNumber input success (.inl (e,left))).val =
      if left then (publicNegativeEdgeRank input success e).val else
        count input + (publicNegativeEdgeRank input success e).val := by
  cases left <;> rfl

/-- The spoke of edge `e` has wire number `2 * count + e`. -/
@[simp] theorem publicCheckerboardWireNumber_spoke (e : Fin input.val.edges.length) :
    (publicCheckerboardWireNumber input success (.inr e)).val = 2*count input + e.val := by
  change count input + count input + e.val = _
  omega

/-- Number the plane skeleton's flag carrier by the exact
arithmetical public output addresses. -/
def publicCheckerboardFlagIndex : PublicCheckerboardDart input success ≃ Fin (2 * wireCount input) :=
  ((publicCheckerboardWireChart input success).symm.trans
    ((publicCheckerboardWireNumber input success).prodCongr (Equiv.refl Bool))).trans
    (dartIndexEquiv (wireCount input))

/-- The raw flag index at end `endBit` of a wire is twice the wire number plus `endBit`. -/
theorem publicCheckerboardFlagIndex_atWire (wire : PublicCheckerboardWire input success) (endBit : Bool) :
    (publicCheckerboardFlagIndex input success (publicCheckerboardWireChart input success (wire,endBit))).val =
      2 * (publicCheckerboardWireNumber input success wire).val + endBit.toNat := by
  simp only [publicCheckerboardFlagIndex,Equiv.trans_apply,Equiv.symm_apply_apply,
    Equiv.prodCongr_apply,dartIndexEquiv_val,dartIndex]
  cases endBit <;> rfl

private theorem oldPlanar : (map input).IsPlanar :=
  let original := input.toOrdinaryInput
  original.val.computedMap_isPlanar (Classical.choose original.property) (Classical.choose_spec original.property)

private abbrev oldWell := (oldPlanar input).1

private theorem flattenMap_length {A B : Type} (label : A → B) (cs : List (List A)) :
    (cs.map (List.map label)).flatten.length = cs.flatten.length := by
  induction cs with
  | nil => rfl
  | cons row tail ih => simp [ih]

private def contourSize (rows : List ℕ × List (List ℕ)) : ℕ :=
  rows.1.length + rows.2.flatten.length

private theorem contourSize_eq {A B : Type} (label : A → ℕ) (first : List A)
    (seeds : List B) (walk : B → List A) :
    contourSize (first.map label,seeds.map (fun d => (walk d).map label)) =
      (first ++ seeds.flatMap walk).length := by
  have same : seeds.map (fun d => (walk d).map label) = (seeds.map walk).map (List.map label) := by
    rw [List.map_map]
    rfl
  unfold contourSize
  rw [same, List.length_map, flattenMap_length, List.length_append, List.flatMap_def]

include success in
private theorem contour_count (seed : PublicBlackDart input) :
    contourSize (publicExteriorContoursProgram.run (input.toOrdinaryInput,seed.val.val)) =
      input.val.edges.length := by
  have data := publicExteriorContoursProgram_exact input.toOrdinaryInput (oldWell input) seed.val
  have size := congrArg contourSize data
  have counted := publicExteriorContourDarts_length input (oldWell input) success seed.val seed.property
  refine size.trans ?_
  refine (contourSize_eq Fin.val _ _ _).trans ?_
  exact counted

private theorem publicPairing_ofData (data : ExteriorNumberedData) :
    (checkerboardExteriorNumberedRowsProgram.run data).1 =
      (List.range (2*data.1.length + contourSize data.2.2)).flatMap (fun i => [2*i+1,2*i]) := by
  rcases data with ⟨negative,sites,chosen,other⟩
  have row := congrArg Prod.fst (checkerboardExteriorNumberedRowsProgram_exact negative sites chosen other)
  simpa only [contourSize,Nat.add_assoc] using row

include success in
/-- Every raw pairing row is an arithmetic flip over precisely
the same set of physical wires as the checked plane skeleton. -/
theorem publicExteriorRaw_pairing (seed : PublicBlackDart input) :
    (publicExteriorRawShapeProgram.run (input.toOrdinaryInput,seed.val.val)).pairing =
      (List.range (wireCount input)).flatMap (fun i => [2*i+1,2*i]) := by
  let data := publicExteriorNumberedDataProgram.run (input.toOrdinaryInput,seed.val.val)
  have signed : data.1 = publicNegativeRoster input := by
    change numberedCheckerboardNegativeRosterProgram.run (publicExteriorMapTablesProgram.run input.toOrdinaryInput) = _
    rw [publicExteriorMapTablesProgram_exact]
  have total : contourSize data.2.2 = input.val.edges.length := contour_count input success seed
  have read := congrArg RawShapeCode.pairing
    (publicExteriorRawShapeProgram_exact input.toOrdinaryInput seed.val.val)
  refine read.trans ?_
  simp only [exteriorRawShape]
  exact (publicPairing_ofData data).trans
    (congrArg (fun n : ℕ => (List.range n).flatMap (fun i => [2*i+1,2*i]))
      (congrArg₂ (fun (r : List ℕ) (size : ℕ) => 2 * r.length + size) signed total))

include success in
/-- The signed-spoke skeleton has the correct cardinality for the
serialized raw shape, including parallel edges. -/
theorem publicExteriorRaw_flagCount (seed : PublicBlackDart input) :
    (publicExteriorRawShapeProgram.run (input.toOrdinaryInput,seed.val.val)).flag_count = 2 * wireCount input := by
  simp only [publicExteriorRawShapeProgram_exact,exteriorRawShape]
  have pair := publicExteriorRaw_pairing input success seed
  simp only [publicExteriorRawShapeProgram_exact,exteriorRawShape] at pair
  refine (congrArg List.length pair).trans ?_
  simp [List.length_flatMap,Nat.mul_comm]

/-- The exact finite flag carrier of the emitted raw diagram. -/
def publicCheckerboardRawFlag (seed : PublicBlackDart input) :
    PublicCheckerboardDart input success ≃ Fin
      (publicExteriorRawShapeProgram.run (input.toOrdinaryInput,seed.val.val)).flag_count :=
  (publicCheckerboardFlagIndex input success).trans (finCongr (publicExteriorRaw_flagCount input success seed).symm)

end SymPlGH.Record
