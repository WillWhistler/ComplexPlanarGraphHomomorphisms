module

public import SymPlGH.Problem.BlackFace.BlackFacePhysicalSiteRows

/-!
# Exact flag and site addresses in the public raw shape

The stored pairing row pairs the two ends of each physical wire.
Its initial internal port rows store the ordered retained flags at
the original left and right sites.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Diagram SymPlGH.TwoSorted

variable (input : PlaneInput)
variable (success : (numberedCheckerboardProgram.run
  (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
variable (seed : PublicBlackDart input)

abbrev BlackFaceRawPhysicalReads.raw := publicExteriorRawShapeProgram.run (input.toOrdinaryInput,seed.val.val)
open BlackFaceRawPhysicalReads
private abbrev data := publicExteriorNumberedDataProgram.run (input.toOrdinaryInput,seed.val.val)
private abbrev wireCount := 2*(publicNegativeRoster input).length + input.val.edges.length

private theorem rawPortFlags_ofData (d : ExteriorNumberedData) :
    ∃ rest : List (List ℕ),
      (exteriorRawShape (checkerboardExteriorNumberedRowsProgram.run d)).portFlag =
        d.2.1.map (List.map Prod.fst) ++ rest := by
  rcases d with ⟨negative,sites,chosen,other⟩
  unfold exteriorRawShape
  rw [checkerboardExteriorNumberedRowsProgram_exact]
  exact ⟨_,rfl⟩

private theorem rawPublicSiteFlags_length :
    (publicExteriorSiteRowsProgram.run input.toOrdinaryInput).length = input.toOrdinaryInput.val.vertices := by
  rw [publicExteriorSiteRowsProgram_exact,List.length_ofFn]

/-- The raw bit-program writes the original site's literal
physical flag word at that site's original public address. -/
theorem publicExteriorRaw_sitePortRow (v : PublicExteriorSite input) :
    ((raw input seed).portFlag[(finSumFinEquiv v).val]?).getD [] =
      (publicCheckerboardSiteDarts input success v).map
        (fun d => (publicCheckerboardRawFlag input success seed d).val) := by
  have same := publicExteriorRawShapeProgram_exact input.toOrdinaryInput seed.val.val
  let index : Fin input.toOrdinaryInput.val.vertices := finSumFinEquiv v
  have sites : (data input seed).2.1 = publicExteriorSiteRowsProgram.run input.toOrdinaryInput := rfl
  obtain ⟨rest,append⟩ := rawPortFlags_ofData (data input seed)
  refine (congrArg (fun out : RawShapeCode => out.portFlag[index.val]?.getD []) same).trans ?_
  rw [append,sites,List.getElem?_append_left]
  · have mapOption (value : Option (List ExteriorSiteFlag)) :
        (value.map (List.map Prod.fst)).getD [] = (value.getD []).map Prod.fst := by
      cases value <;> rfl
    rw [List.getElem?_map,mapOption]
    exact (publicCheckerboardSiteDarts_number input success v).symm
  · rw [List.length_map,rawPublicSiteFlags_length]
    exact index.isLt

private def consecutiveMates (n : ℕ) : List ℕ :=
  (List.range n).flatMap (fun i => [2*i+1,2*i])

private theorem consecutiveMates_length (n : ℕ) : (consecutiveMates n).length = 2*n := by
  simp [consecutiveMates,List.length_flatMap,Nat.mul_comm]

private theorem consecutiveMates_read (n i : ℕ) (inside : i < n) (side : Bool) :
    (consecutiveMates n)[2*i+side.toNat]? = some (2*i+(!side).toNat) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have split : consecutiveMates (n+1) = consecutiveMates n ++ [2*n+1,2*n] := by
      simp [consecutiveMates,List.range_succ,List.flatMap_append]
    rw [split]
    by_cases early : i < n
    · rw [List.getElem?_append_left]
      · exact ih early
      · rw [consecutiveMates_length]
        cases side <;> simp <;> omega
    · have last : i = n := by omega
      subst i
      rw [List.getElem?_append_right]
      · rw [consecutiveMates_length]
        cases side <;> simp
      · rw [consecutiveMates_length]
        omega

/-- The emitted raw pairing cell at each checked physical flag
contains its actual mate, at the same arithmetical wire number. -/
theorem publicExteriorRaw_pairing_at (d : PublicCheckerboardDart input success) :
    (raw input seed).pairing[(publicCheckerboardRawFlag input success seed d).val]? =
      some (publicCheckerboardRawFlag input success seed (publicCheckerboardPair input success d)).val := by
  obtain ⟨⟨wire,outer⟩,rfl⟩ := (publicCheckerboardWireChart input success).surjective d
  change (raw input seed).pairing[(publicCheckerboardFlagIndex input success
    (publicCheckerboardWireChart input success (wire,outer))).val]? =
      some (publicCheckerboardFlagIndex input success
        (publicCheckerboardPair input success (publicCheckerboardWireChart input success (wire,outer)))).val
  rw [publicExteriorRaw_pairing input success seed,publicCheckerboardPair_wire]
  rw [publicCheckerboardFlagIndex_atWire,publicCheckerboardFlagIndex_atWire]
  exact consecutiveMates_read (wireCount input) _
    (publicCheckerboardWireNumber input success wire).isLt outer

end SymPlGH.Record
