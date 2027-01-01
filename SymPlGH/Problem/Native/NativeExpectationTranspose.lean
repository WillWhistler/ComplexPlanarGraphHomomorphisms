module

public import SymPlGH.Problem.Native.NativeAnchoredProjections

/-!
# Transpose closure of native anchored expectations

Turning the neutral cut exchanges input and output assignments.
The transpose of a Hermitian channel is its coefficient
conjugate, which preserves the Gram form and the real anchors.
The extremal common projection is fixed by this operation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin n → Bool}

namespace MarkedRectangularOperator

/-- A neutral cut can be turned without any conjugate edge or
mark substitution. -/
def transposeNeutral
    (G : MarkedRectangularOperator R word word (fun _ => 0) (fun _ => 0)) :
    MarkedRectangularOperator R word word (fun _ => 0) (fun _ => 0) where
  gadget := G.gadget.turnOperatorCut
  entry j := by
    rw [ResidueBoundaryGadget.turnOperatorCut_entryCurrent]
    simpa only [add_zero,sub_zero] using G.exit j
  exit j := by
    rw [ResidueBoundaryGadget.turnOperatorCut_exitCurrent]
    simpa only [add_zero,sub_zero] using G.entry j

/-- The table of the neutral transpose of a square marked operator is the transpose of its table. -/
theorem table_transposeNeutral
    (G : MarkedRectangularOperator R word word (fun _ => 0) (fun _ => 0)) :
    G.transposeNeutral.table = G.tableᵀ := by
  ext y x
  exact G.gadget.turnOperatorCut_tensor y x

end MarkedRectangularOperator

variable {I : Type} [Fintype I] [DecidableEq I]
  {pins : (I × I) ↪ (Fin n → Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}

omit [Fintype I] [DecidableEq I] in
/-- Conjugating the entries of a normalized Gram channel gives the channel of the conjugate factor. -/
theorem normalizedGramChannel_mapStar {J : Type} [Fintype J]
    (U : Matrix (I × I) J ℂ) (m : ℕ) :
    (normalizedGramChannel U m).map (starRingEnd ℂ) =
      normalizedGramChannel (U.map (starRingEnd ℂ)) m := by
  ext a b
  simp only [normalizedGramChannel,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
    adjacentChoiOperator,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    map_mul,map_inv₀,map_natCast,map_sum,starRingEnd_apply]

omit [DecidableEq I] in
/-- A real fixed vector of `A` is fixed by the conjugate of `A`. -/
theorem mapStar_fixed {A : Matrix (I × I) (I × I) ℂ} (v : I × I → ℂ)
    (real : ∀ j, star (v j) = v j) (fixed : A *ᵥ v = v) :
    A.map (starRingEnd ℂ) *ᵥ v = v := by
  have vector : (starRingEnd ℂ) ∘ v = v := funext real
  funext j
  have h := congrArg (starRingEnd ℂ) (congrFun fixed j)
  rw [RingHom.map_mulVec,vector,starRingEnd_apply,real] at h
  exact h

namespace NativeAnchoredChannel

/-- The physical transpose of a native expectation is another
native expectation of the same type, with the same field scale. -/
theorem expectation_transpose {E : Matrix (I × I) (I × I) ℂ}
    (hE : E ∈ expectationFamily R word pins embed) :
    Eᵀ ∈ expectationFamily R word pins embed := by
  obtain ⟨native,hermitian,projection⟩ := hE
  have hE : Eᴴ = E := hermitian
  have starTable : Eᵀ = E.map (starRingEnd ℂ) := by
    ext i j
    have h := congrArg star (congrArg (fun M : Matrix (I × I) (I × I) ℂ => M i j) hE)
    simpa only [Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      star_star,starRingEnd_apply] using h
  have skew : Eᵀᴴ = Eᵀ := hermitian.transpose
  have unit : Eᵀ *ᵥ entries (1 : Matrix I I ℂ) = entries 1 := by
    rw [starTable]
    apply mapStar_fixed _ _ native.identity
    rintro ⟨i,j⟩
    simp [entries,Matrix.one_apply]
  refine ⟨⟨?_,?_,unit,by rwa [skew],?_⟩,hermitian.transpose,?_⟩
  · obtain ⟨G,s,live,read⟩ := native.placement
    refine ⟨G.transposeNeutral,s,live,?_⟩
    rw [G.table_transposeNeutral]
    ext x y
    exact congrArg (fun M : Matrix (I × I) (I × I) ℂ => M y x) read
  · obtain ⟨J,_,U,m,mp,h⟩ := native.kraus
    refine ⟨J,inferInstance,U.map (starRingEnd ℂ),m,mp,?_⟩
    rw [starTable,h,normalizedGramChannel_mapStar]
  · rw [starTable]
    exact mapStar_fixed _ (fun _ => star_one ℂ) native.uniform
  · change Eᵀ * Eᵀ = Eᵀ
    rw [← Matrix.transpose_mul,projection.eq]

/-- The common expectation can be chosen transpose invariant.
This uses the same fixed boundary for every member and its
transpose. -/
theorem exists_transposeStable_commonExpectation
    (complete : ∀ a, (∀ j, shoreSide (a j) = word j) → a ∈ Set.range pins)
    (inhabited : Nonempty I)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    (nonempty : (expectationFamily R word pins embed).Nonempty) :
    ∃ E ∈ expectationFamily R word pins embed, Eᵀ = E ∧
      ∀ F ∈ expectationFamily R word pins embed, E*F = E ∧ F*E = E := by
  obtain ⟨E,member,common⟩ := exists_commonExpectation complete inhabited finite nonempty
  refine ⟨E,member,?_,common⟩
  have corner := common Eᵀ (expectation_transpose member)
  have h := congrArg Matrix.transpose corner.2
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,corner.2] at h
  exact h.symm

end NativeAnchoredChannel

end SymPlGH.TwoSorted
