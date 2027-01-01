module

public import SymPlGH.Problem.Native.NativeChannelChoiProjection
public import SymPlGH.Problem.Native.NativeExpectationTranspose
public import SymPlGH.Core.SplitExpectationCommutant

/-!
# Uniform blocks of the common anchored expectation

The common expectation and its normalized Choi turn have
literal placements on the same neutral word. Calibrating the
Choi spectrum of their centre product makes the two block
dimensions uniform. The uniform rank-one anchor then forces
multiplicity one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}

local notation "channelWord[" s "]" => MarkedRectangularOperator.neutralChannelWord s

/-- The common fixed-algebra projection and its code range on
the same physical cut. The displayed blocks have equal size. -/
structure NativeUniformCodeModel (R : ResiduePalette P) (side : Bool)
    (colour : I ↪ (Fin l ⊕ Fin r)) (embed : P.field.K →+* ℂ) where
  expectation : Matrix (I×I) (I×I) ℂ
  member : expectation ∈ NativeAnchoredChannel.expectationFamily R channelWord[side]
    (physicalChannelNumbering colour) embed
  common : ∀ F ∈ NativeAnchoredChannel.expectationFamily R channelWord[side]
      (physicalChannelNumbering colour) embed,
    expectation*F = expectation ∧ F*expectation = expectation
  transpose : expectationᵀ = expectation
  split : SplitExpectationModel I expectation
  oneMultiplicity : ∀ a, split.multiplicity a = 1
  uniformSize : ∀ a b, split.size a = split.size b
  codePlacement :
    ∃ G : MarkedRectangularOperator R channelWord[side] channelWord[side] (fun _ => 0) (fun _ => 0),
      ∃ s : P.field.K, s ≠ 0 ∧
        (G.table.submatrix (physicalChannelNumbering colour) (physicalChannelNumbering colour)).map embed =
          embed s • split.commutantChannel

variable (colour : I ↪ (Fin l ⊕ Fin r)) (embed : P.field.K →+* ℂ)
  (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
  (inhabited : Nonempty I)
  (finite : (ResidueBoundaryGadget.rays R (operatorContour channelWord[side] channelWord[side])).Finite)

include complete inhabited finite in
/-- Every native anchored expectation has scalar-multiplicity
blocks of one size, including the individual initial and final
returns of a filled reader. Its commutant is an actual turned
Choi projection on the same original host. -/
theorem NativeAnchoredChannel.exists_uniformSplit {E : Matrix (I × I) (I × I) ℂ}
    (member : E ∈ NativeAnchoredChannel.expectationFamily R channelWord[side]
      (physicalChannelNumbering colour) embed) :
    ∃ D : SplitExpectationModel I E,
      (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧
      ∃ G : MarkedRectangularOperator R channelWord[side] channelWord[side] (fun _ => 0) (fun _ => 0),
        ∃ s : P.field.K, s ≠ 0 ∧
          (G.table.submatrix (physicalChannelNumbering colour) (physicalChannelNumbering colour)).map embed =
            embed s • D.commutantChannel := by
  let N := physicalChannelNumbering colour
  let covers := physicalChannelNumbering_complete colour complete
  obtain ⟨native,hermitian,idempotent⟩ := member
  obtain ⟨D⟩ : Nonempty (SplitExpectationModel I E) := by
    obtain ⟨Z,_,U,m,positive,read⟩ := native.kraus
    have forward := native.identity
    have backward := native.traceIdentity
    rw [read] at forward backward hermitian idempotent ⊢
    exact exists_splitExpectationModel U positive forward backward hermitian idempotent
  obtain ⟨c,_,Q,_,Q_idem,_,read,_⟩ :=
    native.exists_nativeChoiProjection colour embed complete finite E inhabited
  let turned := NativeAnchoredChannel.expectation_transpose ⟨native,hermitian,idempotent⟩
  obtain ⟨b,bPos,Q',Q'_herm,Q'_idem,_,read',placed⟩ :=
    turned.1.exists_nativeChoiProjection colour embed complete finite Eᵀ inhabited
  have code : Q' = D.commutantChannel :=
    D.commutantChannel_eq_of_transposedChoiProjection hermitian Q' Q'_herm Q'_idem (b : ℂ)
      (Complex.ofReal_ne_zero.mpr bPos.ne') read'
  rw [code] at placed
  obtain ⟨G,s,s_live,G_read⟩ := native.placement
  obtain ⟨H,t,t_live,H_read⟩ := placed
  let C := H.series G
  have table : (C.table.submatrix N N).map embed = embed (s*t) • D.centreChannel := by
    rw [show C = H.series G from rfl,
      MarkedRectangularOperator.table_series_submatrix _ _ _ _ _ covers,
      Matrix.map_mul,G_read,H_read,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      D.mul_commutantChannel_eq_centreChannel,map_mul]
  have centralFactor : ∃ (J : Type) (_ : Fintype J) (U : Matrix (I×I) J ℂ) (m : ℕ),
      D.centreChannel = normalizedGramChannel U m :=
    ⟨SplitBlockKrausLabels (fun a => D.size a * D.multiplicity a),inferInstance,_,1,rfl⟩
  have live : D.centreChannel ≠ 0 := by
    intro hz
    have row := D.centreChannel_identity
    rw [hz,Matrix.zero_mulVec] at row
    obtain ⟨i⟩ := inhabited
    exact zero_ne_one (by simpa only [entries,Pi.zero_apply,Matrix.one_apply_eq] using congrFun row (i,i))
  obtain ⟨b,_,Z,_,Z_idem,_,Z_read,_⟩ :=
    exists_nativeChoiProjection_of_actualKraus colour embed complete finite D.centreChannel
      ⟨C,s*t,mul_ne_zero s_live t_live,table⟩ centralFactor live
  have equal (a a' : Fin D.blockCount) :
      D.size a = D.size a' ∧ D.multiplicity a = D.multiplicity a' :=
    splitBlockSizeMultiplicity_equal D.size D.multiplicity D.size_pos D.multiplicity_pos
      ((D.size_div_multiplicity_eq_of_choiProjection Q Q_idem (c : ℂ) read a).trans
        (D.size_div_multiplicity_eq_of_choiProjection Q Q_idem (c : ℂ) read a').symm)
      ((D.size_mul_multiplicity_inv_of_centreChoi Z Z_idem (b : ℂ) Z_read a).trans
        (D.size_mul_multiplicity_inv_of_centreChoi Z Z_idem (b : ℂ) Z_read a').symm)
  obtain ⟨vacuum,one⟩ := D.exists_multiplicity_one_of_uniform inhabited native.uniform
  exact ⟨D,fun a => (equal a vacuum).2.trans one,fun a b => (equal a b).1,⟨H,t,t_live,H_read⟩⟩

include complete inhabited finite in
/-- The anchored common code and its literal occupied carrier. -/
theorem exists_nativeUniformCodeModel
    (seed : (NativeAnchoredChannel.expectationFamily R channelWord[side] (physicalChannelNumbering colour) embed).Nonempty) :
    Nonempty (NativeUniformCodeModel R side colour embed) := by
  let covers := physicalChannelNumbering_complete colour complete
  obtain ⟨E,member,transpose,common⟩ :=
    NativeAnchoredChannel.exists_transposeStable_commonExpectation covers inhabited finite seed
  obtain ⟨D,multiplicity,size,placed⟩ :=
    NativeAnchoredChannel.exists_uniformSplit colour embed complete inhabited finite member
  exact ⟨⟨E,member,common,transpose,D,multiplicity,size,placed⟩⟩

end SymPlGH.TwoSorted
