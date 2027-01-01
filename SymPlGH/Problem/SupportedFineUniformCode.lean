module

public import SymPlGH.Problem.Marked.MarkedSupportedChoi
public import SymPlGH.Problem.SupportedAnchoredProjection
public import SymPlGH.Core.SplitExpectationCommutant
public import SymPlGH.Core.RotatedGramChannel
public import SymPlGH.Problem.CurrentDoubledProbe

/-!
# The uniform code on a real fine carrier

The calibrated quarter turns read the main, opposite, and
centre projections on the same occupied chart. Their two
trace scales force a common block size and multiplicity one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => (orderedProductChart J J)
local notation "word" => neutralChannelWord side
local notation "bank" => R.currentCodeMapBank word word 0 0 pair pair

private theorem transpose_expectation
    (real : ∀ x u, star (J x u) = J x u)
    {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word 0 pair E) :
    SupportedAnchoredExpectation (I := I) R word 0 pair Eᵀ := by
  have starTable : Eᵀ = E.map (starRingEnd ℂ) := by
    ext i j
    have h := congrArg star (congrArg (fun M : Matrix (I × I) (I × I) ℂ => M i j)
      (show Eᴴ = E from native.hermitian))
    simpa only [Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      star_star, starRingEnd_apply] using h
  refine ⟨R.currentCodeMapBank_transposeNeutral J real native.placed, native.hermitian.transpose,?_,?_,?_,?_⟩
  · change Eᵀ * Eᵀ = Eᵀ
    rw [← Matrix.transpose_mul, native.idempotent.eq]
  · obtain ⟨Z,_,U,m,positive,read⟩ := native.kraus
    refine ⟨Z,inferInstance,U.map (starRingEnd ℂ),m,positive,?_⟩
    rw [starTable,read,normalizedGramChannel_mapStar]
  · rw [starTable]
    apply mapStar_fixed _ _ native.identity
    rintro ⟨i,j⟩
    simp [entries,Matrix.one_apply]
  · rw [starTable]
    exact mapStar_fixed _ (fun _ => star_one ℂ) native.uniform

/-- The common expectation equals its transpose because its
transpose is an actual member of the same occupied family. -/
theorem SupportedAnchoredExpectation.real_of_common
    (real : ∀ x u, star (J x u) = J x u)
    {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word 0 pair E)
    (common : ∀ A, SupportedAnchoredExpectation (I := I) R word 0 pair A → E * A = E) :
    E.map (starRingEnd ℂ) = E := by
  have absorb := common Eᵀ (transpose_expectation J real native)
  have reverse := congrArg Matrix.transpose absorb
  rw [Matrix.transpose_mul,Matrix.transpose_transpose] at reverse
  have equal : Eᵀ = E := reverse.symm.trans absorb
  ext i j
  calc
    star (E i j) = E j i := congrArg (fun A : Matrix (I × I) (I × I) ℂ => A j i)
      native.hermitian.eq
    _ = E i j := congrArg (fun A : Matrix (I × I) (I × I) ℂ => A i j) equal

private theorem paid_choi_expectation
    (iso : pairᴴ * pair = 1) (real : ∀ x u, star (J x u) = J x u)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    {E : Matrix (I × I) (I × I) ℂ} (placed : E ∈ bank)
    (kraus : ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (I × I) Z ℂ) (mass : ℕ),
      E = normalizedGramChannel U mass) (live : E ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∃ Q : Matrix (I × I) (I × I) ℂ,
      Q.IsHermitian ∧ IsIdempotentElem Q ∧ Q ≠ 0 ∧ adjacentChoiOperator E = (t : ℂ) • Q ∧ Q ∈ bank := by
  have positive : (adjacentChoiOperator E).PosSemidef := by
    obtain ⟨Z,_,V,m,read⟩ := kraus
    rw [read]
    exact adjacentChoiOperator_normalizedGramChannel_posSemidef V m
  have nz : adjacentChoiOperator E ≠ 0 := by
    intro zero
    exact live (adjacentChoiOperator_injective (zero.trans (show adjacentChoiOperator
      (0 : Matrix (I × I) (I × I) ℂ) = 0 from rfl).symm))
  exact R.exists_supportedPsdProjection pair iso _ positive nz
    (R.currentCodeMapBank_adjacentChoi J real placed) finite

private theorem expectation_nonzero (inhabited : Nonempty I)
    {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word 0 pair E) : E ≠ 0 := by
  obtain ⟨i⟩ := inhabited
  intro zero
  have fixed := native.uniform
  rw [zero, Matrix.zero_mulVec] at fixed
  exact zero_ne_one (congrFun fixed (i,i))

private theorem expectation_kraus {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word 0 pair E) :
    ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (I × I) Z ℂ) (mass : ℕ), E = normalizedGramChannel U mass := by
  obtain ⟨Z,_,U,m,_,read⟩ := native.kraus
  exact ⟨Z,inferInstance,U,m,read⟩

/-- The common fine code and its paid commutant projection use
the original fine chart and its marked boundary. -/
theorem exists_supportedFineUniformCode (iso : Jᴴ * J = 1)
    (inhabited : Nonempty I) (real : ∀ x u, star (J x u) = J x u)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    (seed : ∃ A, SupportedAnchoredExpectation (I := I) R word 0 pair A) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word 0 pair E ∧
      (∀ A, SupportedAnchoredExpectation (I := I) R word 0 pair A → E * A = E ∧ A * E = E) ∧
      ∃ D : SplitExpectationModel I E,
        (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank := by
  have pairIso := orderedProductChart_isometry J J iso iso
  obtain ⟨E,actual,common⟩ := SupportedAnchoredExpectation.exists_common (by convert pairIso) inhabited finite seed
  obtain ⟨D⟩ : Nonempty (SplitExpectationModel I E) := by
    obtain ⟨Z,_,U,m,positive,read⟩ := actual.kraus
    have unit := actual.identity
    have adj := actual.hermitian
    have idem := actual.idempotent
    have trace : Eᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1 :=
      (show Eᴴ = E from adj).symm ▸ unit
    rw [read] at unit adj idem trace ⊢
    exact exists_splitExpectationModel U positive unit trace adj idem
  obtain ⟨t,_,Q,_,qIdem,_,read,_⟩ := paid_choi_expectation J (by convert pairIso) real finite
    actual.placed (expectation_kraus J actual) (expectation_nonzero J inhabited actual)
  have mate := transpose_expectation J real actual
  obtain ⟨u,uPos,Q',qAdj,qIdem',_,read',placed⟩ := paid_choi_expectation J (by convert pairIso) real finite
    mate.placed (expectation_kraus J mate) (expectation_nonzero J inhabited mate)
  have code : Q' = D.commutantChannel :=
    D.commutantChannel_eq_of_transposedChoiProjection actual.hermitian Q' qAdj qIdem' (u : ℂ)
      (Complex.ofReal_ne_zero.mpr uPos.ne') read'
  rw [code] at placed
  have centre : D.centreChannel ∈ bank := by
    have paid := R.currentCodeMapBank_series (by convert pairIso) placed actual.placed
    rwa [D.mul_commutantChannel_eq_centreChannel] at paid
  have centreLive : D.centreChannel ≠ 0 := by
    intro zero
    have fixed := D.centreChannel_identity
    rw [zero,Matrix.zero_mulVec] at fixed
    obtain ⟨i⟩ := inhabited
    exact zero_ne_one (by simpa only [entries,Pi.zero_apply,Matrix.one_apply_eq] using congrFun fixed (i,i))
  have centreKraus : ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (I × I) Z ℂ) (mass : ℕ),
      D.centreChannel = normalizedGramChannel U mass :=
    ⟨SplitBlockKrausLabels (fun a => D.size a * D.multiplicity a),inferInstance,_,1,rfl⟩
  obtain ⟨v,_,Q'',_,centreIdem,_,centreRead,_⟩ :=
    paid_choi_expectation J (by convert pairIso) real finite centre centreKraus centreLive
  have sizes (a b : Fin D.blockCount) : D.size a = D.size b ∧ D.multiplicity a = D.multiplicity b :=
    splitBlockSizeMultiplicity_equal D.size D.multiplicity D.size_pos D.multiplicity_pos
      ((D.size_div_multiplicity_eq_of_choiProjection Q qIdem (t : ℂ) read a).trans
        (D.size_div_multiplicity_eq_of_choiProjection Q qIdem (t : ℂ) read b).symm)
      ((D.size_mul_multiplicity_inv_of_centreChoi Q'' centreIdem (v : ℂ) centreRead a).trans
        (D.size_mul_multiplicity_inv_of_centreChoi Q'' centreIdem (v : ℂ) centreRead b).symm)
  obtain ⟨vacuum,one⟩ := D.exists_multiplicity_one_of_uniform inhabited actual.uniform
  exact ⟨E,actual,common,D,fun a => (sizes a vacuum).2.trans one,fun a b => (sizes a b).1,placed⟩

end SymPlGH.TwoSorted
