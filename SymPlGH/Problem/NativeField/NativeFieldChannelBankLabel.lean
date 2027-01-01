module

public import SymPlGH.Problem.Native.NativeFilledReaderCurrent
public import SymPlGH.Problem.NativeField.NativeFieldAmbientRange
public import SymPlGH.Problem.NativeField.NativeFieldExpectation
public import SymPlGH.Problem.Field.FieldChannelAnchors

/-!
# The conjugate field current is a current of the bank of either shore

Lemma 14.13 and Section 14. The conjugated field channel of a
field current, given as a native anchored channel on the host of a shore (with its mate), is anchored; its Kraus slices are the conjugate field currents `conj(V_y)`, with
`conj(V_y) η = conj(f_y) η`, and its weighted return `Σ_y f_y conj(V_y)` is entrywise `q |T|^2 ≥ 0`, vanishing
exactly where every slice vanishes. So its saturated current is a current of the bank (Section 14), and the class
range of the field (the span of the normalized conjugate rows, `fieldRangeInclusion`) lies in it.

* `exists_bankLabel_of_fieldChannel`: a label of the bank of the shore whose carried atom chart contains the class
  range of the field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope
open SymPlGH.ChannelProjection (entries)
open scoped Matrix ComplexOrder

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  [Nonempty (Fin q)] {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q} {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Atom" => Fin C.split.blockCount
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "η" => (1 : Fin q → ℂ)
local notation "P₀" => C.split.codeAtom D.root

omit [Nonempty (Fin q)] in
private theorem normalizedGramChannel_rescale {Z : Type} [Fintype Z] (U : Matrix (Fin q × Fin q) Z ℂ) (mass : ℕ) :
    normalizedGramChannel U mass = normalizedGramChannel (((Real.sqrt (mass : ℝ) : ℂ)⁻¹) • U) 1 := by
  have sq : ((Real.sqrt (mass : ℝ) : ℂ)⁻¹) * star ((Real.sqrt (mass : ℝ) : ℂ)⁻¹) = (mass : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  ext a b
  simp only [normalizedGramChannel, adjacentChoiOperator, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Nat.cast_one, inv_one, one_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← sq]
  ring

omit [Nonempty (Fin q)] in
private theorem adjacentKraus_smul {Z : Type} (U : Matrix (Fin q × Fin q) Z ℂ) (c : ℂ) (z : Z) :
    adjacentKraus (c • U) z = c • adjacentKraus U z := by
  ext a b
  simp [adjacentKraus]

set_option maxHeartbeats 1600000 in
/-- **The class range of a field lies in a current of the bank** (Lemma 14.13 and Section 14): for
the field current `M_f` whose conjugated channel is a native anchored channel on the host of the shore,
some label of the bank carries, in its atom chart, every normalized
conjugate row of the field: `J J^* V = V` for the chart `J` of the label and `V = fieldRangeInclusion`. -/
theorem exists_bankLabel_of_fieldChannel (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (A B : Matrix (Fin q) (Fin q) P.field.K) (f : Fin q → P.field.K) {mass : ℕ} (positive : 0 < mass)
    (leftHadamard : (A.map embed).IsHadamard) (rightHadamard : (B.map embed).IsHadamard)
    (norm : (∑ y, embed (f y) * star (embed (f y))) = (mass : ℂ))
    (native₀ : NativeAnchoredChannel R host pins embed
      (normalizedGramChannel (fieldChannelFactor embed (fieldCurrentHost conj A B f)) mass))
    (mate₀ : NativeAnchoredChannel R host pins embed
      (normalizedGramChannel (fieldChannelFactor embed (fieldCurrentHost conj A B f)) mass)ᴴ) :
    ∃ x : D.Label,
      C.carriedAtomProbeChart x.selected.representative D.root *
          (C.carriedAtomProbeChart x.selected.representative D.root)ᴴ *
          fieldRangeInclusion embed (fieldCurrentHost conj A B f) mass =
        fieldRangeInclusion embed (fieldCurrentHost conj A B f) mass := by
  let rows := fieldCurrentHost conj A B f
  let U₀ := fieldChannelFactor embed rows
  let c : ℂ := (Real.sqrt (mass : ℝ) : ℂ)⁻¹
  let U := c • U₀
  let T := normalizedGramChannel U 1
  have rescale := normalizedGramChannel_rescale U₀ mass
  have native : NativeAnchoredChannel R host pins embed T := by
    rw [show T = normalizedGramChannel U₀ mass from rescale.symm]; exact native₀
  have mate : NativeAnchoredChannel R host pins embed Tᴴ := by
    rw [show T = normalizedGramChannel U₀ mass from rescale.symm]; exact mate₀
  -- the slices: conjugate field currents
  let Cc := fieldCurrent (starRingEnd ℂ) (A.map embed) (B.map embed) (embed ∘ f)
  let L : Fin q → Matrix (Fin q) (Fin q) ℂ := fun u => adjacentKraus U u
  have kraus (u : Fin q) : L u = c • (Cc u).map (starRingEnd ℂ) := by
    change adjacentKraus (c • U₀) u = _
    rw [adjacentKraus_smul, adjacentKraus_fieldCurrentHost embed conj compatible A B f u]
  let ψ : Fin q → ℂ := fun u => c * star (embed (f u))
  have cReal : star c = c := by
    simp only [c, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have cSq : c * c = (mass : ℂ)⁻¹ := by
    simp only [c]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have mass_live : (mass : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have stateNorm : star ψ ⬝ᵥ ψ = 1 := by
    simp only [dotProduct, Pi.star_apply, ψ, star_mul', star_star, cReal]
    calc (∑ u, c * embed (f u) * (c * star (embed (f u))))
        = (c * c) * ∑ u, embed (f u) * star (embed (f u)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
      _ = 1 := by rw [norm, cSq, inv_mul_cancel₀ mass_live]
  have anchorRead (u : Fin q) : L u *ᵥ η = ψ u • η := by
    rw [kraus, Matrix.smul_mulVec]
    funext i
    have rowsum := fieldCurrent_rowSum (A.map embed) (B.map embed) (embed ∘ f) rightHadamard leftHadamard u i
    have r := congrArg star rowsum
    rw [star_sum] at r
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.one_apply, mul_one,
      ψ, starRingEnd_apply]
    exact congrArg (c * ·) r
  -- the individual spatial code of the channel
  have initial := NativeAnchoredChannel.initial_expectation (physicalChannelNumbering_complete _ D.control.complete)
    ‹Nonempty (Fin q)› D.finiteHost native mate
  obtain ⟨E,one,sizes,W,iso,coiso,spatial⟩ := NativeAnchoredChannel.exists_individualSpatialCode
    colour embed D.control.complete ‹Nonempty (Fin q)› D.finiteHost native mate
  obtain ⟨owner,partition⟩ := C.exists_individualCodeAtomPartition E initial one
  let root := owner D.root
  have occupiedLine := C.individualCodeAtomPartition_uniform E owner partition D.root D.line
  obtain ⟨V,vCoiso,expanded⟩ := E.exists_spatialKrausCoefficients U W iso root one (fun a => sizes a root) spatial
  have expansion (u : Fin q) : L u = ∑ a, V a u • (W * E.codeAtom a) := expanded u
  obtain ⟨s,phase,anchor,returnRead⟩ := exists_anchoredReaderPhase E.codeAtom root η
    (fun zero => one_ne_zero (congrFun zero (Classical.choice ‹Nonempty (Fin q)›)))
    occupiedLine W V vCoiso L ψ stateNorm expansion anchorRead
  let W₁ := s • W
  let EFactor := checkerboardCodeAtomFactor E.codeAtom
  have reversePhase : s * star s = 1 := by rwa [mul_comm]
  have iso₁ : W₁ᴴ * W₁ = 1 := by
    change (s • W)ᴴ * (s • W) = _
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,phase,one_smul,iso]
  have coiso₁ : W₁ * W₁ᴴ = 1 := by
    change (s • W) * (s • W)ᴴ = _
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,reversePhase,one_smul,coiso]
  have spatial₁ : T = normalizedGramChannel (leftKrausFactor W₁ EFactor) 1 := by
    rw [show W₁ = s • W from rfl,SplitExpectationModel.normalizedGramChannel_leftKraus_phase W EFactor s phase]
    exact spatial
  let atomCode := C.codeAtomMatrix.submatrix Prod.swap id
  have codeRead : C.expectation = normalizedGramChannel atomCode 1 :=
    C.split.normalizedGramChannel_codeAtoms C.oneMultiplicity
  have saturation {Z : Type} [Fintype Z] (G : Matrix (Fin q × Fin q) Z ℂ)
      (h : C.expectation = normalizedGramChannel G 1) :
      T * C.expectation = normalizedGramChannel (leftKrausFactor W₁ G) 1 := by
    rw [spatial₁,h]
    apply normalizedGramChannel_leftKraus_mul_of_absorbs
    have codeRead' : normalizedGramChannel EFactor 1 = Tᴴ * T :=
      (E.normalizedGramChannel_codeAtoms one).symm
    rw [← h,codeRead']
    exact (C.common _ initial).2
  let code := transportedKrausFactor C.split.unitary (splitBlockKrausFactor C.split.size C.split.multiplicity)
  have sat := C.common_code_saturation D.control.complete ‹Nonempty (Fin q)› D.finiteHost native mate
  obtain ⟨perm,atoms⟩ := C.spatialCurrent_atomPermutation_on_host ‹Nonempty (Fin q)› (T * C.expectation)
    sat.2.2.1 sat.2.2.2 W₁ iso₁ (saturation code C.split.read)
  -- the weighted return
  let Bret : Matrix (Fin q) (Fin q) ℂ := ∑ u, star (ψ u) • L u
  let Mid := fieldCurrentMiddle (A.map embed) (B.map embed) (embed ∘ f)
  have qLive : (Fintype.card (Fin q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have midRead (i j : Fin q) : (∑ u, embed (f u) * (A.map embed) i u * star ((B.map embed) j u)) =
      (Fintype.card (Fin q) : ℂ) * Mid i j := by
    simp only [Mid, fieldCurrentMiddle, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ qLive, one_mul, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Function.comp_apply]
    exact Finset.sum_congr rfl fun u _ => by ring
  have returnEntry (i j : Fin q) : Bret i j = (c * c) * ((Fintype.card (Fin q) : ℂ) * (star (Mid i j) * Mid i j)) := by
    have slice (u : Fin q) : L u i j = c * star (star ((A.map embed) i u) * Mid i j * (B.map embed) j u) := by
      rw [kraus, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, starRingEnd_apply]
      change c * star (Cc u i j) = _
      rw [show Cc u i j = _ from fieldCurrent_apply (A.map embed) (B.map embed) (embed ∘ f) u i j]
    simp only [Bret, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, slice, ψ, star_mul', star_star, cReal]
    calc (∑ u, c * embed (f u) * (c * ((A.map embed) i u * star (Mid i j) * star ((B.map embed) j u))))
        = (c * c) * star (Mid i j) * ∑ u, embed (f u) * (A.map embed) i u * star ((B.map embed) j u) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
      _ = _ := by rw [midRead]; ring
  have cPos : 0 ≤ c * c := by
    rw [cSq]
    exact inv_nonneg.mpr (by exact_mod_cast Nat.zero_le mass)
  have nonnegative (i j : Fin q) : 0 ≤ Bret i j := by
    rw [returnEntry]
    refine mul_nonneg cPos (mul_nonneg (by exact_mod_cast Nat.zero_le _) ?_)
    have sq : star (Mid i j) * Mid i j = (Complex.normSq (Mid i j) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    rw [sq]
    exact_mod_cast Complex.normSq_nonneg _
  have cLive : c ≠ 0 := by
    simp only [c, ne_eq, inv_eq_zero, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr (by exact_mod_cast positive)).ne'
  have zeroTransfer (i j : Fin q) (zero : Bret i j = 0) : W₁ i j = 0 := by
    rw [returnEntry] at zero
    have midZero : Mid i j = 0 := by
      rcases mul_eq_zero.mp zero with h | h
      · exact absurd h (mul_ne_zero cLive cLive)
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h qLive
      rcases mul_eq_zero.mp h with h | h
      · exact star_eq_zero.mp h
      · exact h
    have slices : ∀ u, L u i j = 0 := by
      intro u
      rw [kraus, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, starRingEnd_apply]
      change c * star (Cc u i j) = 0
      rw [show Cc u i j = _ from fieldCurrent_apply (A.map embed) (B.map embed) (embed ∘ f) u i j]
      change c * star (star ((A.map embed) i u) * Mid i j * (B.map embed) j u) = 0
      rw [midZero]
      simp
    have raw := readerSpatial_zero E.codeAtom E.codeAtom_sum W V vCoiso L expansion i j slices
    simp only [W₁,Matrix.smul_apply,raw,smul_zero]
  have throughRoot : Bret * P₀ = W₁ * P₀ := by
    have readP := C.individualCodeAtomPartition_projector E owner partition root D.root
    rw [show owner D.root = root from rfl,ite_eq_left rfl] at readP
    rw [show Bret = W₁ * E.codeAtom root from returnRead,Matrix.mul_assoc,readP]
  obtain ⟨π,components⟩ := D.exists_weightedReturn_permutation W₁ Bret iso₁
    (D.preserves_root_of_anchoredPermutation W₁ iso₁ anchor perm atoms) throughRoot nonnegative zeroTransfer
  let Uc := leftKrausFactor W₁ atomCode
  have realized : NativeAnchoredChannel R host pins embed (normalizedGramChannel Uc 1) :=
    (saturation atomCode codeRead) ▸ sat.1
  obtain ⟨Q,t,live,place⟩ := C.exists_nativeCarriedAtomProjector D.control.complete ‹Nonempty (Fin q)› D.finiteHost
    Uc Nat.one_pos realized W₁ iso₁ coiso₁ D.root (C.mem_carriedAtomKrausSpan W₁)
    D.control.mirror D.control.conjugate D.control.compatible D.control.edge D.control.left D.control.right
  let Mp : NativeBasedCurrentPlacement C D.root D.classes :=
    ⟨W₁,iso₁,coiso₁,anchor,π,components,realized,Q,Units.mk0 t live,place⟩
  -- the class range lies in the occupied range of the placed current
  let S : Submodule ℂ ((Fin q × Fin q) → ℂ) :=
    LinearMap.range ((Fintype.linearCombination ℂ fun a : Atom => entries (W₁ * C.split.codeAtom a)))
  have entriesInj : ∀ X Y : Matrix (Fin q) (Fin q) ℂ, entries X = entries Y → X = Y := by
    intro X Y h
    ext i j
    exact congrFun h (i, j)
  have entriesSum (k : Atom → ℂ) :
      entries (∑ a, k a • (W₁ * C.split.codeAtom a)) = ∑ a, k a • entries (W₁ * C.split.codeAtom a) := by
    funext ⟨i, j⟩
    simp [entries, Matrix.sum_apply, Finset.sum_apply]
  have span : ∀ X : Matrix (Fin q) (Fin q) ℂ, entries X ∈ S ↔
      ∃ k : Atom → ℂ, X = ∑ a, k a • (W₁ * C.split.codeAtom a) := by
    intro X
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, entriesInj _ _ ?_⟩
      rw [entriesSum, ← hk, Fintype.linearCombination_apply]
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [entriesSum, Fintype.linearCombination_apply]⟩
  have sliceIn (u : Fin q) : ∃ k : Atom → ℂ, L u = ∑ a, k a • (W₁ * C.split.codeAtom a) := by
    refine ⟨fun g => star s * ∑ b, if owner g = b then V b u else 0, ?_⟩
    rw [expansion u]
    have atomSplit (b : Fin E.blockCount) : W * E.codeAtom b =
        ∑ g : Atom, (if owner g = b then star s else 0) • (W₁ * C.split.codeAtom g) := by
      rw [partition b, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h : owner g = b
      · simp only [h, ↓reduceIte, W₁, Matrix.smul_mul, smul_smul]
        rw [mul_comm, reversePhase, one_smul]
      · simp [h]
    simp_rw [atomSplit, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : owner g = b <;> simp [h, mul_comm]
  have colRead (a : FieldReaderClass rows) :
      (fieldRangeInclusion embed rows mass).col a = entries (L (fieldReaderRepresentative rows a)) := by
    funext ⟨i, j⟩
    simp only [Matrix.col_apply, fieldRangeInclusion, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, entries, L, U,
      adjacentKraus, U₀, fieldChannelFactor, conjugatedFieldMatrix, Matrix.submatrix_apply,
      Prod.swap_prod_mk, c]
    rfl
  have inRange (a : FieldReaderClass rows) :
      ∃ w : Atom → ℂ, C.carriedAtomProbeChart W₁ D.root *ᵥ w = (fieldRangeInclusion embed rows mass).col a := by
    rw [colRead]
    exact (C.carriedAtomProbeChart_range W₁ D.root S span _).mp ((span _).mpr (sliceIn _))
  -- the label of the placed current
  let x : D.Label := ActualCurrentBank.label Mp
  have sameRange : x.selected.occupiedRange = Mp.occupiedRange := Classical.choose_spec x.property
  refine ⟨x, ?_⟩
  let J := C.carriedAtomProbeChart x.selected.representative D.root
  have jIso : Jᴴ * J = 1 := C.carriedAtomProbeChart_isometry _ x.selected.iso x.selected.coiso D.root
  ext pq a
  obtain ⟨w, hw⟩ := inRange a
  have mem : (fieldRangeInclusion embed rows mass).col a ∈ x.selected.occupiedRange := by
    rw [sameRange]
    exact ⟨w, hw⟩
  obtain ⟨w', hw'⟩ := mem
  have fixed : (J * Jᴴ) *ᵥ (fieldRangeInclusion embed rows mass).col a = (fieldRangeInclusion embed rows mass).col a := by
    rw [← hw']
    change (J * Jᴴ) *ᵥ (J *ᵥ w') = J *ᵥ w'
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, jIso, Matrix.mul_one]
  have e2 := congrFun fixed pq
  simpa only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply] using e2

end SymPlGH.TwoSorted.NativeBankShoreData
