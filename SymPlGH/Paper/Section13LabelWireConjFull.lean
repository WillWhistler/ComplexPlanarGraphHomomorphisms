module

public import SymPlGH.Paper.Section13ColourWireFull

@[expose] public section

attribute [local simp] Function.swap

/-!
# Theorem 13.6 for a label wire closed under conjugation

A label wire `V` is closed under conjugation when the entrywise conjugate of the matrix of every
realisable map of `V ⊗ V` to itself is, up to a nonzero complex factor, the matrix of a realisable map
(Section 12: a realisable map is a nonzero complex multiple of the value of a gadget). For a nonzero
idempotent the factor is read off from the map and its square, and the conjugate of a realisable
expectation is realisable; the proof of Theorem 13.6 then runs unchanged.

* `mem_currentCodeMapBank_of_smul_idempotent`: a nonzero idempotent with a realisable nonzero
  multiple is realisable.
* `theorem_13_6_labelWire_full`: Theorem 13.6 for a label wire on any string closed under conjugation.
* `theorem_13_6_labelWire_full_at`: the same for framed product tables whose entries have a common
  period, with the printed hypotheses only.
* `theorem_13_6_printed_full`: Theorem 13.6, the label wire and the colour wire.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted.LabelWireConj

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.Evaluation.Structural SymPlGH.Paper.LabelWireLabels SymPlGH.TwoSorted.LabelWireWord
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker ComplexOrder
open PlanarCounting.Statement (ExactFieldPresentation)

variable {l r a : ℕ} {P : Presentation l r} {R : ResiduePalette P}

section Bank

variable {m : ℕ} {I : Type} [Fintype I] {w : Fin m → Bool} {p : Fin m → R.PortCurrent}
  {B : Matrix (Fin m → Fin l ⊕ Fin r) I ℂ}

open Classical in
/-- A nonzero idempotent map of which a nonzero complex multiple is realisable is realisable: the
factor is a value of the field, read off one entry of the multiple and of its square. -/
theorem mem_currentCodeMapBank_of_smul_idempotent (iso : Bᴴ * B = 1) {X : Matrix I I ℂ}
    (idem : X * X = X) (live : X ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (h : c • X ∈ R.currentCodeMapBank w w p p B B) : X ∈ R.currentCodeMapBank w w p p B B := by
  have sq : (c * c) • X ∈ R.currentCodeMapBank w w p p B B := by
    have h2 := R.currentCodeMapBank_series (by convert iso) h h
    rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, idem] at h2
  obtain ⟨G₁, s₁, l₁, r₁⟩ := sq
  obtain ⟨G₂, s₂, l₂, r₂⟩ := h
  rw [Matrix.mul_smul, Matrix.smul_mul] at r₁ r₂
  have hN : B * X * Bᴴ ≠ 0 := by
    intro zero
    apply live
    calc X = (Bᴴ * B) * X * (Bᴴ * B) := by rw [iso, Matrix.one_mul, Matrix.mul_one]
      _ = Bᴴ * (B * X * Bᴴ) * B := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [zero, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨i, j, hij⟩ : ∃ i j, (B * X * Bᴴ) i j ≠ 0 := by
    by_contra none
    exact hN (Matrix.ext fun i j => by_contra fun h => none ⟨i, j, h⟩)
  have e₁ := congrFun (congrFun r₁ i) j
  have e₂ := congrFun (congrFun r₂ i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at e₁ e₂
  have t₁ : P.field.complexEmbedding s₁ ≠ 0 := (map_ne_zero _).mpr l₁
  have t₂ : P.field.complexEmbedding s₂ ≠ 0 := (map_ne_zero _).mpr l₂
  have hk : P.field.complexEmbedding (G₁.table i j * s₂ / (G₂.table i j * s₁)) = c := by
    rw [map_div₀, map_mul, map_mul, e₁, e₂]
    field_simp
  have k0 : G₁.table i j * s₂ / (G₂.table i j * s₁) ≠ 0 := by
    intro zero
    apply hc
    rw [← hk, zero, map_zero]
  refine ⟨G₂, s₂ * (G₁.table i j * s₂ / (G₂.table i j * s₁)), mul_ne_zero l₂ k0, ?_⟩
  rw [r₂, map_mul, hk, smul_smul]

end Bank

section Lift

variable {b : ℕ} {F : ExactFieldPresentation} (lift : P.field.K →+* F.K)
  (keep : ∀ z, F.complexEmbedding (lift z) = P.field.complexEmbedding z)
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {I J : Type} [Fintype I] [Fintype J]
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}

include keep in
/-- **Closure under conjugation up to nonzero multiples over the larger field.** If a nonzero
multiple of the complex conjugate of every map realisable over the given field is realisable, then
the same holds over the larger field. -/
theorem conjugate_smul_lift
    (conjugate : ∀ Y, Y ∈ R.currentCodeMapBank u v p q A B →
      ∃ c : ℂ, c ≠ 0 ∧ c • Y.map (starRingEnd ℂ) ∈ R.currentCodeMapBank u v p q A B) :
    ∀ Y, Y ∈ (R.coefficientExtend lift).currentCodeMapBank u v p q A B →
      ∃ c : ℂ, c ≠ 0 ∧ c • Y.map (starRingEnd ℂ) ∈
        (R.coefficientExtend lift).currentCodeMapBank u v p q A B := by
  intro Y hY
  obtain ⟨G, s, live, read⟩ := exists_of_mem_currentCodeMapBank_coefficientExtend lift keep hY
  have scaled : F.complexEmbedding s • Y ∈ R.currentCodeMapBank u v p q A B := by
    refine ⟨G, 1, one_ne_zero, ?_⟩
    rw [read, map_one, one_smul, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨c, hc, hmem⟩ := conjugate _ scaled
  refine ⟨c * star (F.complexEmbedding s),
    mul_ne_zero hc (star_ne_zero.mpr ((map_ne_zero _).mpr live)), ?_⟩
  have star_smul : (F.complexEmbedding s • Y).map (starRingEnd ℂ) =
      star (F.complexEmbedding s) • Y.map (starRingEnd ℂ) := by
    ext i j
    simp [Matrix.map_apply, Matrix.smul_apply]
  rw [star_smul, smul_smul] at hmem
  exact currentCodeMapBank_lift lift keep hmem

end Lift

variable {I : Type} [Fintype I] [DecidableEq I]
  {u : Fin a → Bool} {κ : Fin a → R.PortCurrent} (J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => orderedProductChart J J
local notation "word" => Fin.append u u
local notation "charge" => Fin.append κ κ
local notation "bank" => R.currentCodeMapBank word word charge charge pair pair
local notation "cupI" => (coordinateCupColumn : Matrix (I × I) Unit ℂ)

/-- The transpose of a realisable expectation is a realisable expectation, when the label wire is
closed under conjugation up to nonzero multiples: it is the entrywise conjugate of the Hermitian
matrix, a nonzero idempotent. -/
theorem transposeExpectation_of_conjugate_smul (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (conjugate : ∀ X, X ∈ bank → ∃ c : ℂ, c ≠ 0 ∧ c • X.map (starRingEnd ℂ) ∈ bank)
    {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word charge pair E) :
    SupportedAnchoredExpectation (I := I) R word charge pair Eᵀ := by
  have starTable : Eᵀ = E.map (starRingEnd ℂ) := by
    ext i j
    have h := congrArg star (congrArg (fun M : Matrix (I × I) (I × I) ℂ => M i j)
      (show Eᴴ = E from native.hermitian))
    simpa only [Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      star_star, starRingEnd_apply] using h
  have idem : Eᵀ * Eᵀ = Eᵀ := by rw [← Matrix.transpose_mul, native.idempotent.eq]
  have live : Eᵀ ≠ 0 := by
    intro zero
    have hE : E = 0 := by rw [← Matrix.transpose_transpose E, zero, Matrix.transpose_zero]
    obtain ⟨i⟩ := inhabited
    have fixed := native.uniform
    rw [hE, Matrix.zero_mulVec] at fixed
    exact zero_ne_one (congrFun fixed (i, i))
  obtain ⟨c, hc, scaled⟩ := conjugate E native.placed
  have placed : Eᵀ ∈ bank := by
    refine mem_currentCodeMapBank_of_smul_idempotent
      (one_inst_word _ _ (orderedProductChart_isometry J J iso iso)) idem
      live hc ?_
    rw [starTable]
    exact scaled
  refine ⟨placed, native.hermitian.transpose, ?_, ?_, ?_, ?_⟩
  · change Eᵀ * Eᵀ = Eᵀ
    exact idem
  · obtain ⟨Z, _, U, m, positive, read⟩ := native.kraus
    refine ⟨Z, inferInstance, U.map (starRingEnd ℂ), m, positive, ?_⟩
    rw [starTable, read, normalizedGramChannel_mapStar]
  · rw [starTable]
    apply mapStar_fixed _ _ native.identity
    rintro ⟨i, j⟩
    simp [entries, Matrix.one_apply]
  · rw [starTable]
    exact mapStar_fixed _ (fun _ => star_one ℂ) native.uniform

/-- The least expectation is real, when the label wire is closed under conjugation up to nonzero
multiples. -/
theorem real_of_common_of_conjugate_smul (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (conjugate : ∀ X, X ∈ bank → ∃ c : ℂ, c ≠ 0 ∧ c • X.map (starRingEnd ℂ) ∈ bank)
    {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word charge pair E)
    (common : ∀ A, SupportedAnchoredExpectation (I := I) R word charge pair A → E * A = E) :
    E.map (starRingEnd ℂ) = E := by
  have absorb := common Eᵀ (transposeExpectation_of_conjugate_smul J iso inhabited conjugate native)
  have reverse := congrArg Matrix.transpose absorb
  rw [Matrix.transpose_mul, Matrix.transpose_transpose] at reverse
  have equal : Eᵀ = E := reverse.symm.trans absorb
  ext i j
  calc
    star (E i j) = E j i := congrArg (fun A : Matrix (I × I) (I × I) ℂ => A j i)
      native.hermitian.eq
    _ = E i j := congrArg (fun A : Matrix (I × I) (I × I) ℂ => A i j) equal

open Classical in
private theorem paidChoiExpectation_smul [Nonempty I] (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 charge emptyPacketChart pair)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 charge 0 pair emptyPacketChart)
    (finite : FiniteLinesAt R word word charge charge)
    {E : Matrix (I × I) (I × I) ℂ} (placed : E ∈ bank)
    (kraus : ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (I × I) Z ℂ) (mass : ℕ),
      E = normalizedGramChannel U mass) (live : E ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∃ Q : Matrix (I × I) (I × I) ℂ,
      Q.IsHermitian ∧ IsIdempotentElem Q ∧ Q ≠ 0 ∧ adjacentChoiOperator E = (t : ℂ) • Q ∧
        Q ∈ bank := by
  have pairIso := orderedProductChart_isometry J J iso iso
  have positive : (adjacentChoiOperator E).PosSemidef := by
    obtain ⟨Z, _, V, m, read⟩ := kraus
    rw [read]
    exact adjacentChoiOperator_normalizedGramChannel_posSemidef V m
  have nz : adjacentChoiOperator E ≠ 0 := by
    intro zero
    exact live (adjacentChoiOperator_injective (zero.trans (show adjacentChoiOperator
      (0 : Matrix (I × I) (I × I) ℂ) = 0 from rfl).symm))
  exact R.exists_supportedPsdProjection_at pair (one_inst_word _ _ pairIso) _ positive nz
    (adjacentChoi_mem_bank_word J iso wire cup cap placed) finite

private theorem expectation_nonzero_smul (inhabited : Nonempty I)
    {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word charge pair E) : E ≠ 0 := by
  obtain ⟨i⟩ := inhabited
  intro zero
  have fixed := native.uniform
  rw [zero, Matrix.zero_mulVec] at fixed
  exact zero_ne_one (congrFun fixed (i, i))

private theorem expectation_kraus_smul {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word charge pair E) :
    ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (I × I) Z ℂ) (mass : ℕ),
      E = normalizedGramChannel U mass := by
  obtain ⟨Z, _, U, m, _, read⟩ := native.kraus
  exact ⟨Z, inferInstance, U, m, read⟩

open Classical in
/-- The least realisable expectation of a label wire closed under conjugation up to nonzero
multiples, its split model with multiplicity one and one block size, and the realisable projection
onto the commutant. -/
theorem exists_supportedFineUniformCode_of_conjugate_smul (iso : Jᴴ * J = 1)
    (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 charge emptyPacketChart pair)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 charge 0 pair emptyPacketChart)
    (conjugate : ∀ X, X ∈ bank → ∃ c : ℂ, c ≠ 0 ∧ c • X.map (starRingEnd ℂ) ∈ bank)
    (finite : FiniteLinesAt R word word charge charge)
    (seed : ∃ A, SupportedAnchoredExpectation (I := I) R word charge pair A) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word charge pair E ∧
      (∀ A, SupportedAnchoredExpectation (I := I) R word charge pair A → E * A = E ∧ A * E = E) ∧
      ∃ D : SplitExpectationModel I E,
        (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank := by
  have := inhabited
  have pairIso := orderedProductChart_isometry J J iso iso
  obtain ⟨E, actual, common⟩ :=
    SupportedAnchoredExpectation.exists_common_at (one_inst_word _ _ pairIso) inhabited finite seed
  obtain ⟨D⟩ : Nonempty (SplitExpectationModel I E) := by
    obtain ⟨Z, _, U, m, positive, read⟩ := actual.kraus
    have unit := actual.identity
    have adj := actual.hermitian
    have idem := actual.idempotent
    have trace : Eᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1 :=
      (show Eᴴ = E from adj).symm ▸ unit
    rw [read] at unit adj idem trace ⊢
    exact exists_splitExpectationModel U positive unit trace adj idem
  obtain ⟨t, _, Q, _, qIdem, _, read, _⟩ := paidChoiExpectation_smul J iso wire cup cap finite
    actual.placed (expectation_kraus_smul J actual) (expectation_nonzero_smul J inhabited actual)
  have mate := transposeExpectation_of_conjugate_smul J iso inhabited conjugate actual
  obtain ⟨u, uPos, Q', qAdj, qIdem', _, read', placed⟩ := paidChoiExpectation_smul J iso wire
    cup cap finite mate.placed (expectation_kraus_smul J mate) (expectation_nonzero_smul J inhabited mate)
  have code : Q' = D.commutantChannel :=
    D.commutantChannel_eq_of_transposedChoiProjection actual.hermitian Q' qAdj qIdem' (u : ℂ)
      (Complex.ofReal_ne_zero.mpr uPos.ne') read'
  rw [code] at placed
  have centre : D.centreChannel ∈ bank := by
    have paid := R.currentCodeMapBank_series (one_inst_word _ _ pairIso) placed actual.placed
    rwa [D.mul_commutantChannel_eq_centreChannel] at paid
  have centreLive : D.centreChannel ≠ 0 := by
    intro zero
    have fixed := D.centreChannel_identity
    rw [zero, Matrix.zero_mulVec] at fixed
    obtain ⟨i⟩ := inhabited
    exact zero_ne_one (by
      simpa only [entries, Pi.zero_apply, Matrix.one_apply_eq] using congrFun fixed (i, i))
  have centreKraus : ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (I × I) Z ℂ) (mass : ℕ),
      D.centreChannel = normalizedGramChannel U mass :=
    ⟨SplitBlockKrausLabels (fun a => D.size a * D.multiplicity a), inferInstance, _, 1, rfl⟩
  obtain ⟨v, _, Q'', _, centreIdem, _, centreRead, _⟩ :=
    paidChoiExpectation_smul J iso wire cup cap finite centre centreKraus centreLive
  have sizes (a b : Fin D.blockCount) :
      D.size a = D.size b ∧ D.multiplicity a = D.multiplicity b :=
    splitBlockSizeMultiplicity_equal D.size D.multiplicity D.size_pos D.multiplicity_pos
      ((D.size_div_multiplicity_eq_of_choiProjection Q qIdem (t : ℂ) read a).trans
        (D.size_div_multiplicity_eq_of_choiProjection Q qIdem (t : ℂ) read b).symm)
      ((D.size_mul_multiplicity_inv_of_centreChoi Q'' centreIdem (v : ℂ) centreRead a).trans
        (D.size_mul_multiplicity_inv_of_centreChoi Q'' centreIdem (v : ℂ) centreRead b).symm)
  obtain ⟨vacuum, one⟩ := D.exists_multiplicity_one_of_uniform inhabited actual.uniform
  exact ⟨E, actual, common, D, fun a => (sizes a vacuum).2.trans one, fun a b => (sizes a b).1,
    placed⟩

open Classical in
/-- The least realisable expectation of a label wire closed under conjugation up to nonzero
multiples equals its transpose, its split model has multiplicity one and one block size, the
projection onto the commutant is realisable, and exactly one minimal projection fixes `1`. -/
theorem exists_supportedFineUniformCode_labels_of_conjugate_smul (iso : Jᴴ * J = 1)
    (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 charge emptyPacketChart pair)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 charge 0 pair emptyPacketChart)
    (conjugate : ∀ X, X ∈ bank → ∃ c : ℂ, c ≠ 0 ∧ c • X.map (starRingEnd ℂ) ∈ bank)
    (finite : FiniteLinesAt R word word charge charge)
    (seed : ∃ A, SupportedAnchoredExpectation (I := I) R word charge pair A) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word charge pair E ∧
      (∀ A, SupportedAnchoredExpectation (I := I) R word charge pair A → E * A = E ∧ A * E = E) ∧
      Eᵀ = E ∧
      ∃ D : SplitExpectationModel I E,
        (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank ∧
        ∃! a₀ : Fin D.blockCount, ∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0 := by
  obtain ⟨E, actual, common, D, one, size, placed⟩ :=
    exists_supportedFineUniformCode_of_conjugate_smul J iso inhabited wire cup cap conjugate finite seed
  have realE := real_of_common_of_conjugate_smul J iso inhabited conjugate actual
    (fun A hA => (common A hA).1)
  have transpose : Eᵀ = E := by
    ext i j
    calc Eᵀ i j = star (E i j) := by
          simpa only [Matrix.transpose_apply, Matrix.conjTranspose_apply] using
            (congrFun (congrFun actual.hermitian.eq j) i).symm
      _ = E i j := congrFun (congrFun realE i) j
  have := inhabited
  exact ⟨E, actual, common, transpose, D, one, size, placed,
    D.existsUnique_atom_fixing_ones actual.uniform⟩

open Classical in
/-- **Theorem 13.6 (the labels of a wire), for a label wire on any string closed under
conjugation.** Let `V` be a label wire closed under conjugation: the range of a realisable projection
on the string `u`, whose legs have the degree classes `κ`, with the isometric chart `J` of its basis;
the copying tensor, its adjoint, the vector `1` and the adjoint of the cup are realisable, and the
entrywise conjugate of the matrix of every realisable map of `V ⊗ V` to itself is a nonzero complex
multiple of the matrix of a realisable map. Suppose that the weighted matrix has finitely many lines
at the boundary of four legs of `V`, two in and two out. Then among the realisable expectations there
is a least one `E`, with `E F = E = F E` for every other `F`; it equals its transpose; its split model
has multiplicity one and one block size (the commutant of its range is commutative, its minimal
projections `P_a` have one rank, and the range is the algebra of the matrices commuting with them);
the projection onto the commutant is realisable; and exactly one minimal projection `P_{a₀}` fixes
`1`. If moreover every realisable map of `V` to itself is torsion, then, with `n` the dimension of `V`
and `d` the number of the minimal projections, the `n` labels fall into `n / d` disjoint sets of `d`
elements each such that `P_{a₀}` is the sum of the averaging projections of these sets, and every
minimal projection has every diagonal entry `1 / d`, every entry at two elements of one set of
absolute value `1 / d`, and every entry at elements of two different sets zero. -/
theorem theorem_13_6_labelWire_full (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J)
    (copy : copyingTensor I ∈ R.currentCodeMapBank u word κ charge J pair)
    (copyAdj : (copyingTensor I)ᴴ ∈ R.currentCodeMapBank word u charge κ pair J)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      R.currentCodeMapBank Fin.elim0 u 0 κ emptyPacketChart J)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 charge 0 pair emptyPacketChart)
    (conjugate : ∀ X, X ∈ bank → ∃ c : ℂ, c ≠ 0 ∧ c • X.map (starRingEnd ℂ) ∈ bank)
    (finite : FiniteLinesAt R word word charge charge) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word charge pair E ∧
      (∀ A, SupportedAnchoredExpectation (I := I) R word charge pair A → E * A = E ∧ A * E = E) ∧
      Eᵀ = E ∧
      ∃ D : SplitExpectationModel I E,
        (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank ∧
        ∃ a₀ : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0) ∧
          (∀ b : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = b then 1 else 0) →
            b = a₀) ∧
          ((∀ M : Matrix I I ℂ, M ∈ R.currentCodeMapBank u u κ κ J J →
              SymPlGH.HasTorsionRatios (fun p : I × I => M p.1 p.2)) →
            ∃ Q : Finpartition (Finset.univ : Finset I),
              Q.parts.card = Fintype.card I / D.blockCount ∧
              (∀ T ∈ Q.parts, T.card = D.blockCount) ∧
              D.codeAtom a₀ = ∑ T ∈ Q.parts, averagingProjection T ∧
              (∀ a x, D.codeAtom a x x = 1 / D.blockCount) ∧
              (∀ a, ∀ T ∈ Q.parts, ∀ x ∈ T, ∀ y ∈ T, ‖D.codeAtom a x y‖ = 1 / D.blockCount) ∧
              (∀ a, ∀ T ∈ Q.parts, ∀ T' ∈ Q.parts, T ≠ T' → ∀ x ∈ T, ∀ y ∈ T',
                D.codeAtom a x y = 0)) := by
  have cup := wireCup_mem_bank_word J iso copy ones
  obtain ⟨E, actual, common, transpose, D, one, size, placed, a₀, line, only⟩ :=
    exists_supportedFineUniformCode_labels_of_conjugate_smul J iso inhabited wire cup cap conjugate
      finite ⟨1, expectation_ofWire_word J wire⟩
  refine ⟨E, actual, common, transpose, D, one, size, placed, a₀, line, fun b hb => only b hb,
    fun torsion => ?_⟩
  have := inhabited
  have pairIso := orderedProductChart_isometry J J iso iso
  let C := splitCodeAtoms D one size a₀ line
  have hQ := commutantChannel_apply_atoms D one a₀ (fun a => size a a₀)
  have sandwich : ∀ {X : Matrix (I × I) (I × I) ℂ}, X ∈ bank →
      (copyingTensor I)ᴴ * X * copyingTensor I ∈ R.currentCodeMapBank u u κ κ J J := by
    intro X hX
    have h1 := R.currentCodeMapBank_series (B := pair) (one_inst_word _ _ pairIso) copy hX
    have h2 := R.currentCodeMapBank_series (B := pair) (one_inst_word _ _ pairIso) h1 copyAdj
    simpa only [Matrix.mul_assoc] using h2
  have diag : ∀ a (y : I), star (D.codeAtom a y y) = D.codeAtom a y y := by
    intro a y
    have := congrFun (congrFun (D.codeAtom_hermitian a).eq y) y
    simpa [Matrix.conjTranspose_apply] using this
  have bmEq : (fun p : I × I => ((copyingTensor I)ᴴ * D.commutantChannel * copyingTensor I) p.1 p.2) =
      C.bm := by
    funext p
    rw [copyingTensor_sandwich_apply, hQ]
    simp only [CodeAtoms.bm, C, splitCodeAtoms, diag]
    rfl
  have fmEq : (fun p : I × I =>
      ((copyingTensor I)ᴴ * adjacentChoiOperator D.commutantChannel * copyingTensor I) p.2 p.1) =
      C.fm := by
    funext p
    rw [copyingTensor_sandwich_apply]
    simp only [adjacentChoiOperator, Matrix.of_apply]
    rw [hQ]
    simp only [CodeAtoms.fm, C, splitCodeAtoms]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  have flat : C.FlatInput := by
    constructor
    · rw [← bmEq]
      exact finitePointwiseRays_of_hasTorsionRatios (torsion _ (sandwich placed))
    · rw [← fmEq]
      exact finitePointwiseRays_of_hasTorsionRatios (hasTorsionRatios_comp (torsion _
        (sandwich (adjacentChoi_mem_bank_word J iso wire cup cap placed))) Prod.swap)
  obtain ⟨Q, h1, _, h3, h4, h5, h6, h7⟩ := C.wire_labels_sets flat
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [C, splitCodeAtoms, CodeAtoms.s] using h1
  · simpa [C, splitCodeAtoms, CodeAtoms.s] using h3
  · simpa [C, splitCodeAtoms] using h4
  · simpa [C, splitCodeAtoms, CodeAtoms.s] using h5
  · simpa [C, splitCodeAtoms, CodeAtoms.s] using h6
  · simpa [C, splitCodeAtoms] using h7

section Framed

variable {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D₀ : FramedProductData P₀ R₀)
  {ν : Fin a → D₀.residuePalette.PortCurrent}

local notation "charge₀" => Fin.append ν ν

open Classical in
/-- **Theorem 13.6 (the labels of a wire), for a label wire on any string, at the printed
hypotheses.** Let `𝒲` be given by framed product tables whose entries are roots of unity of a common
period, and let `V` be a label wire of `𝒲` closed under conjugation: the range of a realisable
projection on the string `u`, whose legs have the degree classes `ν`, with the isometric chart `J`
of its basis, whose copying tensor and vector `1` are realisable, and such that the entrywise
conjugate of the matrix of every realisable map of `V ⊗ V` to itself is a nonzero complex multiple of
the matrix of a realisable map. Suppose that `𝒲` has finitely many lines at the boundary of four legs
of `V`, two in and two out. Read the realisable maps over a number field `L` closed under conjugation
that contains the field of the tables (they are the nonzero multiples of the realisable maps over that
field). Then among the realisable expectations there is a least one `E`, with `E F = E = F E` for
every other `F`; it equals its transpose; its split model has multiplicity one and one block size (the
commutant of its range is commutative, its minimal projections `P_a` have one rank, and the range is
the algebra of the matrices commuting with them); the projection onto the commutant is realisable; and
exactly one minimal projection `P_{a₀}` fixes `1`. If moreover every realisable map of `V` to itself is
torsion, then, with `n` the dimension of `V` and `d` the number of the minimal projections, the `n`
labels fall into `n / d` disjoint sets of `d` elements each such that `P_{a₀}` is the sum of the
averaging projections of these sets, and every minimal projection has every diagonal entry `1 / d`,
every entry at two elements of one set of absolute value `1 / d`, and every entry at elements of two
different sets zero. -/
theorem theorem_13_6_labelWire_full_at (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1)
    (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ D₀.residuePalette.currentCodeMapBank u u ν ν J J)
    (copy : copyingTensor I ∈ D₀.residuePalette.currentCodeMapBank u word ν charge₀ J pair)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      D₀.residuePalette.currentCodeMapBank Fin.elim0 u 0 ν emptyPacketChart J)
    (conjugate : ∀ X, X ∈ D₀.residuePalette.currentCodeMapBank word word charge₀ charge₀ pair pair →
      ∃ c : ℂ, c ≠ 0 ∧ c • X.map (starRingEnd ℂ) ∈
        D₀.residuePalette.currentCodeMapBank word word charge₀ charge₀ pair pair)
    (finite : FiniteLinesAt D₀.residuePalette word word charge₀ charge₀) :
    ∃ (L : ExactFieldPresentation) (lift : D₀.presentation.field.K →+* L.K)
      (_keep : ∀ z, L.complexEmbedding (lift z) = D₀.presentation.field.complexEmbedding z),
      (∃ conj : L.K →+* L.K, ∀ z, L.complexEmbedding (conj z) = star (L.complexEmbedding z)) ∧
      ∃ E, SupportedAnchoredExpectation (I := I) (D₀.residuePalette.coefficientExtend lift) word charge₀
          pair E ∧
        (∀ A, SupportedAnchoredExpectation (I := I) (D₀.residuePalette.coefficientExtend lift) word charge₀
          pair A → E * A = E ∧ A * E = E) ∧
        Eᵀ = E ∧
        ∃ D : SplitExpectationModel I E,
          (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧
          D.commutantChannel ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank word word
            charge₀ charge₀ pair pair ∧
          ∃ a₀ : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0) ∧
            (∀ b : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = b then 1 else 0) →
              b = a₀) ∧
            ((∀ M : Matrix I I ℂ, M ∈ D₀.residuePalette.currentCodeMapBank u u ν ν J J →
                SymPlGH.HasTorsionRatios (fun p : I × I => M p.1 p.2)) →
              ∃ Q : Finpartition (Finset.univ : Finset I),
                Q.parts.card = Fintype.card I / D.blockCount ∧
                (∀ T ∈ Q.parts, T.card = D.blockCount) ∧
                D.codeAtom a₀ = ∑ T ∈ Q.parts, averagingProjection T ∧
                (∀ a x, D.codeAtom a x x = 1 / D.blockCount) ∧
                (∀ a, ∀ T ∈ Q.parts, ∀ x ∈ T, ∀ y ∈ T, ‖D.codeAtom a x y‖ = 1 / D.blockCount) ∧
                (∀ a, ∀ T ∈ Q.parts, ∀ T' ∈ Q.parts, T ≠ T' → ∀ x ∈ T, ∀ y ∈ T',
                  D.codeAtom a x y = 0)) := by
  obtain ⟨L, lift, keep, conj, compatible⟩ := exists_conjugateClosedExtension D₀.presentation.field
  obtain ⟨Mi⟩ := D₀.exists_bankAdjointData_coefficientExtend entryPeriod positive periodic lift keep conj
    compatible
  have wireL := currentCodeMapBank_lift (R := D₀.residuePalette) lift keep wire
  have copyL := currentCodeMapBank_lift (R := D₀.residuePalette) lift keep copy
  have onesL := currentCodeMapBank_lift (R := D₀.residuePalette) lift keep ones
  have cupL := wireCup_mem_bank_word J iso copyL onesL
  have capL := Mi.adjoint_mem cupL
  have copyAdjL := Mi.adjoint_mem copyL
  obtain ⟨E, actual, common, transpose, D, one, size, placed, a₀, line, only, sets⟩ :=
    theorem_13_6_labelWire_full J iso inhabited wireL copyL copyAdjL onesL capL
      (conjugate_smul_lift (R := D₀.residuePalette) lift keep conjugate)
      (finiteLinesAt_coefficientExtend (R := D₀.residuePalette) lift finite)
  refine ⟨L, lift, keep, ⟨conj, compatible⟩, E, actual, common, transpose, D, one, size, placed, a₀, line,
    only, fun torsion => sets fun M hM => ?_⟩
  obtain ⟨G, s, live, read⟩ := exists_of_mem_currentCodeMapBank_coefficientExtend
    (R := D₀.residuePalette) lift keep hM
  have scaled : L.complexEmbedding s • M ∈ D₀.residuePalette.currentCodeMapBank u u ν ν J J := by
    refine ⟨G, 1, one_ne_zero, ?_⟩
    rw [read, map_one, one_smul, Matrix.mul_smul, Matrix.smul_mul]
  exact hasTorsionRatios_of_smul ((map_ne_zero _).mpr live) (torsion _ scaled)

end Framed

/-- **Theorem 13.6**: the label wire on any string closed under conjugation, and the colour wire of
either side. -/
theorem theorem_13_6_printed_full :
    type_of% @theorem_13_6_labelWire_full_at ∧ type_of% @TwoSorted.theorem_13_6_colourWire_full :=
  ⟨@theorem_13_6_labelWire_full_at, @TwoSorted.theorem_13_6_colourWire_full⟩

/-- **Theorem 13.6 (the labels of a wire).** The printed statement: `SymPlGH.TwoSorted.LabelWireConj.theorem_13_6_printed_full`. -/
alias _root_.SymPlGH.TwoSorted.labelWire_labels_sets := SymPlGH.TwoSorted.LabelWireConj.theorem_13_6_printed_full

end SymPlGH.TwoSorted.LabelWireConj
