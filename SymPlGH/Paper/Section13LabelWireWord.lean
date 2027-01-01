module

public import SymPlGH.Paper.Section13LabelsPassAt
public import SymPlGH.Paper.Section13WireLabelsSetsInstances
public import SymPlGH.Problem.CurrentCodeMapBankAssociator

@[expose] public section

attribute [local simp] Function.swap

/-!
# A label wire on any string: the steps of Theorem 13.6

The label wire `V` is the range of a realisable projection on a string `u`, whose legs carry the
degree classes `κ`, with an isometric chart `J` given by its basis. The four legs of `V`, two in and
two out, form the string `u u` with the classes `κ κ`, and finiteness is asked at that boundary
only (`MarkedRectangularOperator.FiniteLinesAt`).

* `wireCup_mem_bank_word`: the cup `Δ 1` of the wire is realisable.
* `adjacentChoi_mem_bank_word`: the Choi operator of a realisable map of `V ⊗ V`, the four legs rotated, is
  realisable. It is `(cap ⊗ 1 ⊗ 1)(1 ⊗ X ⊗ 1)(1 ⊗ 1 ⊗ cup)`, built from realisable maps by
  juxtaposition and composition, with the cup of the wire and its adjoint.
* `exists_supportedFineUniformCode_labels_of_conjugate_word`: the least expectation, its transpose, its split model and the
  minimal projection fixing `1`, for a label wire closed under conjugation.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted.LabelWireWord

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r
local notation "emb" => P.field.complexEmbedding

/-! ### Strings of the wire -/

theorem append_apply_dite_word {α : Type*} {m k : ℕ} (x : Fin m → α) (y : Fin k → α) (i : Fin (m + k)) :
    Fin.append x y i = if h : (i : ℕ) < m then x ⟨i, h⟩ else y ⟨i - m, by omega⟩ := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, Fin.val_castAdd, j.isLt, dite_true]
  · have : ¬ ((Fin.natAdd m j : Fin (m + k)) : ℕ) < m := by simp
    rw [Fin.append_right, dite_eq_right_of_eq_false (eq_false this)]
    congr 1
    ext
    simp

theorem orderedProductChart_apply_word {m k : ℕ} {X Y : Type} (A : Matrix (Fin m → Colour) X ℂ)
    (B : Matrix (Fin k → Colour) Y ℂ) (pins : Fin (m + k) → Colour) (i : X) (j : Y) :
    orderedProductChart A B pins (i, j) =
      A (fun t => pins (Fin.castAdd k t)) i * B (fun t => pins (Fin.natAdd m t)) j := rfl

variable {a : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {u : Fin a → Bool} {κ : Fin a → R.PortCurrent}

local notation "word" => Fin.append u u
local notation "charge" => Fin.append κ κ
local notation "cupI" => (coordinateCupColumn : Matrix (I × I) Unit ℂ)

/-- The identity matrix does not depend on the decidability instance. -/
theorem one_inst_word {X : Type} (d₁ d₂ : DecidableEq X) {M : Matrix X X ℂ}
    (h : M = @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one X ℂ d₁ _ _))) :
    M = @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one X ℂ d₂ _ _)) := by
  obtain rfl := Subsingleton.elim d₁ d₂
  exact h

/-- The four legs `V (V V) V` regrouped as `(V V) (V V)`. -/
def regroupWord (I : Type) : (I × I) × (I × I) ≃ I × ((I × I) × I) where
  toFun p := (p.1.1, ((p.1.2, p.2.1), p.2.2))
  invFun p := ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem regroupWord_length : (a + a) + (a + a) = a + ((a + a) + a) := by omega

theorem regroupWord_string {α : Type*} (x : Fin a → α) :
    Fin.append x (Fin.append (Fin.append x x) x) ∘ Fin.cast regroupWord_length =
      Fin.append (Fin.append x x) (Fin.append x x) := by
  funext i
  have := i.isLt
  simp only [Function.comp_apply, append_apply_dite_word, Fin.val_cast]
  split_ifs <;> first | omega | (congr 1 <;> ext <;> (try simp) <;> omega)

theorem regroupWord_chart (J : Matrix (Fin a → Colour) I ℂ) :
    (orderedProductChart J (orderedProductChart (orderedProductChart J J) J)).submatrix
        (fun pins => pins ∘ Fin.cast regroupWord_length.symm) (regroupWord I) =
      orderedProductChart (orderedProductChart J J) (orderedProductChart J J) := by
  ext pins ⟨⟨x, y⟩, ⟨z, t⟩⟩
  simp only [Matrix.submatrix_apply, regroupWord, Equiv.coe_fn_mk, orderedProductChart_apply_word,
    Function.comp_apply, mul_assoc]
  have e {f g : Fin a → Fin ((a + a) + (a + a))} (h : ∀ k, (f k : ℕ) = g k) (w : I) :
      J (fun t => pins (f t)) w = J (fun t => pins (g t)) w :=
    congrArg (fun F => J F w) (funext fun k => congrArg pins (Fin.ext (h k)))
  refine congrArg₂ (· * ·) (e (fun k => ?_) x) (congrArg₂ (· * ·) (e (fun k => ?_) y)
    (congrArg₂ (· * ·) (e (fun k => ?_) z) (e (fun k => ?_) t))) <;>
  simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] <;> omega

theorem append_nil_word {α : Type*} {m : ℕ} (x : Fin m → α) (y : Fin 0 → α) :
    Fin.append x y ∘ Fin.cast (Nat.add_zero m).symm = x := by
  funext i
  have := i.isLt
  simp only [Function.comp_apply, append_apply_dite_word, Fin.val_cast]
  split_ifs <;> first | omega | (congr 1 <;> ext <;> (try simp) <;> omega)

theorem nil_append_word {α : Type*} {m : ℕ} (x : Fin 0 → α) (y : Fin m → α) :
    Fin.append x y ∘ Fin.cast (Nat.zero_add m).symm = y := by
  funext i
  have := i.isLt
  simp only [Function.comp_apply, append_apply_dite_word, Fin.val_cast]
  split_ifs <;> first | omega | (congr 1 <;> ext <;> (try simp) <;> omega)

theorem chart_nil_word {X : Type} {m : ℕ} (A : Matrix (Fin m → Colour) X ℂ) :
    (orderedProductChart A (emptyPacketChart : Matrix (Fin 0 → Colour) Unit ℂ)).submatrix
      (fun pins => pins ∘ Fin.cast (Nat.add_zero m).symm.symm) (Equiv.prodPUnit X).symm = A := by
  ext pins x
  simp only [Matrix.submatrix_apply, Equiv.prodPUnit_symm_apply, orderedProductChart_apply_word,
    emptyPacketChart, Matrix.of_apply, mul_one, Function.comp_apply]
  exact congrArg (fun F => A F x) (funext fun k => congrArg pins (Fin.ext (by simp)))

theorem nil_chart_word {X : Type} {m : ℕ} (A : Matrix (Fin m → Colour) X ℂ) :
    (orderedProductChart (emptyPacketChart : Matrix (Fin 0 → Colour) Unit ℂ) A).submatrix
      (fun pins => pins ∘ Fin.cast (Nat.zero_add m).symm.symm) (Equiv.punitProd X).symm = A := by
  ext pins x
  simp only [Matrix.submatrix_apply, Equiv.punitProd_symm_apply, orderedProductChart_apply_word,
    emptyPacketChart, Matrix.of_apply, one_mul, Function.comp_apply]
  exact congrArg (fun F => A F x) (funext fun k => congrArg pins (Fin.ext (by simp)))

/-- The cup `Δ 1 = ∑_a e_a ⊗ e_a` of the wire is realisable. -/
theorem wireCup_mem_bank_word (J : Matrix (Fin a → Colour) I ℂ) (iso : Jᴴ * J = 1)
    (copy : copyingTensor I ∈ R.currentCodeMapBank u word κ charge J (orderedProductChart J J))
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      R.currentCodeMapBank Fin.elim0 u 0 κ emptyPacketChart J) :
    cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 charge emptyPacketChart (orderedProductChart J J) := by
  have h := R.currentCodeMapBank_series (by convert iso) ones copy
  convert h using 1
  ext ⟨x, y⟩ v
  simp only [coordinateCupColumn, copyingTensor, Matrix.mul_apply, Matrix.of_apply, mul_one]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    by_cases hx : x = a
    · subst hx
      have hyx : y ≠ x := fun h => hxy h.symm
      simp [hyx]
    · simp [hx]

/-- **The Choi operator of a realisable map of `V ⊗ V` is realisable**: it is the composite
`(cap ⊗ 1 ⊗ 1)(1 ⊗ X ⊗ 1)(1 ⊗ 1 ⊗ cup)` of realisable maps, in the chart of the basis of the wire. -/
theorem adjacentChoi_mem_bank_word (J : Matrix (Fin a → Colour) I ℂ) (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 charge emptyPacketChart
      (orderedProductChart J J))
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 charge 0 (orderedProductChart J J)
      emptyPacketChart)
    {X : Matrix (I × I) (I × I) ℂ}
    (placed : X ∈ R.currentCodeMapBank word word charge charge (orderedProductChart J J)
      (orderedProductChart J J)) :
    adjacentChoiOperator X ∈ R.currentCodeMapBank word word charge charge (orderedProductChart J J)
      (orderedProductChart J J) := by
  have pairIso := orderedProductChart_isometry J J iso iso
  have quadIso := orderedProductChart_isometry _ _ pairIso pairIso
  have one2 : (1 : Matrix (I × I) (I × I) ℂ) ∈ R.currentCodeMapBank word word charge charge
      (orderedProductChart J J) (orderedProductChart J J) := by
    simpa only [Matrix.one_kronecker_one] using R.currentCodeMapBank_parallel wire wire
  have S1 := R.currentCodeMapBank_parallel one2 cup
  have S2raw := R.currentCodeMapBank_parallel wire (R.currentCodeMapBank_parallel placed wire)
  have S2 := R.currentCodeMapBank_recastCuts S2raw regroupWord_length regroupWord_length
    (regroupWord_string u) (regroupWord_string u) (regroupWord_string κ) (regroupWord_string κ)
    (regroupWord I) (regroupWord I) (regroupWord_chart J) (regroupWord_chart J)
  have S3 := R.currentCodeMapBank_parallel cap one2
  have T := R.currentCodeMapBank_series (one_inst_word _ _ quadIso)
    (R.currentCodeMapBank_series (one_inst_word _ _ quadIso) S1 S2) S3
  have F := R.currentCodeMapBank_recastCuts T (Nat.add_zero (a + a)).symm (Nat.zero_add (a + a)).symm
    (append_nil_word word Fin.elim0) (nil_append_word Fin.elim0 word)
    (append_nil_word charge 0) (nil_append_word 0 charge)
    (Equiv.prodPUnit (I × I)).symm (Equiv.punitProd (I × I)).symm
    (chart_nil_word (orderedProductChart J J)) (nil_chart_word (orderedProductChart J J))
  convert F using 1
  have hU : ∀ (y : (I × I) × (I × I)) (q : I × I),
      (((1 : Matrix I I ℂ) ⊗ₖ (X ⊗ₖ (1 : Matrix I I ℂ))).submatrix (regroupWord I) (regroupWord I) *
        ((1 : Matrix (I × I) (I × I) ℂ) ⊗ₖ cupI)) y (q, ()) =
        if y.1.1 = q.1 then X (y.1.2, y.2.1) (q.2, y.2.2) else 0 := by
    rintro ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩ ⟨q1, q2⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, regroupWord,
      Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, Matrix.one_apply, coordinateCupColumn,
      Matrix.of_apply, Prod.mk.injEq]
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.submatrix_apply, Equiv.punitProd_symm_apply, Equiv.prodPUnit_symm_apply]
  rw [Matrix.mul_apply]
  simp only [hU]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    coordinateCupColumn, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, adjacentChoiOperator]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]

/-! ### The least expectation of a label wire closed under conjugation -/

variable (J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => (orderedProductChart J J)
local notation "bank" => R.currentCodeMapBank word word charge charge (orderedProductChart J J)
  (orderedProductChart J J)

/-- The transpose of a realisable expectation is a realisable expectation, when the label wire is
closed under conjugation: it is the entrywise conjugate of the Hermitian matrix. -/
theorem transposeExpectation_of_conjugate_word
    (conjugate : ∀ X, X ∈ bank → X.map (starRingEnd ℂ) ∈ bank)
    {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word charge pair E) :
    SupportedAnchoredExpectation (I := I) R word charge pair Eᵀ := by
  have starTable : Eᵀ = E.map (starRingEnd ℂ) := by
    ext i j
    have h := congrArg star (congrArg (fun M : Matrix (I × I) (I × I) ℂ => M i j)
      (show Eᴴ = E from native.hermitian))
    simpa only [Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      star_star, starRingEnd_apply] using h
  refine ⟨starTable ▸ conjugate E native.placed, native.hermitian.transpose, ?_, ?_, ?_, ?_⟩
  · change Eᵀ * Eᵀ = Eᵀ
    rw [← Matrix.transpose_mul, native.idempotent.eq]
  · obtain ⟨Z, _, U, m, positive, read⟩ := native.kraus
    refine ⟨Z, inferInstance, U.map (starRingEnd ℂ), m, positive, ?_⟩
    rw [starTable, read, normalizedGramChannel_mapStar]
  · rw [starTable]
    apply mapStar_fixed _ _ native.identity
    rintro ⟨i, j⟩
    simp [entries, Matrix.one_apply]
  · rw [starTable]
    exact mapStar_fixed _ (fun _ => star_one ℂ) native.uniform

/-- The least expectation is real, when the label wire is closed under conjugation. -/
theorem real_of_common_of_conjugate_word
    (conjugate : ∀ X, X ∈ bank → X.map (starRingEnd ℂ) ∈ bank)
    {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word charge pair E)
    (common : ∀ A, SupportedAnchoredExpectation (I := I) R word charge pair A → E * A = E) :
    E.map (starRingEnd ℂ) = E := by
  have absorb := common Eᵀ (transposeExpectation_of_conjugate_word J conjugate native)
  have reverse := congrArg Matrix.transpose absorb
  rw [Matrix.transpose_mul, Matrix.transpose_transpose] at reverse
  have equal : Eᵀ = E := reverse.symm.trans absorb
  ext i j
  calc
    star (E i j) = E j i := congrArg (fun A : Matrix (I × I) (I × I) ℂ => A j i)
      native.hermitian.eq
    _ = E i j := congrArg (fun A : Matrix (I × I) (I × I) ℂ => A i j) equal

private theorem paidChoiExpectation_word [Nonempty I] (iso : Jᴴ * J = 1)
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

private theorem expectation_nonzero_word (inhabited : Nonempty I)
    {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word charge pair E) : E ≠ 0 := by
  obtain ⟨i⟩ := inhabited
  intro zero
  have fixed := native.uniform
  rw [zero, Matrix.zero_mulVec] at fixed
  exact zero_ne_one (congrFun fixed (i, i))

private theorem expectation_kraus_word {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word charge pair E) :
    ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (I × I) Z ℂ) (mass : ℕ),
      E = normalizedGramChannel U mass := by
  obtain ⟨Z, _, U, m, _, read⟩ := native.kraus
  exact ⟨Z, inferInstance, U, m, read⟩

/-- The least realisable expectation of a label wire closed under conjugation, its split model with
multiplicity one and one block size, and the realisable projection onto the commutant. -/
theorem exists_supportedFineUniformCode_of_conjugate_word (iso : Jᴴ * J = 1)
    (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 charge emptyPacketChart pair)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 charge 0 pair emptyPacketChart)
    (conjugate : ∀ X, X ∈ bank → X.map (starRingEnd ℂ) ∈ bank)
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
  obtain ⟨t, _, Q, _, qIdem, _, read, _⟩ := paidChoiExpectation_word J iso wire cup cap finite
    actual.placed (expectation_kraus_word J actual) (expectation_nonzero_word J inhabited actual)
  have mate := transposeExpectation_of_conjugate_word J conjugate actual
  obtain ⟨u, uPos, Q', qAdj, qIdem', _, read', placed⟩ := paidChoiExpectation_word J iso wire
    cup cap finite mate.placed (expectation_kraus_word J mate) (expectation_nonzero_word J inhabited mate)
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
    paidChoiExpectation_word J iso wire cup cap finite centre centreKraus centreLive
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

/-- **Theorem 13.6, the labels of a label wire closed under conjugation.** Let the label wire be
the range of a realisable projection on the string `u` with the degree classes `κ`, with an isometric chart
`J` given by its basis, whose cup `∑_a e_a ⊗ e_a` and the adjoint of the cup are realisable (as they
are for the equality structure of a label wire), and suppose the wire is closed under conjugation:
the entrywise conjugate of the matrix of every realisable map of `V ⊗ V` to itself is the matrix of
a realisable map. Suppose finitely many lines at the boundary of four legs of the wire, and that a
realisable expectation exists. Then there is a least realisable expectation `E`; it is equal to its
transpose; in split coordinates its range is a direct sum of full matrix algebras with multiplicity
one and one block size; the projection onto the commutant of its range is realisable; and exactly
one minimal projection of that commutant fixes the vector `1`, every other one killing it. -/
theorem exists_supportedFineUniformCode_labels_of_conjugate_word (iso : Jᴴ * J = 1)
    (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 charge emptyPacketChart pair)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 charge 0 pair emptyPacketChart)
    (conjugate : ∀ X, X ∈ bank → X.map (starRingEnd ℂ) ∈ bank)
    (finite : FiniteLinesAt R word word charge charge)
    (seed : ∃ A, SupportedAnchoredExpectation (I := I) R word charge pair A) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word charge pair E ∧
      (∀ A, SupportedAnchoredExpectation (I := I) R word charge pair A → E * A = E ∧ A * E = E) ∧
      Eᵀ = E ∧
      ∃ D : SplitExpectationModel I E,
        (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank ∧
        ∃! a₀ : Fin D.blockCount, ∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0 := by
  obtain ⟨E, actual, common, D, one, size, placed⟩ :=
    exists_supportedFineUniformCode_of_conjugate_word J iso inhabited wire cup cap conjugate finite seed
  have realE := real_of_common_of_conjugate_word J conjugate actual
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


/-- The identity of `V ⊗ V` is a realisable expectation. -/
theorem expectation_ofWire_word
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J) :
    SupportedAnchoredExpectation (I := I) R word charge pair 1 := by
  have place : (1 : Matrix (I × I) (I × I) ℂ) ∈ bank := by
    simpa only [Matrix.one_kronecker_one] using R.currentCodeMapBank_parallel wire wire
  refine ⟨place,Matrix.isHermitian_one,by simp [IsIdempotentElem],?_,by simp,by simp⟩
  let F : Matrix (I × I) Unit ℂ := Matrix.of fun ab _ => if ab.1 = ab.2 then 1 else 0
  refine ⟨Unit,inferInstance,F,1,Nat.one_pos,?_⟩
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [normalizedGramChannel,Nat.cast_one,inv_one,one_smul,adjacentChoiOperator,Matrix.of_apply,
    Matrix.mul_apply,Fintype.sum_unique,Matrix.conjTranspose_apply,Matrix.one_apply,Prod.mk.injEq,F]
  by_cases ac : a = c
  · subst c
    by_cases bd : b = d
    · subst d
      simp
    · simp [bd,Ne.symm bd]
  · simp [ac,Ne.symm ac]

end SymPlGH.TwoSorted.LabelWireWord
