module

public import SymPlGH.Paper.Section13LabelWireCode
public import SymPlGH.Problem.NativeFine.NativeFineMatrixHost
public import SymPlGH.Problem.CurrentCodeMapBankTrace
public import SymPlGH.Even.Direct.BentCupChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# The labels of a label wire closed under conjugation

Theorem 13.6 of the paper for a label wire that is closed under conjugation, with no reality
assumption on its basis. The label wire `V` is the range of a realisable projection on one leg of
the degree class `0`, given by an isometric chart `J` (its basis vectors are the columns of `J`).
Its equality structure gives the cup `∑_a e_a ⊗ e_a` of the wire and its adjoint as realisable
maps. It is *closed under conjugation* when the entrywise complex conjugate of the matrix of every
realisable map of `V ⊗ V` to itself is again the matrix of a realisable map.

The proof of the theorem uses the complex conjugate of a realisable map at two places, and both
are supplied here from these hypotheses alone:

* the transpose of a realisable expectation is realisable, since it is the entrywise conjugate of
  the Hermitian matrix (`transposeExpectation_of_conjugate`);
* the Choi operator (the quarter turn of the four legs) of a realisable map of `V ⊗ V` is
  realisable (`adjacentChoi_mem_bank_of_wireCup`). Turning the legs gives the Choi operator in the
  charts `J ⊗ J̄` and `J̄ ⊗ J`, where `J̄` is the conjugate chart (`rotateNeutralChannel_table_conj`).
  The identity of `V` from the chart `J̄` to the chart `J` is realisable, as the partial trace of the
  cup of the wire against the cap of the bent wire (`one_mem_bank_fromConj`), and so is the identity
  from `J` to `J̄`, as the partial trace of the bent wire against the adjoint of the cup of the wire
  (`one_mem_bank_toConj`). Composing with them returns the Choi operator to the chart `J ⊗ J`.

With these two facts the rest of the proof is that of `exists_supportedFineUniformCode`
(`exists_supportedFineUniformCode_of_conjugate`, `exists_supportedFineUniformCode_labels_of_conjugate`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r
local notation "emb" => P.field.complexEmbedding

/-! ### Charts -/

/-- A bank member is a member at any other charts and matrix with the same table. -/
theorem mem_bank_of_table_eq {a b : ℕ} {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I']
    [Fintype J'] {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent}
    {q : Fin b → R.PortCurrent} {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {A' : Matrix (Fin a → Colour) I' ℂ} {B' : Matrix (Fin b → Colour) J' ℂ}
    {M : Matrix J I ℂ} {M' : Matrix J' I' ℂ} (h : M ∈ R.currentCodeMapBank u v p q A B)
    (e : B * M * Aᴴ = B' * M' * A'ᴴ) : M' ∈ R.currentCodeMapBank u v p q A' B' := by
  obtain ⟨G, s, live, read⟩ := h
  exact ⟨G, s, live, by rw [read, e]⟩

theorem triple_apply {α β κ μ : Type} [Fintype κ] [Fintype μ] (K₁ : Matrix α κ ℂ) (Y : Matrix κ μ ℂ)
    (K₂ : Matrix β μ ℂ) (i : α) (j : β) :
    (K₁ * Y * K₂ᴴ) i j = ∑ k, ∑ m, K₁ i k * Y k m * star (K₂ j m) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem orderedProductChart_append {n m : ℕ} {X Y : Type} (A : Matrix (Fin n → Colour) X ℂ)
    (B : Matrix (Fin m → Colour) Y ℂ) (x : Fin n → Colour) (y : Fin m → Colour) (i : X) (j : Y) :
    orderedProductChart A B (Fin.append x y) (i, j) = A x i * B y j := by
  change (A ⊗ₖ B) ((Fin.appendEquiv n m).symm (Fin.appendEquiv n m (x, y))) (i, j) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem emptyPacketChart_isometry :
    (emptyPacketChart : Matrix (Fin 0 → Colour) Unit ℂ)ᴴ *
      (emptyPacketChart : Matrix (Fin 0 → Colour) Unit ℂ) = 1 := by
  ext u v
  simp [emptyPacketChart, Matrix.mul_apply]

variable {I : Type} [Fintype I] [DecidableEq I] {side : Bool}

/-- The conjugate chart: the entrywise complex conjugates of the basis vectors. -/
def conjChart (J : Matrix (Fin 1 → Colour) I ℂ) : Matrix (Fin 1 → Colour) I ℂ :=
  J.map (starRingEnd ℂ)

theorem conjChart_isometry {J : Matrix (Fin 1 → Colour) I ℂ} (iso : Jᴴ * J = 1) :
    (conjChart J)ᴴ * conjChart J = 1 := by
  have e : (conjChart J)ᴴ = (Jᴴ).map (starRingEnd ℂ) := by ext i j; rfl
  rw [e, conjChart, ← Matrix.map_mul, iso, Matrix.map_one _ (map_zero _) (map_one _)]

theorem reverseDualProbeChart_one (J : Matrix (Fin 1 → Colour) I ℂ) :
    reverseDualProbeChart J = conjChart J := by
  ext p i
  have hp : p ∘ Fin.rev = p := funext fun k => congrArg p (Subsingleton.elim _ _)
  change star (J (p ∘ Fin.rev) i) = _
  rw [hp]; rfl

local notation "site" => (fun _ : Fin 1 => side)
local notation "word" => neutralChannelWord side
local notation "cupI" => (coordinateCupColumn : Matrix (I × I) Unit ℂ)

theorem zeroAppend_one :
    Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) = 0 := by
  funext z
  fin_cases z <;> rfl

theorem negRev_zero_eq {n : ℕ} : (fun i : Fin n => -(0 : Fin n → R.PortCurrent) i.rev) = 0 := by
  funext i; simp

/-- The bent wire: the vector `∑_a e_a ⊗ \bar e_a`, realisable in the charts `J` and `J̄`. -/
theorem bentWire_mem_bank [Nonempty I] (J : Matrix (Fin 1 → Colour) I ℂ)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J) :
    cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart
      (orderedProductChart J (conjChart J)) := by
  have bent := R.currentCodeMapBank_bendIdentity J wire
  have zeroInput : (Fin.elim0 : Fin 0 → R.PortCurrent) = 0 := funext fun i => i.elim0
  have reverse : (site ∘ Fin.rev : Fin 1 → Bool) = site := rfl
  rw [bentCupInclusion_eq_orderedProductChart, reverseDualProbeChart_one] at bent
  simpa only [negRev_zero_eq, zeroInput, reverse, zeroAppend_one] using bent

/-- The cap of the bent wire, realisable in the charts `J` and `J̄`. -/
theorem bentCap_mem_bank [Nonempty I] (J : Matrix (Fin 1 → Colour) I ℂ)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J) :
    cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 0 0 (orderedProductChart J (conjChart J))
      emptyPacketChart := by
  have turned := R.currentCodeMapBank_dualTranspose (bentWire_mem_bank J wire)
  have w1 : (word ∘ Fin.rev : Fin 2 → Bool) = word := by funext i; fin_cases i <;> rfl
  have w0 : ((Fin.elim0 : Fin 0 → Bool) ∘ Fin.rev) = Fin.elim0 := Subsingleton.elim _ _
  have zeroInput : (Fin.elim0 : Fin 0 → R.PortCurrent) = 0 := funext fun i => i.elim0
  rw [w1, w0, negRev_zero_eq, negRev_zero_eq] at turned
  refine mem_bank_of_table_eq turned ?_
  ext u pins
  obtain ⟨⟨x, y⟩, rfl⟩ := (Fin.appendEquiv 1 1).surjective pins
  rw [triple_apply, triple_apply]
  have hrev : (Fin.appendEquiv 1 1 (x, y) ∘ Fin.rev) = Fin.append y x := by
    funext i; fin_cases i <;> rfl
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  obtain ⟨i, j⟩ := m
  by_cases hij : i = j
  · subst hij
    have e1 : reverseDualProbeChart (orderedProductChart J (conjChart J))
        (Fin.appendEquiv 1 1 (x, y)) (i, i) = orderedProductChart J (conjChart J)
        (Fin.appendEquiv 1 1 (x, y)) (i, i) := by
      change star (orderedProductChart J (conjChart J) (Fin.appendEquiv 1 1 (x, y) ∘ Fin.rev) (i, i)) = _
      rw [hrev]
      change star (orderedProductChart J (conjChart J) (Fin.append y x) (i, i)) =
        orderedProductChart J (conjChart J) (Fin.append x y) (i, i)
      rw [orderedProductChart_append, orderedProductChart_append]
      simp only [conjChart, Matrix.map_apply, star_mul', RCLike.star_def, Complex.conj_conj]
      ring
    have e2 : reverseDualProbeChart (emptyPacketChart : Matrix (Fin 0 → Colour) Unit ℂ) u k =
        emptyPacketChart u k := by
      simp [reverseDualProbeChart, emptyPacketChart]
    rw [e1, e2]; simp [coordinateCupColumn]
  · simp [coordinateCupColumn, hij]

/-- **The identity from `J` to `J̄` is realisable**: the partial trace of the bent wire against the
adjoint of the cup of the wire. -/
theorem one_mem_bank_toConj [Nonempty I] (J : Matrix (Fin 1 → Colour) I ℂ) (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 0 0 (orderedProductChart J J)
      emptyPacketChart) :
    (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J (conjChart J) := by
  have M := R.currentCodeMapBank_series (by convert emptyPacketChart_isometry (l := l) (r := r)) cap (bentWire_mem_bank J wire)
  have tr := R.currentCodeMapBank_traceFirst (probe := site) (u := site) (v := site) iso M
  convert tr using 1
  ext b a
  simp [traceFirstFactor, Matrix.mul_apply, coordinateCupColumn, Matrix.one_apply, eq_comm]

/-- **The identity from `J̄` to `J` is realisable**: the partial trace of the cup of the wire against
the cap of the bent wire. -/
theorem one_mem_bank_fromConj [Nonempty I] (J : Matrix (Fin 1 → Colour) I ℂ) (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart
      (orderedProductChart J J)) :
    (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 (conjChart J) J := by
  have M := R.currentCodeMapBank_series (by convert emptyPacketChart_isometry (l := l) (r := r)) (bentCap_mem_bank J wire) cup
  have tr := R.currentCodeMapBank_traceFirst (probe := site) (u := site) (v := site) iso M
  convert tr using 1
  ext b a
  simp [traceFirstFactor, Matrix.mul_apply, coordinateCupColumn, Matrix.one_apply, eq_comm]

/-! ### The quarter turn -/

private theorem append_point (a b : Fin 1 → Colour) : Fin.append a b = ![a 0, b 0] := by
  funext j
  fin_cases j <;> rfl

/-- Turning the four legs of a realisable map of `V ⊗ V` gives its Choi operator in the charts
`J ⊗ J̄` (outputs) and `J̄ ⊗ J` (inputs). -/
theorem rotateNeutralChannel_table_conj (J : Matrix (Fin 1 → Colour) I ℂ)
    (G : MarkedRectangularOperator R word word 0 0) (X : Matrix (I × I) (I × I) ℂ) (s : P.field.K)
    (read : G.table.map emb = emb s • (orderedProductChart J J * X * (orderedProductChart J J)ᴴ)) :
    G.rotateNeutralChannel.table.map emb = emb s • (orderedProductChart J (conjChart J) *
      adjacentChoiOperator X * (orderedProductChart (conjChart J) J)ᴴ) := by
  ext out input
  obtain ⟨⟨a, b⟩, rfl⟩ := (Fin.appendEquiv 1 1).surjective out
  obtain ⟨⟨c, d⟩, rfl⟩ := (Fin.appendEquiv 1 1).surjective input
  have turn : G.rotateNeutralChannel.table (Fin.append a b) (Fin.append c d) =
      G.table (Fin.append c a) (Fin.append d b) := by
    rw [append_point a b, append_point c d, G.table_rotateNeutralChannel, ← append_point c a,
      ← append_point d b]
  have entry := congrArg (fun M : Matrix (Fin 2 → Colour) (Fin 2 → Colour) ℂ =>
    M (Fin.append c a) (Fin.append d b)) read
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at entry ⊢
  change emb (G.rotateNeutralChannel.table (Fin.append a b) (Fin.append c d)) =
    emb s * (orderedProductChart J (conjChart J) * adjacentChoiOperator X *
      (orderedProductChart (conjChart J) J)ᴴ) (Fin.append a b) (Fin.append c d)
  rw [turn, entry]
  congr 1
  rw [triple_apply, triple_apply, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : ((I × I) × (I × I)) ≃ ((I × I) × (I × I)) :=
    ⟨fun t => ((t.1.2, t.2.2), (t.1.1, t.2.1)), fun t => ((t.2.1, t.1.1), (t.2.2, t.1.2)),
      fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv e _ _ fun t => ?_
  obtain ⟨⟨x, y⟩, ⟨z, w⟩⟩ := t
  simp only [e, Equiv.coe_fn_mk, orderedProductChart_append, adjacentChoiOperator, Matrix.of_apply,
    conjChart, Matrix.map_apply, star_mul', RCLike.star_def, Complex.conj_conj]
  ring

variable (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => (orderedProductChart J J)
local notation "bank" => R.currentCodeMapBank word word 0 0 (orderedProductChart J J)
  (orderedProductChart J J)

/-- **The Choi operator of a realisable map of a label wire is realisable**, from the cup of the wire
and its adjoint, with no reality assumption on the basis. -/
theorem adjacentChoi_mem_bank_of_wireCup [Nonempty I] (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart pair)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 0 0 pair emptyPacketChart)
    {X : Matrix (I × I) (I × I) ℂ} (placed : X ∈ bank) :
    adjacentChoiOperator X ∈ bank := by
  obtain ⟨G, s, live, read⟩ := placed
  have turned : adjacentChoiOperator X ∈ R.currentCodeMapBank word word 0 0
      (orderedProductChart (conjChart J) J) (orderedProductChart J (conjChart J)) :=
    ⟨G.rotateNeutralChannel, s, live, rotateNeutralChannel_table_conj J G X s read⟩
  have isoBar := conjChart_isometry iso
  have outFix := R.currentCodeMapBank_parallel wire (one_mem_bank_fromConj J iso wire cup)
  have inFix := R.currentCodeMapBank_parallel (one_mem_bank_toConj J iso wire cap) wire
  rw [zeroAppend_one, Matrix.one_kronecker_one] at outFix inFix
  have step := R.currentCodeMapBank_series (by convert orderedProductChart_isometry J (conjChart J) iso isoBar)
    turned outFix
  have step' := R.currentCodeMapBank_series (by convert orderedProductChart_isometry (conjChart J) J isoBar iso)
    inFix step
  simpa only [Matrix.one_mul, Matrix.mul_one] using step'

/-! ### Transpose and the least expectation -/

/-- The transpose of a realisable expectation is a realisable expectation, when the label wire is
closed under conjugation: it is the entrywise conjugate of the Hermitian matrix. -/
theorem transposeExpectation_of_conjugate
    (conjugate : ∀ X, X ∈ bank → X.map (starRingEnd ℂ) ∈ bank)
    {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word 0 pair E) :
    SupportedAnchoredExpectation (I := I) R word 0 pair Eᵀ := by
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
theorem SupportedAnchoredExpectation.real_of_common_of_conjugate
    (conjugate : ∀ X, X ∈ bank → X.map (starRingEnd ℂ) ∈ bank)
    {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word 0 pair E)
    (common : ∀ A, SupportedAnchoredExpectation (I := I) R word 0 pair A → E * A = E) :
    E.map (starRingEnd ℂ) = E := by
  have absorb := common Eᵀ (transposeExpectation_of_conjugate J conjugate native)
  have reverse := congrArg Matrix.transpose absorb
  rw [Matrix.transpose_mul, Matrix.transpose_transpose] at reverse
  have equal : Eᵀ = E := reverse.symm.trans absorb
  ext i j
  calc
    star (E i j) = E j i := congrArg (fun A : Matrix (I × I) (I × I) ℂ => A j i)
      native.hermitian.eq
    _ = E i j := congrArg (fun A : Matrix (I × I) (I × I) ℂ => A i j) equal

private theorem paidChoiExpectation_of_wireCup [Nonempty I] (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart pair)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 0 0 pair emptyPacketChart)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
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
  exact R.exists_supportedPsdProjection pair (by convert pairIso) _ positive nz
    (adjacentChoi_mem_bank_of_wireCup J iso wire cup cap placed) finite

private theorem expectation_nonzero' (inhabited : Nonempty I)
    {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word 0 pair E) : E ≠ 0 := by
  obtain ⟨i⟩ := inhabited
  intro zero
  have fixed := native.uniform
  rw [zero, Matrix.zero_mulVec] at fixed
  exact zero_ne_one (congrFun fixed (i, i))

private theorem expectation_kraus' {E : Matrix (I × I) (I × I) ℂ}
    (native : SupportedAnchoredExpectation (I := I) R word 0 pair E) :
    ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (I × I) Z ℂ) (mass : ℕ),
      E = normalizedGramChannel U mass := by
  obtain ⟨Z, _, U, m, _, read⟩ := native.kraus
  exact ⟨Z, inferInstance, U, m, read⟩

/-- The least realisable expectation of a label wire closed under conjugation, its split model with
multiplicity one and one block size, and the realisable projection onto the commutant. -/
theorem exists_supportedFineUniformCode_of_conjugate (iso : Jᴴ * J = 1)
    (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart pair)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 0 0 pair emptyPacketChart)
    (conjugate : ∀ X, X ∈ bank → X.map (starRingEnd ℂ) ∈ bank)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    (seed : ∃ A, SupportedAnchoredExpectation (I := I) R word 0 pair A) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word 0 pair E ∧
      (∀ A, SupportedAnchoredExpectation (I := I) R word 0 pair A → E * A = E ∧ A * E = E) ∧
      ∃ D : SplitExpectationModel I E,
        (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank := by
  have := inhabited
  have pairIso := orderedProductChart_isometry J J iso iso
  obtain ⟨E, actual, common⟩ :=
    SupportedAnchoredExpectation.exists_common (by convert pairIso) inhabited finite seed
  obtain ⟨D⟩ : Nonempty (SplitExpectationModel I E) := by
    obtain ⟨Z, _, U, m, positive, read⟩ := actual.kraus
    have unit := actual.identity
    have adj := actual.hermitian
    have idem := actual.idempotent
    have trace : Eᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1 :=
      (show Eᴴ = E from adj).symm ▸ unit
    rw [read] at unit adj idem trace ⊢
    exact exists_splitExpectationModel U positive unit trace adj idem
  obtain ⟨t, _, Q, _, qIdem, _, read, _⟩ := paidChoiExpectation_of_wireCup J iso wire cup cap finite
    actual.placed (expectation_kraus' J actual) (expectation_nonzero' J inhabited actual)
  have mate := transposeExpectation_of_conjugate J conjugate actual
  obtain ⟨u, uPos, Q', qAdj, qIdem', _, read', placed⟩ := paidChoiExpectation_of_wireCup J iso wire
    cup cap finite mate.placed (expectation_kraus' J mate) (expectation_nonzero' J inhabited mate)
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
    rw [zero, Matrix.zero_mulVec] at fixed
    obtain ⟨i⟩ := inhabited
    exact zero_ne_one (by
      simpa only [entries, Pi.zero_apply, Matrix.one_apply_eq] using congrFun fixed (i, i))
  have centreKraus : ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (I × I) Z ℂ) (mass : ℕ),
      D.centreChannel = normalizedGramChannel U mass :=
    ⟨SplitBlockKrausLabels (fun a => D.size a * D.multiplicity a), inferInstance, _, 1, rfl⟩
  obtain ⟨v, _, Q'', _, centreIdem, _, centreRead, _⟩ :=
    paidChoiExpectation_of_wireCup J iso wire cup cap finite centre centreKraus centreLive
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
the range of a realisable projection on one leg of the degree class `0`, with an isometric chart
`J` given by its basis, whose cup `∑_a e_a ⊗ e_a` and the adjoint of the cup are realisable (as they
are for the equality structure of a label wire), and suppose the wire is closed under conjugation:
the entrywise conjugate of the matrix of every realisable map of `V ⊗ V` to itself is the matrix of
a realisable map. Suppose finitely many lines at the boundary of four legs of the wire, and that a
realisable expectation exists. Then there is a least realisable expectation `E`; it is equal to its
transpose; in split coordinates its range is a direct sum of full matrix algebras with multiplicity
one and one block size; the projection onto the commutant of its range is realisable; and exactly
one minimal projection of that commutant fixes the vector `1`, every other one killing it. -/
theorem exists_supportedFineUniformCode_labels_of_conjugate (iso : Jᴴ * J = 1)
    (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart pair)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 0 0 pair emptyPacketChart)
    (conjugate : ∀ X, X ∈ bank → X.map (starRingEnd ℂ) ∈ bank)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    (seed : ∃ A, SupportedAnchoredExpectation (I := I) R word 0 pair A) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word 0 pair E ∧
      (∀ A, SupportedAnchoredExpectation (I := I) R word 0 pair A → E * A = E ∧ A * E = E) ∧
      Eᵀ = E ∧
      ∃ D : SplitExpectationModel I E,
        (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank ∧
        ∃! a₀ : Fin D.blockCount, ∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0 := by
  obtain ⟨E, actual, common, D, one, size, placed⟩ :=
    exists_supportedFineUniformCode_of_conjugate J iso inhabited wire cup cap conjugate finite seed
  have realE := SupportedAnchoredExpectation.real_of_common_of_conjugate J conjugate actual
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

end SymPlGH.TwoSorted
