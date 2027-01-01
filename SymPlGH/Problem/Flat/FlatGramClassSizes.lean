module

public import SymPlGH.Problem.Flat.FlatGramUnitLevel
public import SymPlGH.Problem.PoleBridgePaidHardness
public import SymPlGH.Problem.TypedPendantFiniteQuery
public import SymPlGH.Problem.Source.SourceTypedTransposeGramBatch
public import SymPlGH.Reduction.StructuredFiniteQueryChangeSemantics

/-!
# The class-size unary of a flat block

A unit-level mask on the normalized Gram records proportional
rows. A pendant sums this mask over the row domain. The result
is payable together with the original language, so the
neutral-unary theorem makes its positive values equal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.TypedGadgetAppend
open scoped Matrix

variable {K : Type} [Field K] [Algebra ℚ K]
variable {q dimension b u dt hostColours : ℕ}

private def paddedGram (G : Matrix (Fin q) (Fin q) K) (row : Set (Fin q))
    [DecidablePred (· ∈ row)] : Matrix (Fin q) (Fin q) K :=
  fun x y => if x ∈ row ∧ y ∈ row then G x y else 0

private theorem flatRowsProportional_left_iff
    {X Y : Type*} (A : Matrix X Y ℂ) {x y : X}
    (h : FlatRowsProportional A x y) (z : X) :
    FlatRowsProportional A x z ↔ FlatRowsProportional A y z := by
  obtain ⟨c, nonzero, ratio⟩ := h
  constructor
  · rintro ⟨d, hd, values⟩
    refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero nonzero) hd, fun a => ?_⟩
    rw [mul_assoc, ← values, ratio a, ← mul_assoc, inv_mul_cancel₀ nonzero, one_mul]
  · rintro ⟨d, hd, values⟩
    exact ⟨c * d, mul_ne_zero nonzero hd, fun a => by rw [ratio a, values a, mul_assoc]⟩

omit [Algebra ℚ K] in
private theorem sum_pendant_classIndicator
    (row : Set (Fin q)) [DecidablePred (· ∈ row)] (p : row → Prop) [DecidablePred p]
    (f : Fin q → K) (alignment : ∀ i : row, f i.val = (if p i then 1 else 0)) :
    (∑ i, f i * indicator row i) = (Fintype.card {i : row // p i} : K) := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ row)]
  have outside : (∑ i : {i : Fin q // i ∉ row}, f i.val * indicator row i.val) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [indicator, i.property]
  rw [outside, add_zero]
  have inside :
      (∑ i : row, f i.val * indicator row i.val) = ∑ i : row, if p i then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    simp [indicator, i.property, alignment i]
  rw [inside, ← Fintype.sum_subtype_add_sum_subtype p]
  have insideClass :
      (∑ i : {i : row // p i}, (if p i.val then 1 else 0 : K)) =
        (Fintype.card {i : row // p i} : K) := by
    have one : ∀ i : {i : row // p i}, (if p i.val then 1 else 0 : K) = 1 :=
      fun i => ite_eq_left i.property
    simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have outsideClass :
      (∑ i : {i : row // ¬ p i}, (if p i.val then 1 else 0 : K)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right i.property
  rw [insideClass, outsideClass, add_zero]

/-- If the original typed palette reaches a public oracle that is
not hard, the proportional row classes of a paid flat interaction
all have the same size. -/
theorem flatProportionalRowClasses_card_eq_of_notHard_core
    (P : SymPlGH.GHStatement.Presentation hostColours)
    (basis : Module.Basis (Fin dimension) ℚ K) (embed : K →ₐ[ℚ] ℂ)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (rowTag colTag : Fin dt)
    (placed : B original rowTag colTag)
    [DecidablePred (· ∈ D rowTag)] [DecidablePred (· ∈ D colTag)] [Nonempty (D colTag)]
    (flat : ∀ (i : D rowTag) (j : D colTag), ‖embed (M original i.val j.val)‖ = 1)
    (available : DomainProductQuery basis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (SymPlGH.GHStatement.value P))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard P) (i j : D rowTag) :
    let A : Matrix (D rowTag) (D colTag) ℂ := fun i a => embed (M original i.val a.val)
    open Classical in
    Fintype.card {x : D rowTag // FlatRowsProportional A i x} =
      Fintype.card {x : D rowTag // FlatRowsProportional A j x} := by
  classical
  let A : Matrix (D rowTag) (D colTag) ℂ := fun i a => embed (M original i.val a.val)
  let row := D rowTag
  let ColClass (x : row) := {y : row // FlatRowsProportional A x y}
  let H := normalizedSquaredRowGramK (M original) (D colTag)
  let H₀ := paddedGram H row
  let S : Matrix (Fin q) (Fin q) K := fun x y => unitValueMask (H₀ x y)
  let rowPolicy : Fin dt → Fin dt → Prop := fun x y => x = rowTag ∧ y = rowTag
  let B₁ := appendOne B rowPolicy
  let B₂ := appendOne B₁ rowPolicy
  let M₁ := appendOne M H₀
  let M₂ := appendOne M₁ S
  let gLabel := Fin.last b
  let sLabel := Fin.last (b + 1)
  have hRowLabel : B₂ sLabel rowTag rowTag := by simp [B₂, sLabel, appendOne_aux, rowPolicy]
  have gramAvailable := normalizedSquaredGramStructuredFiniteQuery basis M U D B T
    original rowTag colTag placed available
  have values :
      (fun g : {g : MixedCode // EncodedGraph B₁ T g} =>
        totalEvaluation (appendOne M H) (extendedUnaries U D) (fun _ => 1) g.val) =
      (fun g : {g : MixedCode // EncodedGraph B₁ T g} =>
        totalEvaluation M₁ (extendedUnaries U D) (fun _ => 1) g.val) := by
    funext g
    apply totalEvaluation_congr_on_domains basis (appendOne M H) M₁ U (fun _ => 1) D B₁ T
      _ g.val g.property
    intro l
    refine Fin.lastCases ?_ ?_ l
    · intro x y allowed a ha d hd
      have hxy : x = rowTag ∧ y = rowTag := by
        simpa only [B₁, gLabel, appendOne_aux, rowPolicy] using allowed
      obtain ⟨rfl, rfl⟩ := hxy
      simp [M₁, appendOne_aux, H₀, paddedGram, row, ha, hd]
    · intro j x y allowed a ha d hd
      rw [show j.castSucc = Fin.castAdd 1 j from Fin.ext rfl]
      simp only [M₁, appendOne_old]
  let paidPadded := gramAvailable.changeSemantics values rfl
  have onRows (x y : row) : embed (H₀ x.val y.val) = (normalizedSquaredRowGram A x y : ℂ) := by
    have inside : H₀ x.val y.val = H x.val y.val := by simp [H₀, paddedGram, x.property, y.property]
    rw [inside]
    exact embed_normalizedSquaredRowGramK_eq (M original) (D colTag) embed.toRingHom
      (fun x : row => x.val) flat x y
  have range (p : Fin q × Fin q) :
      ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ embed (H₀ p.1 p.2) = (r : ℂ) := by
    by_cases membership : p.1 ∈ row ∧ p.2 ∈ row
    · let x : row := ⟨p.1, membership.1⟩
      let y : row := ⟨p.2, membership.2⟩
      exact ⟨normalizedSquaredRowGram A x y, normalizedSquaredRowGram_nonnegative A x y,
        normalizedSquaredRowGram_le_one A flat x y, onRows x y⟩
    · exact ⟨0, le_rfl, zero_le_one, by simp [H₀, paddedGram, membership]⟩
  have payMask := domainBinaryAppendProductStructuredFiniteQuery basis M₁ U (fun _ => 1)
    D B₁ T rowPolicy S gLabel
    (fun x y h => by simpa only [B₁, gLabel, appendOne_aux] using h)
    (fun x y zero => by
      have hz : H₀ x y = 0 := by simpa only [M₁, gLabel, appendOne_aux] using zero
      change unitValueMask (H₀ x y) = 0
      rw [hz, unitValueMask_zero])
    (by
      simp only [M₁, gLabel, appendOne_aux]
      exact unitValueMask_hasProductMaps embed.toRingHom
        (fun p : Fin q × Fin q => H₀ p.1 p.2) range)
  let unary := SymPlGH.TypedPendant.unaryTable M₂ D sLabel rowTag
  let U₂ := appendOne U unary
  let T₂ := appendOne T (· = rowTag)
  let mark := Fin.last u
  let original₂ := Fin.castAdd 1 (Fin.castAdd 1 original)
  have origTable : M₂ original₂ = M original := by simp only [M₂, original₂, M₁, appendOne_old]
  have paidUnary := SymPlGH.TypedPendant.structuredFiniteQuery basis M₂ U D B₂ T
    sLabel rowTag rowTag hRowLabel
  have allAvailable := paidPadded.comp (payMask.comp paidUnary)
  have hlevel (x y : row) : H₀ x.val y.val = 1 ↔ FlatRowsProportional A x y := by
    rw [← normalizedSquaredRowGram_eq_one_iff_flatRowsProportional A flat]
    constructor
    · intro one
      exact Complex.ofReal_inj.mp ((onRows x y).symm.trans ((congrArg embed one).trans (map_one _)))
    · intro one
      apply embed.injective
      change embed (H₀ x.val y.val) = embed 1
      rw [onRows, one, Complex.ofReal_one, map_one]
  have sized (x : row) : U₂ mark x.val = (Fintype.card (ColClass x) : K) := by
    rw [show U₂ mark = unary from appendOne_aux U unary]
    unfold unary SymPlGH.TypedPendant.unaryTable
    apply sum_pendant_classIndicator row (FlatRowsProportional A x)
    intro y
    rw [show M₂ sLabel = S from appendOne_aux M₁ S]
    change unitValueMask (H₀ x.val y.val) = _
    simp only [unitValueMask, hlevel]
  have cardPositive (x : row) : 0 < Fintype.card (ColClass x) :=
    Fintype.card_pos_iff.mpr ⟨⟨x, 1, one_ne_zero, fun _ => (one_mul _).symm⟩⟩
  have nonzero (x : row) : U₂ mark x.val ≠ 0 := by
    let : CharZero K := Algebra.charZero_of_charZero ℚ K
    rw [sized]
    exact Nat.cast_ne_zero.mpr (cardPositive x).ne'
  let allColours : row ≃ {x : Fin q // x ∈ D rowTag ∧ U₂ mark x ≠ 0} :=
    { toFun := fun x => ⟨x.val, x.property, nonzero x⟩
      invFun := fun x => ⟨x.val, x.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let enumerate := (Fintype.equivFin row).symm
  let support := enumerate.trans allColours
  let weights (x : Fin (Fintype.card row)) : ℝ := Fintype.card (ColClass (enumerate x))
  have embedded (x) : embed (U₂ mark (support x).val) = (weights x : ℂ) := by
    change embed (U₂ mark (enumerate x).val) = _
    rw [sized, map_natCast, Complex.ofReal_natCast]
  have hneutral (x y : Fin (Fintype.card row))
      (h : ∃ c : ℂ, c ≠ 0 ∧ ∀ a : D colTag,
        embed (M₂ original₂ (support x).val a.val) =
        c * embed (M₂ original₂ (support y).val a.val)) : weights x = weights y := by
    have related : FlatRowsProportional A (enumerate x) (enumerate y) := by
      rw [origTable] at h
      exact h
    have e : ColClass (enumerate x) ≃ ColClass (enumerate y) :=
      Equiv.subtypeEquivRight (flatRowsProportional_left_iff A related)
    change (Fintype.card (ColClass (enumerate x)) : ℝ) =
      (Fintype.card (ColClass (enumerate y)) : ℝ)
    exact_mod_cast Fintype.card_congr e
  have constant := positiveSupportWeight_eq_of_flatProportionalRows P basis embed M₂ U₂ D B₂ T₂
    original₂ mark rowTag colTag
    (by simpa only [B₂, original₂, B₁, appendOne_old] using placed)
    (by simp [T₂, mark, appendOne_aux])
    (by rw [origTable]; exact flat)
    support weights embedded (fun _ => Nat.cast_nonneg _) hneutral allAvailable notHard
  have equal := constant (enumerate.symm i) (enumerate.symm j)
  change (Fintype.card (ColClass (enumerate (enumerate.symm i))) : ℝ) =
    (Fintype.card (ColClass (enumerate (enumerate.symm j))) : ℝ) at equal
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at equal
  exact_mod_cast equal

/-- Uniformity of column-class sizes follows by paid transposition
in the same typed language. -/
theorem flatProportionalColumnClasses_card_eq_of_notHard
    (P : SymPlGH.GHStatement.Presentation hostColours)
    (basis : Module.Basis (Fin dimension) ℚ K) (embed : K →ₐ[ℚ] ℂ)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (rowTag colTag : Fin dt)
    (placed : B original rowTag colTag)
    [DecidablePred (· ∈ D rowTag)] [DecidablePred (· ∈ D colTag)] [Nonempty (D rowTag)]
    (flat : ∀ (i : D rowTag) (j : D colTag), ‖embed (M original i.val j.val)‖ = 1)
    (available : DomainProductQuery basis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (SymPlGH.GHStatement.value P))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard P) (i j : D colTag) :
    let A : Matrix (D colTag) (D rowTag) ℂ := fun i a => embed (M original a.val i.val)
    open Classical in
    Fintype.card {x : D colTag // FlatRowsProportional A i x} =
      Fintype.card {x : D colTag // FlatRowsProportional A j x} := by
  let N := appendOne M (M original)ᵀ
  let NB := appendOne B (fun x y => B original y x)
  let transpose := Fin.last b
  have place : NB transpose colTag rowTag := by
    simpa only [NB, transpose, appendOne_aux] using placed
  have flatTranspose (i : D colTag) (a : D rowTag) : ‖embed (N transpose i.val a.val)‖ = 1 := by
    simpa only [N, transpose, appendOne_aux, Matrix.transpose_apply] using flat a i
  have access := available.comp (SymPlGH.TypedPendant.transposeAppendStructuredFiniteQuery
    basis M U D B T original colTag)
  classical
  let A : Matrix (D colTag) (D rowTag) ℂ := fun i a => embed (M original a.val i.val)
  let A' : Matrix (D colTag) (D rowTag) ℂ := fun i a => embed (N transpose i.val a.val)
  have aligned : A' = A := by
    funext i a
    change embed (N transpose i.val a.val) = embed (M original a.val i.val)
    simp only [N, transpose, appendOne_aux, Matrix.transpose_apply]
  have before := flatProportionalRowClasses_card_eq_of_notHard_core P basis embed N U D NB T
    transpose colTag rowTag place flatTranspose access notHard i j
  have counts (x : D colTag) :
      Fintype.card {z : D colTag // FlatRowsProportional A' x z} =
      Fintype.card {z : D colTag // FlatRowsProportional A x z} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun z => by rw [aligned]))
  change Fintype.card {x : D colTag // FlatRowsProportional A i x} =
    Fintype.card {x : D colTag // FlatRowsProportional A j x}
  rw [← counts i, ← counts j]
  exact before

end SymPlGH.TwoSorted
