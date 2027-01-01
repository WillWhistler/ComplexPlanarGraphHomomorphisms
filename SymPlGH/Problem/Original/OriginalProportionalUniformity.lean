module

public import SymPlGH.Problem.ClassPreservingTorsionSpecialization
public import SymPlGH.Problem.Flat.FlatGramClassSizes

/-!
# Uniform proportional data for a paid zero-free block

The class-preserving extension keeps the value of each old unary
on its original support. The flat-block conclusions therefore
apply to the original class cardinalities and unary values.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open scoped Matrix

variable {q b u dt hostColours : ℕ}

private theorem classCard_eq_of_sameRelation {X : Type} [Fintype X]
    (P Q : X → Prop) [DecidablePred P] [DecidablePred Q]
    (same : ∀ i, P i ↔ Q i) :
    Fintype.card {i // P i} = Fintype.card {i // Q i} :=
  Fintype.card_congr (Equiv.subtypeEquivRight same)

/-- In a typed language reducing to a nonhard public oracle, a
zero-free placed block has uniform proportional-class sizes on
each shore. -/
theorem paidZeroFreeBlock_uniformProportionalClassSizes
    (P : SymPlGH.GHStatement.Presentation hostColours) (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (rowTag colTag : Fin dt) (placed : B original rowTag colTag)
    [DecidablePred (· ∈ D rowTag)] [DecidablePred (· ∈ D colTag)]
    [Nonempty (D rowTag)] [Nonempty (D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M original i.val j.val ≠ 0)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (SymPlGH.GHStatement.value P))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard P) :
    let A : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
      F.complexEmbedding (M original i.val j.val)
    open Classical in
    (∀ i j : D rowTag, Fintype.card {k : D rowTag // FlatRowsProportional A i k} =
      Fintype.card {k : D rowTag // FlatRowsProportional A j k}) ∧
    (∀ i j : D colTag, Fintype.card {k : D colTag // FlatRowsProportional Aᵀ i k} =
      Fintype.card {k : D colTag // FlatRowsProportional Aᵀ j k}) := by
  classical
  obtain ⟨G, φ, A, _, ⟨flat, sameRows, sameColumns⟩, ⟨query⟩⟩ :=
    exists_paidFlatSpecialization_preserving_classes F M U (fun _ => 1) D B T
      original rowTag colTag zeroFree available
  let M' := appendOne (fun l i j => φ (M l i j)) A
  let U' := fun l i => φ (U l i)
  let B' := appendOne B (B original)
  let fresh := Fin.last b
  let orig : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
    F.complexEmbedding (M original i.val j.val)
  let target : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
    G.complexEmbedding (A i.val j.val)
  have label : M' fresh = A := appendOne_aux _ _
  have placed' : B' fresh rowTag colTag := by simpa only [B', fresh, appendOne_aux] using placed
  have unit : (fun _ : Fin q => φ (1 : F.K)) = (fun _ => (1 : G.K)) := by
    funext _
    exact map_one φ
  rw [unit] at query
  have flat' (i : D rowTag) (j : D colTag) :
      ‖G.complexEmbedding.toRatAlgHom (M' fresh i.val j.val)‖ = 1 := by
    rw [label]
    exact flat i j
  let embedded : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
    G.complexEmbedding.toRatAlgHom (M' fresh i.val j.val)
  have eqTarget : embedded = target := by
    funext i j
    change G.complexEmbedding (M' fresh i.val j.val) = G.complexEmbedding (A i.val j.val)
    rw [label]
  constructor
  · intro i j
    have uniform := flatProportionalRowClasses_card_eq_of_notHard_core P G.planarHomBasis
      G.complexEmbedding.toRatAlgHom M' U' D B' T fresh rowTag colTag placed' flat' query
      notHard i j
    change Fintype.card {k : D rowTag // FlatRowsProportional embedded i k} =
      Fintype.card {k : D rowTag // FlatRowsProportional embedded j k} at uniform
    have sizes (x : D rowTag) :
        Fintype.card {k : D rowTag // FlatRowsProportional embedded x k} =
        Fintype.card {k : D rowTag // FlatRowsProportional orig x k} :=
      classCard_eq_of_sameRelation _ _ (fun k => by rw [eqTarget]; exact sameRows x k)
    exact (sizes i).symm.trans (uniform.trans (sizes j))
  · intro i j
    have uniform := flatProportionalColumnClasses_card_eq_of_notHard P G.planarHomBasis
      G.complexEmbedding.toRatAlgHom M' U' D B' T fresh rowTag colTag placed' flat' query
      notHard i j
    change Fintype.card {k : D colTag // FlatRowsProportional embeddedᵀ i k} =
      Fintype.card {k : D colTag // FlatRowsProportional embeddedᵀ j k} at uniform
    have sizes (x : D colTag) :
        Fintype.card {k : D colTag // FlatRowsProportional embeddedᵀ x k} =
        Fintype.card {k : D colTag // FlatRowsProportional origᵀ x k} :=
      classCard_eq_of_sameRelation _ _ (fun k => by rw [eqTarget]; exact sameColumns x k)
    exact (sizes i).symm.trans (uniform.trans (sizes j))

/-- Under public nonhardness, a paid nonnegative unary that is
constant on proportional rows of a zero-free placed block is
constant on its nonzero support. -/
theorem paidZeroFreeBlock_uniformProportionalRowUnary
    {count : ℕ} (P : SymPlGH.GHStatement.Presentation hostColours) (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (mark : Fin u) (rowTag colTag : Fin dt)
    (placed : B original rowTag colTag) (markPlaced : T mark rowTag)
    [DecidablePred (· ∈ D rowTag)] [DecidablePred (· ∈ D colTag)]
    [Nonempty (D rowTag)] [Nonempty (D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M original i.val j.val ≠ 0)
    (e : Fin count ≃ {i : Fin q // i ∈ D rowTag ∧ U mark i ≠ 0})
    (w : Fin count → ℝ) (weight : ∀ i, F.complexEmbedding (U mark (e i).val) = (w i : ℂ))
    (nonnegative : ∀ i, 0 ≤ w i)
    (neutral : ∀ i j : Fin count, (∃ c : ℂ, c ≠ 0 ∧ ∀ a : D colTag,
      F.complexEmbedding (M original (e i).val a.val) =
        c * F.complexEmbedding (M original (e j).val a.val)) → w i = w j)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (SymPlGH.GHStatement.value P))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard P) : ∀ i j, w i = w j := by
  obtain ⟨G, φ, A, preserve, ⟨flat, sameRows, _⟩, ⟨query⟩⟩ :=
    exists_paidFlatSpecialization_preserving_classes F M U (fun _ => 1) D B T
      original rowTag colTag zeroFree available
  let M' := appendOne (fun l i j => φ (M l i j)) A
  let U' := fun l i => φ (U l i)
  let B' := appendOne B (B original)
  let fresh := Fin.last b
  let mapped := G.complexEmbedding.toRatAlgHom
  have label : M' fresh = A := appendOne_aux _ _
  have placed' : B' fresh rowTag colTag := by simpa only [B', fresh, appendOne_aux] using placed
  have unit : (fun _ : Fin q => φ (1 : F.K)) = (fun _ => (1 : G.K)) := by
    funext _
    exact map_one φ
  rw [unit] at query
  let support : {i : Fin q // i ∈ D rowTag ∧ U mark i ≠ 0} ≃
      {i : Fin q // i ∈ D rowTag ∧ U' mark i ≠ 0} :=
    Equiv.subtypeEquivRight (fun i => and_congr_right (fun _ => (map_ne_zero φ).symm))
  let e' := e.trans support
  have flat' (i : D rowTag) (j : D colTag) : ‖mapped (M' fresh i.val j.val)‖ = 1 := by
    rw [label]
    exact flat i j
  have weight' (i : Fin count) : mapped (U' mark (e' i).val) = (w i : ℂ) := by
    change SymPlGH.Bridge.qbarComplexEmbedding (G.intoQbar (φ (U mark (e i).val))) = _
    rw [preserve]
    exact weight i
  have neutral' (i j : Fin count) (h : ∃ c : ℂ, c ≠ 0 ∧ ∀ a : D colTag,
      mapped (M' fresh (e' i).val a.val) = c * mapped (M' fresh (e' j).val a.val)) :
      w i = w j := by
    rw [label] at h
    let x : D rowTag := ⟨(e i).val, (e i).property.1⟩
    let y : D rowTag := ⟨(e j).val, (e j).property.1⟩
    exact neutral i j ((sameRows x y).mp h)
  exact positiveSupportWeight_eq_of_flatProportionalRows P G.planarHomBasis mapped M' U' D B' T
    fresh mark rowTag colTag placed' markPlaced flat' e' w weight' nonnegative neutral' query notHard

/-- The column conclusion uses one paid ordered transposition. -/
theorem paidZeroFreeBlock_uniformProportionalColumnUnary
    {count : ℕ} (P : SymPlGH.GHStatement.Presentation hostColours) (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (mark : Fin u) (rowTag colTag : Fin dt)
    (placed : B original rowTag colTag) (markPlaced : T mark colTag)
    [DecidablePred (· ∈ D rowTag)] [DecidablePred (· ∈ D colTag)]
    [Nonempty (D rowTag)] [Nonempty (D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M original i.val j.val ≠ 0)
    (e : Fin count ≃ {i : Fin q // i ∈ D colTag ∧ U mark i ≠ 0})
    (w : Fin count → ℝ) (weight : ∀ i, F.complexEmbedding (U mark (e i).val) = (w i : ℂ))
    (nonnegative : ∀ i, 0 ≤ w i)
    (neutral : ∀ i j : Fin count, (∃ c : ℂ, c ≠ 0 ∧ ∀ a : D rowTag,
      F.complexEmbedding (M original a.val (e i).val) =
        c * F.complexEmbedding (M original a.val (e j).val)) → w i = w j)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (SymPlGH.GHStatement.value P))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard P) : ∀ i j, w i = w j := by
  let N := appendOne M (M original)ᵀ
  let NB := appendOne B (fun x y => B original y x)
  let transpose := Fin.last b
  have place : NB transpose colTag rowTag := by
    simpa only [NB, transpose, appendOne_aux] using placed
  have live (j : D colTag) (i : D rowTag) : N transpose j.val i.val ≠ 0 := by
    simpa only [N, transpose, appendOne_aux, Matrix.transpose_apply] using zeroFree i j
  have query := available.comp (SymPlGH.TypedPendant.transposeAppendStructuredFiniteQuery
    F.planarHomBasis M U D B T original colTag)
  exact paidZeroFreeBlock_uniformProportionalRowUnary P F N U D NB T transpose mark
    colTag rowTag place markPlaced live e w weight nonnegative
    (fun i j h => neutral i j (by
      simpa only [N, transpose, appendOne_aux, Matrix.transpose_apply] using h)) query notHard

end SymPlGH.TwoSorted
