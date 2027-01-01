module

public import SymPlGH.Problem.PhasedCoreNativeSchur
public import SymPlGH.Problem.Native.NativeNeutralDiagonalClosure

/-!
# Paid neutral row and diagonal readouts

The capped edge, loop, and loop with one subdivision give the row
sum, the diagonal, and the squared diagonal of a placed return. All
three unary tests use the same public payment as the return.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open PlanarHom.PrescribedDomains PlanarHom.TypedBipartiteContext
open SymPlGH.TypedPendant SymPlGH.Bridge
open scoped BigOperators Classical Matrix

variable {F : ExactFieldPresentation} {l r c d b u : ℕ} (D : TwinPhaseCompletionData F l r c d)
variable [Nonempty (crossDomains l r 0)] [Nonempty (crossDomains l r 1)]

local notation "Dom" => crossDomains l r

/-- A paid nonnegative unary constant on the physical twin classes
has one positive value if the original public problem is nonhard.
The labels may be paid over an extension that reads the same
primitive under the fixed algebraic embedding. -/
theorem eq_of_overfieldPaidNeutralUnary_positive
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (nonhard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (E : ExactFieldPresentation) (lift : F.K →+* E.K)
    (fieldRead : ∀ x, E.intoQbar (lift x) = F.intoQbar x)
    (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K) (U : Fin u → Fin (l+r) → E.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (original : Fin b) (originalTable : M original = Matrix.of (fun x y => lift (D.nativeTable x y)))
    (originalPlaced : B original 0 1)
    (paid : DomainProductQuery E.planarHomBasis M U (fun _ => 1) Dom B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (value D.originalPresentation.symmetricBlockPresentation))
    (mark : Fin u) (tag : Fin 2) (placed : T mark tag)
    (f : Dom tag → ℝ) (read : ∀ i, E.complexEmbedding (U mark i.val) = (f i : ℂ))
    (nonnegative : ∀ i, 0 ≤ f i)
    (neutral : ∀ i j : Dom tag, D.NativeTwins tag i j → f i = f j)
    (i j : Dom tag) (hi : 0 < f i) (hj : 0 < f j) : f i = f j := by
  by_contra different
  have originalRead (x y : Fin (l+r)) :
      E.complexEmbedding (M original x y) = F.complexEmbedding (D.nativeTable x y) := by
    rw [originalTable, Matrix.of_apply]
    exact congrArg qbarComplexEmbedding (fieldRead (D.nativeTable x y))
  refine (not_hasNeutralUnaryLabel_of_public_notHard D.originalPresentation.symmetricBlockPresentation E
    M U Dom D.NativeTwins B T original 0 1 originalPlaced ?_ ?_ ?_ ?_ paid nonhard) ?_
  · rw [originalTable]
    exact fun x y => (map_ne_zero lift).mpr (D.nativeTable_zeroFree zeroFree x y)
  · intro t
    fin_cases t <;> simp
  · intro x y prop
    exact D.nativeTwins_of_proportionalRows reduced zeroFree x y (by simpa only [originalRead] using prop)
  · intro x y prop
    exact D.nativeTwins_of_proportionalColumns reduced zeroFree x y (by simpa only [originalRead] using prop)
  · refine ⟨mark, tag, placed, ?_, fun x => ⟨f x, nonnegative x, read x⟩,
      i, j, f i, f j, hi, hj, different, read i, read j⟩
    intro x y twins
    apply E.complexEmbedding.injective
    rw [read x, read y, neutral x y twins]

/-- A paid nonnegative unary constant on the physical twin classes
has one positive value if the original public problem is nonhard. -/
theorem eq_of_paidNeutralUnary_positive
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (nonhard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) F.K) (U : Fin u → Fin (l+r) → F.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (original : Fin b) (originalTable : M original = D.nativeTable)
    (originalPolicy : B original = sidePolicies 0)
    (paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) Dom B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (value D.originalPresentation.symmetricBlockPresentation))
    (mark : Fin u) (tag : Fin 2) (placed : T mark tag)
    (f : Dom tag → ℝ) (read : ∀ i, F.complexEmbedding (U mark i.val) = (f i : ℂ))
    (nonnegative : ∀ i, 0 ≤ f i)
    (neutral : ∀ i j : Dom tag, D.NativeTwins tag i j → f i = f j)
    (i j : Dom tag) (hi : 0 < f i) (hj : 0 < f j) : f i = f j :=
  D.eq_of_overfieldPaidNeutralUnary_positive reduced zeroFree nonhard F (RingHom.id F.K)
    (fun _ => rfl) M U B T original originalTable (by
      rw [originalPolicy]
      simp [sidePolicies, PlanarHom.TypedBipartiteContext.crossPolicy]) paid mark tag placed
    f read nonnegative neutral i j hi hj

omit [Nonempty (Dom 0)] [Nonempty (Dom 1)] in
private theorem rooted_loop_value {bt : ℕ}
    (M : Fin bt → Matrix (Fin (l+r)) (Fin (l+r)) F.K) (label : Fin bt)
    (tag : Fin 2) (i : Fin (l+r)) :
    rootedDomainUnary RootedGraph.singleLoop (fun _ => label) (fun _ => tag) M Dom i = M label i i := by
  unfold rootedDomainUnary
  apply (Fintype.sum_unique _).trans
  simp [RootedGraph.singleLoop]

omit [Nonempty (Dom 0)] [Nonempty (Dom 1)] in
private theorem rooted_square_value {bt : ℕ}
    (M : Fin bt → Matrix (Fin (l+r)) (Fin (l+r)) F.K) (label : Fin bt)
    (tag : Fin 2) (i : Fin (l+r)) :
    rootedDomainUnary crossGramPath.diagonalClosure (fun _ => label) (fun _ => tag) M Dom i =
      ∑ j : Dom tag, M label i j.val * M label j.val i := by
  unfold rootedDomainUnary
  refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (l+r))) _
    (fun j => indicator (Dom tag) j * (M label i j * M label j i)) (fun a => ?_)).trans ?_
  · simp [TwoTerminal.diagonalClosure, TwoTerminal.identifyTerminals, crossGramPath,
      TwoTerminal.reindexInternal, MultiGraph.reindex, TwoTerminal.twoEdgePath, Fin.prod_univ_succ,
      Equiv.funUnique, Equiv.piUnique, Equiv.ofUnique, finTwoEquiv]
  · rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ Dom tag)]
    have yes (j : Dom tag) : indicator (R := F.K) (Dom tag) j.val = 1 := ite_eq_left j.property
    have no (j : {j : Fin (l+r) // j ∉ Dom tag}) :
        indicator (R := F.K) (Dom tag) j.val = 0 := ite_eq_right j.property
    simp only [yes, no, one_mul, zero_mul, Finset.sum_const_zero, add_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The row sum and the first two diagonal closures of a paid neutral
nonnegative return are constant where they are positive. -/
theorem paidNeutralReturn_positive_readouts_constant
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (nonhard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) F.K) (U : Fin u → Fin (l+r) → F.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (original : Fin b) (originalTable : M original = D.nativeTable)
    (originalPolicy : B original = sidePolicies 0)
    (paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) Dom B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (value D.originalPresentation.symmetricBlockPresentation))
    (label : Fin b) (tag : Fin 2) (placed : B label tag tag)
    (S : Matrix (Dom tag) (Dom tag) ℝ)
    (read : ∀ i j, F.complexEmbedding (M label i.val j.val) = (S i j : ℂ))
    (nonnegative : ∀ i j, 0 ≤ S i j)
    (neutral : ∀ i i' j j' : Dom tag, D.NativeTwins tag i i' → D.NativeTwins tag j j' → S i j = S i' j') :
    (∀ i j, 0 < (∑ x, S i x) → 0 < (∑ x, S j x) → (∑ x, S i x) = ∑ x, S j x) ∧
    (∀ i j, 0 < S i i → 0 < S j j → S i i = S j j) ∧
    (∀ i j, 0 < (S * S) i i → 0 < (S * S) j j → (S * S) i i = (S * S) j j) := by
  let mark := Fin.last u
  let T₁ := appendOne T (· = tag)
  have placeMark : T₁ mark tag := by
    change appendOne T (· = tag) (Fin.last u) tag
    rw [appendOne_aux]
  have twinReflexive (x : Dom tag) : D.NativeTwins tag x x := rfl
  constructor
  · intro i j hi hj
    let f := unaryTable M Dom label tag
    let U₁ := appendOne U f
    have value (i : Dom tag) : F.complexEmbedding (U₁ mark i.val) = (((∑ j, S i j) : ℝ) : ℂ) := by
      change F.complexEmbedding ((appendOne U f) (Fin.last u) i.val) = _
      rw [appendOne_aux]
      change F.complexEmbedding (unaryTable M Dom label tag i.val) = _
      rw [unaryTable_eq_domain_sum, map_sum]
      simp only [read, Complex.ofReal_sum]
    exact D.eq_of_paidNeutralUnary_positive reduced zeroFree nonhard M U₁ B T₁ original
      originalTable originalPolicy (paid.comp (SymPlGH.TypedPendant.structuredFiniteQuery F.planarHomBasis
        M U Dom B T label tag tag placed)) mark tag placeMark _ value
      (fun _ => Finset.sum_nonneg (fun _ _ => nonnegative _ _))
      (fun x y twins => Finset.sum_congr rfl (fun z _ => neutral x y z z twins (twinReflexive z))) i j hi hj
  have rootConst {p e : ℕ} (G : PlanarHom.MultiGraph (Unit ⊕ Fin p) (Fin e)) (plane : G.Planar)
      (f : Dom tag → ℝ)
      (fread : ∀ i, F.complexEmbedding (rootedDomainUnary G (fun _ => label) (fun _ => tag) M Dom i.val) = (f i : ℂ))
      (positive : ∀ i, 0 ≤ f i)
      (twin : ∀ i j, D.NativeTwins tag i j → f i = f j)
      (i j : Dom tag) (hi : 0 < f i) (hj : 0 < f j) : f i = f j := by
    let _ : Nonempty (Dom tag) := ⟨i⟩
    let unary := rootedDomainUnary G (fun _ => label) (fun _ => tag) M Dom
    let M₁ := appendOne M (fun x _ => unary x)
    let B₁ := appendOne B (fun x y => x = tag ∧ y = tag)
    let U₁ := appendOne U unary
    let old := Fin.castAdd 1 original
    have placement (v : Unit ⊕ Fin p) : Sum.elim (fun _ => tag) (fun _ => tag) v = tag :=
      by cases v <;> rfl
    have edges (k : Fin e) : B label (Sum.elim (fun _ => tag) (fun _ => tag) (G.src k))
        (Sum.elim (fun _ => tag) (fun _ => tag) (G.dst k)) := by rw [placement, placement]; exact placed
    have cost := rootedDomainUnaryAppendStructuredFiniteQuery F.planarHomBasis G (fun _ => label)
      (fun _ => tag) plane M U Dom B T tag edges paid
    exact D.eq_of_paidNeutralUnary_positive reduced zeroFree nonhard M₁ U₁ B₁ T₁ old
      ((appendOne_old _ _ _).trans originalTable) ((appendOne_old _ _ _).trans originalPolicy)
      cost mark tag placeMark f
      (fun j => by rw [show U₁ mark = unary from appendOne_aux _ _]; exact fread j)
      positive twin i j hi hj
  constructor
  · exact rootConst RootedGraph.singleLoop RootedGraph.singleLoop_planar (fun i => S i i)
      (fun i => by rw [rooted_loop_value]; exact read i i) (fun i => nonnegative i i)
      (fun i j twins => neutral i j i j twins twins)
  · apply rootConst crossGramPath.diagonalClosure (TwoTerminal.diagonalClosure_planar crossGramPath_planar)
      (fun i => (S * S) i i)
    · intro i
      rw [rooted_square_value, map_sum, Matrix.mul_apply, Complex.ofReal_sum]
      simp only [map_mul, read, Complex.ofReal_mul]
    · intro i
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg (fun _ _ => mul_nonneg (nonnegative _ _) (nonnegative _ _))
    · intro i j twins
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun k _ => by
        rw [neutral i j k k twins (twinReflexive k), neutral k k i j (twinReflexive k) twins])

end SymPlGH.TwoSorted.TwinPhaseCompletionData
