module

public import SymPlGH.Problem.GridMomentSandwich
public import SymPlGH.Problem.Paid.PaidNeutralReturnReadouts

/-!
# Equality of active grid moment amplitudes

A loop of the paid phase sandwich reads the squared modulus of
its component's moment coefficient. Public nonhardness makes
the positive values of this twin-invariant unary equal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r c d b u : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- Two positive active amplitudes are equal. -/
theorem eq_of_overfieldPaidSameShoreDiagonal_positive
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (E : ExactFieldPresentation) (lift : F.K →+* E.K)
    (fieldRead : ∀ z, E.intoQbar (lift z) = F.intoQbar z)
    (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K) (U : Fin u → Fin (l+r) → E.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (original label : Fin b) (tag : Fin 2)
    (originalRead : M original = Matrix.of (fun x y => lift (D.nativeTable x y)))
    (basePlaced : B original 0 1) (placed : B label tag tag)
    (paid : DomainProductQuery E.planarHomBasis M U (fun _ => 1) Dom B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation))
    (f : Dom tag → ℝ) (read : ∀ x, E.complexEmbedding (M label x.val x.val) = (f x : ℂ))
    (nonnegative : ∀ x, 0 ≤ f x)
    (neutral : ∀ x y : Dom tag, D.NativeTwins tag x y → f x = f y)
    (x y : Dom tag) (hx : 0 < f x) (hy : 0 < f y) : f x = f y := by
  let : Nonempty (Dom tag) := ⟨x⟩
  let G := RootedGraph.singleLoop
  let mark := rootedDomainUnary G (fun _ => label) (fun _ => tag) M Dom
  let p (s t : Fin 2) := s = tag ∧ t = tag
  let M' := appendOne M (fun i _ => mark i)
  let B' := appendOne B p
  let U' := appendOne U mark
  let T' := appendOne T (· = tag)
  have endpoint (v : Unit ⊕ Fin 0) : Sum.elim (fun _ => tag) (fun _ => tag) v = tag :=
    by cases v <;> rfl
  have access := rootedDomainUnaryAppendStructuredFiniteQuery E.planarHomBasis G
    (fun _ => label) (fun _ => tag) RootedGraph.singleLoop_planar M U Dom B T tag
    (fun e => by (first | rw [endpoint,endpoint] | (rw [endpoint]; dsimp only; rw [endpoint])); exact placed) paid
  have loopRead (i : Fin (l+r)) : mark i = M label i i := by
    unfold mark rootedDomainUnary
    apply (Fintype.sum_unique _).trans
    simp [G,RootedGraph.singleLoop]
  have placeBase : B' (original.castAdd 1) 0 1 := by simpa only [B',appendOne_old] using basePlaced
  have placeMark : T' (Fin.last u) tag := by rw [show T' (Fin.last u) = (· = tag) from appendOne_aux _ _]
  exact D.eq_of_overfieldPaidNeutralUnary_positive reduced zeroFree notHard E lift fieldRead
    M' U' B' T' (original.castAdd 1) ((appendOne_old _ _ _).trans originalRead)
    placeBase access (Fin.last u) tag placeMark f (fun i => by
      rw [show U' (Fin.last u) = mark from appendOne_aux _ _,loopRead]
      exact read i) nonnegative neutral x y hx hy

set_option backward.isDefEq.respectTransparency false in
/-- Every live component has the same positive squared moment
coefficient. The result also covers the case of no live component. -/
theorem exists_commonGridMomentAmplitude
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (E : ExactFieldPresentation) (lift : F.K →+* E.K)
    (fieldRead : ∀ z, E.intoQbar (lift z) = F.intoQbar z)
    (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K) (U : Fin u → Fin (l+r) → E.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (original label : Fin b) (tag : Fin 2)
    (originalRead : M original = Matrix.of (fun x y => lift (D.nativeTable x y)))
    (basePlaced : B original 0 1) (placed : B label tag tag)
    (paid : DomainProductQuery E.planarHomBasis M U (fun _ => 1) Dom B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation))
    {A I : Type} [Nonempty I] {width : ℕ}
    (coord : Dom tag ≃ A × (Fin width × I)) (positive : 0 < width)
    (twin : ∀ x y : Dom tag, D.NativeTwins tag x y → (coord x).1 = (coord y).1)
    (coef : A → ℂ) (read : ∀ x : Dom tag, E.complexEmbedding (M label x.val x.val) =
      ((‖coef (coord x).1‖ ^ 2 : ℝ) : ℂ)) :
    ∃ amplitude : ℝ, 0 < amplitude ∧ ∀ a, coef a ≠ 0 → ‖coef a‖ ^ 2 = amplitude := by
  by_cases active : ∃ a, coef a ≠ 0
  · obtain ⟨a,active₀⟩ := active
    let site : I := Classical.choice inferInstance
    let row (i : A) := coord.symm (i,⟨0,positive⟩,site)
    let f (x : Dom tag) := ‖coef (coord x).1‖ ^ 2
    have rowRead (i : A) : f (row i) = ‖coef i‖ ^ 2 := by simp only [f,row,Equiv.apply_symm_apply]
    have fPos (i : A) (active : coef i ≠ 0) : 0 < f (row i) := by
      rw [rowRead]
      exact sq_pos_of_pos (norm_pos_iff.mpr active)
    refine ⟨‖coef a‖ ^ 2,sq_pos_of_pos (norm_pos_iff.mpr active₀),fun i live => ?_⟩
    have same := D.eq_of_overfieldPaidSameShoreDiagonal_positive reduced zeroFree notHard E lift fieldRead
      M U B T original label tag originalRead basePlaced placed paid f read (fun _ => sq_nonneg _)
      (fun x y h => congrArg (fun a => ‖coef a‖ ^ 2) (twin x y h)) (row i) (row a) (fPos i live) (fPos a active₀)
    simpa only [rowRead] using same
  · exact ⟨1,zero_lt_one,fun a h => (active ⟨a,h⟩).elim⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData
