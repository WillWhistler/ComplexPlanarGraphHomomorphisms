module

public import SymPlGH.Problem.GridMomentTieWeights
public import SymPlGH.Problem.Paid.PaidNeutralReturnReadouts
public import SymPlGH.Problem.Source.SourceTypedEntryProducts

/-!
# Paid equality of the active tie weights

A placed test on a grid is read together with the physical
moment interaction. Its Schur product has a nonnegative cap
with a Fourier eigenvalue on each active component. A single
fixed probe per tie group suffices for the weight comparison.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Boolean (Cube character tensor eigenvalue)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r c d b u : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- A paid row cap can be nonnegative even when the entries of its
interaction have signs. Only the cap is tested by nonhardness. -/
theorem eq_of_overfieldPaidRowCap_positive
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (E : ExactFieldPresentation) (lift : F.K →+* E.K)
    (fieldRead : ∀ z, E.intoQbar (lift z) = F.intoQbar z)
    (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K) (U : Fin u → Fin (l+r) → E.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (base selected : Fin b) (tag : Fin 2)
    (originalRead : M base = Matrix.of (fun x y => lift (D.nativeTable x y)))
    (baseTag : B base 0 1) (placed : B selected tag tag)
    (paid : DomainProductQuery E.planarHomBasis M U (fun _ => 1) Dom B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation))
    (f : Dom tag → ℝ) (read : ∀ x, E.complexEmbedding (∑ y : Dom tag, M selected x.val y.val) = (f x : ℂ))
    (nonnegative : ∀ x, 0 ≤ f x) (neutral : ∀ x y, D.NativeTwins tag x y → f x = f y)
    (x y : Dom tag) (hx : 0 < f x) (hy : 0 < f y) : f x = f y := by
  let cap := unaryTable M Dom selected tag
  let T' := appendOne T (· = tag)
  have mark : T' (Fin.last u) tag := by rw [show T' (Fin.last u) = (· = tag) from appendOne_aux _ _]
  let available := paid.comp (SymPlGH.TypedPendant.structuredFiniteQuery
    E.planarHomBasis M U Dom B T selected tag tag placed)
  exact D.eq_of_overfieldPaidNeutralUnary_positive reduced zeroFree notHard E lift fieldRead
    M (appendOne U cap) B T' base originalRead baseTag available (Fin.last u) tag mark f
    (fun i => by
      rw [appendOne_aux]
      change E.complexEmbedding (unaryTable M Dom selected tag i.val) = _
      rw [unaryTable_eq_domain_sum]
      exact read i)
    nonnegative neutral x y hx hy

set_option backward.isDefEq.respectTransparency false in
/-- One placed strict Ising probe reads a common positive Fourier
eigenvalue on all active components of the character sandwich. -/
theorem equalEigenvalues_of_paidGridProbe
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (E : ExactFieldPresentation) (lift : F.K →+* E.K)
    (fieldRead : ∀ z, E.intoQbar (lift z) = F.intoQbar z)
    (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K) (U : Fin u → Fin (l+r) → E.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (base moment : Fin b) (tag : Fin 2)
    (originalRead : M base = Matrix.of (fun x y => lift (D.nativeTable x y)))
    (baseTag : B base 0 1) (placed : B moment tag tag)
    (paid : DomainProductQuery E.planarHomBasis M U (fun _ => 1) Dom B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation))
    {A : Type} [Fintype A] {width e : ℕ} (coord : Dom tag ≃ A × (Fin width × Cube e))
    (positive : 0 < width)
    (twins : ∀ x y : Dom tag, D.NativeTwins tag x y → (coord x).1 = (coord y).1)
    (coef : A → ℂ) (h : A → Cube e) (L : ℝ) (LPositive : 0 < L)
    (amplitude : ∀ a, coef a ≠ 0 → ‖coef a‖ ^ 2 = L)
    (momentRead : ∀ x y : Dom tag, E.complexEmbedding (M moment x.val y.val) =
      if (coord x).1 = (coord y).1 then ((‖coef (coord x).1‖ ^ 2 : ℝ) : ℂ) *
        (character (h (coord x).1) (coord x).2.2 : ℂ) * (character (h (coord x).1) (coord y).2.2 : ℂ) else 0)
    (ρ : Fin e → ℝ) (positiveEigenvalue : ∀ h, 0 < eigenvalue ρ h)
    (probe : Fin b) (probeTag : B probe tag tag)
    (probeRead : ∀ x y : Dom tag, E.complexEmbedding (M probe x.val y.val) =
      (tensor ρ (coord x).2.2 (coord y).2.2 : ℂ)) :
    ∀ a a', coef a ≠ 0 → coef a' ≠ 0 → eigenvalue ρ (h a) = eigenvalue ρ (h a') := by
  intro a a' ha ha'
  let S : Matrix (Dom tag) (Dom tag) ℂ := fun x y => E.complexEmbedding (M moment x.val y.val)
  let f (x : Dom tag) := (width : ℝ) * ‖coef (coord x).1‖ ^ 2 * eigenvalue ρ (h (coord x).1)
  let capLabel : Matrix (Fin (l+r)) (Fin (l+r)) E.K := fun x y => M moment x y * M probe x y
  let M' := appendOne M capLabel
  let P (x y : Fin 2) := x = tag ∧ y = tag
  let B' := appendOne B P
  let selected := Fin.last b
  let access := paid.comp (SymPlGH.TypedIncidence.appendParallelProductStructuredFiniteQuery
    E.planarHomBasis M U Dom B T P moment probe (by
      rintro x y ⟨rfl,rfl⟩
      exact ⟨placed,probeTag⟩))
  have capRead (x : Dom tag) : E.complexEmbedding (∑ y : Dom tag, M' selected x.val y.val) = (f x : ℂ) := by
    rw [show M' selected = capLabel from appendOne_aux _ _,map_sum]
    have probeValue (y : Dom tag) : E.complexEmbedding (capLabel x.val y.val) =
        S x y * (tensor ρ (coord x).2.2 (coord y).2.2 : ℂ) := by
      change E.complexEmbedding (M moment x.val y.val * M probe x.val y.val) = _
      rw [map_mul,probeRead]
    simp only [probeValue,gridCharacterCap_eq_eigenvalue coord S (fun a => ‖coef a‖ ^ 2) h momentRead, f,
      Complex.ofReal_mul,Complex.ofReal_natCast]
  have posWidth : (0 : ℝ) < width := by exact_mod_cast positive
  have nonnegative (x : Dom tag) : 0 ≤ f x :=
    mul_nonneg (mul_nonneg posWidth.le (sq_nonneg _)) (positiveEigenvalue _).le
  let pick (i : A) : Dom tag := coord.symm (i, ⟨0,positive⟩, fun _ => false)
  have readPick (i : A) (live : coef i ≠ 0) : f (pick i) = (width : ℝ) * L * eigenvalue ρ (h i) := by
    simp only [f,pick,Equiv.apply_symm_apply,amplitude i live]
  have live (i : A) (hi : coef i ≠ 0) : 0 < f (pick i) := by
    rw [readPick i hi]
    exact mul_pos (mul_pos posWidth LPositive) (positiveEigenvalue _)
  have orig₁ : M' (base.castAdd 1) = Matrix.of (fun x y => lift (D.nativeTable x y)) :=
    (appendOne_old _ _ _).trans originalRead
  have base₁ : B' (base.castAdd 1) 0 1 := by simpa only [B',appendOne_old] using baseTag
  have capTag : B' selected tag tag := by simp [B',P,selected,appendOne_aux]
  have equal := D.eq_of_overfieldPaidRowCap_positive reduced zeroFree notHard E lift fieldRead
    M' U B' T (base.castAdd 1) selected tag orig₁ base₁ capTag access f capRead nonnegative
    (fun x y z => by simp only [f,twins x y z]) (pick a) (pick a') (live a ha) (live a' ha')
  rw [readPick a ha,readPick a' ha'] at equal
  exact mul_left_cancel₀ (mul_pos posWidth LPositive).ne' equal

end SymPlGH.TwoSorted.TwinPhaseCompletionData
