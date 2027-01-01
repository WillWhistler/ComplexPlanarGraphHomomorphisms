module

public import SymPlGH.Problem.Directed.DirectedMomentReturnValue
public import SymPlGH.Problem.RealizedWeightedPublicClass
public import SymPlGH.Problem.Source.SourceTypedSideAccessBatch
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch

/-!
# Public nonnegative test for signed moment diagonals

The two paid directed powers build the signed moment path. Its
product with its reverse and the field conjugate is a literal
nonnegative same-shore table. The weighted classification applies
to the original colours and their positive unit background.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open SymPlGH.GHStatement SymPlGH.TypedIncidence
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.Structures
open scoped Classical

variable {d l r : ℕ} {A Y K : Type} [Fintype A] [Fintype Y] [Field K] [Algebra ℚ K]

/-- Public nonhardness classifies a sampled moment return once its two
directed powers are available on the designated left shore. -/
theorem directedMomentReturnSample_class_of_public_notHard
    {b u dimension host : ℕ} (P : SymPlGH.GHStatement.Presentation host)
    (basis : Module.Basis (Fin dimension) ℚ K)
    (left : Fin l ≃ Cube d × A) (weights : Fin d → ℕ)
    (a : Fin l → K) (g : Cube d → K)
    (aLive : ∀ i, a i ≠ 0) (gLive : ∀ x, g x ≠ 0)
    (Ψ H : Cube d → Cube d → K)
    (dephased : ∀ x y, Ψ x y / Ψ y y = g x / g y * H x y)
    (conj : K →+* K) (embed : K →ₐ[ℚ] ℂ)
    (conjugates : ∀ k, embed (conj k) = star (embed k))
    (unitPhase : ∀ i, Complex.normSq (embed (a i * g (left i).1)) = 1)
    (m n : ℕ) (t : K)
    (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) K) (U : Fin u → Fin (l + r) → K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (first second : Fin b) (firstPlaced : B first 0 0) (secondPlaced : B second 0 0)
    (firstRead : M first = directedTwinCrossTable (r := r) (Y := Y)
      (fun i => (left i).1) a Ψ (fun x y => t ^ cubeWeightDistance weights x y) m)
    (secondRead : M second = directedTwinCrossTable (r := r) (Y := Y)
      (fun i => (left i).1) a Ψ (fun x y => t ^ cubeWeightDistance weights x y) n)
    (available : DomainProductQuery basis M U (fun _ => 1) (crossDomains l r) B T
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P))
    (notHard : ¬ IsTuringHard P) :
    let a' := fun i => a i * g (left i).1
    let E := fun x => embed (signedTwinMoment left a' ((n : ℤ) - m) x)
    let S := directedMomentReturnSample (fun i => (left i).1) weights
      (fun x y => embed (H x y)) E m n (embed t) ((Fintype.card Y : ℝ)^8)
    ∃ symmetric : ∀ i j, S i j = S j i, PositiveVertexWeightClass S (fun _ => 1) symmetric := by
  let a' := fun i => a i * g (left i).1
  let E := fun x => embed (signedTwinMoment left a' ((n : ℤ) - m) x)
  let S := directedMomentReturnSample (fun i => (left i).1) weights
    (fun x y => embed (H x y)) E m n (embed t) ((Fintype.card Y : ℝ)^8)
  let D := crossDomains l r
  let path := restrictedPoweredPathTable (M first) (M second) (D 0) 1 1
  let W := entryNormSquare conj (directedSymmetrizedTable path)
  let R : Matrix (Fin l) (Fin l) K := fun i j => W (Fin.castAdd r i) (Fin.castAdd r j)
  have entries (i j : Fin l) : embed (R i j) = (S i j : ℂ) := by
    unfold R W path
    rw [firstRead, secondRead]
    exact directedMomentReturnSample_realizes (Y := Y) left weights a g aLive gLive Ψ H
      dephased conj embed.toRingHom conjugates unitPhase m n t i j
  have symmetric (i j : Fin l) : S i j = S j i := by
    unfold S directedMomentReturnSample
    rw [mul_comm
      ((directedMomentPolynomial weights (fun x y => embed (H x y)) E m n
        (left i).1 (left j).1).eval (embed t))]
  have nonnegative (i j : Fin l) : 0 ≤ S i j :=
    mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  let policy (x y : Fin 2) := x = 0 ∧ y = 0
  let M₁ := appendOne M path
  let B₁ := appendOne B policy
  let p := Fin.last b
  let M₂ := appendOne M₁ W
  let B₂ := appendOne B₁ policy
  let w := Fin.last (b + 1)
  have pPlaced : B₁ p 0 0 := by
    simp only [p, B₁, appendOne_aux, policy, and_self]
  have pRead : M₁ p = path := appendOne_aux _ _
  have payPath := poweredPathAppendStructuredFiniteQuery basis M U D B T first second
    0 0 0 1 1 firstPlaced secondPlaced
  have paySquare := directedSymmetrizedSquareAppendStructuredFiniteQuery
    basis M₁ U D B₁ T p 0 pPlaced conj
  rw [pRead] at paySquare
  have wPlaced (_ : Fin 1) : B₂ w 0 0 := by
    simp only [w, B₂, appendOne_aux, policy, and_self]
  have side := PlanarHom.TypedSideSourceAccess.structuredFiniteQuery
    basis M₂ U B₂ T (fun _ : Fin 1 => w) wPlaced
  have matrixRead : M₂ w = W := appendOne_aux _ _
  have domainRead : PlanarHom.TypedBipartiteContext.domains l r = D := by
    rw [PlanarHom.TypedSideSourceAccess.domains_eq_bipartite]
    have sideRead : PlanarHom.TypedSideSourceAccess.ambientSide l r =
        (colourSide (leftColours := l) (rightColours := r)) := by
      funext i
      obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective i
      cases c with
      | inl x =>
        change PlanarHom.TypedSideSourceAccess.ambientSide l r (Fin.castAdd r x) =
          colourSide (Fin.castAdd r x)
        simp
      | inr y =>
        change PlanarHom.TypedSideSourceAccess.ambientSide l r (Fin.natAdd l y) =
          colourSide (Fin.natAdd l y)
        simp
    rw [sideRead]
  rw [matrixRead, domainRead] at side
  have access := available.comp (payPath.comp (paySquare.comp side))
  exact ⟨symmetric, positiveVertexWeightClass_of_realizedPublicFiniteQuery P basis embed
    R (fun _ => 1) S (fun _ => 1) entries (fun _ => by simp) symmetric nonnegative
    (fun _ => zero_lt_one) access notHard⟩

end SymPlGH.TwoSorted
