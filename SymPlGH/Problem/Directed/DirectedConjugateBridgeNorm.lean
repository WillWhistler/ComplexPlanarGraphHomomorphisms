module

public import SymPlGH.Problem.Directed.DirectedConjugateBridgeValue
public import SymPlGH.Problem.Source.SourceTypedEntryProducts

/-!
# Exact norm squares of the signed Wheatstone bridge

The directed bridge is adjoined together with its conjugate square
in the same field. Its boundary gauge has norm one. The exact
answer is therefore the squared modulus of the conjugate-profile
kernel, multiplied by the fixed bundle scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open SymPlGH.TypedIncidence
open scoped BigOperators Classical

variable {d l r : ℕ} {A K : Type} [Fintype A] [Field K]

/-- Map the literal weighted-bridge norm into the complex embedding.
The same constant multiplies every pair of cube sites. -/
theorem directedConjugateBridgeNorm_realizes
    (left : Fin l ≃ Cube d × A) (a : Fin l → K) (live : ∀ i, a i ≠ 0)
    (C : K) (T : Cube d → Cube d → K) (symmetric : ∀ s t, T s t = T t s)
    (conj : K →+* K) (inverse : ∀ i, conj (a i) = (a i)⁻¹)
    (embed : K →+* ℂ) (conjugates : ∀ k, embed (conj k) = star (embed k))
    (unitPhase : ∀ i, Complex.normSq (embed (a i)) = 1)
    (n : ℕ) (M : Matrix (Fin (l + r)) (Fin (l + r)) K)
    (read : ∀ i j : Fin l, M (Fin.castAdd r i) (Fin.castAdd r j) =
      C * a i ^ n / a j ^ n * T (left i).1 (left j).1)
    (i j : Fin l) :
    let E (s : Cube d) := embed (signedTwinMoment left a (n : ℤ) s)
    let T' (s t : Cube d) := embed (T s t)
    let B := directedConjugateBridgeTable M (crossDomains l r 0)
    embed (entryNormSquare conj B (Fin.castAdd r i) (Fin.castAdd r j)) =
      ((Complex.normSq (embed C)^5 *
        Complex.normSq (signedMomentBridgeKernel T' E (fun s => star (E s)) (left i).1 (left j).1) : ℝ) : ℂ) := by
  let E := signedTwinMoment left a (n : ℤ)
  let E' (s : Cube d) := embed (E s)
  let T' (s t : Cube d) := embed (T s t)
  let B := directedConjugateBridgeTable M (crossDomains l r 0)
  let entry := B (Fin.castAdd r i) (Fin.castAdd r j)
  have kernelMap (s t : Cube d) :
      embed (signedMomentBridgeKernel T E (conj ∘ E) s t) =
        signedMomentBridgeKernel T' E' (fun s => star (E' s)) s t := by
    unfold signedMomentBridgeKernel
    simp only [E', T', map_sum, map_mul, Function.comp_apply, conjugates]
  change embed (entry * conj entry) = _
  rw [map_mul, conjugates, Complex.star_def, Complex.mul_conj]
  apply congrArg Complex.ofReal
  unfold entry B
  rw [directedConjugateBridgeTable_conjugateMoments left a live C T symmetric conj inverse n M read]
  dsimp only
  simp only [map_mul, map_pow, map_div₀,
    map_pow Complex.normSq, map_div₀ Complex.normSq, unitPhase, one_pow, div_one, mul_one]
  exact congrArg (fun z => Complex.normSq (embed C) ^ 5 * Complex.normSq z)
    (kernelMap (left i).1 (left j).1)

end SymPlGH.TwoSorted

namespace SymPlGH.TypedIncidence

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped Classical

/-- Append a directed bridge and its entrywise conjugate square in
one costed composition, preserving all original typed labels. -/
def directedConjugateBridgeNormAppendStructuredFiniteQuery
    {K : Type} [Field K] [Algebra ℚ K] {q b u dt dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (f : Fin b) (tag : Fin dt) (placed : B f tag tag) (conj : K →+* K) :
    let allowed (x y : Fin dt) := x = tag ∧ y = tag
    let B₂ := appendOne (appendOne B allowed) allowed
    let bridge := directedConjugateBridgeTable (M f) (D tag)
    let M₂ := appendOne (appendOne M bridge) (entryNormSquare conj bridge)
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B₂ T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun h : {g : MixedCode // EncodedGraph B₂ T g} =>
        totalEvaluation M₂ (extendedUnaries U D) (fun _ => 1) h.val)
      (fun h : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) h.val) := by
  let allowed (x y : Fin dt) := x = tag ∧ y = tag
  let bridge := directedConjugateBridgeTable (M f) (D tag)
  let M₁ := appendOne M bridge
  let B₁ := appendOne B allowed
  let fresh := Fin.last b
  let payBridge := directedConjugateBridgeAppendStructuredFiniteQuery basis M U D B T f tag placed
  have paySquare := entryNormSquareAppendStructuredFiniteQuery basis M₁ U D B₁ T allowed fresh conj
    (fun x y h => by simpa only [B₁, fresh, appendOne_aux] using h)
  rw [show M₁ fresh = bridge from appendOne_aux _ _] at paySquare
  exact payBridge.comp paySquare

end SymPlGH.TypedIncidence
