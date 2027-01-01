module

public import SymPlGH.Problem.CubeMomentBaselineValue
public import SymPlGH.Problem.Directed.DirectedMomentDiagonalValue
public import SymPlGH.Problem.Source.SourceSameShoreDiagonalWeight
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch

/-!
# Constancy of the sampled signed moment modulus

The signed two-bundle path gives the vertex weight as a diagonal
edge. Its conjugate product is positive at the chosen sample. The
normed original cross table supplies a separate positive same-shore
baseline with constant diagonal and distinct rows on the cube.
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
open scoped Classical

variable {d l r : ℕ} {A Y K : Type} [Fintype A] [Nonempty A] [Fintype Y] [Nonempty Y]
  [Field K] [Algebra ℚ K]

/-- At a paid sample in the open unit disc with no zero diagonal
moment, public nonhardness forces the same squared modulus at every
cube site. The original cross table and both directed powers are
present together in the supplied typed language. -/
theorem directedMomentDiagonalNorm_constant_of_public_notHard
    {b u dimension host : ℕ} (P : SymPlGH.GHStatement.Presentation host)
    (basis : Module.Basis (Fin dimension) ℚ K)
    (left : Fin l ≃ Cube d × A) (right : Fin r ≃ Cube d × Y)
    (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i)
    (a : Fin l → K) (c : Fin r → K) (g : Cube d → K)
    (aLive : ∀ i, a i ≠ 0) (gLive : ∀ x, g x ≠ 0)
    (Ψ H : Cube d → Cube d → K)
    (dephased : ∀ x y, Ψ x y / Ψ y y = g x / g y * H x y)
    (conj : K →+* K) (embed : K →ₐ[ℚ] ℂ)
    (conjugates : ∀ k, embed (conj k) = star (embed k))
    (unitPhase : ∀ i, Complex.normSq (embed (a i * g (left i).1)) = 1)
    (unitCross : ∀ i j, Complex.normSq (embed (a i * c j * Ψ (left i).1 (right j).1)) = 1)
    (m n : ℕ) (t : K) (strict : 0 < Complex.normSq (embed t) ∧ Complex.normSq (embed t) < 1)
    (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) K) (U : Fin u → Fin (l + r) → K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (cross first second : Fin b) (crossPlaced : B cross 0 1)
    (firstPlaced : B first 0 0) (secondPlaced : B second 0 0)
    (crossRead : M cross = torsionTwinCrossTable (fun i => (left i).1) right a c Ψ
      (fun x y => t ^ cubeWeightDistance weights x y))
    (firstRead : M first = directedTwinCrossTable (r := r) (Y := Y)
      (fun i => (left i).1) a Ψ (fun x y => t ^ cubeWeightDistance weights x y) m)
    (secondRead : M second = directedTwinCrossTable (r := r) (Y := Y)
      (fun i => (left i).1) a Ψ (fun x y => t ^ cubeWeightDistance weights x y) n)
    (available : DomainProductQuery basis M U (fun _ => 1) (crossDomains l r) B T
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P))
    (notHard : ¬ IsTuringHard P) :
    let E := fun x => embed (signedTwinMoment left (fun i => a i * g (left i).1) ((n : ℤ) - m) x)
    let p (s : Cube d) := (directedMomentPolynomial weights
      (fun x y => embed (H x y)) E m n s s).eval (embed t)
    (∀ s, p s ≠ 0) → ∀ s v, Complex.normSq (p s) = Complex.normSq (p v) := by
  let site := fun i => (left i).1
  have onto : Function.Surjective site := fun s =>
    ⟨left.symm (s, Classical.choice inferInstance), by simp [site]⟩
  let E := fun x => embed (signedTwinMoment left (fun i => a i * g (left i).1) ((n : ℤ) - m) x)
  let p (s : Cube d) := (directedMomentPolynomial weights (fun x y => embed (H x y)) E m n s s).eval (embed t)
  change (∀ s, p s ≠ 0) → _
  intro live
  let D := crossDomains l r
  let same (x y : Fin 2) := x = 0 ∧ y = 0
  let across (x y : Fin 2) := x = 0 ∧ y = 1
  let path := restrictedPoweredPathTable (M first) (M second) (D 0) 1 1
  let W := entryNormSquare conj path
  let C := entryNormSquare conj (M cross)
  let G := restrictedPairedRowGram C C (D 1)
  let M₁ := appendOne M path
  let M₂ := appendOne M₁ W
  let M₃ := appendOne M₂ C
  let M₄ := appendOne M₃ G
  let B₁ := appendOne B same
  let B₂ := appendOne B₁ same
  let B₃ := appendOne B₂ across
  let B₄ := appendOne B₃ same
  let pathIndex := Fin.last b
  let crossIndex := (cross.castAdd 1).castAdd 1
  let normIndex := Fin.last (b + 2)
  let gramIndex := Fin.last (b + 3)
  let weightIndex := ((Fin.last (b + 1)).castAdd 1).castAdd 1
  have pathRead : M₁ pathIndex = path := appendOne_aux _ _
  have crossRead₂ : M₂ crossIndex = M cross := by
    simp only [M₂, crossIndex, M₁, appendOne_old]
  have normRead : M₃ normIndex = C := appendOne_aux _ _
  have gramRead : M₄ gramIndex = G := appendOne_aux _ _
  have weightRead : M₄ weightIndex = W := by
    simp only [M₄, weightIndex, M₃, M₂, appendOne_old, appendOne_aux]
  let payPath := poweredPathAppendStructuredFiniteQuery basis M U D B T first second 0 0 0 1 1
    firstPlaced secondPlaced
  have payWeight := entryNormSquareAppendStructuredFiniteQuery basis M₁ U D B₁ T same pathIndex conj
    (fun x y h => by simpa only [B₁, pathIndex, appendOne_aux] using h)
  rw [pathRead] at payWeight
  have payCross := entryNormSquareAppendStructuredFiniteQuery basis M₂ U D B₂ T across crossIndex conj
    (by
      intro x y h
      obtain ⟨hx, hy⟩ := h
      subst x
      subst y
      simpa only [B₂, crossIndex, B₁, appendOne_old] using crossPlaced)
  rw [crossRead₂] at payCross
  have normPlaced : B₃ normIndex 0 1 := by
    simp only [B₃, normIndex, appendOne_aux, across, and_self]
  have payGram := pairedRowGramAppendStructuredFiniteQuery basis M₃ U D B₃ T normIndex normIndex
    0 1 normPlaced normPlaced
  rw [normRead] at payGram
  have gramPlaced : B₄ gramIndex 0 0 := by
    simp only [B₄, gramIndex, appendOne_aux, same, and_self]
  have weightPlaced : B₄ weightIndex 0 0 := by
    simp only [B₄, weightIndex, B₃, B₂, appendOne_old, appendOne_aux, same, and_self]
  let ρ (j : Fin d) := Complex.normSq (embed t) ^ weights j
  have ρpos (j : Fin d) : 0 < ρ j := pow_pos strict.1 _
  have ρlt (j : Fin d) : ρ j < 1 :=
    pow_lt_one₀ strict.1.le strict.2 (positive j).ne'
  let R (i j : Fin l) := cubeMomentBaseline right ρ (site i) (site j)
  let w (i : Fin l) := (Fintype.card Y : ℝ)^4 * Complex.normSq (p (site i))
  have rReal (i j : Fin l) : embed (M₄ gramIndex (Fin.castAdd r i) (Fin.castAdd r j)) = (R i j : ℂ) := by
    rw [gramRead]
    apply restrictedCubePairedRowGram_realizes left right ρ C embed.toRingHom
    intro x y
    unfold C
    rw [crossRead]
    exact torsionTwinCrossNorm_realizes left right a c Ψ conj embed.toRingHom conjugates unitCross
      weights t x y
  have wReal (i : Fin l) : embed (M₄ weightIndex (Fin.castAdd r i) (Fin.castAdd r i)) = (w i : ℂ) := by
    rw [weightRead]
    unfold W path
    rw [firstRead, secondRead]
    exact directedMomentPathDiagonalNorm_realizes (Y := Y) left weights a g aLive gLive Ψ H
      dephased conj embed.toRingHom conjugates unitPhase m n t i
  obtain ⟨rPos, rSym, ⟨diagonal, dPos, dRead⟩, rowInjective⟩ :=
    cubeMomentBaseline_properties right ρ ρpos ρlt
  have scale : 0 < (Fintype.card Y : ℝ)^4 := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have wPos (i : Fin l) : 0 < w i :=
    mul_pos scale (Complex.normSq_pos.mpr (live (site i)))
  have neutral (i j : Fin l) (rows : ∀ k, R i k = R j k) : w i = w j := by
    have sites : site i = site j := by
      apply rowInjective
      funext v
      obtain ⟨k, rfl⟩ := onto v
      exact rows k
    simp only [w, sites]
  have constant := sameShoreDiagonalWeight_constant_of_public_notHard P basis embed M₄ U B₄ T
    gramIndex weightIndex gramPlaced weightPlaced R w rReal wReal
    (fun i j => rSym _ _) (fun i j => rPos _ _) diagonal dPos (fun i => dRead _) wPos neutral
    (available.comp (payPath.comp (payWeight.comp (payCross.comp payGram)))) notHard
  intro s v
  obtain ⟨i, hi⟩ := onto s
  obtain ⟨j, hj⟩ := onto v
  have h := constant i j
  simp only [w, hi, hj] at h
  exact mul_left_cancel₀ scale.ne' h

end SymPlGH.TwoSorted
