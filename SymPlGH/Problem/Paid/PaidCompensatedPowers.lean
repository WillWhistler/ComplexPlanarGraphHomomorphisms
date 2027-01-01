module

public import SymPlGH.Problem.Binary.BinaryPositiveRootPowers

/-!
# Paid compensated samples from the modulus-square label

The placed modulus square pays both root factors in one overfield.
The compensated six-edge gadget then adds each power sample to the
same original palette, keeping the prescribed middle domain.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open scoped Matrix

variable {q b u dt : ℕ}

/-- The exact field table of a compensated positive power sample. -/
def binaryCompensatedPowerSample {K : Type} [Field K]
    (G V root : Matrix (Fin q) (Fin q) K) (domain : Set (Fin q)) (n : ℕ) :
    Matrix (Fin q) (Fin q) K :=
  restrictedCompensatedSquare G (binaryRelativeRootPower V root n) (G.map Inv.inv) root domain

/-- The original Gram and its modulus-square label suffice to pay
every compensated positive power in one exact extension. The query
for a power retains its square root and its relative power labels,
together with all originally placed tables. -/
theorem exists_paidCompensatedPowerSquares
    {Q W : Type} {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W}
    {oracle : Q → W}
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (gram modulus : Fin b) (tag : Fin dt)
    (gramPlaced : B gram tag tag) (modulusPlaced : B modulus tag tag)
    (r : Fin q → Fin q → ℝ) (nonnegative : ∀ i j, 0 ≤ r i j)
    (realizes : ∀ i j, F.complexEmbedding (M modulus i j) = (r i j : ℂ))
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T qbits wbits oracle) :
    ∃ (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K) (root : Matrix (Fin q) (Fin q) G.K),
      (∀ x, G.intoQbar (φ x) = F.intoQbar x) ∧
      (∀ i j, G.complexEmbedding (root i j) = (Real.sqrt (r i j) : ℂ)) ∧
      ∀ n, Nonempty (DomainProductQuery G.planarHomBasis
        (appendOne (appendOne (appendOne (fun l i j => φ (M l i j)) root)
          (binaryRelativeRootPower (fun i j => φ (M modulus i j)) root n))
          (binaryCompensatedPowerSample (fun i j => φ (M gram i j))
            (fun i j => φ (M modulus i j)) root (D tag) n))
        (fun l i => φ (U l i)) (fun _ => 1) D
        (appendOne (appendOne (appendOne B (fun x y => x = tag ∧ y = tag))
          (fun x y => x = tag ∧ y = tag)) (fun x y => x = tag ∧ y = tag)) T qbits wbits oracle) := by
  obtain ⟨G, φ, root, fixedField, fixedRoot, powers⟩ := exists_paidBinaryPositiveRootPowerFamily
    F M U D B T modulus tag modulusPlaced r nonnegative realizes available
  refine ⟨G, φ, root, fixedField, fixedRoot, ?_⟩
  intro n
  obtain ⟨paid⟩ := powers n
  let M₀ : Fin b → Matrix (Fin q) (Fin q) G.K := fun l i j => φ (M l i j)
  let U₀ : Fin u → Fin q → G.K := fun l i => φ (U l i)
  let same : Fin dt → Fin dt → Prop := fun x y => x = tag ∧ y = tag
  let M₁ := appendOne M₀ root
  let B₁ := appendOne B same
  let H := binaryRelativeRootPower (M₀ modulus) root n
  let M₂ := appendOne M₁ H
  let B₂ := appendOne B₁ same
  let g₂ := Fin.castAdd 1 (Fin.castAdd 1 gram)
  let t₂ := Fin.castAdd 1 (Fin.last b)
  let h₂ := Fin.last (b + 1)
  have placedG : B₂ g₂ tag tag := by
    simpa only [B₂, B₁, g₂, appendOne_old] using gramPlaced
  have placedT : B₂ t₂ tag tag := by
    simp only [B₂, B₁, t₂, appendOne_old, appendOne_aux, same, and_self]
  have placedH : B₂ h₂ tag tag := by
    simp only [B₂, h₂, appendOne_aux, same, and_self]
  have paySquare := compensatedSquareFromOriginalStructuredFiniteQuery
    G.planarHomBasis M₂ U₀ D B₂ T g₂ h₂ t₂ tag placedG placedH placedT
  have readG : M₂ g₂ = M₀ gram := by
    simp only [M₂, M₁, g₂, appendOne_old]
  have readH : M₂ h₂ = H := appendOne_aux _ _
  have readT : M₂ t₂ = root := by simp only [M₂, M₁, t₂, appendOne_old, appendOne_aux]
  rw [readG, readH, readT] at paySquare
  exact ⟨paid.comp paySquare⟩

/-- On the selected domain, the physical private-vertex sum reads
as a matrix product over precisely that domain. -/
theorem embed_restrictedCompensatedSquare_eq
    {C K : Type} [Fintype C] [Field K]
    (G H T : Matrix C C K) (D : Set C) [DecidablePred (· ∈ D)] (embed : K →+* ℂ)
    (x y : D) :
    let read (M : Matrix C C K) : Matrix D D ℂ := fun i j => embed (M i.val j.val)
    embed (restrictedCompensatedSquare G H (G.map Inv.inv) T D x.val y.val) =
      (((read G ⊙ read H) * (read G ⊙ read H)) ⊙ ((read G).map Inv.inv ⊙ read T)) x y := by
  let read (M : Matrix C C K) : Matrix D D ℂ := fun i j => embed (M i.val j.val)
  change embed (restrictedOrderedPath (G ⊙ H) (G ⊙ H) D x.val y.val *
    ((G x.val y.val)⁻¹ * T x.val y.val)) =
    (((read G ⊙ read H) * (read G ⊙ read H)) ⊙ ((read G).map Inv.inv ⊙ read T)) x y
  rw [restrictedOrderedPath_eq_subtypeSum]
  simp only [Matrix.hadamard_apply, Matrix.mul_apply, read,
    map_mul, map_inv₀, map_sum]
  rfl

end SymPlGH.TwoSorted
