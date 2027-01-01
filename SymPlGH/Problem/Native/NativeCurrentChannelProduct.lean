module

public import SymPlGH.Problem.Native.NativeCurrentProductCoordinates

/-!
# Composition of native saturated current channels

The products of the original Kraus atoms have one occupied pair
for each surviving atom. Composing their actual channel placements
therefore gives the channel of the product carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- The selected Kraus atoms of a product have exactly the same
Gram channel, now written in the fixed atom order. -/
theorem normalizedCurrentChannel_product
    (U : Matrix (I × I) A ℂ)
    (orthogonal : ∀ g h, adjacentKraus U g * adjacentKraus U h =
      if g = h then adjacentKraus U g else 0)
    (V W : Matrix I I ℂ) (p : Equiv.Perm A) (unitary : Wᴴ * W = 1)
    (permutes : ∀ a, W * adjacentKraus U a * Wᴴ = adjacentKraus U (p a)) :
    normalizedGramChannel (leftKrausFactor V U) 1 *
        normalizedGramChannel (leftKrausFactor W U) 1 =
      normalizedGramChannel (leftKrausFactor (V * W) U) 1 := by
  rw [normalizedGramChannel_compose, one_mul]
  apply Matrix.mulVec_injective
  funext v
  let X : Matrix I I ℂ := Matrix.of fun i j => v (i,j)
  change (normalizedGramChannel (composeKrausFactors (leftKrausFactor V U) (leftKrausFactor W U)) 1) *ᵥ
      entries X = normalizedGramChannel (leftKrausFactor (V * W) U) 1 *ᵥ entries X
  rw [normalizedGramChannel_kraus, normalizedGramChannel_kraus]
  simp only [Nat.cast_one, inv_one, one_smul, Fintype.sum_prod_type, adjacentKraus_composeKrausFactors]
  congr 1
  have raw (S : Matrix I I ℂ) (a : A) : adjacentKraus (leftKrausFactor S U) a =
      S * adjacentKraus U a := rfl
  simp only [raw]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  have matchPair (g : A) :
      (V * adjacentKraus U g) * (W * adjacentKraus U h) =
        if g = p h then (V * W) * adjacentKraus U h else 0 := by
    simpa only [normalizedCurrentAtom, inv_one, one_smul] using
      normalizedCurrentAtom_mul (adjacentKraus U) orthogonal V W p unitary permutes
        (1 : ℂ) one_ne_zero g h
  simp only [matchPair]
  rw [Finset.sum_eq_single (p h)]
  · simp
  · intro g _ off
    simp [off]
  · simp

namespace NativeUniformCodeModel

variable {l r : ℕ} {Pres : Presentation l r} {R : ResiduePalette Pres}
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : Pres.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "row" => MarkedRectangularOperator.neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour

/-- The channel whose Kraus matrices are the original carried
atoms without their Hilbert–Schmidt normalization. -/
def carriedCurrentChannel (W : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  normalizedGramChannel (leftKrausFactor W (C.codeAtomMatrix.submatrix Prod.swap id)) 1

/-- If `W` is unitary and permutes the code atoms by conjugation, the carried current channel of
    `V` composed with that of `W` is the carried current channel of `V * W`. -/
theorem carriedCurrentChannel_product
    (V W : Matrix I I ℂ) (p : Equiv.Perm Atom) (unitary : Wᴴ * W = 1)
    (permutes : ∀ a, W * C.split.codeAtom a * Wᴴ = C.split.codeAtom (p a)) :
    C.carriedCurrentChannel V * C.carriedCurrentChannel W = C.carriedCurrentChannel (V * W) :=
  normalizedCurrentChannel_product (C.codeAtomMatrix.submatrix Prod.swap id) C.split.codeAtom_mul V W p
    unitary permutes

/-- Composing the two literal source channels witnesses the
product current at the same physical shore and in the same field. -/
theorem native_carriedCurrentChannel_product
    (V W : Matrix I I ℂ) (p : Equiv.Perm Atom) (unitary : Wᴴ * W = 1)
    (permutes : ∀ a, W * C.split.codeAtom a * Wᴴ = C.split.codeAtom (p a))
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (first : NativeAnchoredChannel R row pins embed (C.carriedCurrentChannel V))
    (second : NativeAnchoredChannel R row pins embed (C.carriedCurrentChannel W)) :
    NativeAnchoredChannel R row pins embed (C.carriedCurrentChannel (V * W)) := by
  rw [← C.carriedCurrentChannel_product V W p unitary permutes]
  exact NativeAnchoredChannel.series (physicalChannelNumbering_complete colour complete) second first

end NativeUniformCodeModel
end SymPlGH.TwoSorted
