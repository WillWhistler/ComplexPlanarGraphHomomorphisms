module

public import SymPlGH.Problem.Source.SourceTypedPairedGram
public import SymPlGH.Problem.NeutralLevelProjector
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch

/-!
# Exact normalized squared Gram of a placed flat block

On an allowed row-column pair the inverse table embeds as the
complex conjugate. Each path includes the inverse column count
once, so the paired table has the square of that normalization.
The original palette pays the normalized table at the row tag.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

open scoped Matrix

variable {C K : Type} [Fintype C] [Field K]
variable {dimension b u dt : ℕ}

/-- The exact field table of the normalized squared Gram. -/
def normalizedSquaredRowGramK
    (A : Matrix C C K) (columns : Set C) [Fintype columns] : Matrix C C K :=
  restrictedPairedRowGram A
    (scaledEntryInverse A (Fintype.card columns : K)⁻¹) columns

private theorem sum_indicator_mul_eq
    (columns : Set C) [DecidablePred (· ∈ columns)] (f : C → K) :
    (∑ c, indicator columns c * f c) = ∑ c : columns, f c.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ columns)]
  have inside : (∑ c : columns, indicator columns c.val * f c.val) =
      ∑ c : columns, f c.val := by
    apply Finset.sum_congr rfl
    intro c _
    simp [indicator, c.property]
  have outside : (∑ c : {c // c ∉ columns}, indicator columns c.val * f c.val) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    simp [indicator, c.property]
  rw [inside, outside, add_zero]

/-- The field table is the real normalized squared Gram on any
listed row colours. Flatness is needed exactly on these rows and
the selected column domain. -/
theorem embed_normalizedSquaredRowGramK_eq
    {X : Type} (A : Matrix C C K) (columns : Set C) [DecidablePred (· ∈ columns)]
    (embed : K →+* ℂ) (row : X → C)
    (flat : ∀ (i : X) (c : columns), ‖embed (A (row i) c.val)‖ = 1) (i j : X) :
    embed (normalizedSquaredRowGramK A columns (row i) (row j)) =
      (normalizedSquaredRowGram (fun (i : X) (c : columns) =>
        embed (A (row i) c.val)) i j : ℂ) := by
  let U : Matrix X columns ℂ := fun i c => embed (A (row i) c.val)
  let G := U * Uᴴ
  let n := Fintype.card columns
  let V := scaledEntryInverse A (n : K)⁻¹
  have path (i j : X) :
      embed (∑ c : C, indicator columns c * (A (row i) c * V (row j) c)) =
        G i j / (n : ℂ) := by
    rw [sum_indicator_mul_eq, map_sum]
    change (∑ c : columns, embed (A (row i) c.val * V (row j) c.val)) =
      ((∑ c : columns, U i c * star (U j c)) / (n : ℂ))
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    have conjugate : (embed (A (row j) c.val))⁻¹ =
        star (embed (A (row j) c.val)) := by
      simpa only [Complex.star_def] using Complex.inv_eq_conj (flat j c)
    simp only [V, scaledEntryInverse, map_mul, map_inv₀, map_natCast, conjugate, U]
    ac_rfl
  have mirror : G j i = star (G i j) :=
    ((Matrix.isHermitian_mul_conjTranspose_self U).apply j i).symm
  change embed
      ((∑ c : C, indicator columns c * (A (row i) c * V (row j) c)) *
        (∑ c : C, indicator columns c * (A (row j) c * V (row i) c))) =
    ((‖G i j‖ ^ 2 / (n : ℝ) ^ 2 : ℝ) : ℂ)
  rw [map_mul, path i j, path j i, div_mul_div_comm, mirror]
  simp only [Complex.ofReal_div, Complex.star_def,
    Complex.mul_conj', pow_two, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- Append the normalized squared Gram to the original paid
unweighted language, restricting the new label to the row tag. -/
def normalizedSquaredGramStructuredFiniteQuery
    {Q W : Type} {q : ℕ} [Algebra ℚ K]
    {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (rowTag colTag : Fin dt) (placed : B original rowTag colTag)
    [Fintype (D colTag)]
    (available : DomainProductQuery basis M U (fun _ => 1) D B T qbits wbits oracle) :
    DomainProductQuery basis
      (appendOne M (normalizedSquaredRowGramK (M original) (D colTag))) U
      (fun _ => 1) D (appendOne B (fun x y => x = rowTag ∧ y = rowTag)) T
      qbits wbits oracle :=
  available.comp (pairedScaledInverseGramStructuredFiniteQuery basis M U D B T
    original rowTag colTag placed (Fintype.card (D colTag) : K)⁻¹)

end SymPlGH.TwoSorted
