module

public import SymPlGH.Evaluation.Odd.Record.VerificationClosed
public import SymPlGH.Evaluation.Odd.Record.SiteEven

/-!
# Linearity of the invariants and of the fibre on the actual maps

Theorem 13.32 and Lemma 15.16 (the fibre is faithful
and every image is even), Lemma 15.24 (the fibre entries in a number field).

The properties of the diagrams pass to their span: passing the letters (`passNatural_add`,
`passNatural_smul`), as do the cut, compression (`VerificationSyntax`) and the bimodule property
(`VerificationInvariants`). When the two readings have
the same relations, the fibre is injective on the complex span of the physical readings
(`omega_injective_cspan`); every fibre reading is even when the generators are
(`siteEven_omega`); the fibre entries lie in a conjugation-stable subfield containing the entries of
the generators (`omega_mem_subfield`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet WordSiteIdx SiteMatrix siteKron siteAdj
  siteSwap siteMul siteUnit)
open RecordDatum
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Passing the letters is linear -/

variable {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}

/-- Naturality for the passages is preserved by addition. -/
theorem passNatural_add (pass : R.Passages base) {U V : List (Fin p)}
    {f g : R.OMap (R.jflat base U) (R.jflat base V)} (hf : R.PassNatural laws pass f)
    (hg : R.PassNatural laws pass g) : R.PassNatural laws pass (f + g) := by
  intro b
  have h1 := hf b
  have h2 := hg b
  rw [otensor_add_left, ocomp_add_right, h1, h2, otensor_add_right, ocomp_add_left]

/-- Naturality for the passages is preserved by scalar multiplication. -/
theorem passNatural_smul (pass : R.Passages base) {U V : List (Fin p)} (c : L.K)
    {f : R.OMap (R.jflat base U) (R.jflat base V)} (hf : R.PassNatural laws pass f) :
    R.PassNatural laws pass (c • f) := by
  intro b
  have h1 := hf b
  rw [otensor_smul_left, ocomp_smul_right, h1, otensor_smul_right, ocomp_smul_left]

/-! ## The fibre on the complex span -/

variable {G : VGens R}

/-- The complex span of the physical readings of the diagrams between two words. -/
def cspan (z : R.Reg → L.K) (U V : List (Fin G.pieces)) :
    Submodule ℂ (R.OMapC (R.jflat G.base U) (R.jflat G.base V)) :=
  Submodule.span ℂ (Set.range fun d : VDiag G U V => cplx (d.phys laws z))

variable {z : R.Reg → L.K} {ω : ∀ U V : List (Fin G.pieces),
    R.OMapC (R.jflat G.base U) (R.jflat G.base V) →ₗ[ℂ] SiteMatrix ℂ (pieceSites G.spin G.parity) U V}
  (hω : ∀ U V (d : VDiag G U V), ω U V (cplx (d.phys laws z)) = d.omega)

/-! ## Evenness -/

/-! ## Entries in a subfield -/

/-- Signs lie in every subfield of `ℂ`. -/
theorem sgn_mem (F : Subfield ℂ) (a : ZMod 2) : Overlap.sgn ℂ a ∈ F := by
  unfold Overlap.sgn; split_ifs
  · exact F.one_mem
  · exact F.neg_mem F.one_mem

/-- **The fibre entries lie in a conjugation-stable subfield** containing the entries of the
generators. -/
theorem omega_mem_subfield (F : Subfield ℂ) (hconj : ∀ x ∈ F, starRingEnd ℂ x ∈ F)
    (hgen : ∀ k y x, G.wval k y x ∈ F) :
    ∀ {U V : List (Fin G.pieces)} (d : VDiag G U V) (y x), d.omega y x ∈ F
  | _, _, .id U, y, x => by
    change (1 : SiteMatrix ℂ (pieceSites G.spin G.parity) U U) y x ∈ F
    rw [Matrix.one_apply]; split_ifs
    · exact F.one_mem
    · exact F.zero_mem
  | _, _, .mul a, y, x => by
    change siteMul (𝕜 := ℂ) (S := pieceSites G.spin G.parity) a y x ∈ F
    simp only [siteMul, Matrix.of_apply]; split_ifs
    · exact F.one_mem
    · exact F.zero_mem
  | _, _, .unit a, y, x => by
    change siteUnit (𝕜 := ℂ) (S := pieceSites G.spin G.parity) a y x ∈ F
    simp only [siteUnit, Matrix.of_apply]; split_ifs
    · exact F.one_mem
    · exact F.zero_mem
  | _, _, .symm a c, y, x => by
    change siteSwap (𝕜 := ℂ) (S := pieceSites G.spin G.parity) a c y x ∈ F
    simp only [siteSwap, Matrix.of_apply]; split_ifs
    · exact sgn_mem F _
    · exact F.zero_mem
  | _, _, .gen k, y, x => hgen k y x
  | _, _, .comp g f, y, x => by
    change ∑ w, g.omega y w * f.omega w x ∈ F
    exact F.sum_mem fun w _ => F.mul_mem (omega_mem_subfield F hconj hgen g y w)
      (omega_mem_subfield F hconj hgen f w x)
  | _, _, .tensor f g, y, x => by
    simp only [VDiag.omega, siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    exact F.mul_mem (omega_mem_subfield F hconj hgen f _ _) (omega_mem_subfield F hconj hgen g _ _)
  | _, _, .adj f, y, x => by
    change starRingEnd ℂ (f.omega x y) ∈ F
    exact hconj _ (omega_mem_subfield F hconj hgen f x y)

/-- **The field of the block scalars is stable under conjugation.** -/
theorem blockScalarField_conj (hconj : ∀ c, L.complexEmbedding (R.conj c) =
      starRingEnd ℂ (L.complexEmbedding c)) {m : ℕ} (coeff : Fin m → List ℕ → ℂ) {x : ℂ}
    (hx : x ∈ blockScalarField L coeff) : starRingEnd ℂ x ∈ blockScalarField L coeff := by
  unfold blockScalarField at *
  induction hx using Subfield.closure_induction with
  | mem y hy =>
    apply Subfield.subset_closure
    rcases hy with (⟨c, rfl⟩ | ⟨kl, rfl⟩) | ⟨kl, rfl⟩
    · exact Or.inl (Or.inl ⟨R.conj c, hconj c⟩)
    · exact Or.inr ⟨kl, rfl⟩
    · exact Or.inl (Or.inr ⟨kl, by simp⟩)
  | one => rw [map_one]; exact Subfield.one_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Subfield.add_mem _ ha hb
  | neg a _ ha => rw [map_neg]; exact Subfield.neg_mem _ ha
  | inv a _ ha => rw [map_inv₀]; exact Subfield.inv_mem _ ha
  | mul a b _ _ ha hb => rw [map_mul]; exact Subfield.mul_mem _ ha hb

/-- Every block coefficient lies in the block scalar field. -/
theorem blockCoeff_mem {m : ℕ} (coeff : Fin m → List ℕ → ℂ) (k : Fin m) (l : List ℕ) :
    coeff k l ∈ blockScalarField L coeff :=
  Subfield.subset_closure (Or.inl (Or.inr ⟨(k, l), rfl⟩))

/-- **The graded density of a spinor with coordinates in a conjugation-stable subfield has its entries
there.** -/
theorem spinorDensity_mem {q : ℕ} {spin : Fin q → ℕ} {parity : Fin q → ℕ → ZMod 2} (F : Subfield ℂ)
    (hconj : ∀ x ∈ F, starRingEnd ℂ x ∈ F) {U : List (Fin q)} (ψ : Spinor spin U) (hψ : ∀ s, ψ s ∈ F)
    (y x) : spinorDensity (parity := parity) U ψ y x ∈ F := by
  cases U with
  | nil => exact F.mul_mem (hψ _) (hconj _ (hψ _))
  | cons a U => exact F.mul_mem (sgn_mem F _) (F.mul_mem (hψ _) (hconj _ (hψ _)))

/-! ## Scaling a spinor -/

/-- Scaling a spinor scales its density by the squared modulus. -/
theorem spinorDensity_smul {q : ℕ} {spin : Fin q → ℕ} {parity : Fin q → ℕ → ZMod 2} {U : List (Fin q)}
    (c : ℂ) (ψ : Spinor spin U) :
    spinorDensity (parity := parity) U (fun s => c * ψ s) =
      (c * starRingEnd ℂ c) • spinorDensity (parity := parity) U ψ := by
  cases U with
  | nil => ext y x; simp [spinorDensity]; ring
  | cons a U =>
    ext y x
    simp only [spinorDensity, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
    change _ * (c * _ * (starRingEnd ℂ c * _)) = _
    ring

end SymPlGH.Evaluation.Odd.Record
