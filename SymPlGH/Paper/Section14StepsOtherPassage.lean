module

public import SymPlGH.Paper.Section14StepsDisplacementChannel
public import SymPlGH.Paper.Section14StepsBaseVector

/-!
# The passage of the other colour through a displacement wire (Section 14.6, Step 4)

Let `𝕄 = W 𝒜` be a displacement wire of the left side with the basis `X_g`, and for odd `u, u'` let
`κ_{ŷy}(X) = ∑_{y'} P'^{(u)}_{y'y} X P'^{(u')}_{y'ŷ}` (`kap`). The map `Ψ` of the proof of Lemma 14.17 (the
right colour passes the two legs of the argument, `Φ_𝕄` is applied, the colour passes back and is closed, with
the factor `1/n`) has the Kraus family `n^{-1/2} κ_{ŷy}(X_g)` (`kapFamily`).

* `sum_kap` : `∑_{ŷ,y} κ_{ŷy}(X) = n X`.
* `kap_mem` (the step `The passage of the other colour'): if `Ψ` is a channel whose normal form exists (the
  hypotheses of `StepsCommutant.normal_form`), the span of its matrices contains `𝕄` and has dimension at most
  `r = dim 𝕄`; so it is `𝕄`, and `κ_{ŷy}` carries `𝕄` into itself.
* `exists_compression` : then `κ_{ŷy}(X) = R_{ŷy} X` on `𝕄` for the compressions `R_{ŷy}`
  (`compression`), the passage of the right colour through `𝕄` formed with the exponents `u, u'`.
* `runsFrom_of_channel`, `transparent_of_channel` : with it the wire runs from `u` to `u'` (14.yb), and the
  base vector is transparent to the right colour (B1).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsOtherPassage

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsOtherColour
  SymPlGH.Paper.StepsBaseVector SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsCommutant
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}
variable (M : DisplacementWire A) (C : Matrix ι ι ℂ) (u u' : ℤ)

/-- **The Kraus family of `Ψ`**: `n^{-1/2} κ_{ŷy}(X_g)`, indexed by `(ŷ, y, g)`. -/
def kapFamily : ι × ι × Fin r → Matrix ι ι ℂ := fun p =>
  (sqd (Fintype.card ι))⁻¹ • kap C u u' p.1 p.2.1 (basis M p.2.2)

variable {C u u'}

/-- **`∑_{ŷ,y} κ_{ŷy}(X) = n X`.** -/
theorem sum_kap (hu : (pw C u).IsHadamard) (hu' : (pw C u').IsHadamard) (X : Matrix ι ι ℂ) :
    ∑ yh, ∑ y, kap C u u' yh y X = (Fintype.card ι : ℂ) • X := by
  simp only [kap]
  have e1 : ∀ yh, ∑ y, ∑ y', Pp C u u y' y * X * Pp C u' u' y' yh = ∑ y', X * Pp C u' u' y' yh := fun yh => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, Pp_sum_row hu hu y', Matrix.one_mul]
  simp only [e1]
  rw [Finset.sum_comm]
  simp only [← Matrix.mul_sum, Pp_sum_row hu' hu', Matrix.mul_one, Finset.sum_const, Finset.card_univ]
  exact (Nat.cast_smul_eq_nsmul ℂ _ X).symm

theorem basis_linearIndependent [Nonempty ι] : LinearIndependent ℂ (basis M) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc g
  have := tf_basis_elt M g c
  rw [elt, hc] at this
  simpa [tf] using this.symm

variable {L : Type}

/-- **`κ_{ŷy}` carries `𝕄` into itself**, when `Ψ` is a channel with a normal form. -/
theorem kap_mem [Nonempty ι] (hu : (pw C u).IsHadamard) (hu' : (pw C u').IsHadamard)
    (tp : ∑ p, (kapFamily M C u u' p)ᴴ * kapFamily M C u u' p = 1)
    (unital : ∑ p, kapFamily M C u u' p * (kapFamily M C u u' p)ᴴ = 1)
    (finite : SymPlGH.Evaluation.Frames.FinitePowerRays (sopPsi (kapFamily M C u u')))
    (hJ : kraus (kapFamily M C u u') ones = ones)
    (hleast : ∀ Y ∈ comm {X | psi (kapFamily M C u u') X = X}, ∃ c, Y = comb A c) (yh y : ι) (g : Fin r) :
    kap C u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)) := by
  obtain ⟨W₁, _, _, hform⟩ := normal_form A (kapFamily M C u u') tp unital finite hJ hleast
  set B := {X | psi (kapFamily M C u u') X = X}
  have hspan : Submodule.span ℂ (Set.range (kapFamily M C u u')) =
      Submodule.span ℂ (Set.range fun k : Cls A B => W₁ * Ep A B k) :=
    kraus_span_eq _ _ fun X => by
      rw [hform]; simp only [kraus, conjTranspose_mul, Ep_herm, Matrix.mul_assoc]
  have hn : sqd (Fintype.card ι) ≠ 0 := by
    intro h
    have := congrArg (· * sqd (Fintype.card ι)) h
    simp only [zero_mul, sqd_sq] at this
    exact Fintype.card_ne_zero (by exact_mod_cast this)
  have le : Submodule.span ℂ (Set.range (basis M)) ≤ Submodule.span ℂ (Set.range (kapFamily M C u u')) := by
    rw [Submodule.span_le]
    rintro _ ⟨g', rfl⟩
    have e : basis M g' = (sqd (Fintype.card ι))⁻¹ • ∑ yh, ∑ y, kapFamily M C u u' (yh, y, g') := by
      simp only [kapFamily, ← Finset.smul_sum, smul_smul, sum_kap hu hu']
      rw [← mul_assoc, ← mul_inv, sqd_sq, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun yh _ => Submodule.sum_mem _ fun y _ =>
      Submodule.subset_span ⟨_, rfl⟩)
  have eq : Submodule.span ℂ (Set.range (basis M)) = Submodule.span ℂ (Set.range (kapFamily M C u u')) := by
    refine Submodule.eq_of_le_of_finrank_le le ?_
    rw [finrank_span_eq_card (basis_linearIndependent M), Fintype.card_fin, hspan]
    refine (finrank_range_le_card _).trans ?_
    exact (Fintype.card_le_of_surjective (Quotient.mk (rel A B)) Quotient.mk_surjective).trans
      (by rw [Fintype.card_fin])
  rw [eq]
  have : kap C u u' yh y (basis M g) = sqd (Fintype.card ι) • kapFamily M C u u' (yh, y, g) := by
    simp only [kapFamily, smul_smul, mul_inv_cancel₀ hn, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- **The compressions** `R_{ŷy}` of `κ_{ŷy}` to `𝕄`, in the basis `X_g`: `(R_{ŷy})_{g'g} = ⟨X_{g'}, κ_{ŷy}(X_g)⟩`. -/
def compression (C : Matrix ι ι ℂ) (u u' : ℤ) (yh y : ι) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun g' g => tf (basis M g') (kap C u u' yh y (basis M g))

theorem elt_of_mem [Nonempty ι] {X : Matrix ι ι ℂ} (hX : X ∈ Submodule.span ℂ (Set.range (basis M))) :
    X = elt M fun g => tf (basis M g) X := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hX
  have : (fun g => tf (basis M g) (∑ i, c i • basis M i)) = c := by
    funext g
    have := tf_basis_elt M g c
    rwa [elt] at this
  rw [this]; rfl

/-- **The passage of the right colour through `𝕄` formed with the exponents `u, u'`**: if `κ_{ŷy}` carries `𝕄`
into itself, `κ_{ŷy}(X) = R_{ŷy} X` there. -/
theorem exists_compression [Nonempty ι]
    (hmem : ∀ yh y g, kap C u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) (yh y : ι)
    (c : Fin r → ℂ) : kap C u u' yh y (elt M c) = elt M (compression M C u u' yh y *ᵥ c) := by
  have lin : kap C u u' yh y (elt M c) = ∑ g, c g • kap C u u' yh y (basis M g) := by
    simp only [elt, kap, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    exact Finset.sum_comm
  rw [lin]
  conv_lhs => arg 2; ext g; rw [elt_of_mem M (hmem yh y g)]
  simp only [elt, compression, mulVec, dotProduct, Matrix.of_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

/-- **The wire runs from `u` to `u'`** with the passage of the right colour formed with the exponents `u, u'`. -/
theorem runsFrom_of_mem [Nonempty ι] (hu : (pw C u).IsHadamard) (hu' : (pw C u').IsHadamard)
    (hmem : ∀ yh y g, kap C u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) :
    RunsFrom C (pass M) (compression M C u u') u u' :=
  SymPlGH.Paper.StepsDisplacementRuns.displacement_runsFrom M hu hu' _ (exists_compression M hmem)

/-- **(B1)**: the base vector is transparent to the passage of the right colour formed with `u, u'`. -/
theorem transparent_of_mem [Nonempty ι] (hu : (pw C u).IsHadamard) (hu' : (pw C u').IsHadamard)
    (hmem : ∀ yh y g, kap C u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) (yh y : ι) :
    compression M C u u' yh y *ᵥ e₀ = if yh = y then e₀ else 0 :=
  baseVector_transparent M hu hu' _ (exists_compression M hmem) yh y

end SymPlGH.Paper.StepsOtherPassage
