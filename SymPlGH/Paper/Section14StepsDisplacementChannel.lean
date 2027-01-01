module

public import SymPlGH.Paper.Section14StepsCriterion

/-!
# The displacement wire of a channel (Section 14.6, Step 4)

Let `Φ(X) = ∑_l G_l X G_l^*` be a channel and `E(Y) = ∑_g E_g Y E_g` the least expectation of the side. The
composite `Φ ∘ E` has the Kraus family `G_l E_g` (`compFamily`); its adjoint family `(G_l E_g)^*` has
`Ψ = Φ E Φ^*`.

* `kraus_comp`, `krausAdj_eq_of_kraus_eq`: Kraus families compose, and one map has one adjoint.
* `span_compFamily` : the matrices of `Φ ∘ E` span `W 𝒜` (`span {W E_g}`), for the unitary `W` of a normal
  form of `Φ`.
* `exists_displacementWire` (**the displacement wire of a channel**): if the commutants of the ranges of
  `Φ^*Φ` and of `Φ E Φ^*` lie in `𝒜`, and the matrix of the criterion on parts of a Kraus family of `Φ` is
  nonnegative and vanishes only where the family does, then a unitary of a normal form of `Φ` gives a
  displacement wire `W 𝒜` (`DisplacementWire`): `W 𝟙 = 𝟙`, `W E_g W^* = E_{π(g)}`, and `W` maps the span of
  the colours of each part onto that of a part. The matrices of `Φ ∘ E` span it, and the matrices `G_l`
  lie in it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCommutant

open Matrix SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel
open scoped ComplexConjugate ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r]
variable (A : SideAlgebra ι r d)
variable {L J : Type} [Fintype L] [DecidableEq L] [Fintype J]

theorem kraus_comp (G : L → Matrix ι ι ℂ) (K : J → Matrix ι ι ℂ) (Y : Matrix ι ι ℂ) :
    kraus (fun p : L × J => G p.1 * K p.2) Y = kraus G (kraus K Y) := by
  simp only [kraus, Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]

theorem krausAdj_eq_of_kraus_eq {M : Type} [Fintype M] [DecidableEq M] (G : L → Matrix ι ι ℂ) (H : M → Matrix ι ι ℂ)
    (h : ∀ X, kraus G X = kraus H X) (Y : Matrix ι ι ℂ) : krausAdj G Y = krausAdj H Y := by
  have key : ∀ X, trace (Xᴴ * (krausAdj G Y - krausAdj H Y)) = 0 := fun X => by
    rw [Matrix.mul_sub, trace_sub, ← trace_kraus_adj, ← trace_kraus_adj, h, sub_self]
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp (key _))

/-- **The Kraus family of `Φ ∘ E`**, `G_l E_g`. -/
def compFamily (G : L → Matrix ι ι ℂ) : L × Fin r → Matrix ι ι ℂ := fun p => G p.1 * A.E p.2

variable (G : L → Matrix ι ι ℂ)

theorem kraus_compFamily_eq (B : Set (Matrix ι ι ℂ)) {W : Matrix ι ι ℂ}
    (hform : ∀ X, kraus G X = ∑ k : Cls A B, W * Ep A B k * X * Ep A B k * Wᴴ) (Y : Matrix ι ι ℂ) :
    kraus (compFamily A G) Y = kraus (fun g => W * A.E g) Y := by
  show kraus (fun p : L × Fin r => G p.1 * A.E p.2) Y = _
  rw [kraus_comp, kraus_comp_expect A B G W hform]

/-- **The matrices of `Φ ∘ E` span `W 𝒜`.** -/
theorem span_compFamily (B : Set (Matrix ι ι ℂ)) {W : Matrix ι ι ℂ}
    (hform : ∀ X, kraus G X = ∑ k : Cls A B, W * Ep A B k * X * Ep A B k * Wᴴ) :
    Submodule.span ℂ (Set.range (compFamily A G)) = Submodule.span ℂ (Set.range fun g => W * A.E g) :=
  kraus_span_eq _ _ (kraus_compFamily_eq A G B hform)

/-- `Ψ` of the adjoint family of `Φ ∘ E` is `Ψ` of the adjoint family of `g ↦ W E_g`. -/
theorem psi_adj_compFamily (B : Set (Matrix ι ι ℂ)) {W : Matrix ι ι ℂ}
    (hform : ∀ X, kraus G X = ∑ k : Cls A B, W * Ep A B k * X * Ep A B k * Wᴴ) (X : Matrix ι ι ℂ) :
    psi (fun p => (compFamily A G p)ᴴ) X = psi (fun g => (W * A.E g)ᴴ) X := by
  have e := kraus_compFamily_eq A G B hform
  simp only [psi, ← krausAdj_eq, krausAdj, conjTranspose_conjTranspose]
  have e1 : ∀ Y, ∑ p, (compFamily A G p)ᴴ * Y * compFamily A G p = ∑ g, (W * A.E g)ᴴ * Y * (W * A.E g) :=
    fun Y => krausAdj_eq_of_kraus_eq _ _ e Y
  have e2 : ∀ Y, ∑ p, compFamily A G p * Y * (compFamily A G p)ᴴ = ∑ g, W * A.E g * Y * (W * A.E g)ᴴ :=
    fun Y => e Y
  rw [e1, e2]

local notation "𝟙" => (fun _ : ι => (1 : ℂ))

/-- **The displacement wire of a channel.** -/
theorem exists_displacementWire (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1)
    (finite : SymPlGH.Evaluation.Frames.FinitePowerRays (sopPsi G)) (hJ : kraus G ones = ones)
    (hleast : ∀ Y ∈ comm {X | psi G X = X}, ∃ c, Y = comb A c)
    (hleastE : ∀ Y ∈ comm {X | psi (fun p => (compFamily A G p)ᴴ) X = X}, ∃ c, Y = comb A c)
    (v : L → ℂ) (hv' : ∀ l, (G l)ᴴ *ᵥ 𝟙 = conj (v l) • 𝟙)
    (hnn : ∀ x z, 0 ≤ critMat G v x z) (hvan : ∀ x z, critMat G v x z = 0 → ∀ l, G l x z = 0) :
    ∃ M : DisplacementWire A,
      (∀ X, kraus G X = ∑ k : Cls A {X | psi G X = X},
        M.W * Ep A {X | psi G X = X} k * X * Ep A {X | psi G X = X} k * M.Wᴴ) ∧
      Submodule.span ℂ (Set.range (compFamily A G)) = Submodule.span ℂ (Set.range fun g => M.W * A.E g) ∧
      ∀ l, G l ∈ Submodule.span ℂ (Set.range fun g => M.W * A.E g) := by
  obtain ⟨W, hU, h1, hform⟩ := normal_form A G tp unital finite hJ hleast
  have hleastW : ∀ Y ∈ comm {X | psi (fun g => (W * A.E g)ᴴ) X = X}, ∃ c, Y = comb A c := by
    intro Y hY
    refine hleastE Y ?_
    intro X hX
    refine hY X ?_
    simp only [Set.mem_setOf_eq] at hX ⊢
    rw [← psi_adj_compFamily A G _ hform]
    exact hX
  obtain ⟨π, hπ⟩ := exists_perm A hU hleastW
  have hE0 : W * A.E 0 * Wᴴ = A.E 0 := by
    by_cases hι : IsEmpty ι
    · exact Subsingleton.elim _ _
    rw [not_isEmpty_iff] at hι
    rw [hπ, perm_zero A hU h1 hπ]
  obtain ⟨τ, hτ⟩ := criterion_on_parts A _ G v hU h1 hE0 hform hv' hnn hvan
  refine ⟨⟨W, hU, h1, τ, hτ, π, hπ⟩, hform, span_compFamily A G _ hform, fun l => ?_⟩
  have hspan : Submodule.span ℂ (Set.range G) =
      Submodule.span ℂ (Set.range fun k : Cls A {X | psi G X = X} => W * Ep A {X | psi G X = X} k) :=
    kraus_span_eq _ _ fun X => by
      rw [hform]; simp only [kraus, conjTranspose_mul, Ep_herm, Matrix.mul_assoc]
  have hG : G l ∈ Submodule.span ℂ (Set.range G) := Submodule.subset_span ⟨l, rfl⟩
  rw [hspan] at hG
  refine Submodule.span_le.mpr ?_ hG
  rintro _ ⟨k, rfl⟩
  show W * comb A (ind A _ k) ∈ _
  simp only [comb, Matrix.mul_sum, Matrix.mul_smul]
  exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

end SymPlGH.Paper.StepsCommutant
