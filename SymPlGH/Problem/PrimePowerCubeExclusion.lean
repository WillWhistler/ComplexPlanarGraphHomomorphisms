module

public import SymPlGH.Problem.Odd.OddSpectrumUnipotentSweep
public import SymPlGH.Problem.Odd.OddSweepCubeCyclotomicMoment
public import SymPlGH.Problem.StarCubeChartClosure
public import SymPlGH.Problem.TriangleZigzagCubeObstruction

/-!
# Excluding a represented odd prime-power cube at finite raw type

The actual star cube gives support closure of the three charts.
Quotient induction then gives odd returns of the weighted sweep.
Its cyclotomic fixed-state sum is nonzero, so the actual prism
contradicts finiteness of the binary residue rays.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators ComplexConjugate Classical

variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I]
variable {spectrum : I ↪ AddChar A ℂ}
variable {side₁ side₂ side₃ : AddSubgroup A}

omit [Fintype A] in
private theorem character_eq_zero_of_side_restrictions
    (span : side₁ ⊔ side₂ ⊔ side₃ = ⊤) (χ : AddChar A ℂ)
    (zero₁ : χ.compAddMonoidHom side₁.subtype = 0)
    (zero₂ : χ.compAddMonoidHom side₂.subtype = 0)
    (zero₃ : χ.compAddMonoidHom side₃.subtype = 0) : χ = 0 := by
  ext x
  have live : x ∈ side₁ ⊔ side₂ ⊔ side₃ := by rw [span]; trivial
  obtain ⟨ab, c, eq⟩ := AddSubgroup.mem_sup'.mp live
  obtain ⟨a, b, sum⟩ := AddSubgroup.mem_sup'.mp ab.property
  have point : a.val + b.val + c.val = x := by rw [sum, eq]
  have one₁ : χ a.val = 1 := congrArg (fun ψ : AddChar side₁ ℂ => ψ a) zero₁
  have one₂ : χ b.val = 1 := congrArg (fun ψ : AddChar side₂ ℂ => ψ b) zero₂
  have one₃ : χ c.val = 1 := congrArg (fun ψ : AddChar side₃ ℂ => ψ c) zero₃
  rw [← point, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, one₁, one₂, one₃, mul_one, mul_one,
    AddChar.zero_apply]

/-- The normalized star cube and prism exclude finite binary residue
rays at a nontrivial represented cube of odd prime-power conductor. -/
theorem not_finite_rays_of_oddPrimePower_cube {q p k : ℕ} [Fact p.Prime] {P : Presentation q q}
    (R : ResiduePalette P) (oddPrime : Odd p)
    (leftPeriod : R.leftOrder ∣ p ^ (k + 1)) (rightPeriod : R.rightOrder ∣ p ^ (k + 1))
    (embed : P.field.K →+* ℂ) (H : Matrix (Fin q) (Fin q) ℂ)
    (entry : ∀ i j, embed (P.block i j) = H i j)
    (torsion : ∀ i j, H i j ^ (p ^ (k + 1)) = 1)
    (anchor : Fin q)
    (anchor₁ : ∀ z, universalStar H anchor anchor z = if z = anchor then 1 else 0)
    (anchor₂ : ∀ u, universalStar H u anchor anchor = if u = anchor then 1 else 0)
    (anchor₃ : ∀ v, universalStar H anchor v anchor = if v = anchor then 1 else 0)
    (row₁ : side₁ ↪ Fin q) (row₂ : side₂ ↪ Fin q) (row₃ : side₃ ↪ Fin q)
    (starSupport : StarCube.CubeStarSupport (universalStar H) row₁ row₂ row₃) (phase : I → ℂ)
    (starValues : ∀ a b c, universalStar H (row₁ a) (row₂ b) (row₃ c) =
      spectrumAverage spectrum phase (2 • b.val - a.val - c.val))
    (scale : P.field.K) (scale_ne : scale ≠ 0)
    (tables : Fin 3 → Fin q → Fin q → Fin q → P.field.K)
    (normalize : ∀ i a b c, TriangleZigzag.columnTable P (p ^ (k + 1)) i a b c = scale * tables i a b c)
    (prismAnchor : ∀ i u, tables i anchor anchor u = if u = anchor then 1 else 0)
    (prismSupport : TriangleZigzag.CubeColumnSupport tables row₁ row₂ row₃)
    (prismValues : TriangleZigzag.CubeColumnValues embed tables row₁ row₂ row₃ spectrum phase)
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (restrict₁ : ∀ ψ, first.read ψ = ψ.compAddMonoidHom side₁.subtype)
    (restrict₂ : ∀ ψ, second.read ψ = ψ.compAddMonoidHom side₂.subtype)
    (restrict₃ : ∀ ψ, third.read ψ = ψ.compAddMonoidHom side₃.subtype)
    (span : side₁ ⊔ side₂ ⊔ side₃ = ⊤) (large : 1 < Fintype.card I)
    (phasePeriod : ∀ i, phase i ^ (p ^ (k + 1)) = 1)
    (ambientPeriod : ∀ u : A, (p ^ (k + 1)) • u = 0)
    (bent : ∀ u, ‖spectrumSum spectrum phase u‖ ^ 2 = (Fintype.card I : ℝ)) :
    ¬ (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite := by
  have oddPeriod : Odd (p ^ (k + 1)) := oddPrime.pow
  have unit (i : I) : ‖phase i‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (phasePeriod i) oddPeriod.pos.ne'
  have ambient : IsPGroup p (Multiplicative (AddChar A ℂ)) := by
    intro ψ
    refine ⟨k + 1, ?_⟩
    change (p ^ (k + 1)) • ψ.toAdd = 0
    ext u
    rw [AddChar.nsmul_apply, ← AddChar.map_nsmul_eq_pow, ambientPeriod, AddChar.map_zero_eq_one, AddChar.zero_apply]
  have odd : Odd (Nat.card (AddChar A ℂ)) := by
    obtain ⟨n, card⟩ := ambient.exists_card_eq
    rw [show Nat.card (AddChar A ℂ) = p ^ n from card]
    exact oddPrime.pow
  have oddSide₂ : Odd (Nat.card side₂) := by
    simpa only [Nat.card_eq_fintype_card, AddChar.card_eq] using second.odd_card odd
  have intersection (χ : AddChar A ℂ) (zero₁ : first.read χ = 0) (zero₂ : second.read χ = 0)
      (zero₃ : third.read χ = 0) : χ = 0 :=
    character_eq_zero_of_side_restrictions span χ ((restrict₁ χ).symm.trans zero₁) ((restrict₂ χ).symm.trans zero₂)
      ((restrict₃ χ).symm.trans zero₃)
  intro finite
  obtain ⟨closes₁₂, closes₁₃, closes₂₃⟩ := StarCube.closesWithPhase_of_finite_rays R embed H entry
    (p ^ (k + 1)) oddPeriod.pos leftPeriod rightPeriod torsion anchor anchor₁ anchor₂ anchor₃
    row₁ row₂ row₃ starSupport phase starValues unit bent first second third restrict₁ restrict₂ restrict₃ oddSide₂ span finite
  have returns := first.sweep_exists_oddReturn p oddPrime ambient second third odd
    (first.odd_card odd) (second.odd_card odd) (third.odd_card odd)
    closes₁₂.closes_with closes₁₃.closes_with closes₂₃.closes_with
  have trace := first.cubeFixedTrace_ne_zero_of_prime_power second third odd oddPeriod phase phasePeriod ambientPeriod
    bent intersection
  have anchorValue : embed (TriangleZigzag.twoStepDiagonal tables (fun _ => anchor)) = 1 := by
    rw [TriangleZigzag.twoStepDiagonal_eq_one_of_equal_row_columns tables anchor prismAnchor, map_one]
  exact TriangleZigzag.not_finite_rays_of_bent_cube R (p ^ (k + 1)) oddPeriod leftPeriod rightPeriod
    embed scale scale_ne tables normalize anchor anchorValue row₁ row₂ row₃ prismSupport phase prismValues
    first second third restrict₁ restrict₂ restrict₃ odd large phasePeriod ambientPeriod unit bent intersection returns trace finite

end SymPlGH.TwoSorted
