module

public import SymPlGH.Evaluation.Odd.Fine.LetterCentral
public import SymPlGH.Evaluation.Odd.Fine.PassingComponent
public import SymPlGH.Evaluation.Odd.Chains.BimUnitEnd
public import SymPlGH.Decision.Spaces.Spectral
public import SymPlGH.Evaluation.Odd.Chains.BimPositions
public import SymPlGH.Evaluation.Odd.Fine.BalRead

/-!
# Central elements passing the letters are scalars on a passing component (Section 15)

Lemma 15.16 (`F(P_0)(1)` is the sum over `k` of `z_k δ_k` with `z_k`
central projections of sum one, which pass every word by the transparency of `P_0`. The unit is split by
minimal nonzero central projections passing every strand, and every passing central element is scalar
on each such component: its real and imaginary parts pass, hence so do their spectral projections by
polynomial interpolation) and Lemma 15.16 (the cup table is central, it passes every word, and it
is among the central scalars, so it is scalar on the component).

On an opened letter at a component `p = V Vᴴ`, an element `x` of the corner acting equally on both
sides of the letter lifts to `V x Vᴴ`, which passes the carrier of the letter
(`OpenedLetterData.passes_of_left_eq_right`): the right action of the reference is multiplicative,
`p` passes the carrier, and `W = V ⊗ 1` carries the right action of the corner to that of the
reference. A central self-adjoint idempotent of the corner passing every letter of a family lifts to a
passing projection (`passingProj_lift`). So when `p` is a passing component (every passing projection
`q` has `q p = p` or `q p = 0`), a central element of the corner acting equally on both sides of
every letter is a scalar (`corner_scalar_of_passes`): its real and imaginary parts are combinations of
spectral projections, polynomials in them, which are central, self-adjoint, idempotent and pass,
hence `0` or `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite Polynomial SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedLetterData

variable (D : OpenedLetterData laws std hV hp)

/-- **An element of the corner acting equally on both sides of the letter lifts to an element of
the reference passing its carrier.** -/
theorem passes_of_left_eq_right (x : cornerAlg hV)
    (h : D.letter.bim.left x = D.letter.bim.right (op x)) :
    PassesCarrier m η D.c (V * (x : Matrix (Fin r) (Fin r) ℂ) * Vᴴ) := by
  rw [letter_left, letter_right, unop_op] at h
  set T0 : Matrix X X ℂ := (Supported.pre x : Matrix X X ℂ) with hT0
  have hT0mem : T0 ∈ regularAlg m laws := (Supported.pre x).2
  have hx : Vᴴ * T0 * V = (x : Matrix (Fin r) (Fin r) ℂ) := by
    have h' := Supported.pre_spec x
    rw [cornerHom_apply] at h'
    exact h'
  have hT : V * (x : Matrix (Fin r) (Fin r) ℂ) * Vᴴ = V * Vᴴ * T0 * (V * Vᴴ) := by
    rw [← hx]; simp only [Matrix.mul_assoc]
  have hpT : V * Vᴴ * T0 ∈ regularAlg m laws := mul_mem hp hT0mem
  have e1 : openedRight m η D.c (V * Vᴴ * T0 * (V * Vᴴ)) =
      openedRight m η D.c (V * Vᴴ) * (openedRight m η D.c T0 * openedRight m η D.c (V * Vᴴ)) := by
    rw [openedRight_mul laws D.cu' hpT, openedRight_mul laws D.cu' hp]
  unfold PassesCarrier
  rw [hT, e1, D.pass, ← D.W_proj]
  have e2 : D.W * D.Wᴴ * (openedRight m η D.c T0 * (D.W * D.Wᴴ)) = D.W * D.rightW T0 * D.Wᴴ := by
    simp only [rightW, Matrix.mul_assoc]
  rw [e2, ← h, D.W_adj, W, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

end OpenedLetterData

section Family

variable {L : Type} (Dl : L → OpenedLetterData laws std hV hp) {J : Type} (σ : J → L)

/-- **A central self-adjoint idempotent of the corner passing the letters lifts to a passing
projection.** -/
theorem passingProj_lift (e : cornerAlg hV) (idem : e * e = e) (sa : star e = e)
    (central : ∀ a : cornerAlg hV, e * a = a * e)
    (pass : ∀ j, (Dl (σ j)).letter.bim.left e = (Dl (σ j)).letter.bim.right (op e)) :
    PassingProj m η laws (fun j => (Dl (σ j)).c) (V * (e : Matrix (Fin r) (Fin r) ℂ) * Vᴴ) where
  mem := (cornerIncl hV hp e).2
  idem := by
    have h := congrArg Subtype.val idem
    change (e : Matrix (Fin r) (Fin r) ℂ) * e = e at h
    calc V * (e : Matrix (Fin r) (Fin r) ℂ) * Vᴴ * (V * (e : Matrix (Fin r) (Fin r) ℂ) * Vᴴ)
        = V * ((e : Matrix (Fin r) (Fin r) ℂ) * (Vᴴ * V) * (e : Matrix (Fin r) (Fin r) ℂ)) * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV.iso, Matrix.mul_one, h]
  adj := by
    have h := congrArg Subtype.val sa
    change (e : Matrix (Fin r) (Fin r) ℂ)ᴴ = e at h
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h, Matrix.mul_assoc]
  central T hT := by
    have hc := congrArg Subtype.val (central ⟨Vᴴ * T * V, ⟨T, hT⟩, rfl⟩)
    change (e : Matrix (Fin r) (Fin r) ℂ) * (Vᴴ * T * V) = Vᴴ * T * V * (e : Matrix (Fin r) (Fin r) ℂ) at hc
    calc V * (e : Matrix (Fin r) (Fin r) ℂ) * Vᴴ * T
        = V * ((e : Matrix (Fin r) (Fin r) ℂ) * (Vᴴ * T * V)) * Vᴴ := by
          rw [show V * ((e : Matrix (Fin r) (Fin r) ℂ) * (Vᴴ * T * V)) * Vᴴ =
            V * (e : Matrix (Fin r) (Fin r) ℂ) * (Vᴴ * T * V * Vᴴ) by simp only [Matrix.mul_assoc],
            corner_left laws hV hT]
          simp only [Matrix.mul_assoc]
      _ = V * (Vᴴ * T * V * (e : Matrix (Fin r) (Fin r) ℂ)) * Vᴴ := by rw [hc]
      _ = T * (V * (e : Matrix (Fin r) (Fin r) ℂ) * Vᴴ) := by
          rw [show V * (Vᴴ * T * V * (e : Matrix (Fin r) (Fin r) ℂ)) * Vᴴ =
            V * (Vᴴ * T * V) * (e : Matrix (Fin r) (Fin r) ℂ) * Vᴴ by simp only [Matrix.mul_assoc], ← corner_right laws hV hT]
          simp only [Matrix.mul_assoc]
  pass j := (Dl (σ j)).passes_of_left_eq_right e (pass j)

variable {Dl σ}

/-- The two actions of an element of the corner agree on the letters. -/
def CornerPasses (x : cornerAlg hV) : Prop :=
  ∀ j, (Dl (σ j)).letter.bim.left x = (Dl (σ j)).letter.bim.right (op x)

/-- Corner elements passing through the letter are closed under sums. -/
theorem cornerPasses_add {x y : cornerAlg hV} (hx : CornerPasses (Dl := Dl) (σ := σ) x)
    (hy : CornerPasses (Dl := Dl) (σ := σ) y) : CornerPasses (Dl := Dl) (σ := σ) (x + y) := fun j => by
  rw [map_add, op_add, map_add, hx j, hy j]

/-- Corner elements passing through the letter are closed under scalar multiples. -/
theorem cornerPasses_smul (c : ℂ) {x : cornerAlg hV} (hx : CornerPasses (Dl := Dl) (σ := σ) x) :
    CornerPasses (Dl := Dl) (σ := σ) (c • x) := fun j => by
  rw [map_smul, op_smul, map_smul, hx j]

/-- Corner elements passing through the letter are closed under the star operation. -/
theorem cornerPasses_star {x : cornerAlg hV} (hx : CornerPasses (Dl := Dl) (σ := σ) x) :
    CornerPasses (Dl := Dl) (σ := σ) (star x) := fun j => by
  rw [(Dl (σ j)).letter.bim.left_star, (Dl (σ j)).letter.bim.right_star, hx j]

/-- Powers of a corner element passing through the letter pass through it. -/
theorem cornerPasses_pow {x : cornerAlg hV} (hx : CornerPasses (Dl := Dl) (σ := σ) x) (n : ℕ) :
    CornerPasses (Dl := Dl) (σ := σ) (x ^ n) := fun j => by
  rw [map_pow, op_pow, map_pow, hx j]

/-- Every polynomial in a corner element passing through the letter passes through it. -/
theorem cornerPasses_aeval {x : cornerAlg hV} (hx : CornerPasses (Dl := Dl) (σ := σ) x) (q : ℂ[X]) :
    CornerPasses (Dl := Dl) (σ := σ) (aeval x q) := by
  rw [aeval_eq_sum_range]
  intro j
  rw [map_sum, Finset.op_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => cornerPasses_smul _ (cornerPasses_pow hx i) j

/-- If `y` commutes with `a`, then every polynomial in `y` commutes with `a`. -/
theorem commute_aeval_left {A : Type*} [Ring A] [Algebra ℂ A] {y a : A} (h : Commute y a) (q : ℂ[X]) :
    Commute (aeval y q) a := by
  rw [aeval_eq_sum_range]
  exact Commute.sum_left _ _ _ fun i _ => (h.pow_left i).smul_left _

variable (Dl σ)

/-- **A central self-adjoint element of the corner passing every letter is a scalar on a passing
component.** -/
theorem corner_scalar_of_sa
    (hmin : ∀ z, PassingProj m η laws (fun j => (Dl (σ j)).c) z →
      z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)
    (y : cornerAlg hV) (sa : star y = y) (central : ∀ a : cornerAlg hV, y * a = a * y)
    (hy : CornerPasses (Dl := Dl) (σ := σ) y) : ∃ c : ℂ, y = c • 1 := by
  classical
  have hA : (y : Matrix (Fin r) (Fin r) ℂ).IsHermitian := congrArg Subtype.val sa
  obtain ⟨Λ, E, hpoly, horth, hsa, hsum⟩ := Decision.Spaces.exists_spectralProjections _ hA
  have coe_aeval : ∀ q : ℂ[X], ((aeval y q : cornerAlg hV) : Matrix (Fin r) (Fin r) ℂ) =
      aeval (y : Matrix (Fin r) (Fin r) ℂ) q := fun q =>
    (aeval_algHom_apply (cornerAlg hV).toSubalgebra.val y q).symm
  -- every spectral projection is `0` or `1`
  have key : ∀ μ ∈ Λ, E μ = 0 ∨ E μ = 1 := by
    intro μ hμ
    obtain ⟨q, hq⟩ := hpoly μ
    set e : cornerAlg hV := aeval y q
    have he : (e : Matrix (Fin r) (Fin r) ℂ) = E μ := by rw [hq, coe_aeval]
    have idem : e * e = e := Subtype.ext (by
      change (e : Matrix (Fin r) (Fin r) ℂ) * e = e
      rw [he, horth μ hμ μ hμ]; simp)
    have esa : star e = e := Subtype.ext (by
      change (e : Matrix (Fin r) (Fin r) ℂ)ᴴ = e
      rw [he, hsa μ hμ])
    have ecent : ∀ a : cornerAlg hV, e * a = a * e := fun a => commute_aeval_left (central a) q
    have pp := passingProj_lift Dl σ e idem esa ecent (cornerPasses_aeval hy q)
    have iso := hV.iso
    have back : ∀ M : Matrix (Fin r) (Fin r) ℂ, Vᴴ * (V * M * Vᴴ * (V * Vᴴ)) * V = M := fun M => by
      calc Vᴴ * (V * M * Vᴴ * (V * Vᴴ)) * V = (Vᴴ * V) * M * (Vᴴ * V) * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
        _ = M := by rw [iso, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    have back1 : Vᴴ * (V * Vᴴ) * V = 1 := by
      rw [← Matrix.mul_assoc, iso, Matrix.one_mul, iso]
    rcases hmin _ pp with h | h
    · right
      have h' := congrArg (fun M => Vᴴ * M * V) h
      simp only [back, back1] at h'
      rw [← he, h']
    · left
      have h' := congrArg (fun M => Vᴴ * M * V) h
      simp only [back, Matrix.mul_zero, Matrix.zero_mul] at h'
      rw [← he, h']
  -- hence `y` is a scalar
  refine ⟨∑ μ ∈ Λ.filter (fun μ => E μ = 1), μ, Subtype.ext ?_⟩
  change (y : Matrix (Fin r) (Fin r) ℂ) = (∑ μ ∈ Λ.filter (fun μ => E μ = 1), μ) • (1 : Matrix (Fin r) (Fin r) ℂ)
  rw [hsum, Finset.sum_smul, ← Finset.sum_filter_add_sum_filter_not Λ (fun μ => E μ = 1)]
  have z : ∑ μ ∈ Λ.filter (fun μ => ¬ E μ = 1), μ • E μ = 0 :=
    Finset.sum_eq_zero fun μ hμ => by
      rw [Finset.mem_filter] at hμ
      rw [(key μ hμ.1).resolve_right hμ.2, smul_zero]
  rw [z, add_zero]
  exact Finset.sum_congr rfl fun μ hμ => by rw [(Finset.mem_filter.mp hμ).2]

/-- **A central element of the corner passing every letter is a scalar on a passing component**
(Lemma 15.16). -/
theorem corner_scalar_of_passes
    (hmin : ∀ z, PassingProj m η laws (fun j => (Dl (σ j)).c) z →
      z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)
    (x : cornerAlg hV) (central : ∀ a : cornerAlg hV, x * a = a * x)
    (hx : CornerPasses (Dl := Dl) (σ := σ) x) : ∃ c : ℂ, x = c • 1 := by
  set x₁ : cornerAlg hV := (1 / 2 : ℂ) • (x + star x)
  set x₂ : cornerAlg hV := (-Complex.I / 2) • (x - star x)
  have hstar_central : ∀ a : cornerAlg hV, star x * a = a * star x := fun a => by
    have h := congrArg star (central (star a))
    rw [star_mul, star_mul, star_star] at h
    exact h.symm
  have hx' : CornerPasses (Dl := Dl) (σ := σ) (star x) := cornerPasses_star hx
  have c₁ : ∀ a : cornerAlg hV, x₁ * a = a * x₁ := fun a => by
    simp only [x₁, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, central a, hstar_central a]
  have c₂ : ∀ a : cornerAlg hV, x₂ * a = a * x₂ := fun a => by
    simp only [x₂, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, central a, hstar_central a]
  have s₁ : star x₁ = x₁ := by
    simp only [x₁, star_smul, star_add, star_star]
    rw [add_comm (star x) x, show star (1 / 2 : ℂ) = 1 / 2 by norm_num [Complex.ext_iff]]
  have s₂ : star x₂ = x₂ := by
    simp only [x₂, star_smul, star_sub, star_star]
    rw [show star (-Complex.I / 2) = -(-Complex.I / 2) by simp [Complex.ext_iff]; norm_num, neg_smul,
      ← smul_neg, neg_sub]
  have p₁ : CornerPasses (Dl := Dl) (σ := σ) x₁ := cornerPasses_smul _ (cornerPasses_add hx hx')
  have p₂ : CornerPasses (Dl := Dl) (σ := σ) x₂ := by
    have := cornerPasses_add hx (cornerPasses_smul (-1) hx')
    rw [neg_one_smul, ← sub_eq_add_neg] at this
    exact cornerPasses_smul _ this
  obtain ⟨a₁, h₁⟩ := corner_scalar_of_sa Dl σ hmin x₁ s₁ c₁ p₁
  obtain ⟨a₂, h₂⟩ := corner_scalar_of_sa Dl σ hmin x₂ s₂ c₂ p₂
  refine ⟨a₁ + Complex.I * a₂, ?_⟩
  have e : x = x₁ + Complex.I • x₂ := by
    simp only [x₁, x₂, smul_smul]
    rw [show Complex.I * (-Complex.I / 2) = 1 / 2 by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I]; norm_num]
    rw [← smul_add, show x + star x + (x - star x) = (2 : ℂ) • x by
      rw [two_smul]; abel, smul_smul]
    norm_num
  rw [e, h₁, h₂, smul_smul, ← add_smul]

end Family

section Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Symmetric

variable {L : Type} (Dl : L → OpenedLetterData laws std hV hp) {J : Type} (σ : J → L)

/-- **A closed arrow of the balanced word category at a passing component acting equally on both
sides of the letters `σ j` is its read times the identity** (Lemma 15.16). -/
theorem bal_scalar_of_passes (hk : 0 < (cornerRefFrobenius hV).k)
    (hmin : ∀ z, PassingProj m η laws (fun j => (Dl (σ j)).c) z →
      z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)
    (f : 𝟙_ (BalObj (openedLetters Dl)) ⟶ 𝟙_ (BalObj (openedLetters Dl)))
    (h : ∀ j, (λ_ (letterObj (openedLetters Dl) (σ j))).inv ≫ (f ▷ letterObj (openedLetters Dl) (σ j)) ≫
      (λ_ (letterObj (openedLetters Dl) (σ j))).hom =
      (ρ_ (letterObj (openedLetters Dl) (σ j))).inv ≫ (letterObj (openedLetters Dl) (σ j) ◁ f) ≫
        (ρ_ (letterObj (openedLetters Dl) (σ j))).hom) :
    f = (balPositiveRead (openedLetters Dl) hk).read f • 𝟙 _ := by
  let f' : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)) := f
  set x : cornerAlg hV := BimCat.unitElt (cornerRefFrobenius hV) f'
  have hx : ∀ a : cornerAlg hV, x * a = a * x := fun a => by
    apply (cornerRefFrobenius hV).leftMat_injective
    have e : BimCat.mat f' * (cornerRefFrobenius hV).leftMat a =
        (cornerRefFrobenius hV).leftMat a * BimCat.mat f' := f'.left_comm a
    rw [BimCat.mat_eq_leftMat] at e
    rw [map_mul, map_mul, e]
  have hf : f' = BimCat.centralUnit x hx := BimCat.mat_injective (by
    rw [BimCat.mat_centralUnit]
    exact BimCat.mat_eq_leftMat _ f')
  have pass : CornerPasses (Dl := Dl) (σ := σ) x := fun j => by
    have e := congrArg BimCat.mat (h j)
    change BimCat.mat (unitLeft f' ((Dl (σ j)).letter)) = BimCat.mat (unitRight f' ((Dl (σ j)).letter)) at e
    rw [hf, BimCat.mat_unitLeft, BimCat.mat_unitRight] at e
    exact e
  obtain ⟨c, hc⟩ := corner_scalar_of_passes Dl σ hmin x hx pass
  have hfc : f = c • 𝟙 _ := by
    change f' = c • 𝟙 _
    apply BimCat.mat_injective
    rw [hf, BimCat.mat_centralUnit, hc, map_smul, map_one]
    rfl
  rw [hfc, map_smul, (balPositiveRead (openedLetters Dl) hk).read_id, smul_eq_mul, mul_one]

end Bal

end SymPlGH.Evaluation.Odd.Fine
