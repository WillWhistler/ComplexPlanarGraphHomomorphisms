module

public import SymPlGH.Evaluation.Odd.Fine.FlatCornerClosures

@[expose] public section

attribute [local simp] Function.swap

/-!
# The left trace of a standard special dagger Frobenius bimodule (Lemma 15.17)

Lemma 15.17 (the squared norm of the unit of the vacuum is its dimension, as these identities
multiply, and symmetry of the cup says exactly that the counit is tracial; the standardness lemma).

* `trace_leftAction_of_cup_symm`: in a special dagger Frobenius matrix algebra `(M, u)` with `M Mᴴ = 1` whose cup
  `Mᴴ u` is symmetric, the left multiplication by `c` has the trace `⟨u, c⟩`: the snake identity of the cup writes
  every trace as `Σ_a ε(f(y_a) e_a)` with `y_a = Σ_b γ(a, b) e_b`, associativity moves the product into the second
  factor, and the symmetric cup multiplies to `M Mᴴ u = u`;
* `leftTrace_of_flatStandard`: **a special dagger Frobenius algebra on a bimodule over the reference whose flat unit
  is standard and whose unit has the Gram `λ` is free of rank `λ` on the left**: the left action of `x` has the trace
  `λ τ(x)`, the left action of `x` being the flat left multiplication by the image of `x`;
* `flatStandard_tensorUnit`: **the unit `η_V ⊗ η_W` of the balanced product of two bimodules is standard** when the
  two units are standard with scalar Grams and the left action on `W` has a trace proportional to `τ`: the dimension
  of `V ⊗ W` is then the product of the two Grams times `τ(1)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair.BalObj SymPlGH.CopyPartition
open scoped Kronecker

/-! ### The trace of a left multiplication -/

/-- Three finite sums in reversed order. -/
theorem sum_comm₃ {α : Type} [Fintype α] (f : α → α → α → ℂ) :
    ∑ r, ∑ q, ∑ p, f r q p = ∑ p, ∑ q, ∑ r, f r q p := by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun q _ => Finset.sum_comm).trans ?_
  exact Finset.sum_comm

section MatrixTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι (ι × ι) ℂ} {u : Matrix ι Unit ℂ}

/-- Entries of the flat multiplication with a right unit inserted. -/
theorem flatMul_insertRightUnit_apply (v : Matrix ι Unit ℂ) (r x : ι) :
    (M * insertRightUnit v) r x = ∑ q, M r (x, q) * v q () := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, insertRightUnit, Matrix.one_apply]

/-- Entries of the flat multiplication with a left unit inserted. -/
theorem flatMul_insertLeftUnit_apply (v : Matrix ι Unit ℂ) (r x : ι) :
    (M * insertLeftUnit v) r x = ∑ q, M r (q, x) * v q () := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, insertLeftUnit, Matrix.one_apply]

variable (laws : SpecialDaggerFrobeniusMatrix M u 1)
include laws

/-- The flat unit is a right unit, entrywise. -/
theorem flat_rightUnit_apply (r x : ι) : ∑ q, M r (x, q) * u q () = (1 : Matrix ι ι ℂ) r x := by
  rw [← flatMul_insertRightUnit_apply, laws.rightUnit]

/-- The flat unit is a left unit, entrywise. -/
theorem flat_leftUnit_apply (r x : ι) : ∑ q, M r (q, x) * u q () = (1 : Matrix ι ι ℂ) r x := by
  rw [← flatMul_insertLeftUnit_apply, laws.leftUnit]

/-- The Frobenius law of the flat multiplication, entrywise. -/
theorem flat_frobenius_apply (a b c d : ι) :
    ∑ p, star (M p (a, b)) * M p (c, d) = ∑ y, M a (c, y) * star (M d (y, b)) := by
  have h := congrFun (congrFun laws.frobenius (a, b)) (c, d)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, multiplyFirstPair, Matrix.one_apply,
    Matrix.conjTranspose_apply, apply_ite (starRingEnd ℂ), mul_ite] using h

/-- **The snake identity of the cup in coordinates**: `Σ_a γ(a, b) ε(e_x e_a) = δ_{b x}` for the cup `γ = Mᴴ u` and
the counit `ε = ⟨u, ·⟩`. -/
theorem flat_snake_apply (b x : ι) :
    ∑ a, (Mᴴ * u) (a, b) () * (uᴴ * M) () (x, a) = (1 : Matrix ι ι ℂ) b x := by
  have e1 : ∀ a, (Mᴴ * u) (a, b) () * (uᴴ * M) () (x, a) =
      ∑ p, ∑ q, star (u p ()) * u q () * (M p (x, a) * star (M q (a, b))) := by
    intro a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have e2 : ∀ p q, ∑ a, star (u p ()) * u q () * (M p (x, a) * star (M q (a, b))) =
      star (u p ()) * u q () * ∑ r, star (M r (p, b)) * M r (x, q) := by
    intro p q
    rw [← Finset.mul_sum, flat_frobenius_apply laws p b x q]
  calc ∑ a, (Mᴴ * u) (a, b) () * (uᴴ * M) () (x, a)
      = ∑ p, ∑ q, star (u p ()) * u q () * ∑ r, star (M r (p, b)) * M r (x, q) := by
        simp only [e1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => e2 p q
    _ = ∑ r, (∑ q, M r (x, q) * u q ()) * star (∑ p, M r (p, b) * u p ()) := by
        simp only [Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
        rw [sum_comm₃]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
        ring
    _ = (1 : Matrix ι ι ℂ) b x := by
        simp only [flat_rightUnit_apply laws, flat_leftUnit_apply laws, Matrix.one_apply]
        simp [eq_comm]

/-- **Every trace read through the counit and the cup**: `Tr f = ⟨u, M (f ⊗ 1) γ⟩` for the symmetric cup `γ = Mᴴ u`
(the snake identity). -/
theorem trace_eq_counit_cup (hsym : ∀ a b, (Mᴴ * u) (a, b) () = (Mᴴ * u) (b, a) ()) (f : Matrix ι ι ℂ) :
    f.trace = (uᴴ * M * ((f ⊗ₖ (1 : Matrix ι ι ℂ)) * (Mᴴ * u))) () () := by
  have rhs : (uᴴ * M * ((f ⊗ₖ (1 : Matrix ι ι ℂ)) * (Mᴴ * u))) () () =
      ∑ x, ∑ a, (uᴴ * M) () (x, a) * ∑ b, f x b * (Mᴴ * u) (a, b) () := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hsym]
  rw [rhs]
  calc f.trace = ∑ x, ∑ b, f x b * (1 : Matrix ι ι ℂ) b x := by
        simp [Matrix.trace, Matrix.one_apply]
    _ = ∑ x, ∑ b, ∑ a, f x b * ((Mᴴ * u) (a, b) () * (uᴴ * M) () (x, a)) := by
        simp only [← flat_snake_apply laws, Finset.mul_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring

/-- **The left multiplications of a special dagger Frobenius matrix algebra with a symmetric cup have the counit as
their trace** (Lemma 15.17): `Tr (L_c) = ⟨u, c⟩`. -/
theorem trace_leftAction_of_cup_symm (hsym : ∀ a b, (Mᴴ * u) (a, b) () = (Mᴴ * u) (b, a) ())
    (c : Matrix ι Unit ℂ) : (frobeniusLeftAction M c).trace = (uᴴ * c) () () := by
  have hint : frobeniusLeftAction M c * M = M * (frobeniusLeftAction M c ⊗ₖ (1 : Matrix ι ι ℂ)) :=
    frobeniusLeftAction_intertwines M c laws.assoc
  have hsp : M * (Mᴴ * u) = u := by rw [← Matrix.mul_assoc, laws.special, Matrix.one_mul]
  have hun : frobeniusLeftAction M c * u = c := by
    rw [frobeniusLeftAction_at_unit M c u 1 laws.rightUnit, Matrix.one_mul]
  rw [trace_eq_counit_cup laws hsym, Matrix.mul_assoc, ← Matrix.mul_assoc M, ← hint, Matrix.mul_assoc, hsp, hun]

end MatrixTrace

/-! ### Bimodules over the reference -/

section Bim

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The vector of `1 ∈ K` against the coordinates of `x` is `τ(x)`. -/
theorem refOne_refCoords (x : K) : ((refOne F)ᴴ * refCoords F x) () () = F.τ x := by
  have hreal : ∀ i, star (F.τ (F.b i)) = F.τ (F.b i) := fun i => by rw [← F.trace_star, F.sa]
  have e : F.τ x = ∑ i, F.τ (F.b i) * F.τ (F.b i * x) := by
    conv_lhs => rw [← one_mul x, ← F.expand 1]
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul, mul_one]
  rw [e]
  simp only [Matrix.mul_apply, conjTranspose_apply, refOne, refCoords, Matrix.of_apply, hreal]

/-- **A special dagger Frobenius algebra on a bimodule with a standard flat unit of Gram `λ` is free of rank `λ` on
the left** (Lemma 15.17): the left action of `x` has the trace `λ τ(x)`. -/
theorem leftTrace_of_flatStandard {V : BimCat F} (mul : V ⊗ V ⟶ V) (unit : 𝟙_ (BimCat F) ⟶ V)
    (hassoc : (mul ▷ V) ≫ mul = (α_ V V V).hom ≫ (V ◁ mul) ≫ mul)
    (hunitL : (λ_ V).inv ≫ (unit ▷ V) ≫ mul = 𝟙 V)
    (hunitR : (ρ_ V).inv ≫ (V ◁ unit) ≫ mul = 𝟙 V)
    (hsp : (bimMonoidalDagger (F := F)).adjoint mul ≫ mul = 𝟙 V)
    (hfrob : (V ◁ (bimMonoidalDagger (F := F)).adjoint mul) ≫ (α_ V V V).inv ≫ (mul ▷ V) =
      mul ≫ (bimMonoidalDagger (F := F)).adjoint mul)
    (hstd : FlatStandard unit) {lam : ℂ} (hgram : (mat unit)ᴴ * mat unit = lam • 1) (x : K) :
    (V.bim.left x).trace = lam * F.τ x := by
  let mulB : letterObj (oneLetter V) () ⊗ letterObj (oneLetter V) () ⟶ letterObj (oneLetter V) () := mul
  let unitB : 𝟙_ (BalObj (oneLetter V)) ⟶ letterObj (oneLetter V) () := unit
  have hb : bflat unitB = mat unit := bflat_oneLetter_point unitB
  have laws : SpecialDaggerFrobeniusMatrix (bflat mulB) (bflat unitB * refOne F) 1 :=
    (FlatFrobeniusData.ofLaws mulB unitB hassoc hunitL hunitR hsp hfrob).specialDaggerFrobenius
  have hstd' : ((bflat unitB * refOne F)ᴴ * (bflat unitB * refOne F)) () () =
      Fintype.card (oneLetter V ()).bim.ι := by
    rw [hb]
    exact hstd
  have hsym := flatCup_symm laws hstd'
  have hL : bflat mulB * insertLeftUnit (V.bim.left x * (bflat unitB * refOne F)) = V.bim.left x :=
    (FlatFrobeniusData.ofLaws mulB unitB hassoc hunitL hunitR hsp hfrob).mul_leftUnit x
  have htr := trace_leftAction_of_cup_symm laws hsym (V.bim.left x * (bflat unitB * refOne F))
  change (bflat mulB * insertLeftUnit (V.bim.left x * (bflat unitB * refOne F))).trace = _ at htr
  rw [hL, hb] at htr
  rw [htr]
  have hc : V.bim.left x * mat unit = mat unit * (unitObj F).bim.left x := (unit.left_comm x).symm
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (V.bim.left x), ← Matrix.mul_assoc (V.bim.left x),
    hc, Matrix.mul_assoc (refOne F)ᴴ, ← Matrix.mul_assoc (mat unit)ᴴ, ← Matrix.mul_assoc (mat unit)ᴴ, hgram,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
    FlatFrobeniusData.left_refOne,
    refOne_refCoords, smul_eq_mul]

/-- **The unit of the balanced product of two bimodules is standard** (Lemma 15.17: the squared norm of a unit is
the dimension, as these identities multiply): for units `u`, `w` of `V`, `W` with the Grams `c_V` and `c_W`, `u`
standard and the left action on `W` of trace `c_W τ`, the unit `u ⊗ w` has squared norm `c_V c_W τ(1)`, the
dimension of `V ⊗ W`. -/
theorem flatStandard_tensorUnit {V W : BimCat F} (u : 𝟙_ (BimCat F) ⟶ V) (w : 𝟙_ (BimCat F) ⟶ W) {cV cW : ℂ}
    (hu : (mat u)ᴴ * mat u = cV • 1) (hw : (mat w)ᴴ * mat w = cW • 1) (sV : FlatStandard u)
    (hL : ∀ x, (W.bim.left x).trace = cW * F.τ x) :
    FlatStandard ((λ_ (𝟙_ (BimCat F))).inv ≫ (u ⊗ₘ w)) := by
  have hg : (mat ((λ_ (𝟙_ (BimCat F))).inv ≫ (u ⊗ₘ w)))ᴴ * mat ((λ_ (𝟙_ (BimCat F))).inv ≫ (u ⊗ₘ w)) =
      (cW * cV) • 1 := by
    have e := congrArg mat (twistedUnit_comp_adjoint (D := bimMonoidalDagger (F := F)) u w)
    change mat (adj ((λ_ (𝟙_ (BimCat F))).inv ≫ (u ⊗ₘ w))) * mat ((λ_ (𝟙_ (BimCat F))).inv ≫ (u ⊗ₘ w)) =
      (mat (adj w) * mat w) * (mat (adj u) * mat u) at e
    rw [mat_adj, mat_adj, mat_adj, hu, hw, smul_mul_smul_comm, Matrix.one_mul] at e
    exact e
  have hV : (Fintype.card V.bim.ι : ℂ) = cV * F.τ 1 := by
    rw [← sV, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (mat u)ᴴ, hu, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_apply, refOne_normSq, smul_eq_mul]
  unfold FlatStandard
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (mat _)ᴴ, hg, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_apply, refOne_normSq, smul_eq_mul]
  change _ = ((Fintype.card (BimCat.tensorObj V W).bim.ι : ℕ) : ℂ)
  rw [card_tensorObj, RefBimodule.trace_balancing_of_free_left _ _ F cW hL, hV]
  ring

end Bim

end SymPlGH.Evaluation.Odd.Fine
