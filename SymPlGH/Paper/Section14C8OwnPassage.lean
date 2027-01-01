module

public import SymPlGH.Paper.Section14C8AtomLabels
public import SymPlGH.Paper.Section14C8Decomp
public import SymPlGH.Problem.Native.NativeOwnCodeRectangle

/-!
# The own passage of the code of a side of `C₈`

Section 14, the worked instance "The matrix `C₈` on two parallel edges", Table 17, the column of the algebra of a side
at the colour wire of its own side and at its matrix wires. The own passage of the code of a side through the colour
wire of that side (`NativeBankShoreData.originalOwnCodePassage`, the passage of `𝒜_L` through `A_L` and of `𝒜_R` through
`A_R`) has, with the atoms read by their labels `g` (`P_a = E_g`), the entries
`(1/4) (4E_{g_a})(x,y) conj (4E_{g_b})(x,y)` (`own_entry`), that is the blocks `E_{g_a - g_b}`:

* `own_chi`: on `χ_{p,m}` the label `g` goes to `g - m`, with the coefficient `1`;
* `ownInduced_Fg`: through the matrix `E_g` of the basis of `N` the label is kept;
* `ownInduced_ZX`: through the matrix `conj(V₀) E_g` of the basis vector `X_g` of `M̂` the label `g'` goes to `g' + 2g`;
* `ownInduced_ZX_matched`: in particular a label `g' ≡ g (mod 2)` goes to `-g'`, the reflection `r₀`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.RouteC8

open SymPlGH.TwoSorted SymPlGH SymPlGH.CopyPartition SymPlGH.Paper.ExamplesC8 SymPlGH.Paper.Examples14
open SymPlGH.Evaluation.Structural
open scoped Matrix

local notation "toC" => GaussianInt.toComplex

/-! ## The numbers -/

/-- A label of `Fin 4` read in `ℤ/4`. -/
def gz (g : Fin 4) : ZMod 4 := g

/-- The own passage cleared of `1/4`: from the label `J` at the colour `x` to the label `k` at the colour `f`. -/
def ownL (f : Fin 8) (k J : ZMod 4) (x : Fin 8) : GaussianInt := Fg J f x * star (Fg k f x)

/-- The passage of a label of the algebra of a side through its own colour wire on `χ_{p,m}`: `g ↦ g - m`. -/
def sigOwn (q : Fin 2 × ZMod 4) (J : ZMod 4) : ZMod 4 := J - q.2

theorem ownL_decomp : ∀ f k J x, ownL f k J x =
    1 * ∑ q : Fin 2 × ZMod 4, if k = sigOwn q J then chiC q f * star (chiC q x) else 0 := by
  decide +kernel

theorem supp_ZX_own : ∀ (g : Fin 4) (q q' : Fin 2 × ZMod 4),
    sXlitTab g q.1 q.2 q'.1 q'.2 ≠ 0 → ∀ J J', (sigOwn q J = sigOwn q' J' ↔ J' = J + 2 * gz g) := by
  decide +kernel

theorem supp_ZE_own : ∀ (g : Fin 4) (q q' : Fin 2 × ZMod 4),
    sElitTab g q.1 q.2 q'.1 q'.2 ≠ 0 → ∀ J J', (sigOwn q J = sigOwn q' J' ↔ J' = J) := by
  decide +kernel

/-- A label `g' ≡ g (mod 2)` translated by `2g` is reflected: `g' + 2g = -g'`. -/
theorem translate_matched : ∀ g J : ZMod 4, (J.val + g.val) % 2 = 0 → J + 2 * g = -J := by
  decide

/-! ## The own passage of a side -/

section Own

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {colour : Fin 8 ↪ Fin l ⊕ Fin r} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (B : NativeBankShoreData C)
  (hcode : C.codeAtoms.code = Submodule.span ℂ (Set.range XC)) (hcard : C.codeAtoms.s = 4)

/-- The label of an atom of the code. -/
abbrev lab (a : Fin C.split.blockCount) : ZMod 4 := atomLabel C.codeAtoms hcode hcard a

theorem codeAtom_eq (a : Fin C.split.blockCount) : C.split.codeAtom a = Ec (lab hcode hcard a) :=
  atom_eq_Ec_label C.codeAtoms hcode hcard a

include hcard in
theorem split_size_eq_two (a : Fin C.split.blockCount) : C.split.size a = 2 := by
  rw [C.uniformSize a C.codeVacuum]
  exact codeAtoms_d_eq_two C.codeAtoms hcard

include hcode hcard in
/-- **The entries of the own passage**: from the atom `a` at the colour `y` to the atom `g` at the colour `x`,
`(1/4) (4E_{g_a})(x,y) conj (4E_{g_g})(x,y)`. -/
theorem own_entry (x y : Fin 8) (g a : Fin C.split.blockCount) :
    B.originalOwnCodePassage (x, g) (a, y) =
      (1 / 4 : ℂ) * toC (ownL x (lab hcode hcard g) (lab hcode hcard a) y) := by
  have h := congrFun₂ (checkerboardCurrentOppositePassage_block (Real.sqrt (Fintype.card (Fin 8) : ℝ) : ℂ)
    (C.codeAtomProbeChart B.root) x y) a g
  simp only [passageBlock, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_star, smul_eq_mul] at h
  change star (checkerboardCurrentOppositePassage _ (C.codeAtomProbeChart B.root) (a, y) (x, g)) = _
  rw [h]
  have hs : star ((Real.sqrt (Fintype.card (Fin 8) : ℝ) : ℂ)) * ((Real.sqrt (Fintype.card (Fin 8) : ℝ) : ℂ)) = 8 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  have hJ : ∀ b, C.codeAtomProbeChart B.root (x, y) b =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((1 / 4 : ℂ) * toC (Fg (lab hcode hcard b) x y)) := by
    intro b
    simp only [NativeUniformCodeModel.codeAtomProbeChart, NativeUniformCodeModel.codeAtomMatrix,
      NativeUniformCodeModel.codeAtomLength, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      codeAtom_eq hcode hcard, split_size_eq_two hcard, Ec, Matrix.map_apply]
    norm_num
  rw [hs, hJ, hJ]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have r2 : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  simp only [star_mul', star_star, r2, ownL, map_mul, ← star_toComplex, star_ofNat, star_div₀, star_one]
  linear_combination (toC (Fg (lab hcode hcard a) x y) * star (toC (Fg (lab hcode hcard g) x y)) / 2) * h2

include hcode hcard in
/-- **Table 17, the algebra of a side at its own colour wire**: on `χ_{p,m}` the label `g` goes to `g - m`, with the
coefficient `1`. -/
theorem own_chi (q : Fin 2 × ZMod 4) (k a : Fin C.split.blockCount) (f : Fin 8) :
    ∑ x : Fin 8, B.originalOwnCodePassage (f, k) (a, x) * toC (chiC q x) =
      if lab hcode hcard k = lab hcode hcard a - q.2 then toC (chiC q f) else 0 := by
  simp only [own_entry B hcode hcard, mul_assoc, ← Finset.mul_sum, ← map_mul, ← map_sum,
    mulVec_of_decomp ownL 1 sigOwn ownL_decomp]
  simp only [sigOwn]
  split_ifs <;> simp [map_ofNat] <;> ring

include hcode hcard in
/-- The induced passage of the own passage on a Gaussian matrix, read on the labels. -/
theorem own_induced_sum (Z : Fin 8 → Fin 8 → GaussianInt) (J J' : Fin C.split.blockCount) (u w : Fin 8) :
    ∑ p : Fin 8 × Fin 8, mixedProbePassage B.originalOwnCodePassage B.originalOwnCodePassage ((u, w), J') (J, p) *
        toC (Z p.1 p.2) =
      (1 / 4 : ℂ) ^ 2 * toC (∑ k : ZMod 4, ∑ a : Fin 8, ∑ b : Fin 8,
        ownL u k (lab hcode hcard J) a * Z a b * ownL b k (lab hcode hcard J') w) := by
  have e1 : ∑ p : Fin 8 × Fin 8, mixedProbePassage B.originalOwnCodePassage B.originalOwnCodePassage
      ((u, w), J') (J, p) * toC (Z p.1 p.2) =
      ∑ k : Fin C.split.blockCount, (fun m : ZMod 4 => ∑ a : Fin 8, ∑ b : Fin 8, (1 / 4 : ℂ) ^ 2 *
        (toC (ownL u m (lab hcode hcard J) a) * toC (Z a b) * toC (ownL b m (lab hcode hcard J') w)))
        (lab hcode hcard k) := by
    simp only [mixedProbePassage_apply, passageBlock, own_entry B hcode hcard, Fintype.sum_prod_type, Finset.sum_mul]
    calc _ = ∑ a : Fin 8, ∑ k : Fin C.split.blockCount, ∑ b : Fin 8,
          (1 / 4 : ℂ) * toC (ownL u (lab hcode hcard k) (lab hcode hcard J) a) *
          ((1 / 4 : ℂ) * toC (ownL b (lab hcode hcard k) (lab hcode hcard J') w)) * toC (Z a b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          ring
  rw [e1]
  refine (Fintype.sum_bijective _ (atomLabel_bijective C.codeAtoms hcode hcard) _
    (fun m : ZMod 4 => ∑ a : Fin 8, ∑ b : Fin 8, (1 / 4 : ℂ) ^ 2 *
      (toC (ownL u m (lab hcode hcard J) a) * toC (Z a b) * toC (ownL b m (lab hcode hcard J') w)))
    (fun k => rfl)).trans ?_
  simp only [map_sum, map_mul, Finset.mul_sum]

include hcode hcard in
/-- **Table 17, the algebra of a side at the matrix `E_g` of its wire `N`**: the label is kept. -/
theorem ownInduced_Fg (g : Fin 4) (J J' : Fin C.split.blockCount) (u w : Fin 8) :
    ∑ p : Fin 8 × Fin 8, mixedProbePassage B.originalOwnCodePassage B.originalOwnCodePassage ((u, w), J') (J, p) *
        toC (Fg g p.1 p.2) = if J' = J then toC (Fg g u w) else 0 := by
  have hinj := atomLabel_injective C.codeAtoms hcode hcard
  rw [own_induced_sum B hcode hcard, Fg_eq, induced_of_decomp ownL 1 sigOwn ownL_decomp (ZElit g)
    (fun q q' => sElitTab g q.1 q.2 q'.1 q'.2) (sOf_ZE g) (comp_ZE g) id (supp_ZE_own g)]
  by_cases h : J' = J
  · subst h; simp [map_ofNat]; ring
  · have : ¬ lab hcode hcard J' = lab hcode hcard J := fun e => h (hinj e)
    simp [h, this]

include hcode hcard in
/-- **The algebra of a side at the matrix `conj(V₀) E_g` of the basis vector `X_g` of `M̂`**: the label `g'` goes
to `g' + 2g`, with the coefficient `1`. -/
theorem ownInduced_ZX (g : Fin 4) (J J' : Fin C.split.blockCount) (u w : Fin 8) :
    ∑ p : Fin 8 × Fin 8, mixedProbePassage B.originalOwnCodePassage B.originalOwnCodePassage ((u, w), J') (J, p) *
        toC (ZX g p.1 p.2) =
      if lab hcode hcard J' = lab hcode hcard J + 2 * gz g then toC (ZX g u w) else 0 := by
  rw [own_induced_sum B hcode hcard, ZX_eq, induced_of_decomp ownL 1 sigOwn ownL_decomp (ZXlit g)
    (fun q q' => sXlitTab g q.1 q.2 q'.1 q'.2) (sOf_ZX g) (comp_ZX g) (fun J => J + 2 * gz g)
    (supp_ZX_own g)]
  split_ifs <;> simp [map_ofNat] <;> ring

include hcode hcard in
/-- **The matched reading at `X_g`**: a label `g' ≡ g (mod 2)` goes to `-g'`, the reflection `r₀`, with the
coefficient `1`. -/
theorem ownInduced_ZX_matched (g : Fin 4) (J J' : Fin C.split.blockCount)
    (matched : ((lab hcode hcard J).val + (g : ZMod 4).val) % 2 = 0) (u w : Fin 8) :
    ∑ p : Fin 8 × Fin 8, mixedProbePassage B.originalOwnCodePassage B.originalOwnCodePassage ((u, w), J') (J, p) *
        toC (ZX g p.1 p.2) =
      if lab hcode hcard J' = -lab hcode hcard J then toC (ZX g u w) else 0 := by
  have e : lab hcode hcard J + 2 * gz g = -lab hcode hcard J := translate_matched _ _ matched
  rw [ownInduced_ZX B hcode hcard]
  simp only [e]

end Own

end SymPlGH.Paper.RouteC8
