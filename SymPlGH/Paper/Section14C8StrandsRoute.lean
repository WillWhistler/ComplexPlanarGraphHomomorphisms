module

public import SymPlGH.Paper.Section14C8Decomp
public import SymPlGH.Paper.Section14C8CarrierRoute
public import SymPlGH.Paper.Section14LeafF8Strands

/-!
# The passages of the square classes through the colour wires and the matrix wires, for `C₈`, at the route

Section 14, the worked instance "The matrix `C₈` on two parallel edges", Table 17, the column of the wires `D_{c₁}`,
`D_{c₃}`, for the formal passages of the class code of the route, at every choice of the route data, for a
presentation whose block reads `C₈`:

* `codeStrandL_classCode_C8`, `codeStrandR_classCode_C8`: the passages of the class code through the left strand at a
  source `t` (the copy `D_{c_t}`) and through the right strand, in the Gaussian integers;
* `leftStrand_chi` (the row of the left colour wire): on the basis vector `χ_{p,m}` of the left colour wire the copy
  `D_{c_t}` passes by `sigL t (p, m)`, the translation by `t m` (`p = 0`) or `-t m` (`p = 1`) in the cyclic order
  `0, 3, 1, 2` of the square classes: `1` for `m = 0`, `(0 1)(2 3)` for `m = 2`, the cycle `0 → 3 → 1 → 2` or its
  inverse for odd `m`, and for `D_{c₃}` the inverse of that for `D_{c₁}`;
* `rightStrand_chi` (the row of the right colour wire): on `χ_{p,m}` the label is kept for even `m` and moved by
  `(2 3)` on the part `{x₁ = 0}`, by `(0 1)` on the other, for odd `m`;
* `inducedLeft_ZX` (the row of `M̂_{f'}`): through the matrix `conj(V₀) E_g` of the basis vector `X_g` the induced
  passage of `D_{c_t}` is `passM g`, `1` if `g` is even and `(0 1)(2 3)` if `g` is odd;
* `inducedLeft_ZE` (the row of `N_L`): through `E_g` it is `1`;
* `inducedRight_ZX`, `inducedRight_ZE` (the rows of `M̂_f` and `N_R`): through the right strand, on the same
  matrices, it is `1`.

Every passage carries the basis vector to itself with the coefficient `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.RouteC8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.CopyPartition Complex SymPlGH.Record.Direct
open SymPlGH.Paper.ExamplesC8
open scoped Matrix Kronecker

local notation "toC" => GaussianInt.toComplex

theorem star_sqrt_two : star (((Real.sqrt 2 : ℝ) : ℂ)) = ((Real.sqrt 2 : ℝ) : ℂ) := Complex.conj_ofReal _

/-! ## Exponents of the sources -/

theorem odd_mod_four (t : ℕ) (h : t % 2 = 1) : t % 4 = 1 ∨ t % 4 = 3 := by omega

theorem natCast_zmod4 (t : ℕ) : ((t : ℕ) : ZMod 4) = ((t % 4 : ℕ) : ZMod 4) := by
  rw [ZMod.natCast_mod]

section Strands

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (hc8 : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = toC (c8 x y))

local notation "read" => D.presentation.field.complexEmbedding
local notation "conj" => DR.control.conjugate
local notation "rows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "Fine" => FieldReaderClass rows

include hc8 in
/-- **The passage of the class code through the left strand at the source `t`, for `C₈`**: `1/16` times the Gaussian
integer `csL t`. -/
theorem codeStrandL_classCode_C8 (t : NativeSourceUnit period phasePeriod) (f x : Fin 8) (J J' : Fine) :
    codeStrandL D DL DR C t .classCode (f, J') (J, x) =
      (1 / 16 : ℂ) * toC (csL t.val.val f (classNum conj J') (classNum conj J) x) := by
  have compatible := DR.control.compatible
  have hw := chart_width_eq_two read conj compatible hc8 C.fine
  have hV : (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine
      C.fine).neutralChart = phasedClassChart (fieldReaderClass rows) 2 (fun _ => (1 : ℂ)) := by
    show phasedClassChart (fieldReaderClass rows) C.fine.width (fun _ => (1 : ℂ)) = _
    rw [hw]
  have hH : ∀ i j : Fin 8, (C.source DL.control t).matrix i j = toC (c8 i j ^ t.val.val) := by
    intro i j
    show read (D.presentation.block i j ^ t.val.val) = _
    rw [map_pow, hc8, map_pow]
  simp only [codeStrandL, Matrix.conjTranspose_apply]
  rw [hV, LeafF8.restrictProbePassage_apply']
  simp only [LeafF8.neutralWeight, fieldReaderClass_eq_iff_classNum read conj compatible hc8]
  simp only [csL, map_sum, star_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [checkerboardSourceCrossing, Matrix.of_apply, checkerboardEncoderPhase_apply, Matrix.conjTranspose_apply,
    hH, Fintype.card_fin]
  by_cases h1 : (a.val : ZMod 4) = classNum conj J <;> by_cases h2 : (b.val : ZMod 4) = classNum conj J' <;>
    simp only [h1, h2, and_self, and_true, and_false, true_and, false_and, ite_true, ite_false, star_zero,
      zero_mul, mul_zero, map_zero, star_inv_sqrt_two]
  simp only [map_mul, toC_star, map_pow, star_mul', star_star, star_inv_sqrt_two, star_pow, star_inv₀, star_natCast,
    star_sqrt_two]
  have h2 := inv_sqrt_two_mul
  push_cast
  linear_combination ((1 / 8 : ℂ) * (toC (c8 f a) ^ t.val.val * star (toC (c8 f b)) ^ t.val.val *
    star (toC (c8 x a)) ^ t.val.val * toC (c8 x b) ^ t.val.val)) * h2

include hc8 in
/-- **The passage of the class code through the right strand, for `C₈`**: `1/65536` times the Gaussian integer
`star (reOf (uu a₀ b₀))` of the base path of the carriers. -/
theorem codeStrandR_classCode_C8 (t : NativeSourceUnit period phasePeriod) (u u₂ : Fin 8) (c c' : Fine) :
    codeStrandR D DL DR C t .classCode (u, c) (c', u₂) =
      (1 / 65536 : ℂ) * toC (star (reOf (uu C.baseStart.val.val C.baseFinish.val.val) (classNum conj c')
        (classNum conj c) u₂ u)) := by
  simp only [codeStrandR, Matrix.conjTranspose_apply]
  rw [reverseEndFine_apply read conj DR.control.compatible hc8 C.fine, star_mul', toC_star]
  congr 1
  rw [star_div₀, star_one]
  norm_num

/-! ## The colour wires on the eigenvectors of `X` -/

include DL C hc8 in
theorem csL_source (t : NativeSourceUnit period phasePeriod) :
    (csL t.val.val = clLit ∧ ((t.val.val : ℕ) : ZMod 4) = 1) ∨
      (csL t.val.val = (fun f J' J x => star (clLit f J' J x)) ∧ ((t.val.val : ℕ) : ZMod 4) = 3) := by
  have h4' : 4 ∣ phasePeriod := four_dvd_of_torsion D hc8 (C.phaseTorsion 0 1)
  have hodd := odd_of_coprime4 h4' t.property
  rw [csL_mod, natCast_zmod4]
  rcases odd_mod_four _ hodd with h | h <;> rw [h]
  · left; exact ⟨funext fun f => funext fun J' => funext fun J => funext fun x => csL_one f J' J x, rfl⟩
  · right; exact ⟨funext fun f => funext fun J' => funext fun J => funext fun x => csL_three f J' J x, rfl⟩

include DL C hc8 in
theorem csL_decomp (t : NativeSourceUnit period phasePeriod) :
    ∀ f k J x, csL t.val.val f k J x = 4 * ∑ q : Fin 2 × ZMod 4,
      if k = sigL ((t.val.val : ℕ) : ZMod 4) q J then chiC q f * star (chiC q x) else 0 := by
  rcases csL_source D DL DR C hc8 t with ⟨h, ht⟩ | ⟨h, ht⟩ <;> rw [h, ht]
  · exact clLit_decomp
  · exact clLit_star_decomp

include hc8 in
/-- **Table 17, the row of the left colour wire**: on `χ_{p,m}` the copy `D_{c_t}` of the class code passes the left
colour wire by `sigL t (p, m)`, with the coefficient `1`: `c_t (e_K ⊗ χ_q) = χ_q ⊗ e_{sigL t q K}`. -/
theorem leftStrand_chi (t : NativeSourceUnit period phasePeriod) (K J' : Fine) (q : Fin 2 × ZMod 4) (f : Fin 8) :
    ∑ x : Fin 8, codeStrandL D DL DR C t .classCode (f, J') (K, x) * toC (chiC q x) =
      if classNum conj J' = sigL ((t.val.val : ℕ) : ZMod 4) q (classNum conj K) then toC (chiC q f) else 0 := by
  simp only [codeStrandL_classCode_C8 D DL DR C hc8, mul_assoc, ← Finset.mul_sum, ← map_mul, ← map_sum,
    mulVec_of_decomp _ 4 _ (csL_decomp D DL DR C hc8 t)]
  split_ifs <;> simp [map_ofNat] <;> ring

include C hc8 in
theorem reOf_base_decomp : ∀ f k J x, star (reOf (uu C.baseStart.val.val C.baseFinish.val.val) J k x f) =
    16384 * ∑ q : Fin 2 × ZMod 4, if k = sigR q J then chiC q f * star (chiC q x) else 0 := by
  have h4 : 4 ∣ period := four_dvd_of_torsion D hc8 (C.torsion 0 1)
  have h4' : 4 ∣ phasePeriod := four_dvd_of_torsion D hc8 (C.phaseTorsion 0 1)
  have hab₀ : C.baseStart.val.val % 4 = (C.baseFinish.val.val + 2) % 4 := by
    have := C.basePath.of_dvd h4
    unfold Nat.ModEq at this
    omega
  rcases uu_of_pair _ _ (odd_of_coprime4 h4' C.baseFinish.property) hab₀ with h | h <;> rw [h]
  · intro f k J x; rw [re31_eq]; exact re31_decomp k J f x
  · intro f k J x; rw [re13_eq]; exact re13_decomp k J f x

include hc8 in
/-- **Table 17, the row of the right colour wire**: on `χ_{p,m}` the class code passes the right colour wire by
`sigR (p, m)`, with the coefficient `1`: the label is kept for even `m`, and moved by `(2 3)` on the part `{x₁ = 0}` and
by `(0 1)` on the part `{x₁ = 1}` for odd `m`. -/
theorem rightStrand_chi (t : NativeSourceUnit period phasePeriod) (K c : Fine) (q : Fin 2 × ZMod 4) (u : Fin 8) :
    ∑ u₂ : Fin 8, codeStrandR D DL DR C t .classCode (u, c) (K, u₂) * toC (chiC q u₂) =
      if classNum conj c = sigR q (classNum conj K) then toC (chiC q u) else 0 := by
  simp only [codeStrandR_classCode_C8 D DL DR C hc8, mul_assoc, ← Finset.mul_sum, ← map_mul, ← map_sum,
    mulVec_of_decomp (fun f k J x => star (reOf (uu C.baseStart.val.val C.baseFinish.val.val) J k x f)) 16384 _
      (reOf_base_decomp D DR C hc8)]
  split_ifs <;> simp [map_ofNat] <;> ring

/-! ## The matrix wires -/

include hc8 in
/-- The induced passage of a passage of the class code through a strand, on a Gaussian matrix, read on the labels. -/
theorem induced_sum
    (A : Matrix (Fin 8 × EntranceCodeType D (L := L) (T := T) DR .classCode)
      (EntranceCodeType D (L := L) (T := T) DR .classCode × Fin 8) ℂ)
    (Lg : Fin 8 → ZMod 4 → ZMod 4 → Fin 8 → GaussianInt) (κ : ℂ)
    (hA : ∀ f K J x, A (f, K) (J, x) = κ * toC (Lg f (classNum conj K) (classNum conj J) x))
    (Z : Fin 8 → Fin 8 → GaussianInt) (J J' : EntranceCodeType D (L := L) (T := T) DR .classCode) (u w : Fin 8) :
    ∑ p : Fin 8 × Fin 8, mixedProbePassage A A ((u, w), J') (J, p) * toC (Z p.1 p.2) =
      κ ^ 2 * toC (∑ k : ZMod 4, ∑ a : Fin 8, ∑ b : Fin 8,
        Lg u k (classNum conj J) a * Z a b * Lg b k (classNum conj J') w) := by
  have compatible := DR.control.compatible
  have e1 : ∑ p : Fin 8 × Fin 8, mixedProbePassage A A ((u, w), J') (J, p) * toC (Z p.1 p.2) =
      ∑ k : EntranceCodeType D (L := L) (T := T) DR .classCode, (fun m : ZMod 4 => ∑ a : Fin 8, ∑ b : Fin 8, κ ^ 2 * (toC (Lg u m (classNum conj J) a) *
        toC (Z a b) * toC (Lg b m (classNum conj J') w))) (classNum conj k) := by
    simp only [mixedProbePassage_apply, passageBlock, hA, Fintype.sum_prod_type, Finset.sum_mul]
    calc _ = ∑ a : Fin 8, ∑ k : EntranceCodeType D (L := L) (T := T) DR .classCode, ∑ b : Fin 8, κ * toC (Lg u (classNum conj k) (classNum conj J) a) *
          (κ * toC (Lg b (classNum conj k) (classNum conj J') w)) * toC (Z a b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          ring
  rw [e1]
  refine (Fintype.sum_bijective (fun k : EntranceCodeType D (L := L) (T := T) DR .classCode => classNum conj k)
    (classNum_bijective read conj compatible hc8) _ (fun m : ZMod 4 => ∑ a : Fin 8, ∑ b : Fin 8,
      κ ^ 2 * (toC (Lg u m (classNum conj J) a) * toC (Z a b) * toC (Lg b m (classNum conj J') w)))
    (fun k => rfl)).trans ?_
  simp only [map_sum, map_mul, Finset.mul_sum]

include hc8 in
/-- **Table 17, the row of `M̂_{f'}`**: through the matrix `conj(V₀) E_g` of the basis vector `X_g` the copy `D_{c_t}`
passes by `passM g`, with the coefficient `1`: `1` if `g` is even, `(0 1)(2 3)` if `g` is odd. -/
theorem inducedLeft_ZX (t : NativeSourceUnit period phasePeriod) (g : Fin 4)
    (J J' : EntranceCodeType D (L := L) (T := T) DR .classCode)
    (u w : Fin 8) :
    ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandL D DL DR C t .classCode) (codeStrandL D DL DR C t .classCode)
        ((u, w), J') (J, p) * toC (ZX g p.1 p.2) =
      if classNum conj J' = passM (g : ZMod 4) (classNum conj J) then toC (ZX g u w) else 0 := by
  refine (induced_sum D DR hc8 (codeStrandL D DL DR C t .classCode) (csL t.val.val) (1 / 16)
    (fun f K J x => codeStrandL_classCode_C8 D DL DR C hc8 t f x J K) (ZX g) J J' u w).trans ?_
  rw [ZX_eq, induced_of_decomp _ 4 _ (csL_decomp D DL DR C hc8 t) (ZXlit g) (fun q q' => sXlitTab g q.1 q.2 q'.1 q'.2)
    (sOf_ZX g) (comp_ZX g) (passM (g : ZMod 4))]
  · split_ifs <;> simp [map_ofNat] <;> ring
  · intro q q' hz J J'
    have hτ : ((t.val.val : ℕ) : ZMod 4) = 1 ∨ ((t.val.val : ℕ) : ZMod 4) = 3 := by
      rcases csL_source D DL DR C hc8 t with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
    exact supp_ZX_left _ hτ g q q' hz J J'

include hc8 in
/-- **Table 17, the row of `N_L`**: through the matrix `E_g` the copy `D_{c_t}` passes by `1`. -/
theorem inducedLeft_ZE (t : NativeSourceUnit period phasePeriod) (g : Fin 4)
    (J J' : EntranceCodeType D (L := L) (T := T) DR .classCode)
    (u w : Fin 8) :
    ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandL D DL DR C t .classCode) (codeStrandL D DL DR C t .classCode)
        ((u, w), J') (J, p) * toC (Fg g p.1 p.2) =
      if J' = J then toC (Fg g u w) else 0 := by
  have hinj := classNum_injective read conj DR.control.compatible hc8
  refine (induced_sum D DR hc8 (codeStrandL D DL DR C t .classCode) (csL t.val.val) (1 / 16)
    (fun f K J x => codeStrandL_classCode_C8 D DL DR C hc8 t f x J K) (Fg g) J J' u w).trans ?_
  rw [Fg_eq, induced_of_decomp _ 4 _ (csL_decomp D DL DR C hc8 t) (ZElit g) (fun q q' => sElitTab g q.1 q.2 q'.1 q'.2)
    (sOf_ZE g) (comp_ZE g) id]
  · by_cases h : J' = J
    · subst h; simp [map_ofNat]; ring
    · have : ¬ classNum conj J' = classNum conj J := fun e => h (hinj e)
      simp [h, this]
  · intro q q' hz J J'
    have hτ : ((t.val.val : ℕ) : ZMod 4) = 1 ∨ ((t.val.val : ℕ) : ZMod 4) = 3 := by
      rcases csL_source D DL DR C hc8 t with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
    exact supp_ZE_left _ hτ g q q' hz J J'

include hc8 in
/-- **Table 17, the row of `M̂_f`**: through the matrix `conj(V₀) E_g` of the basis vector `X'_g` of the right side the
class code passes by `1`. -/
theorem inducedRight_ZX (t : NativeSourceUnit period phasePeriod) (g : Fin 4)
    (J J' : EntranceCodeType D (L := L) (T := T) DR .classCode)
    (u w : Fin 8) :
    ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandR D DL DR C t .classCode) (codeStrandR D DL DR C t .classCode)
        ((u, w), J') (J, p) * toC (ZX g p.1 p.2) =
      if J' = J then toC (ZX g u w) else 0 := by
  have hinj := classNum_injective read conj DR.control.compatible hc8
  refine (induced_sum D DR hc8 (codeStrandR D DL DR C t .classCode)
    (fun f k J x => star (reOf (uu C.baseStart.val.val C.baseFinish.val.val) J k x f))
    (1 / 65536) (fun f K J x => codeStrandR_classCode_C8 D DL DR C hc8 t f x K J) (ZX g) J J' u w).trans ?_
  rw [ZX_eq, induced_of_decomp _ 16384 _ (reOf_base_decomp D DR C hc8) (ZXlit g)
    (fun q q' => sXlitTab g q.1 q.2 q'.1 q'.2) (sOf_ZX g) (comp_ZX g) id]
  · by_cases h : J' = J
    · subst h; simp [map_ofNat]; ring
    · have : ¬ classNum conj J' = classNum conj J := fun e => h (hinj e)
      simp [h, this]
  · exact supp_ZX_right g

include hc8 in
/-- **Table 17, the row of `N_R`**: through the matrix `E_g` of the right side the class code passes by `1`. -/
theorem inducedRight_ZE (t : NativeSourceUnit period phasePeriod) (g : Fin 4)
    (J J' : EntranceCodeType D (L := L) (T := T) DR .classCode)
    (u w : Fin 8) :
    ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandR D DL DR C t .classCode) (codeStrandR D DL DR C t .classCode)
        ((u, w), J') (J, p) * toC (Fg g p.1 p.2) =
      if J' = J then toC (Fg g u w) else 0 := by
  have hinj := classNum_injective read conj DR.control.compatible hc8
  refine (induced_sum D DR hc8 (codeStrandR D DL DR C t .classCode)
    (fun f k J x => star (reOf (uu C.baseStart.val.val C.baseFinish.val.val) J k x f))
    (1 / 65536) (fun f K J x => codeStrandR_classCode_C8 D DL DR C hc8 t f x K J) (Fg g) J J' u w).trans ?_
  rw [Fg_eq, induced_of_decomp _ 16384 _ (reOf_base_decomp D DR C hc8) (ZElit g)
    (fun q q' => sElitTab g q.1 q.2 q'.1 q'.2) (sOf_ZE g) (comp_ZE g) id]
  · by_cases h : J' = J
    · subst h; simp [map_ofNat]; ring
    · have : ¬ classNum conj J' = classNum conj J := fun e => h (hinj e)
      simp [h, this]
  · exact supp_ZE_right g

end Strands

end SymPlGH.Paper.RouteC8
