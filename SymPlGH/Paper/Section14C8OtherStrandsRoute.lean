module

public import SymPlGH.Paper.Section14C8OtherStrands

/-!
# The algebras of the sides of `C₈` through the colour wires of the other side, at the route

Section 14, the worked instance "The matrix `C₈` on two parallel edges", Table 17, the column of `𝒜_R` at the left
colour wire and at the matrix wires of the left side, and the column of `𝒜_L` at the right colour wire and at the
matrix wires of the right side, for the formal passages `codeStrandL t .right` and `codeStrandR t .left` of the route,
at every choice of the route data, the atoms being read by their labels:

* `otherL_route_entry`, `otherR_route_entry`: the entries `(1/2048) otherL`;
* `otherL_chi`, `otherR_chi`: on `χ_{p,m}` the label is kept for even `m` and reflected, `g ↦ -g`, for odd `m`;
* `otherL_induced_ZX`, `otherL_induced_Fg`, `otherR_induced_ZX`, `otherR_induced_Fg`: through the matrices
  `conj(V₀) E_g` and `E_g` of the wires `M̂` and `N` of the other side the label is kept.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.RouteC8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH SymPlGH.CopyPartition SymPlGH.Record.Direct
open SymPlGH.Paper.ExamplesC8 SymPlGH.Paper.Examples14
open scoped Matrix Kronecker

local notation "toC" => GaussianInt.toComplex

theorem aVec_map (H : Matrix (Fin 8) (Fin 8) GaussianInt) (c : ℂ) (Z : Fin 8 → Fin 8 → GaussianInt) (f m x : Fin 8) :
    aVec (H.map toC) (fun u s => c * toC (Z u s)) f m x = c * toC (aVec H Z f m x) := by
  simp only [aVec, Matrix.map_apply, map_sum, map_mul, star_toComplex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => ?_
  ring

theorem aOf_mod (t : ℕ) : aOf t = aOf (t % 4) := by
  funext J f m x
  simp only [aOf, aVec, c8Pow, Matrix.of_apply]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => ?_
  rw [c8_pow_mod f u t, c8_pow_mod m u t, c8_pow_mod m s t, c8_pow_mod x s t]

section Route

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (hc8 : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = toC (c8 x y))
  (hcodeL : L.codeAtoms.code = Submodule.span ℂ (Set.range XC)) (hcardL : L.codeAtoms.s = 4)
  (hcodeT : T.codeAtoms.code = Submodule.span ℂ (Set.range XC)) (hcardT : T.codeAtoms.s = 4)

theorem Fg_eqZ (g : ZMod 4) : Fg g = ZElit g := Fg_eq g

theorem chart_entry {side : Bool} {colour : Fin 8 ↪ Fin 8 ⊕ Fin 8}
    {Cm : NativeUniformCodeModel (P := D.presentation) D.residuePalette side colour D.presentation.field.complexEmbedding}
    (hcode : Cm.codeAtoms.code = Submodule.span ℂ (Set.range XC)) (hcard : Cm.codeAtoms.s = 4)
    (root : Fin Cm.split.blockCount) (a : Fin Cm.split.blockCount) (u s : Fin 8) :
    Cm.codeAtomProbeChart root (u, s) a = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 / 4)) * toC (ZElit (lab hcode hcard a) u s) := by
  simp only [NativeUniformCodeModel.codeAtomProbeChart, NativeUniformCodeModel.codeAtomMatrix,
    NativeUniformCodeModel.codeAtomLength, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    codeAtom_eq hcode hcard, split_size_eq_two hcard, Ec, Matrix.map_apply]
  rw [Fg_eqZ]
  norm_num
  ring

theorem chart_scale : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 / 4)) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 / 4)) = 1 / 32 := by
  have r : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 / 4)) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 / 4) := by
    rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
    congr 1
    rw [map_div₀, map_one, map_ofNat]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [r]
  linear_combination (1 / 16 : ℂ) * h2

/-- The entries for a crossing `C₈^t` read in `ℂ` and a chart of atoms with labels. -/
theorem other_entry_gauss {side : Bool} {colour : Fin 8 ↪ Fin 8 ⊕ Fin 8}
    {Cm : NativeUniformCodeModel (P := D.presentation) D.residuePalette side colour D.presentation.field.complexEmbedding}
    (hcode : Cm.codeAtoms.code = Submodule.span ℂ (Set.range XC)) (hcard : Cm.codeAtoms.s = 4)
    (root : Fin Cm.split.blockCount) (t : ℕ) (f x : Fin 8) (k J : Fin Cm.split.blockCount) :
    (restrictProbePassage (Cm.codeAtomProbeChart root) (successiveCablePassage
        (checkerboardSourceCrossing ((c8Pow t).map toC)) (checkerboardSourceCrossing ((c8Pow t).map toC)))ᴴ)ᴴ
        (f, k) (J, x) =
      (1 / 2048 : ℂ) * toC (otherL (aOf t) f (lab hcode hcard k) (lab hcode hcard J) x) := by
  rw [otherStrand_entry]
  simp only [chart_entry D hcode hcard, aVec_map, otherL, map_sum, map_mul, ← star_toComplex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [star_mul']
  have e := chart_scale
  unfold aOf
  linear_combination (1 / 64 : ℂ) * (toC (aVec (c8Pow t) (fun u s => ZElit (lab hcode hcard J) u s) f m x) *
    star (toC (aVec (c8Pow t) (fun u s => ZElit (lab hcode hcard k) u s) f m x))) * e

include hc8 in
theorem source_matrix_eq (t : NativeSourceUnit period phasePeriod) :
    (C.source DL.control t).matrix = (c8Pow t.val.val).map toC := by
  ext i j
  show D.presentation.field.complexEmbedding (D.presentation.block i j ^ t.val.val) = _
  rw [map_pow, hc8, c8Pow, Matrix.map_apply, Matrix.of_apply, map_pow]

include hc8 in
theorem mirror_matrix_eq (t : NativeSourceUnit period phasePeriod) :
    ((C.source DL.control t).mirrorSource DL.control).matrix = (c8Pow (3 * t.val.val)).map toC := by
  ext i j
  show star ((C.source DL.control t).matrix j i) = _
  rw [source_matrix_eq D DL DR C hc8]
  simp only [Matrix.map_apply, c8Pow, Matrix.of_apply, star_toComplex, star_pow, star_c8, ← pow_mul,
    c8_symm j i]


include C hc8 in
theorem aOf_source (t : NativeSourceUnit period phasePeriod) :
    (aOf t.val.val = aLit1 ∨ aOf t.val.val = aLit3) ∧ (aOf (3 * t.val.val) = aLit1 ∨ aOf (3 * t.val.val) = aLit3) := by
  have h4' : 4 ∣ phasePeriod := four_dvd_of_torsion D hc8 (C.phaseTorsion 0 1)
  have hodd := odd_of_coprime4 h4' t.property
  rw [aOf_mod t.val.val, aOf_mod (3 * t.val.val)]
  have one : aOf 1 = aLit1 := funext fun J => funext fun f => funext fun m => funext fun x => aOf_one J f m x
  have three : aOf 3 = aLit3 := funext fun J => funext fun f => funext fun m => funext fun x => aOf_three J f m x
  rcases odd_mod_four _ hodd with h | h
  · rw [h, show 3 * t.val.val % 4 = 3 by omega, one, three]; exact ⟨Or.inl rfl, Or.inr rfl⟩
  · rw [h, show 3 * t.val.val % 4 = 1 by omega, one, three]; exact ⟨Or.inr rfl, Or.inl rfl⟩

theorem otherL_decomp_of {A : ZMod 4 → Fin 8 → Fin 8 → Fin 8 → GaussianInt} (h : A = aLit1 ∨ A = aLit3) :
    ∀ f k J x, otherL A f k J x =
      512 * ∑ q : Fin 2 × ZMod 4, if k = sigOth q J then chiC q f * star (chiC q x) else 0 := by
  rcases h with h | h <;> rw [h]
  · exact otherL_decomp1
  · exact otherL_decomp3

include hc8 in
/-- **The passage of `𝒜_R` through the left strand, for `C₈`**: `1/2048` times the Gaussian integer `otherL`. -/
theorem otherL_route_entry (t : NativeSourceUnit period phasePeriod) (f x : Fin 8) (k J : Fin T.split.blockCount) :
    codeStrandL D DL DR C t .right (f, k) (J, x) =
      (1 / 2048 : ℂ) * toC (otherL (aOf t.val.val) f (lab hcodeT hcardT k) (lab hcodeT hcardT J) x) := by
  change (restrictProbePassage (T.codeAtomProbeChart DR.root) (successiveCablePassage
    (checkerboardSourceCrossing (C.source DL.control t).matrix)
    (checkerboardSourceCrossing (C.source DL.control t).matrix))ᴴ)ᴴ (f, k) (J, x) = _
  rw [source_matrix_eq D DL DR C hc8]
  exact other_entry_gauss D hcodeT hcardT DR.root _ f x k J

include hc8 in
/-- **The passage of `𝒜_L` through the right strand, for `C₈`**: `1/2048` times the Gaussian integer `otherL`. -/
theorem otherR_route_entry (t : NativeSourceUnit period phasePeriod) (f x : Fin 8) (k J : Fin L.split.blockCount) :
    codeStrandR D DL DR C t .left (f, k) (J, x) =
      (1 / 2048 : ℂ) * toC (otherL (aOf (3 * t.val.val)) f (lab hcodeL hcardL k) (lab hcodeL hcardL J) x) := by
  change (restrictProbePassage (L.codeAtomProbeChart DL.root) (successiveCablePassage
    (checkerboardSourceCrossing ((C.source DL.control t).mirrorSource DL.control).matrix)
    (checkerboardSourceCrossing ((C.source DL.control t).mirrorSource DL.control).matrix))ᴴ)ᴴ (f, k) (J, x) = _
  rw [mirror_matrix_eq D DL DR C hc8]
  exact other_entry_gauss D hcodeL hcardL DL.root _ f x k J

include hc8 in
/-- **Table 17, `𝒜_R` at the left colour wire**: on `χ_{p,m}` the label is kept for even `m` and goes to `-g` for odd
`m`, with the coefficient `1`. -/
theorem otherL_chi (t : NativeSourceUnit period phasePeriod) (q : Fin 2 × ZMod 4) (k a : Fin T.split.blockCount)
    (f : Fin 8) :
    ∑ x : Fin 8, codeStrandL D DL DR C t .right (f, k) (a, x) * toC (chiC q x) =
      if lab hcodeT hcardT k = sigOth q (lab hcodeT hcardT a) then toC (chiC q f) else 0 := by
  simp only [otherL_route_entry D DL DR C hc8 hcodeT hcardT, mul_assoc, ← Finset.mul_sum, ← map_mul, ← map_sum,
    mulVec_of_decomp _ 512 _ (otherL_decomp_of (aOf_source D DR C hc8 t).1)]
  split_ifs <;> simp [map_ofNat] <;> ring

include hc8 in
/-- **Table 17, `𝒜_L` at the right colour wire**: on `χ_{p,m}` the label is kept for even `m` and goes to `-g` for odd
`m`, with the coefficient `1`. -/
theorem otherR_chi (t : NativeSourceUnit period phasePeriod) (q : Fin 2 × ZMod 4) (k a : Fin L.split.blockCount)
    (f : Fin 8) :
    ∑ x : Fin 8, codeStrandR D DL DR C t .left (f, k) (a, x) * toC (chiC q x) =
      if lab hcodeL hcardL k = sigOth q (lab hcodeL hcardL a) then toC (chiC q f) else 0 := by
  simp only [otherR_route_entry D DL DR C hc8 hcodeL hcardL, mul_assoc, ← Finset.mul_sum, ← map_mul, ← map_sum,
    mulVec_of_decomp _ 512 _ (otherL_decomp_of (aOf_source D DR C hc8 t).2)]
  split_ifs <;> simp [map_ofNat] <;> ring

/-- The induced passage of a passage with labelled atoms, read on the labels. -/
theorem labelled_induced_sum {Atom : Type} [Fintype Atom] [DecidableEq Atom] (lb : Atom → ZMod 4)
    (hb : Function.Bijective lb) (A : Matrix (Fin 8 × Atom) (Atom × Fin 8) ℂ)
    (Lg : Fin 8 → ZMod 4 → ZMod 4 → Fin 8 → GaussianInt) (κ : ℂ)
    (hA : ∀ f K J x, A (f, K) (J, x) = κ * toC (Lg f (lb K) (lb J) x))
    (Z : Fin 8 → Fin 8 → GaussianInt) (J J' : Atom) (u w : Fin 8) :
    ∑ p : Fin 8 × Fin 8, mixedProbePassage A A ((u, w), J') (J, p) * toC (Z p.1 p.2) =
      κ ^ 2 * toC (∑ k : ZMod 4, ∑ a : Fin 8, ∑ b : Fin 8, Lg u k (lb J) a * Z a b * Lg b k (lb J') w) := by
  have e1 : ∑ p : Fin 8 × Fin 8, mixedProbePassage A A ((u, w), J') (J, p) * toC (Z p.1 p.2) =
      ∑ k : Atom, (fun m : ZMod 4 => ∑ a : Fin 8, ∑ b : Fin 8, κ ^ 2 *
        (toC (Lg u m (lb J) a) * toC (Z a b) * toC (Lg b m (lb J') w))) (lb k) := by
    simp only [mixedProbePassage_apply, passageBlock, hA, Fintype.sum_prod_type, Finset.sum_mul]
    calc _ = ∑ a : Fin 8, ∑ k : Atom, ∑ b : Fin 8, κ * toC (Lg u (lb k) (lb J) a) *
          (κ * toC (Lg b (lb k) (lb J') w)) * toC (Z a b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          ring
  rw [e1]
  refine (Fintype.sum_bijective _ hb _ (fun m : ZMod 4 => ∑ a : Fin 8, ∑ b : Fin 8, κ ^ 2 *
    (toC (Lg u m (lb J) a) * toC (Z a b) * toC (Lg b m (lb J') w))) (fun k => rfl)).trans ?_
  simp only [map_sum, map_mul, Finset.mul_sum]

theorem induced_keep {Atom : Type} [Fintype Atom] [DecidableEq Atom] (lb : Atom → ZMod 4)
    (hb : Function.Bijective lb) (A : Matrix (Fin 8 × Atom) (Atom × Fin 8) ℂ)
    (Aint : ZMod 4 → Fin 8 → Fin 8 → Fin 8 → GaussianInt) (hAint : Aint = aLit1 ∨ Aint = aLit3)
    (hA : ∀ f K J x, A (f, K) (J, x) = (1 / 2048 : ℂ) * toC (otherL Aint f (lb K) (lb J) x))
    (Z : Fin 8 → Fin 8 → GaussianInt) (s : Fin 2 × ZMod 4 → Fin 2 × ZMod 4 → GaussianInt)
    (hs : ∀ q q', sOf Z q q' = s q q')
    (hcomp : ∀ u w, ∑ q, ∑ q', chiC q u * s q q' * star (chiC q' w) = 16 * Z u w)
    (hsupp : ∀ q q', s q q' ≠ 0 → ∀ J J', (sigOth q J = sigOth q' J' ↔ J' = J))
    (J J' : Atom) (u w : Fin 8) :
    ∑ p : Fin 8 × Fin 8, mixedProbePassage A A ((u, w), J') (J, p) * toC (Z p.1 p.2) =
      if J' = J then toC (Z u w) else 0 := by
  rw [labelled_induced_sum lb hb A _ _ hA, induced_of_decomp _ 512 _ (otherL_decomp_of hAint) Z s hs hcomp id hsupp]
  by_cases h : J' = J
  · subst h; simp [map_ofNat]; ring
  · have : ¬ lb J' = lb J := fun e => h (hb.1 e)
    simp [h, this]

include hc8 hcodeT hcardT in
/-- **Table 17, `𝒜_R` at `M̂_{f'}`**: through `conj(V₀) E_g` the label is kept. -/
theorem otherL_induced_ZX (t : NativeSourceUnit period phasePeriod) (g : Fin 4) (J J' : Fin T.split.blockCount)
    (u w : Fin 8) :
    ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandL D DL DR C t .right) (codeStrandL D DL DR C t .right)
        ((u, w), J') (J, p) * toC (ZX g p.1 p.2) = if J' = J then toC (ZX g u w) else 0 := by
  rw [ZX_eq]
  exact induced_keep _ (atomLabel_bijective T.codeAtoms hcodeT hcardT) _ _ (aOf_source D DR C hc8 t).1
    (fun f K J x => otherL_route_entry D DL DR C hc8 hcodeT hcardT t f x K J) _ _ (sOf_ZX g) (comp_ZX g) (supp_ZX_oth g) J J' u w

include hc8 hcodeT hcardT in
/-- **Table 17, `𝒜_R` at `N_L`**: through `E_g` the label is kept. -/
theorem otherL_induced_Fg (t : NativeSourceUnit period phasePeriod) (g : Fin 4) (J J' : Fin T.split.blockCount)
    (u w : Fin 8) :
    ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandL D DL DR C t .right) (codeStrandL D DL DR C t .right)
        ((u, w), J') (J, p) * toC (Fg g p.1 p.2) = if J' = J then toC (Fg g u w) else 0 := by
  rw [Fg_eqZ]
  exact induced_keep _ (atomLabel_bijective T.codeAtoms hcodeT hcardT) _ _ (aOf_source D DR C hc8 t).1
    (fun f K J x => otherL_route_entry D DL DR C hc8 hcodeT hcardT t f x K J) _ _ (sOf_ZE g) (comp_ZE g) (supp_ZE_oth g) J J' u w

include hc8 hcodeL hcardL in
/-- **Table 17, `𝒜_L` at `M̂_f`**: through `conj(V₀) E_g` the label is kept. -/
theorem otherR_induced_ZX (t : NativeSourceUnit period phasePeriod) (g : Fin 4) (J J' : Fin L.split.blockCount)
    (u w : Fin 8) :
    ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandR D DL DR C t .left) (codeStrandR D DL DR C t .left)
        ((u, w), J') (J, p) * toC (ZX g p.1 p.2) = if J' = J then toC (ZX g u w) else 0 := by
  rw [ZX_eq]
  exact induced_keep _ (atomLabel_bijective L.codeAtoms hcodeL hcardL) _ _ (aOf_source D DR C hc8 t).2
    (fun f K J x => otherR_route_entry D DL DR C hc8 hcodeL hcardL t f x K J) _ _ (sOf_ZX g) (comp_ZX g) (supp_ZX_oth g) J J' u w

include hc8 hcodeL hcardL in
/-- **Table 17, `𝒜_L` at `N_R`**: through `E_g` the label is kept. -/
theorem otherR_induced_Fg (t : NativeSourceUnit period phasePeriod) (g : Fin 4) (J J' : Fin L.split.blockCount)
    (u w : Fin 8) :
    ∑ p : Fin 8 × Fin 8, mixedProbePassage (codeStrandR D DL DR C t .left) (codeStrandR D DL DR C t .left)
        ((u, w), J') (J, p) * toC (Fg g p.1 p.2) = if J' = J then toC (Fg g u w) else 0 := by
  rw [Fg_eqZ]
  exact induced_keep _ (atomLabel_bijective L.codeAtoms hcodeL hcardL) _ _ (aOf_source D DR C hc8 t).2
    (fun f K J x => otherR_route_entry D DL DR C hc8 hcodeL hcardL t f x K J) _ _ (sOf_ZE g) (comp_ZE g) (supp_ZE_oth g) J J' u w

end Route

end SymPlGH.Paper.RouteC8
