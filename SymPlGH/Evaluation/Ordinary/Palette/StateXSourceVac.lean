module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXPsiRange
public import SymPlGH.Evaluation.Ordinary.ClassDoubleCross

@[expose] public section

attribute [local simp] Function.swap

/-!
# The four-cycle blocks are real on the vacuum

For `i ~_F j`, `p_(ij) = conj(p_(ij)) = p_(ji)`: `R` and `R^*` agree on `N ⊗ A` by the neutral monodromy, the
block of `R^*` is `conj(p_(ij))` by the symmetry of the four-cycle matrix, and both projections lie in the image of
the real projection `P_0`; with `c := c_X` on `N`, `M_(ij) = ω_(ij) p_(ij)` (Lemma 17.20), in the form used by the
source relations.

* The double crossing `R²` is a scalar on every `P_a ⊗ P_b` of the code (`doubleCross_mul_kron_atoms_of_lift`); on
  `P_0 ⊗ P_b` the scalar is one, `R²` fixing every vector constant on the first strand. So `R² (P_0 ⊗ 1) = P_0 ⊗ 1`
  (`fourCycle_sq_vac`), the trivial double passage of the vacuum through the strand.
* `R` is unitary and the four-cycle matrix is symmetric, so `R (P_0 ⊗ 1) = R* (P_0 ⊗ 1)` and the block `(y, x)` of
  `R*` is the block `(x, y)` of `R` (`star_fourCycle`): `p_xy P_0 = p_yx P_0` (`fourBlock_swap_vac`).
* The blocks of the crossing of the strand past `X` have the four-cycle block as initial projection,
  `M_yx p_yx = M_yx` (`cross_mul_fourBlock`, Lemma 17.7), and as final projection on the vacuum
  (`hblock_vacuum_atom`). With the realness of the blocks this gives the three block conditions on the vacuum
  for the source relations on `X̄` and for the left action (`hblockR_false_vac`, `hblockL_true_vac`,
  `hblockL_false_vac`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Evaluation.Parity
open scoped BigOperators Matrix Kronecker

section Host

variable {n : ℕ} (D : TriangleData n)

/-- **The block of `R*` is the transposed block of `R`**: `conj R((a, x), (y, e)) = p_xy(e, a)`. -/
theorem star_fourCycle (y x e a : Fin n) : star (fourCycle D (a, x) (y, e)) = fourBlock D x y e a := by
  simp only [fourBlock, fourCycle, star_div₀, star_mul', star_star, star_natCast]
  rw [D.symmetric a y, D.symmetric x e, D.symmetric a x, D.symmetric y e]
  ring

/-- The entries of a map of the pair after `Q ⊗ 1`. -/
theorem pair_mul_kron_one_apply (T : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (y e a' x : Fin n) :
    (T * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) (y, e) (a', x) = ∑ a, T (y, e) (a, x) * Q a a' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single x (fun b _ hb => by rw [kroneckerMap_apply, one_apply_ne hb, mul_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ x) h)]
  rw [kroneckerMap_apply, one_apply_eq, mul_one]

/-- **A trivial double passage makes the blocks real on its range**: if `R² (Q ⊗ 1) = Q ⊗ 1`, then
`p_xy Q = p_yx Q`. -/
theorem fourBlock_swap_of_sq (Q : Matrix (Fin n) (Fin n) ℂ)
    (h2 : fourCycle D * fourCycle D * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
    (y x : Fin n) : fourBlock D x y * Q = fourBlock D y x * Q := by
  have hR : fourCycle D * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (fourCycle D)ᴴ * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    have e : (fourCycle D)ᴴ * (fourCycle D * fourCycle D * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) =
        fourCycle D * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      rw [Matrix.mul_assoc (fourCycle D) (fourCycle D), ← Matrix.mul_assoc (fourCycle D)ᴴ (fourCycle D),
        fourCycle_unitary, Matrix.one_mul]
    rw [← e, h2]
  ext e a'
  have h := congrFun (congrFun hR (y, e)) (a', x)
  rw [pair_mul_kron_one_apply, pair_mul_kron_one_apply] at h
  simp only [conjTranspose_apply, star_fourCycle] at h
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact h.symm

/-- `Σ_a U(l, a) Ū(x, a) v_xy(a) = [l = y]`: the conjugate source cancels the conjugate block vector. -/
theorem source_fourVec_conj (l y x : Fin n) :
    ∑ a, sourceMat D l a * star (sourceMat D x a) * fourVec D x y a = if l = y then 1 else 0 := by
  have hn := D.n_ne_zero
  have key : ∀ a, sourceMat D l a * star (sourceMat D x a) * fourVec D x y a =
      (D.scale⁻¹ * star D.scale⁻¹) * (D.H l a * star (D.H y a)) := by
    intro a
    simp only [sourceMat, Matrix.smul_apply, smul_eq_mul, fourVec, star_mul']
    have hu := D.entry_unit x a
    rw [D.symmetric a y]
    calc D.scale⁻¹ * D.H l a * (star D.scale⁻¹ * star (D.H x a)) * (D.H x a * star (D.H y a))
        = (D.scale⁻¹ * star D.scale⁻¹) * (D.H l a * star (D.H y a)) * (D.H x a * star (D.H x a)) := by ring
      _ = _ := by rw [hu, mul_one]
  rw [Finset.sum_congr rfl fun a _ => key a, ← Finset.mul_sum, H_rows' D l y, scale_inv_mul_star]
  split_ifs
  · exact inv_mul_cancel₀ hn
  · exact mul_zero _

/-- **The conjugate of the left action of the odd strand by the source after the inverse passage is diagonal**
(Section 17): if `p_xy M_yx* Q = M_yx* Q` (the block with the strands exchanged, `conj p_yx`), the entry
`(l, (y, b))` of `U λ (1 ⊗ U*) C* (1 ⊗ Q)` vanishes for `l ≠ y`. -/
theorem sourceLeftU_offDiag (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (hblock : ∀ y x, fourBlock D x y * (oddPassBlock C y x)ᴴ * Q = (oddPassBlock C y x)ᴴ * Q) (l y b : Fin n)
    (hly : l ≠ y) :
    (sourceMat D * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (sourceMat D)ᴴ) * Cᴴ *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q)) l (y, b) = 0 := by
  have h := sourceLeft_apply (sourceMat D)ᴴ C Q l y b
  rw [conjTranspose_conjTranspose] at h
  rw [h]
  refine Finset.sum_eq_zero fun x _ => ?_
  have hb : ∀ a, ((oddPassBlock C y x)ᴴ * Q) a b =
      ∑ f, fourVec D x y a * (star (fourVec D x y f) / n * ((oddPassBlock C y x)ᴴ * Q) f b) := by
    intro a
    conv_lhs => rw [← hblock y x, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [fourBlock_apply]
    ring
  have hz := source_fourVec_conj D l y x
  rw [ite_eq_right hly] at hz
  have hV : ∀ a, star ((sourceMat D)ᴴ a l) * (sourceMat D)ᴴ a x =
      sourceMat D l a * star (sourceMat D x a) := fun a => by
    rw [conjTranspose_apply, conjTranspose_apply, star_star]
  calc ∑ a, star ((sourceMat D)ᴴ a l) * (sourceMat D)ᴴ a x * ((oddPassBlock C y x)ᴴ * Q) a b
      = ∑ a, ∑ f, sourceMat D l a * star (sourceMat D x a) * fourVec D x y a *
          (star (fourVec D x y f) / n * ((oddPassBlock C y x)ᴴ * Q) f b) :=
        Finset.sum_congr rfl fun a _ => by
          rw [hV, hb a, Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ => by ring
    _ = ∑ f, (∑ a, sourceMat D l a * star (sourceMat D x a) * fourVec D x y a) *
          (star (fourVec D x y f) / n * ((oddPassBlock C y x)ᴴ * Q) f b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ => by rw [Finset.sum_mul]
    _ = 0 := by rw [hz]; simp

/-- **The vacuum conditions of the source relations from the two projections of the blocks**: for blocks `M` with
initial projection `p` (`M p = M`) and final projection on the range of `Q` (`p M Q = M Q`), commuting with `Q`, and
with `p` commuting with `Q` and real on its range (`p' Q = p Q` for the block `p'` with the strands exchanged),
`p M* Q = M* Q`, `p' M* Q = M* Q` and `p' M Q = M Q`. -/
theorem vac_conditions (M p p' Q : Matrix (Fin n) (Fin n) ℂ) (hQ : Q * Q = Q) (hQh : Qᴴ = Q) (hp : pᴴ = p)
    (hpp : p * p = p) (hdom : M * p = M) (hran : p * M * Q = M * Q) (hMQ : M * Q = Q * M) (hpQ : p * Q = Q * p)
    (hreal : p' * Q = p * Q) :
    p * Mᴴ * Q = Mᴴ * Q ∧ p' * Mᴴ * Q = Mᴴ * Q ∧ p' * M * Q = M * Q := by
  have hMHQ : Mᴴ * Q = Q * Mᴴ := by
    have e := congrArg conjTranspose hMQ
    rw [conjTranspose_mul, conjTranspose_mul, hQh] at e
    exact e.symm
  -- `M* Q = (M Q)* = p (M Q)*`
  have hMp : M * Q = M * Q * p := by
    conv_rhs => rw [Matrix.mul_assoc, ← hpQ, ← Matrix.mul_assoc, hdom]
  have h1 : Mᴴ * Q = p * (Mᴴ * Q) := by
    have e := congrArg conjTranspose hMp
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hQh, hp, ← hMHQ] at e
    exact e
  have hppQ : p' * (p * Q) = p * Q := by
    rw [← Matrix.mul_assoc]
    calc p' * p * Q = p' * Q * p := by rw [Matrix.mul_assoc, hpQ, ← Matrix.mul_assoc]
      _ = p * Q * p := by rw [hreal]
      _ = p * Q := by rw [Matrix.mul_assoc, ← hpQ, ← Matrix.mul_assoc, hpp]
  have hQMH : Mᴴ * Q = Q * (Mᴴ * Q) := by rw [← Matrix.mul_assoc, ← hMHQ, Matrix.mul_assoc, hQ]
  have hQM : M * Q = Q * (M * Q) := by rw [← Matrix.mul_assoc, ← hMQ, Matrix.mul_assoc, hQ]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← h1]
  · rw [Matrix.mul_assoc, h1, hQMH, ← Matrix.mul_assoc p, ← Matrix.mul_assoc p', hppQ, Matrix.mul_assoc,
      ← hQMH, ← h1]
  · have h2 : M * Q = p * (M * Q) := by rw [← Matrix.mul_assoc, hran]
    rw [Matrix.mul_assoc, h2, hQM, ← Matrix.mul_assoc p, ← Matrix.mul_assoc p', hppQ, Matrix.mul_assoc,
      ← hQM, ← h2]

end Host

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The double passage of the vacuum through the strand is trivial** (Lemma 17.20):
`R² (P_0 ⊗ 1) = P_0 ⊗ 1`. On `P_0 ⊗ P_b` the double crossing is a scalar (`doubleCross_mul_kron_atoms_of_lift`),
and it fixes the nonzero vectors `η ⊗ w`, `w` in the range of `P_b`. -/
theorem fourCycle_sq_vac :
    fourCycle P.tri * fourCycle P.tri * (P.atoms.P P.atoms.vac ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) =
      P.atoms.P P.atoms.vac ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ) := by
  set N := P.atoms.P P.atoms.vac
  have each : ∀ b, fourCycle P.tri * fourCycle P.tri * (N ⊗ₖ P.atoms.P b) = N ⊗ₖ P.atoms.P b := by
    intro b
    obtain ⟨z, hz⟩ := doubleCross_mul_kron_atoms_of_lift L P.hdiag P.scale P.frt P.code P.atoms.vac b
    obtain ⟨i, hi⟩ : ∃ i, P.atoms.P b i i ≠ 0 := by
      by_contra hcon
      simp only [not_exists, ne_eq, not_not] at hcon
      have ht := P.atoms.rank b
      simp only [Matrix.trace, Matrix.diag, hcon, Finset.sum_const_zero] at ht
      exact (Nat.cast_ne_zero.mpr P.atoms.d_pos.ne') ht.symm
    let u : Fin L.order × Fin L.order → ℂ := fun p => P.atoms.P b p.2 i
    have hu : (N ⊗ₖ P.atoms.P b) *ᵥ u = u := by
      funext ⟨p₁, p₂⟩
      have h1 := congrFun P.atoms.unit p₁
      have h2 := congrFun (congrFun (P.atoms.idem b) p₂) i
      simp only [mulVec, dotProduct, mul_one] at h1
      rw [Matrix.mul_apply] at h2
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, u]
      calc ∑ x, ∑ y, N p₁ x * P.atoms.P b p₂ y * P.atoms.P b y i
          = (∑ x, N p₁ x) * ∑ y, P.atoms.P b p₂ y * P.atoms.P b y i := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
        _ = P.atoms.P b p₂ i := by rw [h1, h2, one_mul]
    have hR : (fourCycle P.tri * fourCycle P.tri) *ᵥ u = u := four_sq_mulVec_constLeft P.tri (fun k => P.atoms.P b k i)
    have hzu : z • u = u := by
      calc z • u = (z • (N ⊗ₖ P.atoms.P b)) *ᵥ u := by rw [Matrix.smul_mulVec, hu]
        _ = (fourCycle P.tri * fourCycle P.tri) *ᵥ ((N ⊗ₖ P.atoms.P b) *ᵥ u) := by
            rw [← hz, Matrix.mulVec_mulVec]
        _ = u := by rw [hu, hR]
    have hz1 : z = 1 := by
      have e := congrFun hzu (i, i)
      simp only [Pi.smul_apply, smul_eq_mul, u] at e
      have e' : (z - 1) * P.atoms.P b i i = 0 := by rw [sub_mul, e, one_mul, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_right hi)
    rw [hz, hz1, one_smul]
  have hsum : N ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ) = ∑ b, N ⊗ₖ P.atoms.P b := by
    rw [← P.atoms.total]
    ext ⟨a, b⟩ ⟨c, e⟩
    simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [hsum, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun b _ => each b

/-- **The four-cycle blocks are real on the vacuum** (Lemma 17.20):
`p_xy P_0 = p_yx P_0`. -/
theorem fourBlock_swap_vac (y x : Fin L.order) :
    fourBlock P.tri x y * P.atoms.P P.atoms.vac = fourBlock P.tri y x * P.atoms.P P.atoms.vac :=
  fourBlock_swap_of_sq P.tri _ (fourCycle_sq_vac P) y x

/-- **The four-cycle block is the initial projection of the block of the crossing past `X`** (Lemma 17.7):
`M_yx p_yx = M_yx`. -/
theorem cross_mul_fourBlock (y x : Fin L.order) :
    oddPassBlock (crossClassX P words true) y x * fourBlock P.tri y x =
      oddPassBlock (crossClassX P words true) y x := by
  let Ss := strandProbe P.tri 1 (Matrix.mul_one 1) conjTranspose_one
    (fun y x => by rw [Matrix.mul_one, Matrix.one_mul])
  have hJ : OddChart (oddChartOf P true) := probeRefChart_oddChart L P.hdiag P.live₀
  rw [crossClassX_odd P words Ss rfl true y x]
  have h := Ss.odd_mul_M hJ y x x
  rw [ite_eq_left rfl] at h
  exact h

variable {words}

/-- The block conditions on the vacuum. -/
theorem vac_conditions_cross (Q₀ : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even))
      (Word.letter (some CompiledLetter.even))) (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) (y x : Fin L.order) :
    fourBlock P.tri y x * (oddPassBlock (crossClassX P words true) y x)ᴴ * hostA P words Q₀ =
        (oddPassBlock (crossClassX P words true) y x)ᴴ * hostA P words Q₀ ∧
      fourBlock P.tri x y * (oddPassBlock (crossClassX P words true) y x)ᴴ * hostA P words Q₀ =
        (oddPassBlock (crossClassX P words true) y x)ᴴ * hostA P words Q₀ ∧
      fourBlock P.tri x y * oddPassBlock (crossClassX P words true) y x * hostA P words Q₀ =
        oddPassBlock (crossClassX P words true) y x * hostA P words Q₀ := by
  have hran := hblock_vacuum_atom P Q₀ hQ y x
  rw [hQ] at hran ⊢
  exact vac_conditions _ _ _ _ (P.atoms.idem _) (P.atoms.herm _) (fourBlock_conjTranspose P.tri y x)
    (by rw [fourBlock_mul]; simp) (cross_mul_fourBlock P words y x) hran (cross_vac_comm P words y x)
    (fourBlock_vac_comm P y x) (fourBlock_swap_vac P y x)

/-- **The block condition of the source relation on `X̄` on the vacuum**: `p_yx M̄_yx P_0 = M̄_yx P_0` for the
blocks `M̄_yx = M_yx*` of the crossing past `X̄`. -/
theorem hblockR_false_vac (Q₀ : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even))
      (Word.letter (some CompiledLetter.even))) (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) (y x : Fin L.order) :
    fourBlock P.tri y x * oddPassBlock (crossClassX P words false) y x * hostA P words Q₀ =
      oddPassBlock (crossClassX P words false) y x * hostA P words Q₀ := by
  rw [crossClassX_false_eq]
  exact (vac_conditions_cross P Q₀ hQ y x).1

/-- **The block condition of the source relation for the left action on `X` on the vacuum**:
`p_xy M_yx* P_0 = M_yx* P_0`. -/
theorem hblockL_true_vac (Q₀ : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even))
      (Word.letter (some CompiledLetter.even))) (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) (y x : Fin L.order) :
    fourBlock P.tri x y * (oddPassBlock (crossClassX P words true) y x)ᴴ * hostA P words Q₀ =
      (oddPassBlock (crossClassX P words true) y x)ᴴ * hostA P words Q₀ :=
  (vac_conditions_cross P Q₀ hQ y x).2.1

/-- **The block condition of the source relation for the left action on `X̄` on the vacuum**:
`p_xy M̄_yx* P_0 = M̄_yx* P_0`. -/
theorem hblockL_false_vac (Q₀ : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even))
      (Word.letter (some CompiledLetter.even))) (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) (y x : Fin L.order) :
    fourBlock P.tri x y * (oddPassBlock (crossClassX P words false) y x)ᴴ * hostA P words Q₀ =
      (oddPassBlock (crossClassX P words false) y x)ᴴ * hostA P words Q₀ := by
  rw [crossClassX_false_eq, conjTranspose_conjTranspose]
  exact (vac_conditions_cross P Q₀ hQ y x).2.2

end SymPlGH.Evaluation.Ordinary.Palette
