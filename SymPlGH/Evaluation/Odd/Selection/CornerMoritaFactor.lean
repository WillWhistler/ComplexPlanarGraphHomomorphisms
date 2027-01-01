module

public import SymPlGH.Evaluation.Odd.Selection.CornerMorita
public import SymPlGH.Core.AdjointCompatibleSplitRepresentation

/-!
# The selected pieces are Morita equivalences beyond one column (Lemma 15.17)

See Lemma 15.17.

At one column (CornerMorita.lean) the algebra `C` of the matching cut is all of `End(S)`. In
general `C ⊆ End(S)` is the sum of the endomorphism algebras of the columns (Lemma 15.17), and its centre
may be larger than the scalars (Lemma 15.17). The statements of Lemma 15.17 hold in the
corner `C_a = p_a C p_a`, which plays `End_R(S_a)`:

* `starSubalgebra_doubleCommutant`: the double commutant theorem for a star subalgebra of matrices;
* `MatchingCutAlgebra.cornerCommutant_eq_sum_loops'`, `MatchingCutAlgebra.commutes_iff_mem_loops`: the
  commutant of the vacuum in the corner, the commutant of the right action of `T_a` on `S_a`, is
  exactly `L_a = ⊕_g L_(ag)`;
* `MatchingCutAlgebra.loops_doubleCommutant`: on `S_a = p_a S` the commutant of the commutant of `L_a`
  is `L_a`, the double commutant through which `T_a` maps onto `End_(L_a)(S_a)^op`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.CopyPartition
open scoped BigOperators Kronecker

section DoubleCommutant

variable {I : Type} [Fintype I] [DecidableEq I]

/-- **The double commutant theorem for a star subalgebra of matrices.** -/
theorem starSubalgebra_doubleCommutant (S : StarSubalgebra ℂ (Matrix I I ℂ)) (y : Matrix I I ℂ)
    (hy : ∀ x : Matrix I I ℂ, (∀ b ∈ S, x * b = b * x) → y * x = x * y) : y ∈ S := by
  let includeS : S →ₐ[ℂ] Matrix I I ℂ := S.toSubalgebra.val
  obtain ⟨k, d, nonzero, chart, stars⟩ :=
    adjointClosedMatrixRepresentation_compatibleSplit includeS Subtype.val_injective
      (fun X => ⟨star X, rfl⟩)
  let rho := includeS.comp chart.symm.toAlgHom
  have d_pos (a : Fin k) : 0 < d a := Nat.pos_of_ne_zero (nonzero a).out
  have starLaw (X : SplitMatrixProduct d) : rho (fun a => (X a)ᴴ) = (rho X)ᴴ := by
    let Y := chart.symm X
    have ar : chart (star Y) = fun a => (X a)ᴴ := by
      funext a
      rw [stars Y (star Y) rfl a]
      change (chart (chart.symm X) a)ᴴ = _
      rw [chart.apply_symm_apply]
    rw [← ar]
    change includeS (chart.symm (chart (star Y))) = (includeS Y)ᴴ
    rw [chart.symm_apply_apply]
    rfl
  have inj : Function.Injective rho := Subtype.val_injective.comp chart.symm.injective
  obtain ⟨m, W, hm, iso, coiso, split⟩ := exists_splitBlockUnitaryCoordinates d rho starLaw d_pos inj
  have surj : ∀ b ∈ S, ∃ X, rho X = b := fun b hb => ⟨chart ⟨b, hb⟩, by
    change includeS (chart.symm (chart ⟨b, hb⟩)) = b
    rw [chart.symm_apply_apply]; rfl⟩
  have inB' : ∀ c (M : Matrix (Fin (m c)) (Fin (m c)) ℂ) (b : Matrix I I ℂ), b ∈ S →
      (W * multBlock d m c M * Wᴴ) * b = b * (W * multBlock d m c M * Wᴴ) := by
    intro c M b hb
    obtain ⟨X, rfl⟩ := surj b hb
    rw [split X]
    have comm : multBlock d m c M *
        blockDiagonal' (fun a => X a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) =
        blockDiagonal' (fun a => X a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) *
          multBlock d m c M := by
      rw [multBlock, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
      congr 1
      funext a
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_one, Matrix.one_mul]
    calc W * multBlock d m c M * Wᴴ *
          (W * blockDiagonal' (fun a => X a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) * Wᴴ)
        = W * (multBlock d m c M * (Wᴴ * W) *
            blockDiagonal' (fun a => X a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ))) * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W * (blockDiagonal' (fun a => X a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) * (Wᴴ * W) *
            multBlock d m c M) * Wᴴ := by rw [iso, Matrix.mul_one, Matrix.mul_one, comm]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hy' : ∀ c (M : Matrix (Fin (m c)) (Fin (m c)) ℂ),
      (Wᴴ * y * W) * multBlock d m c M = multBlock d m c M * (Wᴴ * y * W) := by
    intro c M
    have e := hy _ (inB' c M)
    have e2 := congrArg (fun Z => Wᴴ * Z * W) e
    simp only [Matrix.mul_assoc] at e2
    simp only [← Matrix.mul_assoc Wᴴ W, iso, Matrix.one_mul] at e2
    simp only [Matrix.mul_assoc]
    simpa only [← Matrix.mul_assoc, iso, Matrix.one_mul, Matrix.mul_one] using e2
  obtain ⟨Y, hY⟩ := eq_blockDiagonal_of_commute hm _ hy'
  have hyY : y = rho Y := by
    rw [split Y, ← hY]
    simp only [← Matrix.mul_assoc, coiso, Matrix.one_mul]
    rw [Matrix.mul_assoc, coiso, Matrix.mul_one]
  rw [hyY]
  exact (chart.symm Y).2

/-- The double commutant through a chart `φ : M_n ≅ C`: an element of `C` commuting with every
element of `C` that commutes with `B` lies in `B`. -/
theorem doubleCommutant_of_chart {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →+* Matrix I I ℂ)
    (φsmul : ∀ (c : ℂ) M, φ (c • M) = c • φ M) (φstar : ∀ M, φ Mᴴ = (φ M)ᴴ)
    (inj : Function.Injective φ) (C B : StarSubalgebra ℂ (Matrix I I ℂ))
    (surjC : ∀ x ∈ C, ∃ M, φ M = x) (memC : ∀ M, φ M ∈ C) (hBC : B ≤ C) (y : Matrix I I ℂ) (hyC : y ∈ C)
    (hy : ∀ x ∈ C, (∀ b ∈ B, x * b = b * x) → y * x = x * y) : y ∈ B := by
  let Bt : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {M | φ M ∈ B}
      mul_mem' := fun {a b} ha hb => by
        change φ (a * b) ∈ B; rw [map_mul]; exact B.mul_mem ha hb
      add_mem' := fun {a b} ha hb => by
        change φ (a + b) ∈ B; rw [map_add]; exact B.add_mem ha hb
      algebraMap_mem' := fun c => by
        change φ (algebraMap ℂ _ c) ∈ B
        rw [Algebra.algebraMap_eq_smul_one, φsmul, map_one, ← Algebra.algebraMap_eq_smul_one]
        exact B.algebraMap_mem c
      star_mem' := fun {a} ha => by
        change φ (star a) ∈ B
        change φ aᴴ ∈ B
        rw [φstar]; exact star_mem ha }
  obtain ⟨Y, rfl⟩ := surjC y hyC
  have hY : Y ∈ Bt := by
    apply starSubalgebra_doubleCommutant Bt Y
    intro X hX
    apply inj
    rw [map_mul, map_mul]
    apply hy (φ X)
    · exact memC X
    · intro b hb
      obtain ⟨Xb, rfl⟩ := surjC b (hBC hb)
      rw [← map_mul, ← map_mul, hX Xb hb]
  exact hY

end DoubleCommutant

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

theorem mul_mem_C {a b : Matrix A.ι A.ι ℂ} (ha : a ∈ A.C) (hb : b ∈ A.C) : a * b ∈ A.C := by
  rw [← A.sum_gradeProj ha, ← A.sum_gradeProj hb, Finset.sum_mul_sum]
  exact Submodule.sum_mem _ fun g _ => Submodule.sum_mem _ fun h _ =>
    A.part_le_C (g + h) (A.mul_mem (A.gradeProj_mem g a) (A.gradeProj_mem h b))

theorem star_mem_C {a : Matrix A.ι A.ι ℂ} (ha : a ∈ A.C) : aᴴ ∈ A.C := by
  rw [← A.sum_gradeProj ha, conjTranspose_sum]
  exact Submodule.sum_mem _ fun g _ => A.part_le_C (-g) (A.star_mem (A.gradeProj_mem g a))

/-- **The algebra `C` of the matching cut** as a star subalgebra of the matrices. -/
def cAlgebra : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ) where
  carrier := A.C
  mul_mem' := A.mul_mem_C
  one_mem' := A.part_le_C 0 A.one_mem
  add_mem' := A.C.add_mem
  zero_mem' := A.C.zero_mem
  algebraMap_mem' t := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact A.C.smul_mem t (A.part_le_C 0 A.one_mem)
  star_mem' := A.star_mem_C

variable {A}

/-- **The commutant of the vacuum in a corner is the sum of the loops** (Lemma 15.17): an element
of `p_a C p_a` commuting with `B` is the sum of its grade components, each in `L_(ag)`. -/
theorem cornerCommutant_eq_sum_loops' (a : Fin A.vacuumChart.r) {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.C) (corner : A.blockUnit a * x * A.blockUnit a = x) (comm : A.Commutes x) :
    (∀ g, A.gradeProj g x ∈ A.loop a g) ∧ ∑ g, A.gradeProj g x = x := by
  refine ⟨fun g => ⟨A.gradeProj_mem g x, ?_, fun c hc => ?_⟩, A.sum_gradeProj hx⟩
  · rw [← A.gradeProj_bimodule g (A.blockUnit_mem a) (A.blockUnit_mem a) hx, corner]
  · have r := A.gradeProj_bimodule g A.one_mem hc hx
    have l := A.gradeProj_bimodule g hc A.one_mem hx
    simp only [Matrix.one_mul] at r
    simp only [Matrix.mul_one] at l
    rw [← r, ← l, comm c hc]

/-- The loops of a block lie in `C`, in the corner of the block, and commute with the vacuum. -/
theorem mem_loops_corner (a : Fin A.vacuumChart.r) {x : Matrix A.ι A.ι ℂ} (hx : x ∈ ⨆ g, A.loop a g) :
    x ∈ A.C ∧ A.blockUnit a * x * A.blockUnit a = x ∧ A.Commutes x := by
  refine Submodule.iSup_induction (fun g => A.loop a g)
    (motive := fun x => x ∈ A.C ∧ A.blockUnit a * x * A.blockUnit a = x ∧ A.Commutes x) hx ?_ ?_ ?_
  · exact fun g x hx => ⟨A.part_le_C g hx.1, hx.2.1, hx.2.2⟩
  · exact ⟨A.C.zero_mem, by rw [Matrix.mul_zero, Matrix.zero_mul], fun c _ => by
      rw [Matrix.zero_mul, Matrix.mul_zero]⟩
  · intro x y hx hy
    exact ⟨A.C.add_mem hx.1 hy.1, by rw [mul_add, add_mul, hx.2.1, hy.2.1], fun c hc => by
      rw [add_mul, mul_add, hx.2.2 c hc, hy.2.2 c hc]⟩

/-- **The commutant of the vacuum in a corner is exactly the loops** (Lemma 15.17): an
element of the corner `p_a C p_a` commutes with the vacuum exactly when it lies in
`L_a = ⊕_g L_(ag)`. In the matching-cut model the corner `p_a C p_a` is `C_a = End_R(S_a)`, and the
vacuum acting on the left is the right action of `T_a` converted by the passage. -/
theorem commutes_iff_mem_loops (a : Fin A.vacuumChart.r) {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.C)
    (corner : A.blockUnit a * x * A.blockUnit a = x) : A.Commutes x ↔ x ∈ ⨆ g, A.loop a g := by
  refine ⟨fun comm => ?_, fun h => (mem_loops_corner a h).2.2⟩
  obtain ⟨loops, sum⟩ := cornerCommutant_eq_sum_loops' a hx corner comm
  rw [← sum]
  exact Submodule.sum_mem _ fun g _ => (le_iSup (fun g => A.loop a g) g) (loops g)

/-- **The double commutant of the loops** (Lemma 15.17): on the range `S_a = p_a S` of the block unit, an operator
commuting with every operator that commutes with the loops `L_a` lies in `L_a`. So `L_a` is the commutant on `S_a` of
its own commutant `T_a`. -/
theorem loops_doubleCommutant (a : Fin A.vacuumChart.r) {y : Matrix A.ι A.ι ℂ}
    (corner : A.blockUnit a * y * A.blockUnit a = y)
    (comm : ∀ x : Matrix A.ι A.ι ℂ, A.blockUnit a * x * A.blockUnit a = x →
      (∀ l ∈ ⨆ g, A.loop a g, x * l = l * x) → y * x = x * y) :
    y ∈ ⨆ g, A.loop a g := by
  set p := A.blockUnit a with hp
  have pp : p * p = p := A.blockUnit_idem a
  have ph : pᴴ = p := A.blockUnit_herm a
  -- the loops are the elements of `C` in the corner commuting with the vacuum
  let Lset : Set (Matrix A.ι A.ι ℂ) := {x | x ∈ A.C ∧ p * x * p = x ∧ A.Commutes x}
  have left : ∀ {x}, x ∈ Lset → p * x = x := fun {x} hx => by
    rw [← hx.2.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pp]
  have right : ∀ {x}, x ∈ Lset → x * p = x := fun {x} hx => by
    rw [← hx.2.1, Matrix.mul_assoc, pp]
  have one_sub_mul : ∀ {x}, x ∈ Lset → (1 - p) * x = 0 := fun hx => by
    rw [Matrix.sub_mul, Matrix.one_mul, left hx, sub_self]
  have mul_one_sub : ∀ {x}, x ∈ Lset → x * (1 - p) = 0 := fun hx => by
    rw [Matrix.mul_sub, Matrix.mul_one, right hx, sub_self]
  have q_idem : (1 - p) * (1 - p) = 1 - p := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, pp, sub_self, sub_zero]
  have zeroL : (0 : Matrix A.ι A.ι ℂ) ∈ Lset :=
    ⟨A.C.zero_mem, by rw [Matrix.mul_zero, Matrix.zero_mul], fun c _ => by
      rw [Matrix.zero_mul, Matrix.mul_zero]⟩
  have pL : p ∈ Lset := ⟨A.part_le_C 0 (A.blockUnit_mem a), by rw [pp, pp], commutes_blockUnit a⟩
  have Lmul : ∀ {x x'}, x ∈ Lset → x' ∈ Lset → x * x' ∈ Lset := fun {x x'} hx hx' =>
    ⟨A.mul_mem_C hx.1 hx'.1, by rw [← Matrix.mul_assoc p x x', left hx, Matrix.mul_assoc, right hx'],
      hx.2.2.mul hx'.2.2⟩
  have Ladd : ∀ {x x'}, x ∈ Lset → x' ∈ Lset → x + x' ∈ Lset := fun {x x'} hx hx' =>
    ⟨A.C.add_mem hx.1 hx'.1, by rw [mul_add, add_mul, hx.2.1, hx'.2.1], fun c hc => by
      rw [add_mul, mul_add, hx.2.2 c hc, hx'.2.2 c hc]⟩
  have Lsmul : ∀ (t : ℂ) {x}, x ∈ Lset → t • x ∈ Lset := fun t {x} hx =>
    ⟨A.C.smul_mem t hx.1, by rw [Matrix.mul_smul, Matrix.smul_mul, hx.2.1], hx.2.2.smul t⟩
  have Lstar : ∀ {x}, x ∈ Lset → xᴴ ∈ Lset := fun {x} hx =>
    ⟨A.star_mem_C hx.1, by
      have h := congrArg conjTranspose hx.2.1
      simpa only [conjTranspose_mul, ph, Matrix.mul_assoc] using h, hx.2.2.star⟩
  have sum_one : p + (1 - p) = 1 := add_sub_cancel p 1
  -- the loops with the complement of the corner: a unital star algebra of matrices
  let S : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ) :=
    { carrier := {z | ∃ x ∈ Lset, ∃ t : ℂ, z = x + t • (1 - p)}
      mul_mem' := by
        rintro _ _ ⟨x, hx, t, rfl⟩ ⟨x', hx', t', rfl⟩
        refine ⟨x * x', Lmul hx hx', t * t', ?_⟩
        rw [add_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
          one_sub_mul hx', mul_one_sub hx, q_idem, smul_zero, smul_zero, smul_smul, zero_add, add_zero]
      one_mem' := ⟨p, pL, 1, by rw [one_smul, sum_one]⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, t, rfl⟩ ⟨x', hx', t', rfl⟩
        refine ⟨x + x', Ladd hx hx', t + t', ?_⟩
        rw [add_smul]
        abel
      zero_mem' := ⟨0, zeroL, 0, by rw [zero_smul, add_zero]⟩
      algebraMap_mem' := fun t => ⟨t • p, Lsmul t pL, t, by
        rw [Algebra.algebraMap_eq_smul_one, ← smul_add, sum_one]⟩
      star_mem' := by
        rintro _ ⟨x, hx, t, rfl⟩
        refine ⟨xᴴ, Lstar hx, star t, ?_⟩
        change (x + t • (1 - p))ᴴ = _
        rw [conjTranspose_add, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, ph] }
  have hyS : y ∈ S := by
    apply starSubalgebra_doubleCommutant S y
    intro X hX
    have hXq : X * (1 - p) = (1 - p) * X := hX _ ⟨0, zeroL, 1, by rw [one_smul, zero_add]⟩
    have hXp : X * p = p * X := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul] at hXq
      exact sub_right_injective hXq
    have yr : y * p = y := by rw [← corner, Matrix.mul_assoc, pp]
    have yl : p * y = y := by rw [← corner, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pp]
    have pXp : p * X * p = X * p := by rw [← hXp, Matrix.mul_assoc, pp]
    have hcomm : y * (p * X * p) = p * X * p * y := by
      refine comm (p * X * p) ?_ fun l hl => ?_
      · calc p * (p * X * p) * p = p * p * X * (p * p) := by simp only [Matrix.mul_assoc]
          _ = p * X * p := by rw [pp]
      · have hlL : l ∈ Lset := mem_loops_corner a hl
        have hXl : X * l = l * X := hX l ⟨l, hlL, 0, by rw [zero_smul, add_zero]⟩
        rw [pXp, Matrix.mul_assoc X p l, left hlL, hXp, ← Matrix.mul_assoc l p X, right hlL, hXl]
    calc y * X = y * p * X := by rw [yr]
      _ = y * (p * X * p) := by rw [pXp, Matrix.mul_assoc, hXp]
      _ = p * X * p * y := hcomm
      _ = X * y := by rw [pXp, Matrix.mul_assoc, yl]
  obtain ⟨x, hx, t, hyx⟩ := hyS
  have hpq : p * (1 - p) * p = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, pp, sub_self, Matrix.zero_mul]
  have yx : y = x := by
    rw [← corner, hyx, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hpq, smul_zero, add_zero, hx.2.1]
  rw [yx]
  exact (commutes_iff_mem_loops a hx.1 hx.2.1).mp hx.2.2

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
