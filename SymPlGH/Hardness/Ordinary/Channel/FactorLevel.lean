module

public import SymPlGH.Hardness.Ordinary.Channel.FactorSetoid

/-!
# The level of a tensor factor

See Lemma 33.6: `Pl-GH^ev(U)` reduces to `Pl-GH^ev(H)` for a
tensor factor `U` of `H`. Formally, a factor of a level carries a level
(`Factor.level`) whose available binaries are those with available lifts,
and whose consequences of nonhardness descend from the top level by the
lift: the closure rules by `Factor.lift_*`, the unary and Liu–Meng
consequences by restriction to one `W`-label, the lattice by lifting the
relations, and the crossed tests by applying them to the lifted relation and
binary (`FactorNested`, `FactorSetoid`). The universal case of Theorem 33.4 is the
one consequence that is supplied at every factor (`Factor.UniversalAt`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- At a level, an available class average of a uniform relation gives an available
class average of its dual (twin indicator of the diamond). -/
theorem ChannelLevel.av_dual_classAverage (Lv : ChannelLevel ι) {X : Setoid ι} {x j : ℕ}
    (x0 : 0 < x) (j0 : 0 < j) (wX : ClassAverageWidth X x)
    (wE : ClassAverageWidth (hadamardColumnDual Lv.H Lv.hadamard X) j)
    (avPX : Lv.Av (matrixClassAverage X)) [Nonempty ι] :
    Lv.Av (matrixClassAverage (hadamardColumnDual Lv.H Lv.hadamard X)) := by
  have psdX := classAverage_posSemidef_of_width X x wX
  have psd := realOppositeDiamond_posSemidef Lv.H _ psdX (classAverage_nonneg X)
  have twin := Lv.twin_mem (c := Fintype.card ι) (Lv.diamond_mem avPX (classAverage_isSymm wX))
    (realOppositeDiamond_nonnegative _ _ psdX) psd (fun a => by
      rw [realOppositeDiamond_diagonal _ _ Lv.hadamard a]
      have : ∀ a', ∑ b, matrixClassAverage X a' b = 1 := by
        intro a'
        rw [classAverage_eq_smul_indicator wX]
        simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_indicator, wX a']
        exact inv_mul_cancel₀ (by exact_mod_cast x0.ne')
      simp [this]) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [twinInd_diamond_classAverage wX Lv.H Lv.hadamard] at twin
  rw [classAverage_eq_smul_indicator wE]
  have := Lv.smul_mem (c := ((j : ℚ))⁻¹) twin (inv_pos.mpr (by exact_mod_cast j0))
  simpa using this

namespace Factor

variable {Top : ChannelLevel ι} {α : Type} [Fintype α] [DecidableEq α] (F : Factor Top α)

/-- **The universal case of Theorem 33.4 at a factor**. -/
def UniversalAt : Prop :=
  ∀ R : Matrix α α ℝ, Top.Av (F.lift R) → R.IsSymm → RealPosDef R → (∀ a b, 0 < R a b) →
    (∃ d, ∀ a, R a a = d) → ∀ a b, bTwo F.form.U a b = 1

/-- The index set of the level has the product cardinality of the two tensor factors. -/
theorem card_eq : Fintype.card ι = Fintype.card α * Fintype.card F.W := by
  rw [Fintype.card_congr F.form.φ, Fintype.card_prod]

/-- The lift of the diamond at the factor is the diamond of the lift at the level, restricted to
    equal second coordinates and scaled. -/
theorem lift_diamond [Nonempty α] (A : Matrix α α ℝ) :
    F.lift (realOppositeDiamond F.form.U A) =
      ((Fintype.card F.W : ℝ)⁻¹) • (realOppositeDiamond Top.H (F.lift A) ⊙ F.eqW) := by
  have c0 : (Fintype.card F.W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext y y'
  simp only [lift_apply, Matrix.smul_apply, Matrix.hadamard_apply, eqW_apply, F.diamond_lift,
    smul_eq_mul]
  split_ifs
  · field_simp
  · simp

/-- The lift of a matrix vanishing off a relation vanishes off the lifted relation. -/
theorem lift_off {X : Setoid α} {T : Matrix α α ℝ} (off : ∀ a b, ¬ X a b → T a b = 0) (y y' : ι)
    (h : ¬ F.liftSetoid X y y') : F.lift T y y' = 0 := by
  simp only [lift_apply]
  split_ifs with hw
  · exact off _ _ (fun hx => h ⟨hx, hw⟩)
  · rfl

/-- **The level of a factor.** -/
def level_core [Nonempty α] : ChannelLevel α where
  H := F.form.U
  hadamard := F.U_props.1
  symm := F.U_props.2
  diag := F.U_diag
  Av A := Top.Av (F.lift A)
  bTwo_mem := by
    show Top.Av (F.lift (bTwoRe F.form.U))
    rw [F.lift_bTwoRe]; exact Top.schur_mem Top.bTwo_mem F.avEq
  diamond_mem := fun {A} h hs => by
    show Top.Av (F.lift (realOppositeDiamond F.form.U A))
    rw [F.lift_diamond]
    have := Top.smul_mem (c := ((Fintype.card F.W : ℚ))⁻¹)
      (Top.schur_mem (Top.diamond_mem h (F.lift_isSymm hs)) F.avEq)
      (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    simpa [eqW] using this
  schur_mem := fun {A B} hA hB => by
    show Top.Av (F.lift (A ⊙ B)); rw [F.lift_hadamard]; exact Top.schur_mem hA hB
  mul_mem := fun {A B} hA hB => by
    show Top.Av (F.lift (A * B)); rw [F.lift_mul]; exact Top.mul_mem hA hB
  smul_mem := fun {A c} hA hc => by
    show Top.Av (F.lift ((c : ℝ) • A)); rw [F.lift_smul]; exact Top.smul_mem hA hc
  support_mem := fun {A} hA nn => by
    show Top.Av (F.lift (supportInd A)); rw [F.lift_supportInd]
    exact Top.support_mem hA (F.lift_nonneg nn)
  twin_mem := fun {A c} hA nn psd hd c0 => by
    show Top.Av (F.lift (twinInd A c)); rw [F.lift_twinInd A c0.ne']
    exact Top.twin_mem hA (F.lift_nonneg nn) (F.lift_posSemidef psd) (F.lift_diag hd) c0
  supportTrans := fun {A c} hA nn psd hd c0 a b d hab hbd => by
    set w := Classical.arbitrary F.W
    have := Top.supportTrans hA (F.lift_nonneg nn) (F.lift_posSemidef psd) (F.lift_diag hd) c0
      (F.form.φ.symm (a, w)) (F.form.φ.symm (b, w)) (F.form.φ.symm (d, w))
      (by rw [F.lift_at]; exact hab) (by rw [F.lift_at]; exact hbd)
    rwa [F.lift_at] at this
  kernel := fun {A c} hA nn psd hd c0 z hz a => by
    set w := Classical.arbitrary F.W
    set zH : ι → ℂ := fun y => if (F.form.φ y).2 = w then z (F.form.φ y).1 else 0
    have kerH : (F.lift A).map Complex.ofRealHom *ᵥ zH = 0 := by
      funext y
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      rw [← F.form.φ.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single w]
      · by_cases hy : (F.form.φ y).2 = w
        · have := congrFun hz (F.form.φ y).1
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at this
          rw [← this]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [lift_apply, zH, hy]
        · refine Finset.sum_eq_zero fun b _ => ?_
          simp [lift_apply, zH, hy]
      · intro w' _ hw'
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [zH, hw']
      · simp
    have top := Top.kernel hA (F.lift_nonneg nn) (F.lift_posSemidef psd) (F.lift_diag hd) c0 zH kerH
      (F.form.φ.symm (a, w))
    refine Eq.trans ?_ top
    rw [← F.form.φ.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single w]
    · refine Finset.sum_congr rfl fun b _ => ?_
      have rows : (F.lift A (F.form.φ.symm (a, w)) = F.lift A (F.form.φ.symm (b, w))) ↔ A a = A b := by
        constructor
        · intro h; funext d; have := congrFun h (F.form.φ.symm (d, w)); simpa [lift_at] using this
        · intro h; funext y; simp only [lift_apply, Equiv.apply_symm_apply, h]
      by_cases hab : A a = A b
      · rw [ite_eq_left hab, ite_eq_left (rows.mpr hab)]; simp [zH]
      · rw [ite_eq_right hab, ite_eq_right (mt rows.mp hab)]
    · intro w' _ hw'
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [zH, hw']
    · simp
  rowUnary := fun {A} hA nn pos a a' => by
    set w := Classical.arbitrary F.W
    have := Top.rowUnary hA (F.lift_nonneg nn) (fun y => by rw [F.lift_rowSum]; exact pos _)
      (F.form.φ.symm (a, w)) (F.form.φ.symm (a', w))
    simpa [F.lift_rowSum] using this
  oddUnary := fun {T} hT symm psd nn pos z z' => by
    set w := Classical.arbitrary F.W
    have c0 : (0 : ℝ) < Fintype.card F.W := Nat.cast_pos.mpr Fintype.card_pos
    have := Top.oddUnary hT (F.lift_isSymm symm) (F.lift_posSemidef psd) (F.lift_nonneg nn)
      (fun y => by rw [F.nestedUnary_lift]; exact mul_pos c0 (pos _))
      (F.form.φ.symm (z, w)) (F.form.φ.symm (z', w))
    rw [F.nestedUnary_lift, F.nestedUnary_lift] at this
    simp only [Equiv.apply_symm_apply] at this
    exact mul_left_cancel₀ c0.ne' this
  lattice := fun {X Y a b c} hX hY wX wY wXY => by
    have hX' : Top.Av (indicator (F.liftSetoid X)) := by rw [F.indicator_liftSetoid]; exact hX
    have hY' : Top.Av (indicator (F.liftSetoid Y)) := by rw [F.indicator_liftSetoid]; exact hY
    have wXY' := F.width_liftSetoid wXY
    rw [F.liftSetoid_inf] at wXY'
    obtain ⟨j, wJ, hj⟩ := Top.lattice hX' hY' (F.width_liftSetoid wX) (F.width_liftSetoid wY) wXY'
    refine ⟨j, fun p => ?_, hj⟩
    rw [← F.liftSetoid_sup] at wJ
    have := wJ (F.form.φ.symm (p, Classical.arbitrary F.W))
    rwa [F.card_class_liftSetoid, Equiv.apply_symm_apply] at this
  crossed := fun X a e T avX _ wX wE sat incl avT symm psd nn off => by
    have a0 : 0 < a := by
      obtain ⟨p⟩ := ‹Nonempty α›
      rw [← wX p]; exact Finset.card_pos.mpr ⟨p, (mem_matrixAverageClass X).mpr (X.refl p)⟩
    have e0 : 0 < e := by
      obtain ⟨p⟩ := ‹Nonempty α›
      rw [← wE p]; exact Finset.card_pos.mpr ⟨p, (mem_matrixAverageClass _).mpr (Setoid.refl' _ p)⟩
    have : Nonempty ι := ⟨F.form.φ.symm (Classical.arbitrary α, Classical.arbitrary F.W)⟩
    have avX' : Top.Av (matrixClassAverage (F.liftSetoid X)) := by
      rw [F.classAverage_liftSetoid]; exact avX
    have wE' := F.width_dual_liftSetoid wE
    have avE' := Top.av_dual_classAverage a0 (Nat.mul_pos e0 Fintype.card_pos)
      (F.width_liftSetoid wX) wE' avX'
    obtain ⟨h1, h2⟩ := Top.crossed (F.liftSetoid X) a (e * Fintype.card F.W) (F.lift T) avX' avE'
      (F.width_liftSetoid wX) wE' (by rw [F.card_eq, ← sat]; ring) (F.liftSetoid_le_dual incl) avT
      (F.lift_isSymm symm) (F.lift_posSemidef psd) (F.lift_nonneg nn) (F.lift_off off)
    exact ⟨fun p₀ => F.localRankOne_norm_of_lift X T p₀ (h1 _), F.localRankOne_profile_of_lift X T h2⟩

/-- The universal case at a factor is the universal case of its level. -/
theorem universal_level [Nonempty α] (univ : F.UniversalAt) : F.level_core.Universal :=
  fun {R} hR symm pd pos d => univ R hR symm pd pos d

end Factor

end SymPlGH.Hardness.Ordinary.Channel
