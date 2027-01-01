module

public import SymPlGH.Paper.Section15BundlesCodeHoms
public import SymPlGH.Paper.Section15GradeZeroRealisableTables
public import SymPlGH.Paper.Section15StepsLiftsOnesTransparent
public import SymPlGH.Paper.Section15CutsGradeCornerF0
public import SymPlGH.Paper.Section15BundlesLabelsActDef
public import SymPlGH.Paper.Section15BundlesLabelsCentreWithProducts

/-!
# Lemma 15.17(a): the labels of the grades act through evaluation at the neutral label

The label wire of the grades of a side is the copying algebra on its labels `e_γ`. Evaluation at the neutral label
`χ₀(e_γ) = [γ = 0]` is a character of it; followed by the unit `u'` of another object with a product it is the map
`f = u' χ₀`, with `f m = m' (f ⊗ f)`, `f u = u'` and `u'^* m' (f ⊗ 1) = u^* m (1 ⊗ f^*)` whenever `u'` is a left unit
of `m'` (`neutralEval_laws`). The labels of the grades act on a wire through any dagger action of the other bundle
read through the lift of `f`: each label acts by `χ₀(e_γ)` times the action of the unit, that is, by evaluation at
the neutral label.

* `neutralEval`: the row `χ₀`;
* `neutralEval_laws`: the three laws of `u' χ₀`;
* `neutralEval_eq_onesIns`: `χ₀` is a nonzero multiple of the reading of the label wire against `𝟙` (the map of `𝔉₀`
  that reads the string `F F^∨` against its vector of ones).

Paper: Lemma 15.17(a); Lemma 15.68 (the grade labels decompose the doubled wire through their own actions).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Algebra

variable {X' Xg : Type} [Fintype X'] [DecidableEq X'] [Fintype Xg] [DecidableEq Xg]

/-- **Evaluation at the neutral label** `χ₀(e_γ) = [γ = z₀]`. -/
def neutralEval (z₀ : Xg) : Matrix Unit Xg ℂ := Matrix.of fun _ z => if z = z₀ then 1 else 0

/-- **The laws of `u' χ₀`**: for a left unit `u'` of `m'`, the map `f = u' χ₀` from the copying algebra carries the
product to `m'`, the unit `Σ_γ e_γ` to `u'`, and `u'^* m' (f ⊗ 1) = 𝟙^* m (1 ⊗ f^*)`. -/
theorem neutralEval_laws (m' : Matrix X' (X' × X') ℂ) (u' : Matrix X' Unit ℂ) (hL : m' * insertLeftUnit u' = 1)
    (z₀ : Xg) :
    u' * neutralEval z₀ * (coordinateCopy (C := Xg))ᴴ = m' * ((u' * neutralEval z₀) ⊗ₖ (u' * neutralEval z₀)) ∧
    u' * neutralEval z₀ * onesCol Xg = u' ∧
    u'ᴴ * m' * ((u' * neutralEval z₀) ⊗ₖ (1 : Matrix X' X' ℂ)) =
      (onesCol Xg)ᴴ * (coordinateCopy (C := Xg))ᴴ * ((1 : Matrix Xg Xg ℂ) ⊗ₖ (u' * neutralEval z₀)ᴴ) := by
  have hLe : ∀ i j, ∑ a, m' i (a, j) * u' a () = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun hL i) j
    simp only [insertLeftUnit, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Fintype.univ_unit, Finset.sum_singleton, id] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hLL : ∀ i, ∑ a, ∑ b, m' i (a, b) * (u' a () * u' b ()) = u' i () := fun i => by
    rw [Finset.sum_comm]
    calc ∑ b, ∑ a, m' i (a, b) * (u' a () * u' b ()) = ∑ b, (∑ a, m' i (a, b) * u' a ()) * u' b () :=
          Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = u' i () := by simp [hLe]
  refine ⟨?_, ?_, ?_⟩
  · ext i ⟨x, y⟩
    simp only [neutralEval, coordinateCopy, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton]
    rw [Finset.sum_eq_single x (fun z _ hz => by simp [Prod.ext_iff, Ne.symm hz]) (by simp)]
    by_cases hx : x = z₀ <;> by_cases hy : y = z₀
    · subst hx; subst hy; simp [hLL]
    · simp [hx, hy, Prod.ext_iff, show x ≠ y from fun h => hy (h ▸ hx)]
    · simp [hx, hy, Prod.ext_iff, show x ≠ y from fun h => hx (h.symm ▸ hy)]
    · simp [hx, hy]
  · ext i u
    simp [neutralEval, onesCol, Matrix.mul_apply, Finset.sum_ite_eq']
  · ext u ⟨x, j⟩
    cases u
    have lhs : (u'ᴴ * m' * ((u' * neutralEval z₀) ⊗ₖ (1 : Matrix X' X' ℂ))) () (x, j) =
        (if x = z₀ then 1 else 0) * star (u' j ()) := by
      have e1 : (u'ᴴ * m' * ((u' * neutralEval z₀) ⊗ₖ (1 : Matrix X' X' ℂ))) () (x, j) =
          ∑ a, (u'ᴴ * m') () (a, j) * (u' a () * (if x = z₀ then 1 else 0)) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single j (fun c _ hc => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hc])
          (by simp)]
        simp [Matrix.kroneckerMap_apply, Matrix.mul_apply, neutralEval]
      have e2 : ∀ a, (u'ᴴ * m') () (a, j) = ∑ g, star (u' g ()) * m' g (a, j) := fun a => by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      have core : ∑ a, (u'ᴴ * m') () (a, j) * u' a () = star (u' j ()) := by
        simp only [e2, Finset.sum_mul]
        rw [Finset.sum_comm]
        have e3 : ∀ g, ∑ a, star (u' g ()) * m' g (a, j) * u' a () = star (u' g ()) * (if g = j then 1 else 0) :=
          fun g => by
            rw [← hLe g j, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
        simp only [e3, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [e1]
      by_cases hx : x = z₀
      · simp only [hx, ite_true, mul_one, one_mul]
        exact core
      · simp [hx]
    have rhs : ((onesCol Xg)ᴴ * (coordinateCopy (C := Xg))ᴴ *
        ((1 : Matrix Xg Xg ℂ) ⊗ₖ (u' * neutralEval z₀)ᴴ)) () (x, j) = (if x = z₀ then 1 else 0) * star (u' j ()) := by
      have e1 : ((onesCol Xg)ᴴ * (coordinateCopy (C := Xg))ᴴ) () = fun p => if p.1 = p.2 then 1 else 0 := by
        funext p
        obtain ⟨z, w⟩ := p
        simp only [onesCol, coordinateCopy, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_one,
          one_mul, apply_ite star, star_zero, Prod.mk.injEq]
        by_cases h : z = w
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, e1]
      rw [Finset.sum_eq_single x (fun z _ hz => Finset.sum_eq_zero fun w _ => by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hz]) (by simp)]
      rw [Finset.sum_eq_single x (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
      simp [Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, neutralEval, apply_ite star,
        mul_comm]
    rw [lhs, rhs]

end Algebra

section Bundles

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-- **Evaluation at the neutral label of the grades of the side `b`**, from the label wire to the unit object: in the
orthonormal basis `e_γ = r^{-1/2} vec P_γ` of the labels it is `x ↦ ⟨e₀, x⟩`, `e₀ = r^{-1/2} vec P₀`, so that
`u_J χ₀` is the map `f₀(x) = ⟨e₀, x⟩ u_J` through which the bundle of the grades acts. -/
def gradeEval (b : Bool) :
    Matrix (unitBundle M xfer roots conj keep positive d hpc).X.Xo
      (gradeLabelBundle M xfer roots conj keep positive d hpc b).X.Xo ℂ :=
  neutralEval (fineZero d b)

/-- **Evaluation at the neutral label is a nonzero multiple of a map of `𝔉₀`**: the reading of `F F^∨` against its
vector of ones, compressed to the label wire, is `|F| r^{-1/2} χ₀`. -/
theorem gradeEval_F0 (b : Bool) :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map (gradeLabelBundle M xfer roots conj keep positive d hpc b).X
      (unitBundle M xfer roots conj keep positive d hpc).X (c • gradeEval M xfer roots conj keep positive d hpc b) := by
  have hr : (0 : ℝ) < fineRank d b := by exact_mod_cast (d.D b).size_pos (d.root b)
  have hs : (((Real.sqrt (fineRank d b) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  have hc : ((Fintype.card (fineWire d b) : ℕ) : ℂ) ≠ 0 := by
    have : Nonempty (fineWire d b) := FineCodeData.nonempty d b
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨((Fintype.card (fineWire d b) : ℕ) : ℂ) * (((Real.sqrt (fineRank d b) : ℝ) : ℂ))⁻¹,
    mul_ne_zero hc (inv_ne_zero hs), ?_⟩
  have h := F0Map.of_raw xfer conj keep (gradeLabelBundle M xfer roots conj keep positive d hpc b).X
    (unitBundle M xfer roots conj keep positive d hpc).X (g := (onesInsString d [(b, false), (b, true)])ᴴ)
    (FineMap.adjoint (fineMap_onesIns [(b, false), (b, true)]))
  refine (congrArg _ ?_).mpr h
  have key : ∀ z, ∑ p : fineWire d b × (fineWire d b × Unit), gradeLabelIso d b p z =
      (((Real.sqrt (fineRank d b) : ℝ) : ℂ))⁻¹ *
        (((Fintype.card (fineWire d b) : ℕ) : ℂ) * (if z = fineZero d b then 1 else 0)) := fun z => by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, gradeLabelIso_apply, ← Finset.mul_sum]
    congr 1
    have e := fineLabel_ones d b z
    have e' : ∀ x, ∑ y, fineLabel d b z x y = if z = fineZero d b then 1 else 0 := fun x => by
      have := congrFun e x
      simp only [Matrix.mulVec, dotProduct, mul_one] at this
      rw [this]
      split_ifs <;> rfl
    simp only [e', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ext u z
  simp only [Matrix.smul_apply, gradeEval, neutralEval, Matrix.of_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, onesInsString, star_one, mul_one, Fintype.univ_unit, Finset.sum_singleton]
  have hk := key z
  simp only [unitBundle, unitRange, Matrix.conjTranspose_one, Matrix.one_apply_eq, one_mul] at hk ⊢
  let _ : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
  have h1 : ∀ x : fineWire d b × (fineWire d b × Unit), (∑ v : stringWire d [], star ((1 : Matrix (stringWire d []) (stringWire d []) ℂ) v u)) *
      gradeLabelIso d b x z = gradeLabelIso d b x z := fun x => by
    rw [Fintype.sum_unique, Subsingleton.elim (default : stringWire d []) u, Matrix.one_apply_eq, star_one, one_mul]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun x _ => (h1 x).symm)
  exact Eq.trans (by ring) hk.symm

/-- **`u' χ₀` is a nonzero multiple of a map of `𝔉₀`.** -/
theorem gradeMap_F0 (b : Bool)
    (W' : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map (gradeLabelBundle M xfer roots conj keep positive d hpc b).X W'.B.X
      (c • (W'.u * gradeEval M xfer roots conj keep positive d hpc b)) := by
  obtain ⟨c₁, hc₁, hF₁⟩ := gradeEval_F0 M xfer roots conj keep positive d hpc b
  obtain ⟨c₂, hc₂, hF₂⟩ := W'.hu
  have hF := F0Map.comp' hF₁ hF₂
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hF
  exact ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, hF⟩

/-- **The labels of the grades act through evaluation at the neutral label** (Lemma 15.17(a)): for every bundle `W'`
with a product whose unit `u'` is a left unit on the object, the map `u' χ₀` from the label wire of the grades of the
side `b` has a lift `f^♮`, and every dagger action of `W'` read through `f^♮` is a dagger action of the bundle of the
grades. -/
theorem gradeLabel_actionThrough (b : Bool)
    (W' : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    (hL : W'.m * insertLeftUnit W'.u = 1) :
    ∃ fl : Matrix W'.code.H (gradeLabelWithProduct M xfer roots conj keep positive d hpc b).code.H ℂ,
      IsLiftOf (gradeLabelBundle M xfer roots conj keep positive d hpc b).base W'.B.base
        (W'.u * gradeEval M xfer roots conj keep positive d hpc b) fl ∧
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {ρ' : Matrix Y (W'.code.H × Y) ℂ}, W'.code.PlaceAction ρ' →
        (gradeLabelWithProduct M xfer roots conj keep positive d hpc b).code.PlaceAction
          (actionThrough (K := (gradeLabelWithProduct M xfer roots conj keep positive d hpc b).code) (K' := W'.code)
            fl ρ') := by
  obtain ⟨c₁, hc₁, hF₁⟩ := gradeEval_F0 M xfer roots conj keep positive d hpc b
  obtain ⟨c₂, hc₂, hF₂⟩ := W'.hu
  have hF := F0Map.comp' hF₁ hF₂
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hF
  obtain ⟨fl, hfl⟩ := BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (B := gradeLabelBundle M xfer roots conj keep positive d hpc b) (B' := W'.B)
    ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, hF⟩
  obtain ⟨hm, hu, hfrob⟩ := neutralEval_laws W'.m W'.u hL (fineZero d b)
  exact ⟨fl, hfl, fun hρ' => bundleCode_placeAction_through hρ' hfl hm hu hfrob⟩

/-- The lift of `u_J χ₀` from the label wire of the grades of the side `b` into the bundle of `J`. -/
def gradeJLift (b : Bool) :
    Matrix (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H
      (gradeLabelWithProduct M xfer roots conj keep positive d hpc b).code.H ℂ :=
  (gradeLabel_actionThrough M xfer roots conj keep positive d hpc b
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true)
    (pairLoopsBundle_laws M xfer roots conj keep positive d hpc true).leftUnit).choose

/-- **The action of the labels of the grades of the side `b` on the doubled wire `Vᵛ V`** (Lemma 15.17(a)): the action
`υ_J` of the bundle of `J` read through the lift of `u_J χ₀`, evaluation at the neutral label. -/
def gradeLabelDoubledAct (b : Bool) :
    Matrix (Fin q × Fin q) ((gradeLabelWithProduct M xfer roots conj keep positive d hpc b).code.H × (Fin q × Fin q)) ℂ :=
  actionThrough (K := (gradeLabelWithProduct M xfer roots conj keep positive d hpc b).code)
    (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
    (gradeJLift M xfer roots conj keep positive d hpc b) (bundlePairAct M xfer roots conj keep positive d hpc true)

theorem gradeJLift_isLift (b : Bool) :
    IsLiftOf (gradeLabelBundle M xfer roots conj keep positive d hpc b).base
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.base
      ((pairLoopsWithProduct M xfer roots conj keep positive d hpc true).u *
        gradeEval M xfer roots conj keep positive d hpc b) (gradeJLift M xfer roots conj keep positive d hpc b) :=
  (gradeLabel_actionThrough M xfer roots conj keep positive d hpc b
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true)
    (pairLoopsBundle_laws M xfer roots conj keep positive d hpc true).leftUnit).choose_spec.1

/-- **The labels of the grades act on the doubled wire by a dagger action** (Lemma 15.17(a)), given the dagger action
`υ_J` of the bundle of `J`. -/
theorem gradeLabelDoubledAct_placeAction (b : Bool)
    (hJ : (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.PlaceAction
      (bundlePairAct M xfer roots conj keep positive d hpc true)) :
    (gradeLabelWithProduct M xfer roots conj keep positive d hpc b).code.PlaceAction
      (gradeLabelDoubledAct M xfer roots conj keep positive d hpc b) :=
  (gradeLabel_actionThrough M xfer roots conj keep positive d hpc b
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true)
    (pairLoopsBundle_laws M xfer roots conj keep positive d hpc true).leftUnit).choose_spec.2 hJ

/-- **Every dagger action of `J` read through the lift of `u_J χ₀` is a dagger action of the grades of the side
`b`.** -/
theorem gradeJLift_placeAction (b : Bool) {Y : Type} [Fintype Y] [DecidableEq Y]
    {ρ' : Matrix Y ((pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H × Y) ℂ}
    (hρ' : (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.PlaceAction ρ') :
    (gradeLabelWithProduct M xfer roots conj keep positive d hpc b).code.PlaceAction
      (actionThrough (K := (gradeLabelWithProduct M xfer roots conj keep positive d hpc b).code)
        (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
        (gradeJLift M xfer roots conj keep positive d hpc b) ρ') :=
  (gradeLabel_actionThrough M xfer roots conj keep positive d hpc b
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true)
    (pairLoopsBundle_laws M xfer roots conj keep positive d hpc true).leftUnit).choose_spec.2 hρ'

end Bundles

end SymPlGH.Paper.Section15Steps
