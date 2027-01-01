module

public import SymPlGH.Hardness.Ordinary.Channel.UniversalBaseAccess
public import SymPlGH.Hardness.Ordinary.LevelAccess
public import SymPlGH.Hardness.Ordinary.PaletteParallel

@[expose] public section

attribute [local simp] Function.swap

/-!
# The class hypothesis of the universal case from the access of the level

Section 33, universal case.
If the level has access to a nonhard host (`LevelAccess`) and its available
nonnegative binaries are in the class of Liu and Meng, every factor
satisfies the class hypothesis (`Factor.triangleClassAt_of_access`), given
the Boolean step of Lemma 27.12 and the cut binaries. At a stabilised `R`: `R`
is a positive cube (`Factor.exists_cube_of_nonnegativeClass`); the level
access carries `R ⊗ I_W` and `E_W` with `H` and `H̄`; the parallel products
`H ∘ E_W`, `H̄ ∘ E_W` are added; the five `W`-local labels are restricted to
one `W`-block and numbered by the cube (`CubeLabels`); the field is closed
under conjugation; and `CubeLabels.exists_class` gives the class.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open PlanarHom PlanarHom.Boolean SymPlGH
open SymPlGH.Hardness.Sorted.Cycles
open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity.MixedCode PlanarHom.Structures
open scoped BigOperators Classical ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Top : ChannelLevel ι}
variable {α : Type} [Fintype α] [DecidableEq α] (F : Factor Top α)

/-- The cube numbering of one `W`-block. -/
def Factor.cubeBlock {e : ℕ} (φ : α ≃ Cube e) (w₀ : F.W) :
    Cube e ≃ {y : ι // (F.form.φ y).2 = w₀} where
  toFun x := ⟨F.form.φ.symm (φ.symm x, w₀), by simp⟩
  invFun y := φ (F.form.φ y.val).1
  left_inv x := by simp
  right_inv y := by
    obtain ⟨y, hy⟩ := y
    apply Subtype.ext
    change F.form.φ.symm (φ.symm (φ (F.form.φ y).1), w₀) = y
    rw [Equiv.symm_apply_apply, ← hy]
    exact F.form.φ.symm_apply_apply y

/-- The cube block colour at `x` has tensor coordinates `(φ⁻¹ x, w₀)`. -/
theorem Factor.cubeBlock_read {e : ℕ} (φ : α ≃ Cube e) (w₀ : F.W) (x : Cube e) :
    F.form.φ (F.cubeBlock φ w₀ x).val = (φ.symm x, w₀) := by
  simp [Factor.cubeBlock]

/-- **The cube labels of one `W`-block.** Five `W`-local labels of the level
with access, read as `I, H ∘ E_W, H̄ ∘ E_W, R ⊗ I_W, E_W`, give cube labels
with access on the block of `w₀` numbered by `φ`. -/
theorem Factor.exists_cubeLabels [Nonempty α] {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (F₀ : ExactFieldPresentation) {e : ℕ} (φ : α ≃ Cube e) (R : Matrix α α ℝ) (symm : ∀ x y, R x y = R y x)
    (M5 : Fin 5 → Matrix ι ι F₀.K) (acc : BinaryPaletteAccessU host F₀ M5 cubeCharge)
    (r0 : ∀ y y', M5 0 y y' = if y = y' then 1 else 0)
    (r1 : ∀ y y', F₀.complexEmbedding (M5 1 y y') = Top.H y y' * (F.eqW y y' : ℂ))
    (r2 : ∀ y y', F₀.complexEmbedding (M5 2 y y') = star (Top.H y y') * (F.eqW y y' : ℂ))
    (r3 : ∀ y y', F₀.complexEmbedding (M5 3 y y') = (F.lift R y y' : ℂ))
    (r4 : ∀ y y', F₀.complexEmbedding (M5 4 y y') = (F.eqW y y' : ℂ)) :
    ∃ P : CubeLabels e F₀, (∀ x y, P.U x y = F.form.U (φ.symm x) (φ.symm y)) ∧
      (∀ x y, P.R x y = R (φ.symm x) (φ.symm y)) ∧ BinaryPaletteAccessU host F₀ P.N cubeCharge := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty F.W)
  let block : ι → F.W := fun y => (F.form.φ y).2
  have eqWzero : ∀ y y', block y ≠ block y' → F.eqW y y' = 0 := fun y y' hne => by
    rw [F.eqW_apply, ite_eq_right hne]
  have vanish : ∀ l y y', block y ≠ block y' → M5 l y y' = 0 := by
    intro l y y' hne
    apply F₀.complexEmbedding.injective
    rw [map_zero]
    fin_cases l
    · change F₀.complexEmbedding (M5 0 y y') = 0
      rw [r0, ite_eq_right (fun h => hne (by rw [h])), map_zero]
    · change F₀.complexEmbedding (M5 1 y y') = 0
      rw [r1, eqWzero y y' hne]; simp
    · change F₀.complexEmbedding (M5 2 y y') = 0
      rw [r2, eqWzero y y' hne]; simp
    · change F₀.complexEmbedding (M5 3 y y') = 0
      rw [r3, F.lift_apply, ite_eq_right hne]; simp
    · change F₀.complexEmbedding (M5 4 y y') = 0
      rw [r4, eqWzero y y' hne]; simp
  have acc4 := binaryPaletteAccessU_block host F₀ M5 cubeCharge acc block vanish 0
    (fun y y' => by rw [r0]; congr) rfl w₀
  let _ : DecidablePred (fun y => block y = w₀) := fun y => Classical.propDecidable _
  have acc5 := binaryPaletteAccessOn_reindex _ (fun _ hg => by exact hg.1) host F₀ _ acc4 (F.cubeBlock φ w₀)
  let cb := F.cubeBlock φ w₀
  have sameW : ∀ x y, F.blockW (cb x).val = F.blockW (cb y).val := fun x y => by
    simp only [Factor.blockW, cb, Factor.cubeBlock_read]
  have readA : ∀ x, F.blockA (cb x).val = φ.symm x := fun x => by
    simp only [Factor.blockA, cb, Factor.cubeBlock_read]
  have eqWone : ∀ x y, F.eqW (cb x).val (cb y).val = 1 := fun x y => by
    rw [F.eqW_apply, ite_eq_left (show (F.form.φ (cb x).val).2 = (F.form.φ (cb y).val).2 from sameW x y)]
  refine ⟨{ N := fun l x y => M5 l (cb x).val (cb y).val
            g := fun x => F.form.g (cb x).val
            U := fun x y => F.form.U (φ.symm x) (φ.symm y)
            R := fun x y => R (φ.symm x) (φ.symm y)
            g_sq := fun x => F.form.g_sq _
            g_real := fun x => F.form.star_g _
            U_symm := fun x y => (F.U_props).2 _ _
            U_diag := fun x => F.U_diag _
            R_symm := fun x y => symm _ _
            one := fun x y => by rw [r0]; simp [Subtype.ext_iff.symm, cb.injective.eq_iff]
            hE := fun x y => by rw [r1, eqWone, F.H_sameW (sameW x y), readA, readA]; push_cast; ring
            hbE := fun x y => by
              rw [r2, eqWone, F.H_sameW (sameW x y), readA, readA, star_mul, star_mul, F.form.star_g,
                F.form.star_g]
              push_cast; ring
            hR := fun x y => by
              rw [r3, F.lift_apply,
                ite_eq_left (show (F.form.φ (cb x).val).2 = (F.form.φ (cb y).val).2 from sameW x y)]
              simp only [cb, Factor.cubeBlock_read]
            ones := fun x y => by
              apply F₀.complexEmbedding.injective
              rw [r4, eqWone, map_one]; push_cast; rfl },
    fun x y => rfl, fun x y => rfl, acc5⟩

private theorem parallel_castSucc {C K : Type} [Mul K] {b : ℕ} (M : Fin b → Matrix C C K) (i j : Fin b)
    (l : Fin b) : parallelProductPalette M i j l.castSucc = M l := by
  simp [parallelProductPalette, l.isLt]

private theorem parallel_last {C K : Type} [Mul K] {b : ℕ} (M : Fin b → Matrix C C K) (i j : Fin b)
    (x y : C) : parallelProductPalette M i j (Fin.last b) x y = M i x y * M j x y := by
  simp [parallelProductPalette]

private theorem parallelCharge_castSucc {b : ℕ} (charge : Fin b → ℤ) (i j : Fin b) (l : Fin b) :
    parallelProductCharge charge i j l.castSucc = charge l := by
  simp [parallelProductCharge, l.isLt]

private theorem parallelCharge_last {b : ℕ} (charge : Fin b → ℤ) (i j : Fin b) :
    parallelProductCharge charge i j (Fin.last b) = charge i + charge j := by
  simp [parallelProductCharge]

/-- **The class hypothesis of the universal case at every factor.** -/
theorem Factor.triangleClassAt_of_access [Nonempty α] {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    (levelAccess : LevelAccess host Top.H Top.Av)
    (nonneg : ∀ A, Top.Av A → (∀ i j, A i j = A j i) → (∀ i j, 0 ≤ A i j) →
      NonnegativeClass A)
    (matchgate : MatchgateExtraction)
    (cut : ∀ {e m : ℕ} (group : Fin e → Fin m) (C : PlaneClass group), CutBinaries C) :
    F.TriangleClassAt := by
  intro R hR symm pd pos hd
  obtain ⟨d, diag⟩ := hd
  have symm' : ∀ x y, R x y = R y x := fun x y => by
    have := congrFun (congrFun symm x) y
    simpa [Matrix.transpose_apply] using this.symm
  have liftNonneg : ∀ i j, 0 ≤ F.lift R i j := fun i j => by
    rw [F.lift_apply]; split_ifs
    · exact (pos _ _).le
    · exact le_rfl
  have liftSymm : ∀ i j, F.lift R i j = F.lift R j i := fun i j => by
    rw [F.lift_apply, F.lift_apply]
    by_cases h : (F.form.φ i).2 = (F.form.φ j).2
    · rw [ite_eq_left h, ite_eq_left h.symm, symm']
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
  obtain ⟨e, φ, ρ, strict, ising⟩ :=
    F.exists_cube_of_nonnegativeClass R symm' pd pos d diag (nonneg _ hR liftSymm liftNonneg)
  have av : ∀ i, Top.Av (![F.lift R, F.eqW] i) := by
    intro i
    fin_cases i
    · exact hR
    · exact F.avEq
  obtain ⟨F₀, b, M, charge, one, hp, hm, lab, acc, oneRead, oneCh, hpRead, hpCh, hmRead, hmCh,
    labRead, labCh⟩ := levelAccess 2 ![F.lift R, F.eqW] av
  have acc1 := binaryPaletteAccessU_parallel host F₀ M charge acc hp (lab 1)
  have acc2 := binaryPaletteAccessU_parallel host F₀ _ _ acc1 hm.castSucc (lab 1).castSucc
  let M1 := parallelProductPalette M hp (lab 1)
  let c1 := parallelProductCharge charge hp (lab 1)
  let M2 := parallelProductPalette M1 hm.castSucc (lab 1).castSucc
  let c2 := parallelProductCharge c1 hm.castSucc (lab 1).castSucc
  let ι5 : Fin 5 → Fin (b + 1 + 1) :=
    ![one.castSucc.castSucc, (Fin.last b).castSucc, Fin.last (b + 1), (lab 0).castSucc.castSucc,
      (lab 1).castSucc.castSucc]
  have acc3 := binaryPaletteAccessU_sub host F₀ M2 c2 ι5 acc2
  have charges : c2 ∘ ι5 = cubeCharge := by
    funext l
    fin_cases l <;>
      simp [c2, c1, ι5, cubeCharge, parallelCharge_castSucc, parallelCharge_last, oneCh, hpCh, hmCh, labCh]
  rw [charges] at acc3
  have M2c (l : Fin b) : M2 l.castSucc.castSucc = M l := by
    simp only [M2, M1, parallel_castSucc]
  have lab1Read : ∀ y y', F₀.complexEmbedding (M (lab 1) y y') = (F.eqW y y' : ℂ) := fun y y' => by
    rw [labRead 1]; rfl
  obtain ⟨P₀, hU, hRP, accP⟩ := F.exists_cubeLabels host F₀ φ R symm' (M2 ∘ ι5) acc3
    (fun y y' => by simp only [Function.comp_apply, ι5, Matrix.cons_val_zero, M2c, oneRead])
    (fun y y' => by
      change F₀.complexEmbedding (M2 (Fin.last b).castSucc y y') = _
      simp only [M2, parallel_castSucc, M1, parallel_last, map_mul, hpRead, lab1Read])
    (fun y y' => by
      change F₀.complexEmbedding (M2 (Fin.last (b + 1)) y y') = _
      simp only [M2, parallel_last, M1, parallel_castSucc, map_mul, hmRead, lab1Read]
      rfl)
    (fun y y' => by
      change F₀.complexEmbedding (M2 (lab 0).castSucc.castSucc y y') = _
      rw [M2c, labRead 0]; rfl)
    (fun y y' => by
      change F₀.complexEmbedding (M2 (lab 1).castSucc.castSucc y y') = _
      rw [M2c, lab1Read])
  let P := P₀.mapField F₀.conjugateExtensionMap (conjugateExtensionMap_complex F₀)
  have accQ := P₀.access_mapField host F₀.conjugateExtensionMap (conjugateExtensionMap_complex F₀) accP
  let d0 := Classical.arbitrary α
  have hdpos : 0 < d := by
    have := pd (Pi.single d0 1) (by simp)
    rw [← diag d0]
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
  obtain ⟨G, group, C, hmem, hform⟩ := P.exists_class host notHard accQ
    (conj_mem_coeffField_conjugateExtension F₀) strict d hdpos
    (fun x y => by
      change P₀.R x y = _
      rw [hRP, ising]; simp)
    matchgate (fun group C => cut group C)
  refine ⟨e, φ, G, group, C, ?_, hform⟩
  have same : P.triTensor = triangleTensor F.form.U φ := by
    funext l
    change P₀.U _ _ * star (P₀.U _ _) * star (P₀.U _ _) = _
    rw [hU, hU, hU]
    rfl
  rw [← same]
  exact hmem

end SymPlGH.Hardness.Ordinary.Channel
