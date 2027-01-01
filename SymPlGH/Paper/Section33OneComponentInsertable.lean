module

public import SymPlGH.Paper.IndexInsertablePalette
public import SymPlGH.Paper.Section33OneComponent

/-!
# One component with insertable matrices (Lemma 33.8)

Lemma 33.8 with insertability in the sense of Sections 18 and 31: a *factor* of the Hadamard
factor `H` of a choice with unit diagonal is a bijection of the indices with pairs `(a, r)`, signs
`γ` and matrices `U`, `V` with unit diagonal such that `H((a, r), (a', r')) = γ γ' U(a, a') V(r, r')`
(`TensorForm`); for a matrix `X` on the first coordinates, `X ⊗ I` is the matrix
`X(a, a') [r = r']` (`tensorLift`). If `R ⊗ I` and `𝟙 ⊗ I` are insertable (the list of their
pullbacks to the colours is insertable, `IndexListInsertable`), `R` symmetric and positive definite
with a constant diagonal and positive entries, then every entry of `Y₂(U)` is `1`.

The proof is that of Lemma 33.8 (Steps 1 to 4): the insertable list is a class palette with access
to the host, so `R ⊗ I` has the structure of Liu and Meng (Step 1, the Ising test), and the list
with `H`, `H̄` and the identity is carried by one binary palette on the indices with access to the
host; the parallel products `H ∘ (𝟙 ⊗ I)` and `H̄ ∘ (𝟙 ⊗ I)`, restricted to one second coordinate
and numbered by the cube, give the class of the triangle tensor (Step 2, the component test with
several arguments), and the triangle is then a product over the bits, so that `U` is a Sylvester
matrix with phases (Steps 3 and 4).

* `tensorLift`: the matrix `X ⊗ I` on the indices;
* `exists_cube_of_tensorLift`: Step 1;
* `exists_cubeLabels_of_tensor`: the five labels on one block of second coordinates;
* `oneComponent_insertable`: **Lemma 33.8**.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.OneComponent

open Matrix PlanarHom PlanarHom.Boolean PlanarHom.Structures SymPlGH
open SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Channel
open SymPlGH.Hardness.Sorted.Cycles SymPlGH.Paper.IndexInsertable
open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity.MixedCode
open scoped BigOperators Classical ComplexConjugate

local notation "Cube" => PlanarHom.Boolean.Cube

variable {ι α W : Type} [DecidableEq W]

/-- **The matrix `X ⊗ I`** on the indices of a tensor form: `X(a, a') [r = r']` at the indices with
coordinates `(a, r)` and `(a', r')`. -/
def tensorLift {H : Matrix ι ι ℂ} (T : TensorForm H α W) (X : Matrix α α ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun y y' => if (T.φ y).2 = (T.φ y').2 then X (T.φ y).1 (T.φ y').1 else 0

theorem tensorLift_apply {H : Matrix ι ι ℂ} (T : TensorForm H α W) (X : Matrix α α ℝ) (y y' : ι) :
    tensorLift T X y y' = if (T.φ y).2 = (T.φ y').2 then X (T.φ y).1 (T.φ y').1 else 0 := rfl

private theorem posDef_diag' [Fintype α] [DecidableEq α] {R : Matrix α α ℝ} (pd : RealPosDef R) (a : α) : 0 < R a a := by
  have := pd (Pi.single a 1) (by simp)
  simpa [dotProduct, mulVec, Pi.single_apply] using this

private theorem posDef_rows' [Fintype α] [DecidableEq α] {R : Matrix α α ℝ} (pd : RealPosDef R) (symm : ∀ x y, R x y = R y x)
    {a b : α} (rows : ∀ x, R a x = R b x) : a = b := by
  by_contra hab
  have hv : (Pi.single a (1 : ℝ) - Pi.single b 1 : α → ℝ) ≠ 0 := by
    intro h
    have := congrFun h a
    simp [hab] at this
  have zero : R *ᵥ (Pi.single a (1 : ℝ) - Pi.single b 1) = 0 := by
    funext x
    have : (R *ᵥ (Pi.single a (1 : ℝ) - Pi.single b 1)) x = R x a - R x b := by
      simp [mulVec, dotProduct, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
    rw [this, symm x a, symm x b, rows x, sub_self, Pi.zero_apply]
  have := pd _ hv
  rw [zero, dotProduct_zero] at this
  exact lt_irrefl _ this

private theorem posDef_pair' [Fintype α] [DecidableEq α] {R : Matrix α α ℝ} (pd : RealPosDef R) (symm : ∀ x y, R x y = R y x)
    {a b : α} (hab : a ≠ b) : 2 * R a b < R a a + R b b := by
  have hv : (Pi.single a (1 : ℝ) - Pi.single b 1 : α → ℝ) ≠ 0 := by
    intro h
    have := congrFun h a
    simp [hab] at this
  have := pd _ hv
  have e1 : (Pi.single a (1 : ℝ) - Pi.single b 1) ⬝ᵥ (R *ᵥ (Pi.single a (1 : ℝ) - Pi.single b 1)) =
      R a a - R a b - R b a + R b b := by
    simp [dotProduct, mulVec, Pi.single_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e1, symm b a] at this
  linarith

/-- **Step 1 of Lemma 33.8**: a positive definite, entrywise positive matrix `R` with constant
diagonal `d`, such that `R ⊗ I` has the structure of Liu and Meng, is `d · T(ρ)` in coordinates
`α ≃ F₂^e` with `0 < ρ_j < 1`. -/
theorem exists_cube_of_tensorLift [Fintype ι] [Fintype α] [DecidableEq α] {H : Matrix ι ι ℂ} (T : TensorForm H α W) [Nonempty α]
    [Nonempty W] (R : Matrix α α ℝ) (symm : ∀ x y, R x y = R y x) (pd : RealPosDef R)
    (pos : ∀ a b, 0 < R a b) (d : ℝ) (diag : ∀ a, R a a = d)
    (classified : NonnegativeClass (tensorLift T R)) :
    ∃ (e : ℕ) (φ : α ≃ Cube e) (ρ : Fin e → ℝ), (∀ j, 0 < ρ j ∧ ρ j < 1) ∧
      ∀ a b, R a b = d * tensor ρ (φ a) (φ b) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hd : 0 < d := diag a₀ ▸ posDef_diag' pd a₀
  have liftDiag : ∀ y, tensorLift T R y y = d := fun y => by
    rw [tensorLift_apply, ite_eq_left rfl, diag]
  obtain ⟨t, block, -, cross, blocks⟩ :=
    SymPlGH.TwoSorted.nonnegativeClass_uniformPositiveTensor_of_constantDiagonal _ d hd liftDiag
      classified
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  let emb (a : α) : ι := T.φ.symm (a, w₀)
  have embRead (a : α) : T.φ (emb a) = (a, w₀) := T.φ.apply_symm_apply _
  let r := block (emb a₀)
  have liftEmb (a b : α) : tensorLift T R (emb a) (emb b) = R a b := by
    rw [tensorLift_apply, embRead, embRead, ite_eq_left rfl]
  have inBlock (a : α) : block (emb a) = r := by
    by_contra h
    have := cross _ _ (Ne.symm h)
    rw [liftEmb] at this
    exact (pos a₀ a).ne' this
  obtain ⟨k, e, hk, ρ, hρ, chart, read⟩ := blocks r
  let ι' (a : α) : {v // block v = r} := ⟨emb a, inBlock a⟩
  let c (a : α) : Cube e := (chart (ι' a)).2
  have Rread (a b : α) : R a b = d * tensor ρ (c a) (c b) := by
    rw [← liftEmb]; exact read (ι' a) (ι' b)
  have cinj : Function.Injective c := by
    intro a b hab
    apply posDef_rows' pd symm
    intro x
    rw [Rread, Rread, hab]
  have ι'surj : Function.Surjective ι' := by
    rintro ⟨v, hv⟩
    have hW : (T.φ v).2 = w₀ := by
      by_contra hne
      have hzero := tensorLift_apply T R (emb a₀) v
      rw [embRead, ite_eq_right (Ne.symm hne)] at hzero
      have hpos := read (ι' a₀) ⟨v, hv⟩
      change tensorLift T R (emb a₀) v = _ at hpos
      rw [hzero] at hpos
      exact (mul_pos hd (tensor_pos hρ _ _)).ne' hpos.symm
    refine ⟨(T.φ v).1, Subtype.ext ?_⟩
    change T.φ.symm ((T.φ v).1, w₀) = v
    rw [← hW]
    exact T.φ.symm_apply_apply v
  have csurj : Function.Surjective c := by
    intro z
    obtain ⟨a, ha⟩ := ι'surj (chart.symm (⟨0, hk⟩, z))
    refine ⟨a, ?_⟩
    change (chart (ι' a)).2 = z
    rw [ha, Equiv.apply_symm_apply]
  let φ := Equiv.ofBijective c ⟨cinj, csurj⟩
  refine ⟨e, φ, ρ, fun j => ⟨hρ j, ?_⟩, Rread⟩
  obtain ⟨b, hb⟩ := csurj (Function.update (c a₀) j (!(c a₀ j)))
  have hab : a₀ ≠ b := by
    intro h
    have := congrFun hb j
    rw [← h] at this
    simp at this
  have flip : tensor ρ (c a₀) (c b) = ρ j := by
    rw [hb, tensor, Finset.prod_eq_single j]
    · simp only [Function.update_self]
      cases c a₀ j <;> simp [Boolean.W]
    · intro i _ hij
      simp [Function.update_of_ne hij]
    · simp
  have key := posDef_pair' pd symm hab
  rw [Rread a₀ b, flip, diag, diag] at key
  nlinarith

/-- The cube numbering of one block of second coordinates. -/
def tensorCubeBlock {H : Matrix ι ι ℂ} (T : TensorForm H α W) {e : ℕ} (φ : α ≃ Cube e) (w₀ : W) :
    Cube e ≃ {y : ι // (T.φ y).2 = w₀} where
  toFun x := ⟨T.φ.symm (φ.symm x, w₀), by simp⟩
  invFun y := φ (T.φ y.val).1
  left_inv x := by simp
  right_inv y := by
    obtain ⟨y, hy⟩ := y
    apply Subtype.ext
    change T.φ.symm (φ.symm (φ (T.φ y).1), w₀) = y
    rw [Equiv.symm_apply_apply, ← hy]
    exact T.φ.symm_apply_apply y

omit [DecidableEq W] in
theorem tensorCubeBlock_read {H : Matrix ι ι ℂ} (T : TensorForm H α W) {e : ℕ} (φ : α ≃ Cube e)
    (w₀ : W) (x : Cube e) : T.φ (tensorCubeBlock T φ w₀ x).val = (φ.symm x, w₀) := by
  simp [tensorCubeBlock]

omit [DecidableEq W] in
/-- On one second coordinate `H` is `γ γ' U`. -/
theorem tensor_sameW {H : Matrix ι ι ℂ} (T : TensorForm H α W) (hV : ∀ w, T.V w w = 1) {y y' : ι}
    (h : (T.φ y).2 = (T.φ y').2) : H y y' = T.g y * T.g y' * T.U (T.φ y).1 (T.φ y').1 := by
  rw [T.formula, h, hV, mul_one]

/-- **The five labels on one block of second coordinates.** Five labels on the indices with
access, read as `I, H ∘ (𝟙 ⊗ I), H̄ ∘ (𝟙 ⊗ I), R ⊗ I, 𝟙 ⊗ I`, give cube labels with access on the
block of one second coordinate, numbered by `φ`. -/
theorem exists_cubeLabels_of_tensor [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype W] {H : Matrix ι ι ℂ} (T : TensorForm H α W) [Nonempty α]
    [Nonempty W] (hU : ∀ p, T.U p p = 1) (hV : ∀ w, T.V w w = 1)
    (hUs : ∀ p p', T.U p p' = T.U p' p) {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (F₀ : ExactFieldPresentation) {e : ℕ} (φ : α ≃ Cube e) (R : Matrix α α ℝ)
    (symm : ∀ x y, R x y = R y x)
    (M5 : Fin 5 → Matrix ι ι F₀.K) (acc : BinaryPaletteAccessU host F₀ M5 cubeCharge)
    (r0 : ∀ y y', M5 0 y y' = if y = y' then 1 else 0)
    (r1 : ∀ y y', F₀.complexEmbedding (M5 1 y y') =
      H y y' * (tensorLift T (Matrix.of fun _ _ => 1) y y' : ℂ))
    (r2 : ∀ y y', F₀.complexEmbedding (M5 2 y y') =
      star (H y y') * (tensorLift T (Matrix.of fun _ _ => 1) y y' : ℂ))
    (r3 : ∀ y y', F₀.complexEmbedding (M5 3 y y') = (tensorLift T R y y' : ℂ))
    (r4 : ∀ y y', F₀.complexEmbedding (M5 4 y y') =
      (tensorLift T (Matrix.of fun _ _ => 1) y y' : ℂ)) :
    ∃ P : CubeLabels e F₀, (∀ x y, P.U x y = T.U (φ.symm x) (φ.symm y)) ∧
      (∀ x y, P.R x y = R (φ.symm x) (φ.symm y)) ∧ BinaryPaletteAccessU host F₀ P.N cubeCharge := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  let block : ι → W := fun y => (T.φ y).2
  have eqWzero : ∀ y y', block y ≠ block y' →
      tensorLift T (Matrix.of fun _ _ => (1 : ℝ)) y y' = 0 := fun y y' hne => by
    rw [tensorLift_apply]
    exact ite_eq_right hne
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
      rw [r3, tensorLift_apply, ite_eq_right hne]; simp
    · change F₀.complexEmbedding (M5 4 y y') = 0
      rw [r4, eqWzero y y' hne]; simp
  have acc4 := binaryPaletteAccessU_block host F₀ M5 cubeCharge acc block vanish 0
    (fun y y' => by rw [r0]; congr) rfl w₀
  let _ : DecidablePred (fun y => block y = w₀) := fun y => Classical.propDecidable _
  have acc5 := binaryPaletteAccessOn_reindex _ (fun _ hg => by exact hg.1) host F₀ _ acc4
    (tensorCubeBlock T φ w₀)
  let cb := tensorCubeBlock T φ w₀
  have sameW : ∀ x y, (T.φ (cb x).val).2 = (T.φ (cb y).val).2 := fun x y => by
    simp only [cb, tensorCubeBlock_read]
  have readA : ∀ x, (T.φ (cb x).val).1 = φ.symm x := fun x => by
    simp only [cb, tensorCubeBlock_read]
  have eqWone : ∀ x y, tensorLift T (Matrix.of fun _ _ => (1 : ℝ)) (cb x).val (cb y).val = 1 :=
    fun x y => by
      rw [tensorLift_apply, ite_eq_left (sameW x y), Matrix.of_apply]
  refine ⟨{ N := fun l x y => M5 l (cb x).val (cb y).val
            g := fun x => T.g (cb x).val
            U := fun x y => T.U (φ.symm x) (φ.symm y)
            R := fun x y => R (φ.symm x) (φ.symm y)
            g_sq := fun x => T.g_sq _
            g_real := fun x => T.star_g _
            U_symm := fun x y => hUs _ _
            U_diag := fun x => hU _
            R_symm := fun x y => symm _ _
            one := fun x y => by rw [r0]; simp [Subtype.ext_iff.symm, cb.injective.eq_iff]
            hE := fun x y => by
              rw [r1, eqWone, tensor_sameW T hV (sameW x y), readA, readA]; push_cast; ring
            hbE := fun x y => by
              rw [r2, eqWone, tensor_sameW T hV (sameW x y), readA, readA, star_mul, star_mul,
                T.star_g, T.star_g]
              push_cast; ring
            hR := fun x y => by
              rw [r3, tensorLift_apply, ite_eq_left (sameW x y)]
              simp only [cb, tensorCubeBlock_read]
            ones := fun x y => by
              apply F₀.complexEmbedding.injective
              rw [r4, map_one]
              change ((tensorLift T (Matrix.of fun _ _ => (1 : ℝ)) (cb x).val (cb y).val : ℝ) : ℂ) = 1
              rw [eqWone]; push_cast; rfl },
    fun x y => rfl, fun x y => rfl, acc5⟩

private theorem parallel_castSucc' {C K : Type} [Mul K] {b : ℕ} (M : Fin b → Matrix C C K)
    (i j : Fin b) (l : Fin b) : parallelProductPalette M i j l.castSucc = M l := by
  simp [parallelProductPalette, l.isLt]

private theorem parallel_last' {C K : Type} [Mul K] {b : ℕ} (M : Fin b → Matrix C C K)
    (i j : Fin b) (x y : C) : parallelProductPalette M i j (Fin.last b) x y = M i x y * M j x y := by
  simp [parallelProductPalette]

private theorem parallelCharge_castSucc' {b : ℕ} (charge : Fin b → ℤ) (i j : Fin b) (l : Fin b) :
    parallelProductCharge charge i j l.castSucc = charge l := by
  simp [parallelProductCharge, l.isLt]

private theorem parallelCharge_last' {b : ℕ} (charge : Fin b → ℤ) (i j : Fin b) :
    parallelProductCharge charge i j (Fin.last b) = charge i + charge j := by
  simp [parallelProductCharge]

/-- **Lemma 33.8 (one component)**, with insertability in the sense of Sections 18 and 31.
Suppose that the problem of the host `P` is not `#P`-hard, and let `L` be a choice whose Hadamard
factor `H = L.core` has unit diagonal. Let `U` be a factor of `H`: a bijection `φ` of the indices
with pairs `(a, r)`, signs `γ` and matrices `U`, `V` with unit diagonal such that
`H((a, r), (a', r')) = γ(a, r) γ(a', r') U(a, a') V(r, r')`. If a matrix `R` on the first
coordinates is insertable at `U`, together with the equality of the second coordinate (the list
of `R ⊗ I` and `𝟙 ⊗ I` is insertable), and `R` is symmetric and positive definite, with a constant
diagonal and with all entries positive, then every entry of `Y₂(U)` is `1`. -/
theorem oneComponent_insertable {q : ℕ} (P : Presentation q) (L : OrdLift P)
    (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P) {α W : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] [Fintype W] [DecidableEq W] [Nonempty W] (T : TensorForm L.core α W)
    (hU : ∀ p, T.U p p = 1) (hV : ∀ w, T.V w w = 1) (R : Matrix α α ℝ)
    (insertable : IndexListInsertable L
      (fun i y y' => ((![tensorLift T R, tensorLift T (Matrix.of fun _ _ => 1)] i y y' : ℝ) : ℂ)))
    (symm : R.IsSymm) (pd : RealPosDef R) (pos : ∀ a b, 0 < R a b) (hd : ∃ d, ∀ a, R a a = d) :
    ∀ a b, bTwo T.U a b = 1 := by
  obtain ⟨d, diag⟩ := hd
  have hHad : L.core.IsHadamard := SymPlGH.Hardness.Ordinary.core_isHadamard
  obtain ⟨hUH, hUs⟩ := T.left_props hHad (ordLift_core_symm L) hdiag hU hV
  have symm' : ∀ x y, R x y = R y x := fun x y => by
    have := congrFun (congrFun symm x) y
    simpa [Matrix.transpose_apply] using this.symm
  have liftNonneg : ∀ i j, 0 ≤ tensorLift T R i j := fun i j => by
    rw [tensorLift_apply]; split_ifs
    · exact (pos _ _).le
    · exact le_rfl
  have liftSymm : ∀ i j, tensorLift T R i j = tensorLift T R j i := fun i j => by
    rw [tensorLift_apply, tensorLift_apply]
    by_cases h : (T.φ i).2 = (T.φ j).2
    · rw [ite_eq_left h, ite_eq_left h.symm, symm']
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
  -- Step 1: `R` is a positive cube
  have classified := nonnegativeClass_of_indexListInsertable L nh insertable 0 (tensorLift T R)
    (fun _ _ => rfl) liftSymm liftNonneg
  obtain ⟨e, φ, ρ, strict, ising⟩ := exists_cube_of_tensorLift T R symm' pd pos d diag classified
  rcases Nat.eq_zero_or_pos e with he | he
  · -- one index
    subst he
    intro a b
    have hab : a = b := φ.injective (Subsingleton.elim _ _)
    subst hab
    exact bTwo_self_general hUH hUs hU a
  -- Step 2: the triangle tensor in a plane class
  obtain ⟨F₀, b, M, charge, one, hp, hm, lab, acc, oneRead, oneCh, hpRead, hpCh, hmRead, hmCh,
    labRead, labCh⟩ := levelAccess_of_indexListInsertable L _ insertable
  have acc1 := binaryPaletteAccessU_parallel P F₀ M charge acc hp (lab 1)
  have acc2 := binaryPaletteAccessU_parallel P F₀ _ _ acc1 hm.castSucc (lab 1).castSucc
  let M1 := parallelProductPalette M hp (lab 1)
  let c1 := parallelProductCharge charge hp (lab 1)
  let M2 := parallelProductPalette M1 hm.castSucc (lab 1).castSucc
  let c2 := parallelProductCharge c1 hm.castSucc (lab 1).castSucc
  let ι5 : Fin 5 → Fin (b + 1 + 1) :=
    ![one.castSucc.castSucc, (Fin.last b).castSucc, Fin.last (b + 1), (lab 0).castSucc.castSucc,
      (lab 1).castSucc.castSucc]
  have acc3 := binaryPaletteAccessU_sub P F₀ M2 c2 ι5 acc2
  have charges : c2 ∘ ι5 = cubeCharge := by
    funext l
    fin_cases l <;>
      simp [c2, c1, ι5, cubeCharge, parallelCharge_castSucc', parallelCharge_last', oneCh, hpCh,
        hmCh, labCh]
  rw [charges] at acc3
  have M2c (l : Fin b) : M2 l.castSucc.castSucc = M l := by
    simp only [M2, M1, parallel_castSucc']
  have lab1Read : ∀ y y', F₀.complexEmbedding (M (lab 1) y y') =
      (tensorLift T (Matrix.of fun _ _ => 1) y y' : ℂ) := fun y y' => by
    rw [labRead 1]; rfl
  obtain ⟨P₀, hUP, hRP, accP⟩ := exists_cubeLabels_of_tensor T hU hV hUs P F₀ φ R symm'
    (M2 ∘ ι5) acc3
    (fun y y' => by simp only [Function.comp_apply, ι5, Matrix.cons_val_zero, M2c, oneRead])
    (fun y y' => by
      change F₀.complexEmbedding (M2 (Fin.last b).castSucc y y') = _
      simp only [M2, parallel_castSucc', M1, parallel_last', map_mul, hpRead, lab1Read])
    (fun y y' => by
      change F₀.complexEmbedding (M2 (Fin.last (b + 1)) y y') = _
      simp only [M2, parallel_last', M1, parallel_castSucc', map_mul, hmRead, lab1Read]
      rfl)
    (fun y y' => by
      change F₀.complexEmbedding (M2 (lab 0).castSucc.castSucc y y') = _
      rw [M2c, labRead 0]; rfl)
    (fun y y' => by
      change F₀.complexEmbedding (M2 (lab 1).castSucc.castSucc y y') = _
      rw [M2c, lab1Read])
  let Pc := P₀.mapField F₀.conjugateExtensionMap (conjugateExtensionMap_complex F₀)
  have accQ := P₀.access_mapField P F₀.conjugateExtensionMap (conjugateExtensionMap_complex F₀) accP
  let d0 := Classical.arbitrary α
  have hdpos : 0 < d := by
    have := pd (Pi.single d0 1) (by simp)
    rw [← diag d0]
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
  obtain ⟨G, group, C, hmem, hform⟩ := Pc.exists_class P nh accQ
    (conj_mem_coeffField_conjugateExtension F₀) strict d hdpos
    (fun x y => by
      change P₀.R x y = _
      rw [hRP, ising]; simp)
    Extract.matchgateExtraction (fun group C => cut_binaries C)
  have same : Pc.triTensor = triangleTensor T.U φ := by
    funext l
    change P₀.U _ _ * star (P₀.U _ _) * star (P₀.U _ _) = _
    rw [hUP, hUP, hUP]
    rfl
  rw [same] at hmem
  -- Steps 3 and 4: the triangle is a product over the bits
  have hnz : ∃ x : Fin (2 + 1) → Cube e, triangleTensor T.U φ (List.ofFn x) ≠ 0 := by
    refine ⟨fun _ => cube0, ?_⟩
    simp only [triangleTensor, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero,
      List.getD_cons_succ]
    have u := fun x y => Unitary.mul_star_self_of_mem (hUH.apply_mem x y)
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> intro h0
    · have := u (φ.symm cube0) (φ.symm cube0); rw [h0, zero_mul] at this; exact zero_ne_one this
    · have := u (φ.symm cube0) (φ.symm cube0)
      rw [star_eq_zero.mp h0, zero_mul] at this; exact zero_ne_one this
    · have := u (φ.symm cube0) (φ.symm cube0)
      rw [star_eq_zero.mp h0, zero_mul] at this; exact zero_ne_one this
  obtain ⟨tt, htt⟩ := C.three_product_of_normalized he (hform he) hmem hnz
  refine bTwo_eq_one_of_triangleProduct hUH hUs hU φ tt fun c a b => ?_
  have := htt c a b
  simpa [triangleTensor] using this

end SymPlGH.Paper.OneComponent
