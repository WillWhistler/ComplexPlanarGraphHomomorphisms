module

public import SymPlGH.Paper.Section14C8CarrierCodes
public import SymPlGH.Paper.Section14C8OtherStrandsRoute
public import SymPlGH.Even.Direct.CarrierWReader

/-!
# The algebras of the sides of `C₈` through a range of the squares, at the route

Section 14, the worked instance "The matrix `C₈` on two parallel edges", Table 17, the row of the ranges of the
squares `W^{(1)}`, `W^{(3)}`, the columns `𝒜_L` and `𝒜_R`: at `e_J` both go by `r₀`. Here for the formal passages
`carrierPass tag .left` and `carrierPass tag .right` of the codes of the two sides through the carrier of a label of
half-degree one, at every choice of the route data, the atoms being read by their labels:

* `carrierPass_eq_of_cable`: a passage fixed by a cable identity is the compression of the cable;
* `leftCarrierOp_entry`, `rightCarrierOp_entry`: the passages of the two colours through the carrier, of rank one on
  the lines at every pair of colours;
* `carrierPass_left_C8`, `carrierPass_right_C8`: **on every line `J` the label `g` goes to `-g`, the line is kept, with
  the coefficient `1`**.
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

/-! ## A passage fixed by a cable identity -/

theorem carrierPass_eq_of_cable {Line I Atom : Type} [Fintype Line] [DecidableEq Line] [Fintype I] [DecidableEq I]
    [Fintype Atom] [DecidableEq Atom] (Op : Matrix (Line × I) (I × Line) ℂ) (Jc : Matrix (I × I) Atom ℂ)
    (iso : Jcᴴ * Jc = 1) (Pass : Matrix (Line × Atom) (Atom × Line) ℂ)
    (cable : successiveCablePassage Op Op * (Jc ⊗ₖ (1 : Matrix Line Line ℂ)) = ((1 : Matrix Line Line ℂ) ⊗ₖ Jc) * Pass) :
    Pass = ((1 : Matrix Line Line ℂ) ⊗ₖ Jc)ᴴ * (successiveCablePassage Op Op * (Jc ⊗ₖ (1 : Matrix Line Line ℂ))) := by
  rw [cable, ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, iso, Matrix.one_kronecker_one, Matrix.one_mul]

theorem line_sum3 {Line I : Type} [Fintype Line] [DecidableEq Line] [Fintype I] (Y : Line)
    (f : Line → I → I → ℂ) :
    ∑ x : Line, ∑ u : I, ∑ s : I, (if x = Y then f x u s else 0) = ∑ u : I, ∑ s : I, f Y u s := by
  rw [Finset.sum_eq_single Y]
  · simp
  · intro x _ hx; simp [hx]
  · simp

theorem compression_apply {Line I Atom : Type} [Fintype Line] [DecidableEq Line] [Fintype I] [DecidableEq I]
    [Fintype Atom] [DecidableEq Atom] (Op : Matrix (Line × I) (I × Line) ℂ) (Jc : Matrix (I × I) Atom ℂ)
    (Y Y' : Line) (k J : Atom) :
    (((1 : Matrix Line Line ℂ) ⊗ₖ Jc)ᴴ * (successiveCablePassage Op Op * (Jc ⊗ₖ (1 : Matrix Line Line ℂ)))) (Y, k) (J, Y') =
      ∑ m : Line, ∑ u : I, ∑ s : I, ∑ u₂ : I, ∑ s₂ : I,
        star (Jc (u, s) k) * (Op (Y, u) (u₂, m) * Op (m, s) (s₂, Y')) * Jc (u₂, s₂) J := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply,
    successiveCablePassage, passageBlock, Fintype.sum_prod_type]
  simp only [star_mul', apply_ite star, star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine (line_sum3 Y (fun x u s => ∑ u₂ : I, ∑ s₂ : I, ∑ m : Line,
    star (Jc (u, s) k) * (Op (x, u) (u₂, m) * Op (m, s) (s₂, Y') * Jc (u₂, s₂) J))).trans ?_
  calc _ = ∑ u : I, ∑ s : I, ∑ m : Line, ∑ u₂ : I, ∑ s₂ : I,
        star (Jc (u, s) k) * (Op (Y, u) (u₂, m) * Op (m, s) (s₂, Y')) * Jc (u₂, s₂) J := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => ?_
        refine (Finset.sum_congr rfl fun u₂ _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun s₂ _ => ?_
        ring
    _ = _ := by
        refine (Finset.sum_congr rfl fun u _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]

theorem sum5_reorder {L A : Type} [Fintype L] [Fintype A] (F : L → A → A → A → A → ℂ) :
    ∑ m, ∑ u, ∑ s, ∑ u₂, ∑ s₂, F m u s u₂ s₂ = ∑ m, ∑ u₂, ∑ s₂, ∑ s, ∑ u, F m u s u₂ s₂ := by
  refine Finset.sum_congr rfl fun m _ => ?_
  calc ∑ u, ∑ s, ∑ u₂, ∑ s₂, F m u s u₂ s₂ = ∑ u, ∑ u₂, ∑ s, ∑ s₂, F m u s u₂ s₂ :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ u₂, ∑ u, ∑ s, ∑ s₂, F m u s u₂ s₂ := Finset.sum_comm
    _ = ∑ u₂, ∑ u, ∑ s₂, ∑ s, F m u s u₂ s₂ :=
        Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ u₂, ∑ s₂, ∑ u, ∑ s, F m u s u₂ s₂ := Finset.sum_congr rfl fun u₂ _ => Finset.sum_comm
    _ = ∑ u₂, ∑ s₂, ∑ s, ∑ u, F m u s u₂ s₂ :=
        Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun s₂ _ => Finset.sum_comm

/-- **The passage of a labelled code through a carrier with lines of rank one.** -/
theorem compression_labelled {Line Atom : Type} [Fintype Line] [DecidableEq Line] [Fintype Atom] [DecidableEq Atom]
    (cn : Line → ZMod 4) (hcn : Function.Bijective cn) (lb : Atom → ZMod 4)
    (Op : Matrix (Line × Fin 8) (Fin 8 × Line) ℂ) (κ : ℂ) (B : ZMod 4 → ZMod 4 → Fin 8 → Fin 8 → GaussianInt)
    (hOp : ∀ c l l₂ c', Op (c, l) (l₂, c') = κ * toC (B (cn c) (cn c') l₂ l))
    (Jc : Matrix (Fin 8 × Fin 8) Atom ℂ)
    (hJ : ∀ u s a, Jc (u, s) a = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 / 4)) * toC (ZElit (lb a) u s))
    (Y Y' : Line) (k J : Atom) :
    (((1 : Matrix Line Line ℂ) ⊗ₖ Jc)ᴴ * (successiveCablePassage Op Op * (Jc ⊗ₖ (1 : Matrix Line Line ℂ)))) (Y, k) (J, Y') =
      κ ^ 2 / 32 * toC (kOf B (cn Y) (lb k) (lb J) (cn Y')) := by
  rw [compression_apply, sum5_reorder]
  simp only [hOp, hJ]
  refine (Fintype.sum_bijective cn hcn _ (fun m' : ZMod 4 => ∑ u₂ : Fin 8, ∑ s₂ : Fin 8, ∑ s : Fin 8, ∑ u : Fin 8,
      star ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 / 4)) * toC (ZElit (lb k) u s)) *
        (κ * toC (B (cn Y) m' u₂ u) * (κ * toC (B m' (cn Y') s₂ s))) *
          ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 / 4)) * toC (ZElit (lb J) u₂ s₂))) (fun m => rfl)).trans ?_
  unfold kOf
  have sc := inv_sqrt_two_mul
  simp only [map_sum, map_mul, Finset.mul_sum, star_mul', ← star_toComplex, star_inv₀, star_sqrt_two, star_div₀,
    star_one, star_ofNat]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun s₂ _ =>
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
  linear_combination (κ ^ 2 * star (toC (ZElit (lb k) u s)) * toC (B (cn Y) m u₂ u) * toC (B m (cn Y') s₂ s) *
    toC (ZElit (lb J) u₂ s₂) / 16) * sc

/-! ## The carriers at the route -/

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

local notation "read" => D.presentation.field.complexEmbedding
local notation "conj" => DR.control.conjugate
local notation "rows" => rightPowerConjugateRows (P := D.presentation) conj 2

theorem betaOf_mod (a b : ℕ) : betaOf a b = betaOf (a % 4) (b % 4) := by
  funext c l₂ l
  simp only [betaOf]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [c8_pow_mod l₂ y a, c8_pow_mod l y b]

include hc8 in
/-- **The passage of the left colour through the carrier of a label of half-degree one**: of rank one on the lines,
`(1/16) β(c, l₂, l) conj β(c', l₂, l)`. -/
theorem leftCarrierOp_entry (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val = 1)
    (c c' : FieldReaderClass rows) (l l₂ : Fin 8) :
    (C.packetAt DL.control tag).val.left.operator (c, l) (l₂, c') =
      (1 / 16 : ℂ) * toC (bLOf tag.start.val.val tag.finish.val.val (classNum conj c) (classNum conj c') l₂ l) := by
  have compatible := DR.control.compatible
  have hw := chart_width_eq_two read conj compatible hc8 C.fine
  rw [C.packetAt_leftRead DL.control tag]
  have hV : (D.rightCarryChartForControl (half := tag.power.val) DR.control C.positive C.hadamard C.fine
      (C.coarse tag.power)).carryChart = phasedClassChart (fieldReaderClass rows) 2 (fun _ => (1 : ℂ)) := by
    show phasedClassChart (fieldReaderClass rows) C.fine.width
      (read ∘ fun x => fieldReaderPhase conj rows 8 x ^ tag.power.val) = _
    rw [hw]
    congr 1
    funext x
    simp only [Function.comp_apply, fieldReaderPhase_eq_one read conj compatible hc8, one_pow, map_one]
  rw [hV, LeafF8.restrictProbePassage_apply']
  have term : ∀ y y' : Fin 8, star (phasedClassChart (fieldReaderClass rows) 2 (fun _ => (1 : ℂ)) y c) *
      ((((8 : ℕ) : ℂ))⁻¹ • leftChargedCycleMatrix read tag.start.val tag.finish.val) (y, l) (l₂, y') *
      phasedClassChart (fieldReaderClass rows) 2 (fun _ => (1 : ℂ)) y' c' =
      (1 / 16 : ℂ) * toC ((if (y.val : ZMod 4) = classNum conj c then
        star (c8 l₂ y ^ tag.start.val.val) * c8 l y ^ tag.finish.val.val else 0) *
        star (if (y'.val : ZMod 4) = classNum conj c' then
          star (c8 l₂ y' ^ tag.start.val.val) * c8 l y' ^ tag.finish.val.val else 0)) := by
    intro y y'
    simp only [LeafF8.neutralWeight, fieldReaderClass_eq_iff_classNum read conj compatible hc8, Matrix.smul_apply,
      leftChargedCycleMatrix, Matrix.of_apply, leftChargedCycleVector, smul_eq_mul, map_pow, hc8]
    by_cases h1 : (y.val : ZMod 4) = classNum conj c <;> by_cases h2 : (y'.val : ZMod 4) = classNum conj c' <;>
      simp only [h1, h2, ite_true, ite_false, star_zero, zero_mul, mul_zero, map_zero, star_inv_sqrt_two]
    have h2' := inv_sqrt_two_mul
    simp only [map_mul, map_pow, ← star_toComplex, star_mul', star_pow, star_star]
    push_cast
    linear_combination ((1 / 8 : ℂ) * (star (toC (c8 l₂ y)) ^ tag.start.val.val * toC (c8 l y) ^ tag.finish.val.val *
      (toC (c8 l₂ y') ^ tag.start.val.val * star (toC (c8 l y')) ^ tag.finish.val.val))) * h2'
  simp only [term]
  simp only [← Finset.mul_sum, ← map_sum]
  congr 2
  simp only [bLOf, betaOf, star_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]

include hc8 in
theorem rightOp_aux (positive : 0 < 8) (hadamard : D.presentation.complexMatrix.IsHadamard)
    (fine coarse : FieldReaderClassChart conj rows 8) [Fintype (FieldReaderClass rows)]
    (a b a₀ b₀ : Fin period) (k k₂ : FieldReaderClass rows) :
    let T := D.rightCarryChartForControl (half := 1) DR.control positive hadamard fine coarse
    ∀ (i i₂ : Fin 8), rightCarryPassage T.parent (read ∘ T.transition)
        (successiveCarrierPassage (rightPowerRightMatrix read conj coarse a b)
          (reverseEndCoarsePassage (rightPowerRightMatrix read conj fine a₀ b₀))) (k, i) (i₂, k₂) =
      (1 / 16777216 : ℂ) * toC (bROf (uu a.val b.val) (reOf (uu a₀.val b₀.val)) (classNum conj k) (classNum conj k₂)
        i₂ i) := by
  intro T i i₂
  have compatible := DR.control.compatible
  have hparent : ∀ j : FieldReaderClass rows, T.parent j = j := by
    intro j
    show fieldReaderClass rows (fieldReaderRepresentative rows j) = _
    exact fieldReaderClass_representative rows j
  have hphase : ∀ j : FieldReaderClass rows, read (T.transition j) = 1 := by
    intro j
    show read (fieldReaderPhase conj rows 8 (fieldReaderRepresentative rows j)) = 1
    rw [fieldReaderPhase_eq_one read conj compatible hc8, map_one]
  rw [LeafF8.rightCarryPassage_apply, Function.comp_apply, Function.comp_apply, hphase, hphase, hparent, hparent,
    LeafF8.successiveCarrierPassage_apply]
  simp only [rightPowerRightMatrix_apply read conj compatible hc8 coarse,
    reverseEndFine_apply read conj compatible hc8 fine, bROf, map_sum, map_mul, Finset.mul_sum, star_one, one_mul,
    mul_one]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

include hc8 in
/-- **The passage of the right colour through the carrier of a label of half-degree one**: `2⁻²⁴` times the Gaussian
integer `bROf` of its source path and of the base path. -/
theorem rightCarrierOp_entry (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val = 1)
    (k k₂ : FieldReaderClass rows) (i i₂ : Fin 8) :
    (C.packetAt DL.control tag).val.right.operator (k, i) (i₂, k₂) =
      (1 / 16777216 : ℂ) * toC (bROf (uu tag.start.val.val tag.finish.val.val)
        (reOf (uu C.baseStart.val.val C.baseFinish.val.val)) (classNum conj k) (classNum conj k₂) i₂ i) := by
  rw [C.packetAt_rightRead DL.control tag]
  obtain ⟨⟨⟨p, hp⟩, st, fi⟩, law⟩ := tag
  simp only at hk
  subst hk
  exact rightOp_aux D DR hc8 C.positive C.hadamard C.fine (C.coarse ⟨1, hp⟩) st.val fi.val C.baseStart.val
    C.baseFinish.val k k₂ i i₂

theorem kOf_of_left (a b : ℕ) (hb : b % 2 = 1) (hab : a % 4 = (b + 2) % 4) (Y k J Y' : ZMod 4) :
    kOf (bLOf a b) Y k J Y' = if Y = Y' ∧ k = -J then 8192 else 0 := by
  have hB : bLOf a b = bLOf (a % 4) (b % 4) := by
    funext c c' l₂ l; simp only [bLOf]; rw [betaOf_mod a b]
  rw [hB]
  rcases odd_pair_mod a b hb hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rw [show bLOf 3 1 = bL31 from funext fun c => funext fun c' => funext fun l₂ => funext fun l => bL31_eq c c' l₂ l,
      kOf_eq _ _ gL31_eq, kGL31]
  · rw [show bLOf 1 3 = bL13 from funext fun c => funext fun c' => funext fun l₂ => funext fun l => bL13_eq c c' l₂ l,
      kOf_eq _ _ gL13_eq, kGL13]

theorem kOf_of_right (a b a₀ b₀ : ℕ) (hb : b % 2 = 1) (hab : a % 4 = (b + 2) % 4) (hb₀ : b₀ % 2 = 1)
    (hab₀ : a₀ % 4 = (b₀ + 2) % 4) (Y k J Y' : ZMod 4) :
    kOf (bROf (uu a b) (reOf (uu a₀ b₀))) Y k J Y' = if Y = Y' ∧ k = -J then 32 * 2 ^ 48 else 0 := by
  have hR : reOf (uu a₀ b₀) = re31 ∨ reOf (uu a₀ b₀) = re13 := by
    rcases uu_of_pair a₀ b₀ hb₀ hab₀ with h | h
    · left; rw [h]; funext c c' u u₂; exact re31_eq c c' u u₂
    · right; rw [h]; funext c c' u u₂; exact re13_eq c c' u u₂
  have f4 : ∀ {X : ZMod 4 → ZMod 4 → Fin 8 → Fin 8 → GaussianInt} {Y' : ZMod 4 → ZMod 4 → Fin 8 → Fin 8 → GaussianInt},
      (∀ c c' l₂ l, X c c' l₂ l = Y' c c' l₂ l) → X = Y' :=
    fun h => funext fun c => funext fun c' => funext fun l₂ => funext fun l => h c c' l₂ l
  rcases uu_of_pair a b hb hab with h | h <;> rcases hR with h' | h' <;> rw [h, h']
  · rw [f4 bR3131_eq, kOf_eq _ _ gR3131_eq, kGR3131]
  · rw [f4 bR3113_eq, kOf_eq _ _ gR3113_eq, kGR3113]
  · rw [f4 bR1331_eq, kOf_eq _ _ gR1331_eq, kGR1331]
  · rw [f4 bR1313_eq, kOf_eq _ _ gR1313_eq, kGR1313]

include hc8 hcodeL hcardL in
/-- **Table 17, `𝒜_L` at a range of the squares**: through the carrier of a label of half-degree one, on every line
`J`, the label `g` of the algebra of the left side goes to `-g`, the line kept, with the coefficient `1`. -/
theorem carrierPass_left_C8 (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val = 1)
    (Y Y' : FieldReaderClass rows) (k J : Fin L.split.blockCount) :
    carrierPass D DL DR C tag .left (Y, k) (J, Y') =
      if Y = Y' ∧ lab hcodeL hcardL k = -lab hcodeL hcardL J then 1 else 0 := by
  have compatible := DR.control.compatible
  have h4 : 4 ∣ period := four_dvd_of_torsion D hc8 (C.torsion 0 1)
  have h4' : 4 ∣ phasePeriod := four_dvd_of_torsion D hc8 (C.phaseTorsion 0 1)
  have hab : tag.start.val.val % 4 = (tag.finish.val.val + 2) % 4 := law_mod4 h4 tag.property hk
  have eq : carrierPass D DL DR C tag .left = _ := carrierPass_eq_of_cable _ _
    (L.codeAtomProbeChart_isometry DL.root) _ (carrierPass_left_cable D DL DR C tag)
  rw [eq, compression_labelled (classNum conj) (classNum_bijective read conj compatible hc8) (lab hcodeL hcardL) _
    (1 / 16) _ (fun c l l₂ c' => leftCarrierOp_entry D DL DR C hc8 tag hk c c' l l₂) _
    (fun u s a => chart_entry D hcodeL hcardL DL.root a u s),
    kOf_of_left _ _ (odd_of_coprime4 h4' tag.finish.property) hab]
  have hinj := classNum_injective read conj compatible hc8
  by_cases h : Y = Y' ∧ lab hcodeL hcardL k = -lab hcodeL hcardL J
  · rw [if_pos ⟨congrArg _ h.1, h.2⟩, if_pos h]; simp [map_ofNat]; norm_num
  · have : ¬ (classNum conj Y = classNum conj Y' ∧ lab hcodeL hcardL k = -lab hcodeL hcardL J) :=
      fun e => h ⟨hinj e.1, e.2⟩
    rw [if_neg this, if_neg h]; simp

include hc8 hcodeT hcardT in
/-- **Table 17, `𝒜_R` at a range of the squares**: through the carrier of a label of half-degree one, on every line
`J`, the label `g` of the algebra of the right side goes to `-g`, the line kept, with the coefficient `1`. -/
theorem carrierPass_right_C8 (tag : RightCarryLabel period phasePeriod) (hk : tag.power.val = 1)
    (Y Y' : FieldReaderClass rows) (k J : Fin T.split.blockCount) :
    carrierPass D DL DR C tag .right (Y, k) (J, Y') =
      if Y = Y' ∧ lab hcodeT hcardT k = -lab hcodeT hcardT J then 1 else 0 := by
  have compatible := DR.control.compatible
  have h4 : 4 ∣ period := four_dvd_of_torsion D hc8 (C.torsion 0 1)
  have h4' : 4 ∣ phasePeriod := four_dvd_of_torsion D hc8 (C.phaseTorsion 0 1)
  have hab : tag.start.val.val % 4 = (tag.finish.val.val + 2) % 4 := law_mod4 h4 tag.property hk
  have hab₀ : C.baseStart.val.val % 4 = (C.baseFinish.val.val + 2) % 4 := by
    have := C.basePath.of_dvd h4
    unfold Nat.ModEq at this
    omega
  have eq : carrierPass D DL DR C tag .right = _ := carrierPass_eq_of_cable _ _
    (T.codeAtomProbeChart_isometry DR.root) _ (carrierPass_right_cable D DL DR C tag)
  rw [eq, compression_labelled (classNum conj) (classNum_bijective read conj compatible hc8) (lab hcodeT hcardT) _
    (1 / 16777216) _ (fun c l l₂ c' => rightCarrierOp_entry D DL DR C hc8 tag hk c c' l l₂) _
    (fun u s a => chart_entry D hcodeT hcardT DR.root a u s),
    kOf_of_right _ _ _ _ (odd_of_coprime4 h4' tag.finish.property) hab
      (odd_of_coprime4 h4' C.baseFinish.property) hab₀]
  have hinj := classNum_injective read conj compatible hc8
  by_cases h : Y = Y' ∧ lab hcodeT hcardT k = -lab hcodeT hcardT J
  · rw [if_pos ⟨congrArg _ h.1, h.2⟩, if_pos h]; simp [map_ofNat]; norm_num
  · have : ¬ (classNum conj Y = classNum conj Y' ∧ lab hcodeT hcardT k = -lab hcodeT hcardT J) :=
      fun e => h ⟨hinj e.1, e.2⟩
    rw [if_neg this, if_neg h]; simp

end Route

end SymPlGH.Paper.RouteC8
