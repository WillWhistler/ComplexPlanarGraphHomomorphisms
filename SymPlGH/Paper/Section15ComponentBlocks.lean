module

public import SymPlGH.Paper.Section15CutComponents
public import SymPlGH.Evaluation.Odd.Selection.SuperBlocks
public import SymPlGH.Evaluation.Odd.Selection.BlockUnits

/-!
# The blocks of the vacuum of a matching cut are the blocks over its unit components

For a matching cut `A` with unit components `κ` (`Comp A`), the cut on `κ` (`compCut A κ`) has one common unit
component and so, with the trivial parity, its graded blocks (`compBlocks A κ`, the `superBlocks` of the trivial
parity). Carried back by the isometry `v_κ` onto the range of `κ`:

* `compLift κ y = v_κ y v_κᴴ`: a central element of the vacuum of the cut on `κ` lifts to a central element of the
  vacuum of `A` (`compLift_central`), and conversely the compression `v_κᴴ x v_κ` of a central element of the
  vacuum of `A` is central in the vacuum of the cut (`compress_central`);
* `sumBlock ⟨κ, a⟩ = v_κ p_(κ,a) v_κᴴ`: **the blocks over all components together**, orthogonal nonzero
  projections (`sumBlock_mul`, `sumBlock_ne_zero`) spanning the centre of the vacuum of `A` (`central_mem_span_sumBlock`);
* `card_blocks_sum`: **the number of blocks of the vacuum of `A` is the sum over the unit components of the numbers
  of graded blocks of the cuts on them**, `Σ_κ r_κ = r`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Odd.Selection.MatchingCutAlgebra

variable {A : MatchingCutAlgebra}

variable (A) in
/-- **The cut on a unit component with the trivial parity.** -/
abbrev compSuper (κ : Comp A) : SuperCutAlgebra := (compCut A κ).trivialParity (compCut_factor κ)

variable (A) in
/-- **The graded blocks of the vacuum of the cut on a unit component.** -/
abbrev compBlocks (κ : Comp A) : CentralBlocks (compCut A κ) := (compSuper A κ).superBlocks

/-- With the trivial parity the even centre is the centre of the vacuum. -/
theorem evenCentral_trivial_iff (B : MatchingCutAlgebra) (hfac : B.Factor)
    (x : Matrix (B.trivialParity hfac).ι (B.trivialParity hfac).ι ℂ) :
    (B.trivialParity hfac).EvenCentral x ↔ B.grading.Central x := by
  have e : (B.trivialParity hfac).γ = 1 := by
    show SymPlGH.Algebra.Super.gradingOp (0 : B.ι → ZMod 2) = 1
    simp [SymPlGH.Algebra.Super.gradingOp, SymPlGH.Algebra.Super.sgn_zero]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rw [e, Matrix.one_mul, Matrix.mul_one]

theorem compBlocks_central (κ : Comp A) (a : Fin (compBlocks A κ).r) :
    (compCut A κ).grading.Central ((compBlocks A κ).p a) :=
  ((compBlocks A κ).p_mem a).1

theorem vH_mul_comp (κ : Comp A) : (compV κ)ᴴ * κ.1 = (compV κ)ᴴ := by
  rw [← compV_proj, ← Matrix.mul_assoc, compV_iso, Matrix.one_mul]

theorem comp_mul_v (κ : Comp A) : κ.1 * compV κ = compV κ := by
  rw [← compV_proj, Matrix.mul_assoc, compV_iso, Matrix.mul_one]

/-- **A central element of the vacuum of the cut on a component**, in the coordinates of the range: an element of
the compressed vacuum commuting with every compressed vacuum element. -/
def CutCentral (κ : Comp A) (y : Matrix (Fin (compR κ)) (Fin (compR κ)) ℂ) : Prop :=
  y ∈ (A.part 0).map (compressLin (compV κ)) ∧
    ∀ c ∈ A.part 0, y * ((compV κ)ᴴ * c * compV κ) = ((compV κ)ᴴ * c * compV κ) * y

/-- The graded block `a` of the cut on a component, in the coordinates of the range. -/
def blockP (κ : Comp A) (a : Fin (compBlocks A κ).r) : Matrix (Fin (compR κ)) (Fin (compR κ)) ℂ :=
  (compBlocks A κ).p a

theorem blockProgram_cutCentral (κ : Comp A) (a : Fin (compBlocks A κ).r) : CutCentral κ (blockP κ a) := by
  have h := compBlocks_central κ a
  refine ⟨h.1, fun c hc => ?_⟩
  have hm : compressLin (compV κ) c ∈ (A.part 0).map (compressLin (compV κ)) :=
    Submodule.mem_map.mpr ⟨c, hc, rfl⟩
  exact h.2 _ hm

theorem blockProgram_mul (κ : Comp A) (a b : Fin (compBlocks A κ).r) :
    blockP κ a * blockP κ b = if a = b then blockP κ a else 0 :=
  (compBlocks A κ).mul a b

theorem blockProgram_ne_zero (κ : Comp A) (a : Fin (compBlocks A κ).r) : blockP κ a ≠ 0 :=
  (compBlocks A κ).ne_zero a

theorem cutCentral_span (κ : Comp A) {y : Matrix (Fin (compR κ)) (Fin (compR κ)) ℂ} (hy : CutCentral κ y) :
    ∃ t : Fin (compBlocks A κ).r → ℂ, y = ∑ a, t a • blockP κ a := by
  have hc : (compCut A κ).grading.Central y := by
    refine ⟨hy.1, fun c hc => ?_⟩
    have hc2 : (show Matrix (Fin (compR κ)) (Fin (compR κ)) ℂ from c) ∈ (A.part 0).map (compressLin (compV κ)) := hc
    obtain ⟨c', hc', hcc⟩ := Submodule.mem_map.mp hc2
    have e := hy.2 c' hc'
    rw [compressLin_apply] at hcc
    rw [hcc] at e
    exact e
  exact (compBlocks A κ).span y ((evenCentral_trivial_iff (compCut A κ) (compCut_factor κ) y).mpr hc)

/-- The lift of an element of the cut on a component. -/
def compLift (κ : Comp A) (y : Matrix (Fin (compR κ)) (Fin (compR κ)) ℂ) : Matrix A.ι A.ι ℂ :=
  compV κ * y * (compV κ)ᴴ

/-- **A central element of the vacuum of the cut on a component lifts to a central element of the vacuum.** -/
theorem compLift_central (κ : Comp A) {y : Matrix (Fin (compR κ)) (Fin (compR κ)) ℂ}
    (hy : CutCentral κ y) : A.grading.Central (compLift κ y) := by
  obtain ⟨hy0, hyc⟩ := hy
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hy0
  simp only [compressLin_apply] at hyc ⊢
  have hκ0 : κ.1 ∈ A.part 0 := κ.2.vac.1
  have e : compLift κ ((compV κ)ᴴ * b * compV κ) = κ.1 * b * κ.1 := by
    simp only [compLift, ← Matrix.mul_assoc]
    rw [compV_proj, Matrix.mul_assoc _ _ (compV κ)ᴴ, compV_proj]
  refine ⟨?_, fun c hc => ?_⟩
  · rw [e]
    have h1 := A.mul_mem hκ0 hb
    rw [add_zero] at h1
    have h2 := A.mul_mem h1 hκ0
    rwa [add_zero] at h2
  · have hcomm := hyc c hc
    have hck : κ.1 * c = c * κ.1 := comp_commute κ hc
    have l1 : (compV κ)ᴴ * c = (compV κ)ᴴ * c * compV κ * (compV κ)ᴴ := by
      rw [Matrix.mul_assoc _ (compV κ), compV_proj, Matrix.mul_assoc, ← hck, ← Matrix.mul_assoc, vH_mul_comp]
    have l2 : c * compV κ = compV κ * (compV κ)ᴴ * c * compV κ := by
      rw [compV_proj, hck, Matrix.mul_assoc, comp_mul_v]
    set y := (compV κ)ᴴ * b * compV κ
    calc compLift κ y * c = compV κ * y * ((compV κ)ᴴ * c * compV κ) * (compV κ)ᴴ := by
          rw [compLift]
          conv_lhs => rw [Matrix.mul_assoc (compV κ * y), l1]
          simp only [Matrix.mul_assoc]
      _ = compV κ * ((compV κ)ᴴ * c * compV κ) * y * (compV κ)ᴴ := by
          rw [Matrix.mul_assoc (compV κ) y, hcomm, ← Matrix.mul_assoc]
      _ = c * compLift κ y := by
          rw [compLift]
          simp only [← Matrix.mul_assoc]
          rw [← l2]

/-- **The compression of a central element of the vacuum is central in the vacuum of the cut.** -/
theorem compress_central (κ : Comp A) {x : Matrix A.ι A.ι ℂ} (hx : A.grading.Central x) :
    CutCentral κ ((compV κ)ᴴ * x * compV κ) := by
  refine ⟨Submodule.mem_map.mpr ⟨x, hx.1, rfl⟩, fun c' hc' => ?_⟩
  have hxk : x * κ.1 = κ.1 * x := (κ.2.vac.2 0 x hx.1).symm
  calc (compV κ)ᴴ * x * compV κ * ((compV κ)ᴴ * c' * compV κ)
      = (compV κ)ᴴ * x * κ.1 * c' * compV κ := by rw [← compV_proj]; simp only [Matrix.mul_assoc]
    _ = (compV κ)ᴴ * (x * c') * compV κ := by
        rw [Matrix.mul_assoc _ x, hxk, ← Matrix.mul_assoc, vH_mul_comp]; simp only [Matrix.mul_assoc]
    _ = (compV κ)ᴴ * (c' * x) * compV κ := by rw [hx.2 c' hc']
    _ = (compV κ)ᴴ * c' * κ.1 * x * compV κ := by
        rw [Matrix.mul_assoc (compV κ)ᴴ c' κ.1, ← comp_commute κ hc', ← Matrix.mul_assoc (compV κ)ᴴ κ.1 c',
          vH_mul_comp]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [← compV_proj]; simp only [Matrix.mul_assoc]

/-! ### The blocks over all components -/

variable (A) in
/-- **The blocks of the vacuum over all unit components**: `v_κ p_(κ,a) v_κᴴ`. -/
def sumBlock (i : Σ κ : Comp A, Fin (compBlocks A κ).r) : Matrix A.ι A.ι ℂ :=
  compLift i.1 (blockP i.1 i.2)

theorem sumBlock_central (i : Σ κ : Comp A, Fin (compBlocks A κ).r) : A.grading.Central (sumBlock A i) :=
  compLift_central i.1 (blockProgram_cutCentral i.1 i.2)

theorem vH_v_ne {κ κ' : Comp A} (h : κ ≠ κ') : (compV κ)ᴴ * compV κ' = 0 := by
  rw [← vH_mul_comp κ, ← comp_mul_v κ', Matrix.mul_assoc, ← Matrix.mul_assoc κ.1,
    comp_mul_ne κ.2 κ'.2 fun e => h (Subtype.ext e), Matrix.zero_mul, Matrix.mul_zero]

theorem sumBlock_mul (i j : Σ κ : Comp A, Fin (compBlocks A κ).r) :
    sumBlock A i * sumBlock A j = if i = j then sumBlock A i else 0 := by
  obtain ⟨κ, a⟩ := i
  obtain ⟨κ', b⟩ := j
  by_cases hκ : κ = κ'
  · subst hκ
    have e : sumBlock A ⟨κ, a⟩ * sumBlock A ⟨κ, b⟩ =
        compLift κ (blockP κ a * blockP κ b) := by
      simp only [sumBlock, compLift, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (compV κ)ᴴ, compV_iso, Matrix.one_mul]
    rw [e, blockProgram_mul κ a b]
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
    · have hne : (⟨κ, a⟩ : Σ κ : Comp A, Fin (compBlocks A κ).r) ≠ ⟨κ, b⟩ := fun h => hab (eq_of_heq (Sigma.mk.inj h).2)
      rw [ite_eq_right hab, ite_eq_right hne]
      simp [compLift]
  · have hne : (⟨κ, a⟩ : Σ κ : Comp A, Fin (compBlocks A κ).r) ≠ ⟨κ', b⟩ := fun h => hκ (Sigma.mk.inj h).1
    rw [ite_eq_right hne]
    simp only [sumBlock, compLift, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (compV κ)ᴴ, vH_v_ne hκ]
    simp

theorem sumBlock_ne_zero (i : Σ κ : Comp A, Fin (compBlocks A κ).r) : sumBlock A i ≠ 0 := by
  intro h
  apply blockProgram_ne_zero i.1 i.2
  have e := congrArg (fun M => (compV i.1)ᴴ * M * compV i.1) h
  simp only [sumBlock, compLift, Matrix.mul_zero, Matrix.zero_mul] at e
  rw [← e]
  simp only [← Matrix.mul_assoc]
  rw [compV_iso, Matrix.one_mul, Matrix.mul_assoc, compV_iso, Matrix.mul_one]

/-- The blocks over all components are linearly independent. -/
theorem sumBlock_linearIndependent : LinearIndependent ℂ (sumBlock A) := by
  classical
  rw [linearIndependent_iff']
  intro s t hs i hi
  have h := congrArg (· * sumBlock A i) hs
  simp only [Finset.sum_mul, Matrix.smul_mul, sumBlock_mul, smul_ite, smul_zero] at h
  rw [Finset.sum_ite_eq' s i, ite_eq_left hi, Matrix.zero_mul] at h
  exact (smul_eq_zero.mp h).resolve_right (sumBlock_ne_zero i)

/-- **The blocks over all components span the centre of the vacuum.** -/
theorem central_mem_span_sumBlock {x : Matrix A.ι A.ι ℂ} (hx : A.grading.Central x) :
    x ∈ Submodule.span ℂ (Set.range (sumBlock A)) := by
  rw [decomp hx.1]
  refine Submodule.sum_mem _ fun κ _ => ?_
  obtain ⟨t, ht⟩ := cutCentral_span κ (compress_central κ hx)
  have e : compV κ * ((compV κ)ᴴ * x * compV κ) * (compV κ)ᴴ = ∑ a, t a • sumBlock A ⟨κ, a⟩ := by
    rw [ht]
    simp only [sumBlock, compLift, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The two families of blocks span the same space. -/
theorem span_sumBlock_eq :
    Submodule.span ℂ (Set.range (sumBlock A)) = Submodule.span ℂ (Set.range A.blockUnit) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨t, ht⟩ := A.central_eq_sum (sumBlock_central i)
    rw [ht]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact central_mem_span_sumBlock (A.blockUnit_central a)

/-- The block units of the vacuum are linearly independent. -/
theorem blockUnit_linearIndependent : LinearIndependent ℂ A.blockUnit := by
  classical
  rw [linearIndependent_iff']
  intro s t hs i hi
  have h := congrArg (· * A.blockUnit i) hs
  have hm : ∀ j, A.blockUnit j * A.blockUnit i = if j = i then A.blockUnit i else 0 := fun j => by
    by_cases hj : j = i
    · subst hj; rw [ite_eq_left rfl, A.blockUnit_idem]
    · rw [ite_eq_right hj, A.blockUnit_orth hj]
  simp only [Finset.sum_mul, Matrix.smul_mul, hm, smul_ite, smul_zero] at h
  rw [Finset.sum_ite_eq' s i, ite_eq_left hi, Matrix.zero_mul] at h
  exact (smul_eq_zero.mp h).resolve_right (A.blockUnit_ne_zero i)

/-- **The number of blocks of the vacuum is the sum over the unit components of the numbers of graded blocks of the
cuts on them** (with the trivial parity). -/
theorem card_blocks_sum : ∑ κ : Comp A, (compBlocks A κ).r = A.vacuumChart.r := by
  have h1 := finrank_span_eq_card (sumBlock_linearIndependent (A := A))
  have h2 := finrank_span_eq_card (blockUnit_linearIndependent (A := A))
  rw [span_sumBlock_eq, h2, Fintype.card_fin, Fintype.card_sigma] at h1
  simpa only [Fintype.card_fin] using h1.symm

end SymPlGH.Paper.Section15
