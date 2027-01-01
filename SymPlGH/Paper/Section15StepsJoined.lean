module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCodeCables
public import SymPlGH.Evaluation.Odd.Fine.CodeFamily
public import SymPlGH.Evaluation.Frames.CodeFamilySum
public import SymPlGH.Evaluation.Odd.Codes.HalfBraidMoves

/-!
# Lemma 15.27(iii): the coarse classes pass the label wires of the grades (Corollary 13.8)

At the matrices of the shores of a support pair with a fine code datum `d`, the label wire of the
algebra `𝒜` of a side is the range of the projection onto `𝒜` in the pair `D ⊗ D` of the fine wire
`D` of that side, in the chart of its minimal projections `d.B t`. The coarse classes pass `D ⊗ D`
by their passages through `D` one factor after the other, and these passages keep the range of the
projection onto `𝒜` (`codeProj_outerHom`, `codeProj_outerHom_right`). Restricted to that range they
are the passages of the coarse classes through the label wire of `𝒜` (Corollary 13.8(a)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine
  MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Classical Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The product of matrices on a pair -/

section PairMul

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The product of matrices, `vec Y ⊗ vec Z ↦ vec (Y Z)`, on the pair `Y ⊗ Y`. -/
def pairMatMul (Y : Type) [DecidableEq Y] : Matrix (Y × Y) ((Y × Y) × (Y × Y)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1.1 ∧ q.1.2 = q.2.1 ∧ p.2 = q.2.2 then 1 else 0

theorem pairMatMul_apply (i k i' j j' k' : Y) :
    pairMatMul Y (i, k) ((i', j), (j', k')) = if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := rfl

theorem sum4_select (i k : Y) (F : Y → Y → Y → Y → ℂ) :
    (∑ x, ∑ x₁, ∑ x₂, ∑ x₃, (if i = x ∧ x₁ = x₂ ∧ k = x₃ then (1 : ℂ) else 0) * F x x₁ x₂ x₃) =
      ∑ x₁, F i x₁ x₁ k := by
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_eq_single x₁ (fun x₂ _ hx => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single k (fun x₃ _ hx => by simp [Ne.symm hx]) (by simp)]
  simp

theorem sum2_select (i' k' : Y) (c : Prop) [Decidable c] (G : Y → Y → ℂ) :
    (∑ x, ∑ y, G x y * (if x = i' ∧ c ∧ y = k' then (1 : ℂ) else 0)) = if c then G i' k' else 0 := by
  rw [Finset.sum_eq_single i' (fun x _ hx => by simp [hx]) (by simp)]
  rw [Finset.sum_eq_single k' (fun y _ hy => by simp [hy]) (by simp)]
  by_cases hc : c <;> simp [hc]

theorem sum_reorder_pairMatMul {U : Type} [Fintype U] (A E : U → ℂ) (B C : U → U → Y → ℂ) :
    (∑ x₁ : Y, ∑ x₄ : U, (∑ x₅ : U, A x₅ * B x₄ x₅ x₁) * ∑ x : U, C x x₄ x₁ * E x) =
      ∑ x₅, ∑ x, A x₅ * E x * ∑ x₁, ∑ x₄, B x₄ x₅ x₁ * C x x₄ x₁ := by
  have swap : ∀ f : Y → U → U → U → ℂ,
      (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := by
    intro f
    calc (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ d, ∑ c, ∑ b, f a b c d :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ d, ∑ a, ∑ c, ∑ b, f a b c d := Finset.sum_comm
      _ = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun d _ => Finset.sum_comm
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [swap]
  refine Finset.sum_congr rfl fun x₅ _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₄ _ => ?_
  ring

/-- **A carrier with the carrier column law and unit rows passes the product of matrices on its pair**
(Corollary 13.8, "the product of matrices is respected"). -/
theorem pairMatMul_hom (P : F.Carrier Y) (magic : ∀ s, CarrierMagic (P.pass s))
    (row : ∀ s, CarrierRowUnit (P.pass s)) :
    Carrier.Hom ((P.tensor P).tensor (P.tensor P)) (P.tensor P) (pairMatMul Y) := by
  intro s a b
  ext ⟨i, k⟩ ⟨⟨i', j⟩, ⟨j', k'⟩⟩
  simp only [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.mul_apply, pairMatMul_apply,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [sum2_select, sum4_select, sum_reorder_pairMatMul (fun x₅ => passageBlock (P.pass s) x₅ b i i')
    (fun x => passageBlock (P.pass s) a x k k') (fun x₄ x₅ x₁ => passageBlock (P.pass s) x₄ x₅ x₁ j)
    (fun x x₄ x₁ => passageBlock (P.pass s) x x₄ x₁ j')]
  have key : ∀ x₅ x, (∑ x₁, ∑ x₄, passageBlock (P.pass s) x₄ x₅ x₁ j * passageBlock (P.pass s) x x₄ x₁ j') =
      if j = j' ∧ x₅ = x then 1 else 0 := by
    intro x₅ x
    simp only [magic s x₅ x]
    by_cases h : j = j'
    · simp only [h, ↓reduceIte, true_and]
      rw [← h]
      exact row s x₅ x j
    · simp [h]
  simp only [key]
  by_cases h : j = j'
  · simp only [h, ↓reduceIte, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
  · simp [h]

end PairMul

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (d : FineCodeData M.X charts.right charts.left)

/-- The projection onto `𝒜` of the right fine wire is a carrier map of `D_R ⊗ D_R` for the coarse
classes. -/
theorem codeProj_outerHom_right :
    Carrier.Hom (M.DR.tensor M.DR) (M.DR.tensor M.DR) (d.D true).commutantChannel := by
  have hpass : M.DR.pass true = restrictProbePassage (fineIncidence charts.left) charts.right.neutralPassage := by
    rw [M.DR_true, MaskedHadamardClassNumbering.carrierPowerPassage_zero_eq_neutral']
    rfl
  have hostFix : ∀ c c', passageBlock (restrictProbePassage (fineIncidence charts.left)
      charts.right.neutralPassage) c c' *ᵥ (fun _ => (1 : ℂ)) =
      (if c = c' then (fun _ => (1 : ℂ)) else 0 : pair.leftSupport → ℂ) := by
    intro c c'
    rw [← hpass]
    exact block_fix_of_rowUnit (M.DR.pass true) (M.DR.unitary true).2 (M.DR_rowUnit true) c c'
  have magic := M.DR_magic true
  rw [hpass] at magic
  have hshore : d.F.shore true = true := congrFun d.shore true
  have act := d.code true
  rw [hshore, d.chartR] at act
  have wire := d.F.wire true
  rw [hshore, d.chartR] at wire
  have h := M.X.jointCable_comm_identity charts.right charts.rightForm charts.left charts.leftForm
    ((d.D true).commutantChannel) (d.D true).commutantChannel_hermitian (d.D true).commutantChannel_idempotent
    (commutantChannel_identity (d.D true)) act wire hostFix magic
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨charts.left.referenceClass⟩
  intro s a b
  cases s
  · have e : passageBlock (successiveCarrierPassage (M.DR.pass false) (M.DR.pass false)) a b =
        if a = b then 1 else 0 := by
      rw [M.DR_false]
      exact literalCable_block a b
    change passageBlock (successiveCarrierPassage (M.DR.pass false) (M.DR.pass false)) a b * _ =
      _ * passageBlock (successiveCarrierPassage (M.DR.pass false) (M.DR.pass false)) a b
    rw [e]
    split_ifs <;> simp
  · have hb := cable_blocks_of_joint _ _ h a b
    change passageBlock (successiveCarrierPassage (M.DR.pass true) (M.DR.pass true)) a b * _ =
      _ * passageBlock (successiveCarrierPassage (M.DR.pass true) (M.DR.pass true)) a b
    rw [hpass]
    exact hb

/-- The fine wires as carriers of the coarse classes: `D_L` and `D_R`. -/
def coarseStrand : (t : Bool) → (outerCodeFamily _ _ M.hL M.hR).Carrier
    (FineProbeLabel pair.rightSupport pair.leftSupport t)
  | false => M.DL
  | true => M.DR

/-- The projection onto `𝒜` of each fine wire is a carrier map of its pair. -/
theorem codeProj_outerHom_strand : ∀ t : Bool,
    Carrier.Hom ((coarseStrand M t).tensor (coarseStrand M t)) ((coarseStrand M t).tensor (coarseStrand M t))
      (d.D t).commutantChannel
  | false => M.codeProj_outerHom d
  | true => codeProj_outerHom_right M d

theorem gradeChart_keeps (t : Bool) (s : Bool) (a b : (outerCodeFamily _ _ M.hL M.hR).X s) :
    passageBlock (((coarseStrand M t).tensor (coarseStrand M t)).pass s) a b * d.B t =
      d.B t * ((d.B t)ᴴ * passageBlock (((coarseStrand M t).tensor (coarseStrand M t)).pass s) a b * d.B t) := by
  have h := codeProj_outerHom_strand M d t s a b
  rw [← d.B_projection t] at h
  calc passageBlock (((coarseStrand M t).tensor (coarseStrand M t)).pass s) a b * d.B t
      = passageBlock (((coarseStrand M t).tensor (coarseStrand M t)).pass s) a b * (d.B t * (d.B t)ᴴ) * d.B t := by
        rw [Matrix.mul_assoc _ (d.B t * (d.B t)ᴴ), Matrix.mul_assoc (d.B t), d.B_isometry t, Matrix.mul_one]
    _ = d.B t * (d.B t)ᴴ * passageBlock (((coarseStrand M t).tensor (coarseStrand M t)).pass s) a b * d.B t := by
        rw [h]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The label wire of `𝒜_t` as a carrier of the coarse classes** (Corollary 13.8(a)): the range of
the projection onto `𝒜_t` in `D_t ⊗ D_t`, in the chart of the minimal projections. -/
def gradeCarrier (t : Bool) : (outerCodeFamily _ _ M.hL M.hR).Carrier (Fin (d.s t)) :=
  ((coarseStrand M t).tensor (coarseStrand M t)).restrict (d.B t) (d.B_isometry t) (gradeChart_keeps M d t)

/-- **The passage of the coarse classes `s` through the label wire of `𝒜_t`.** -/
def coarseGradePass (s t : Bool) :
    Matrix (Fin (d.s t) × (outerCodeFamily _ _ M.hL M.hR).X s) ((outerCodeFamily _ _ M.hL M.hR).X s × Fin (d.s t)) ℂ :=
  (gradeCarrier M d t).pass s

theorem passageBlock_coarseGradePass (s t : Bool) (a b : (outerCodeFamily _ _ M.hL M.hR).X s) :
    passageBlock (coarseGradePass M d s t) a b =
      (d.B t)ᴴ * passageBlock (((coarseStrand M t).tensor (coarseStrand M t)).pass s) a b * d.B t := rfl

theorem coarseStrand_magic : ∀ (t : Bool) (s : Bool), CarrierMagic ((coarseStrand M t).pass s)
  | false => M.DL_magic
  | true => M.DR_magic

theorem coarseStrand_rowUnit : ∀ (t : Bool) (s : Bool), CarrierRowUnit ((coarseStrand M t).pass s)
  | false => M.DL_rowUnit
  | true => M.DR_rowUnit

/-- The cable over the pair `D_t ⊗ D_t` passes the identity matrix: its blocks fix or kill
`vec 1`. -/
theorem cable_block_identity (t s : Bool) (a b : (outerCodeFamily _ _ M.hL M.hR).X s) :
    passageBlock (((coarseStrand M t).tensor (coarseStrand M t)).pass s) a b *ᵥ
        entries (1 : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport t)
          (FineProbeLabel pair.rightSupport pair.leftSupport t) ℂ) =
      if a = b then entries 1 else 0 := by
  have P := coarseStrand M t
  have flip := carrierCable_identityFlip ((coarseStrand M t).pass s) ((coarseStrand M t).unitary s).1
    ((coarseStrand M t).unitary s).2 (coarseStrand_magic M t s)
    (block_fix_of_rowUnit _ ((coarseStrand M t).unitary s).2 (coarseStrand_rowUnit M t s))
    (fun c => if c = b then 1 else 0)
  funext y
  have e := congrFun flip (y, a)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type (α₁ := (outerCodeFamily _ _ M.hL M.hR).X s)] at e
  have e2 : ∀ c : (outerCodeFamily _ _ M.hL M.hR).X s, c ≠ b →
      (∑ z, successiveCarrierPassage ((coarseStrand M t).pass s) ((coarseStrand M t).pass s) (y, a) (c, z) *
        ((if c = b then 1 else 0) * entries 1 z)) = 0 := by
    intro c hc
    apply Finset.sum_eq_zero; intro z _
    rw [ite_eq_right hc, zero_mul, mul_zero]
  rw [Finset.sum_eq_single b (fun c _ hc => e2 c hc) (fun h => (h (Finset.mem_univ b)).elim)] at e
  simp only [↓reduceIte, one_mul] at e
  change (∑ z, successiveCarrierPassage ((coarseStrand M t).pass s) ((coarseStrand M t).pass s) (y, a) (b, z) *
    entries 1 z) = _
  rw [e]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

/-- The chart of the minimal projections carries the constant vector to a multiple of `vec 1`. -/
theorem B_mulVec_ones (t : Bool) :
    d.B t *ᵥ (fun _ => (1 : ℂ)) = ((d.D t).atomColumnLength (d.root t))⁻¹ •
      entries (1 : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport t)
        (FineProbeLabel pair.rightSupport pair.leftSupport t) ℂ) := by
  rw [← (d.D t).codeAtom_sum]
  funext p
  simp only [SplitExpectationModel.uniformAtomChart, SplitExpectationModel.atomColumnMatrix,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_one, entries, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.of_apply, Finset.mul_sum]

/-- **The constant vector of the label wire of `𝒜_t` flips** through the coarse classes. -/
theorem coarseGradePass_unitFlip (s t : Bool) (a b : (outerCodeFamily _ _ M.hL M.hR).X s) :
    passageBlock (coarseGradePass M d s t) a b *ᵥ (fun _ : Fin (d.s t) => (1 : ℂ)) =
      if a = b then (fun _ : Fin (d.s t) => (1 : ℂ)) else 0 := by
  rw [passageBlock_coarseGradePass, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, B_mulVec_ones,
    Matrix.mulVec_smul, cable_block_identity]
  by_cases h : a = b
  · rw [if_pos h, if_pos h, ← B_mulVec_ones, Matrix.mulVec_mulVec, d.B_isometry t, Matrix.one_mulVec]
  · rw [if_neg h, if_neg h, smul_zero, Matrix.mulVec_zero]

/-- The passage of the coarse classes through the label wire of `𝒜_t` is a magic array. -/
theorem coarseGradePass_magic (s t : Bool) : CheckerboardBlockProjections (coarseGradePass M d s t) :=
  (gradeCarrier M d t).magic s

theorem coarseGradePass_unitary (s t : Bool) :
    (coarseGradePass M d s t)ᴴ * coarseGradePass M d s t = 1 ∧
      coarseGradePass M d s t * (coarseGradePass M d s t)ᴴ = 1 :=
  (gradeCarrier M d t).unitary s

/-- **The constant vector of the coarse classes flips** through the label wire of `𝒜_t`. -/
theorem coarseGradePass_unitFlip_adj (s t : Bool) (a b : Fin (d.s t)) :
    passageBlock (coarseGradePass M d s t)ᴴ a b *ᵥ (fun _ : (outerCodeFamily _ _ M.hL M.hR).X s => (1 : ℂ)) =
      if a = b then (fun _ : (outerCodeFamily _ _ M.hL M.hR).X s => (1 : ℂ)) else 0 := by
  funext u
  have col := congrFun (congrFun ((coarseGradePass_magic M d s t).columnSum u) b) a
  simp only [Matrix.sum_apply, passageBlock] at col
  have e : ∑ w, (coarseGradePass M d s t)ᴴ (u, a) (b, w) = star (∑ w, coarseGradePass M d s t (b, w) (u, a)) := by
    simp only [Matrix.conjTranspose_apply, star_sum]
  simp only [Matrix.mulVec, dotProduct, mul_one, passageBlock]
  rw [e, col, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

/-- On the chart of the minimal projections the product of matrices is the product of the label wire
of `𝒜`: `m (B ⊗ B) = ℓ⁻¹ B μ`, with `ℓ` the norm of a minimal projection. -/
theorem pairMatMul_B (t : Bool) :
    pairMatMul (FineProbeLabel pair.rightSupport pair.leftSupport t) * (d.B t ⊗ₖ d.B t) =
      ((d.D t).atomColumnLength (d.root t))⁻¹ • (d.B t * (coordinateCopy (C := Fin (d.s t)))ᴴ) := by
  ext ⟨i, k⟩ ⟨α, β⟩
  have lhs : (pairMatMul (FineProbeLabel pair.rightSupport pair.leftSupport t) * (d.B t ⊗ₖ d.B t)) (i, k) (α, β) =
      ∑ j, d.B t (i, j) α * d.B t (j, k) β := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, pairMatMul_apply, Matrix.kroneckerMap_apply, ite_and,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    rw [Finset.sum_eq_single k (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp
  rw [lhs]
  have prod := congrFun (congrFun ((d.D t).codeAtom_mul α β) i) k
  simp only [Matrix.mul_apply] at prod
  simp only [SplitExpectationModel.uniformAtomChart, SplitExpectationModel.atomColumnMatrix, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, coordinateCopy]
  set ℓ := (d.D t).atomColumnLength (d.root t)
  have e : (∑ j, ℓ⁻¹ * (d.D t).codeAtom α i j * (ℓ⁻¹ * (d.D t).codeAtom β j k)) =
      ℓ⁻¹ * ℓ⁻¹ * ∑ j, (d.D t).codeAtom α i j * (d.D t).codeAtom β j k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, prod]
  by_cases h : α = β
  · subst h
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single α (fun γ _ hγ => by simp [Prod.ext_iff, Ne.symm hγ]) (by simp)]
    simp
    ring
  · simp only [h, ↓reduceIte, Matrix.zero_apply, mul_zero]
    symm
    rw [mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun γ _ => ?_
    have : ¬ ((α, β) = (γ, γ)) := fun hc => h ((Prod.ext_iff.mp hc).1.trans (Prod.ext_iff.mp hc).2.symm)
    simp [this]

theorem copy_eq_B (t : Bool) :
    (coordinateCopy (C := Fin (d.s t)))ᴴ = (d.D t).atomColumnLength (d.root t) •
      ((d.B t)ᴴ * pairMatMul (FineProbeLabel pair.rightSupport pair.leftSupport t) * (d.B t ⊗ₖ d.B t)) := by
  rw [Matrix.mul_assoc, pairMatMul_B, Matrix.mul_smul, ← Matrix.mul_assoc, d.B_isometry t, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ ((d.D t).atomColumnLength_ne_zero (d.root t)), one_smul]

/-- **The coarse classes pass the product of the label wire of `𝒜_t`** (Corollary 13.8: the product of
matrices is respected, and `𝒜_t` is closed under it). -/
theorem gradeCarrier_copy_hom (t : Bool) :
    Carrier.Hom ((gradeCarrier M d t).tensor (gradeCarrier M d t)) (gradeCarrier M d t)
      (coordinateCopy (C := Fin (d.s t)))ᴴ := by
  rw [copy_eq_B]
  have hB := Carrier.Hom.restrict ((coarseStrand M t).tensor (coarseStrand M t)) (d.B t) (d.B_isometry t)
    (gradeChart_keeps M d t)
  have hBB := hB.kron hB
  have hm := pairMatMul_hom (coarseStrand M t) (coarseStrand_magic M t) (coarseStrand_rowUnit M t)
  have h := ((hBB.comp hm).comp hB.adjoint).smul ((d.D t).atomColumnLength (d.root t))
  rw [Matrix.mul_assoc]
  exact h

/-- **The passage of the label wire of `𝒜_t` through the coarse classes is a magic array.** -/
theorem coarseGradePass_magic_adj (s t : Bool) : CheckerboardBlockProjections (coarseGradePass M d s t)ᴴ := by
  have un := coarseGradePass_unitary M d s t
  have nat := (matrixCarrierNaturality_iff_block _ _ _).mpr (gradeCarrier_copy_hom M d t s)
  change coarseGradePass M d s t * _ = _ * successiveCarrierPassage (coarseGradePass M d s t)
    (coarseGradePass M d s t) at nat
  have cab := successiveCablePassage_unitary (coarseGradePass M d s t)ᴴ (coarseGradePass M d s t)ᴴ
    (by rw [conjTranspose_conjTranspose]; exact un.2) (by rw [conjTranspose_conjTranspose]; exact un.1)
    (by rw [conjTranspose_conjTranspose]; exact un.2) (by rw [conjTranspose_conjTranspose]; exact un.1)
  simp only at cab
  have hS : (successiveCarrierPassage (coarseGradePass M d s t) (coarseGradePass M d s t))ᴴ =
      successiveCablePassage (coarseGradePass M d s t)ᴴ (coarseGradePass M d s t)ᴴ := by
    rw [successiveCarrierPassage, conjTranspose_conjTranspose]
  refine checkerboardBlockProjections_of_copyNatural _ (by rw [conjTranspose_conjTranspose]; exact un.2)
    (by rw [conjTranspose_conjTranspose]; exact un.1) ?_ ?_
  · unfold MatrixPassNatural
    rw [← hS]
    have SS : successiveCarrierPassage (coarseGradePass M d s t) (coarseGradePass M d s t) *
        (successiveCarrierPassage (coarseGradePass M d s t) (coarseGradePass M d s t))ᴴ = 1 := by
      rw [hS, successiveCarrierPassage, cab.1]
    rw [← Matrix.mul_one ((coarseGradePass M d s t)ᴴ * _), ← SS, ← Matrix.mul_assoc,
      Matrix.mul_assoc (coarseGradePass M d s t)ᴴ, ← nat, ← Matrix.mul_assoc, un.1, Matrix.one_mul]
  · intro a
    ext u w
    have flip := congrFun (coarseGradePass_unitFlip M d s t w u) a
    have herm := (coarseGradePass_magic M d s t).hermitian w u
    simp only [Matrix.sum_apply, passageBlock, Matrix.conjTranspose_apply, Matrix.one_apply]
    have e : ∀ x, coarseGradePass M d s t (x, w) (u, a) = star (coarseGradePass M d s t (a, w) (u, x)) := by
      intro x
      have := congrFun (congrFun herm x) a
      simp only [Matrix.conjTranspose_apply, passageBlock] at this
      rw [← this]
    simp only [e, star_star]
    simp only [Matrix.mulVec, dotProduct, mul_one, passageBlock] at flip
    rw [flip]
    by_cases h : w = u
    · subst h; simp
    · simp [h, Ne.symm h]

end SymPlGH.Paper.Section15Steps
