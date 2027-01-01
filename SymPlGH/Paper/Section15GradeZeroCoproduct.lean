module

public import SymPlGH.Paper.Section15GradeZeroJuxtaposition

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii), the induction step: the second letter doubled, with the Gram `1/s` on the part of grade zero

For a string `l l L` of three or more letters of one side, apply the coproduct `μ^*` to its second letter and project
onto the product of the part of grade zero of the first two of the letters so obtained and the part of grade zero of
the remaining ones. On the part of grade zero of the string this map has the Gram `1/s`.

With the numbering adjoined at a component the proof runs on the numbered parts: the two copies of the second letter,
the second carried across the first, are fused by the product with the Gram `1/s` (the fusion rule of the component,
`fusion_carried`); the coproduct commutes with the passage of the numbering wire (`carry_dup`); the parts of the first
letter and of the tail pass the map unchanged.

* `twoParts`, `fusion_twoParts`: the numbered parts of two letters, the second carried across the first, under the
  product, and the fusion rule `= s⁻¹ Θ_{a+e}` on the component.
* `dupMat`: the coproduct of the first letter of a string, `1 ⊗ μ^* ⊗ 1`.
* `fusion_carried`: the same beside a tail.
* `carry_dup`: carrying across the two copies after the coproduct is the coproduct after carrying across the letter.
* `triple_parts`, `outer_parts`: the algebra of commuting cut parts behind the two Grams.
* `inner_gram`: on the component, `E N(γ) μ (Θ_γ ⊗ C(N_{l L}(0))) μ^* N(γ) = s⁻¹ E N(γ)` for the string `l L`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.TwoSorted MarkedRectangularOperator
  SymPlGH.Paper.StepsFamilyNumbering
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Fusion

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d) (b : Bool)

/-- **The numbered parts of two letters of the side under the product**, the second carried across the first:
`Σ Γ(a,x) Γ(e,z) ⊗ μ ((P_x B_{y z}^*) ⊗ P_y) μ^*`, `B` the blocks of the passage of the label wire through the letter. -/
def twoParts (a e : CutNum c b) : Matrix (Fin c.k × fineWire d b) (Fin c.k × fineWire d b) ℂ :=
  ∑ x : d.codeFamily.X b, ∑ y : d.codeFamily.X b, ∑ z : d.codeFamily.X b,
    (cutGamma c b a x * cutGamma c b e z) ⊗ₖ
      ((coordinateCopy (C := FineProbeLabel S T b))ᴴ *
        (((d.strandReader b).proj x * (passageBlock ((d.strandCarrier b).pass b) y z)ᴴ) ⊗ₖ
          (d.strandReader b).proj y) * (coordinateCopy (C := FineProbeLabel S T b))ᴴᴴ)

/-- **The fusion rule for two letters, the second carried across the first**, on the component. -/
theorem fusion_twoParts (a e : CutNum c b) :
    twoParts c b a e * cutP₁ c b = ((fineCount d b : ℂ))⁻¹ • (letterTheta c b false (a + e) * cutP₁ c b) := by
  rw [letterTheta_false]
  have h := (cutN_fusion c b a e).1
  have h2 : cutN c b * (cutTheta c b a ⊗ₖ cutTheta c b e) * (cutN c b)ᴴ = twoParts c b a e :=
    cutN_two_parts_reader c b a e
  rw [h2] at h
  exact h

/-- **The coproduct of the first letter beside a tail**, `1 ⊗ μ^* ⊗ 1`, read from the letter to two copies. -/
def dupMat (T : Type) [Fintype T] [DecidableEq T] :
    Matrix (Fin c.k × (fineWire d b × (fineWire d b × T))) (Fin c.k × (fineWire d b × T)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.1 = q.2.1 ∧ p.2.2.2 = q.2.2 then 1 else 0

variable {Tl : Type} [Fintype Tl] [DecidableEq Tl]

theorem dupMat_sandwich (W : Matrix (Fin c.k) (Fin c.k) ℂ) (B C : Matrix (fineWire d b) (fineWire d b) ℂ) :
    (dupMat c b Tl)ᴴ * (W ⊗ₖ (B ⊗ₖ (C ⊗ₖ (1 : Matrix Tl Tl ℂ)))) * dupMat c b Tl =
      W ⊗ₖ ((Matrix.of fun x y => B x y * C x y) ⊗ₖ (1 : Matrix Tl Tl ℂ)) := by
  ext ⟨k, z, t⟩ ⟨k', z', t'⟩
  simp only [dupMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp only [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases ht : t = t'
  · subst ht; simp
  · simp [ht, Ne.symm ht]

theorem liftY_kron' {K Z : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z]
    (W : Matrix K K ℂ) (A : Matrix Z Z ℂ) (Y : Matrix Tl Tl ℂ) :
    liftY (W ⊗ₖ A) Y = W ⊗ₖ (A ⊗ₖ Y) := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  simp only [liftY, Matrix.of_apply, kroneckerMap_apply]
  ring

theorem liftTail_sum' {K Z : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z] {ι : Type}
    (s : Finset ι) (M : ι → Matrix (K × Z) (K × Z) ℂ) :
    (liftTail (∑ i ∈ s, M i) : Matrix (K × (Z × Tl)) (K × (Z × Tl)) ℂ) = ∑ i ∈ s, liftTail (M i) :=
  (liftY_sum s M 1).symm

/-- The blocks of the passage of the label wire of the side through a letter of the side. -/
abbrev sideLabelBlock (y z : Fin (fineCount d b)) : Matrix (fineWire d b) (fineWire d b) ℂ :=
  passageBlock (labelCross d (b, false) b) y z

/-- **The parts of the letter and of the next letter carried across it.** -/
theorem carried_eq (a e : CutNum c b) :
    (liftTail (letterTheta c b false a) : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Tl)))
        (Fin c.k × (fineWire d b × (fineWire d b × Tl))) ℂ) *
      carryAcross (letterPn c b false) (liftTail (letterTheta c b false e) :
        Matrix (Fin c.k × (fineWire d b × Tl)) (Fin c.k × (fineWire d b × Tl)) ℂ) =
    ∑ x : Fin (fineCount d b), ∑ y : Fin (fineCount d b), ∑ z : Fin (fineCount d b),
      (cutΓ c b a x * cutΓ c b e z) ⊗ₖ
        ((fineLabel d b x * sideLabelBlock b y z) ⊗ₖ (fineLabel d b y ⊗ₖ (1 : Matrix Tl Tl ℂ))) := by
  have hR : ∀ x, letterRead d (b, false) b x = fineLabel d b x := fun x => by
    have e := letterRead_self d (b, false) x
    simpa using e
  rw [letterTheta_eq, letterTheta_eq]
  simp only [hR]
  rw [liftTail_sum', liftTail_sum', carryAcross_sum]
  simp only [liftTail_kron, carryAcross_kron]
  have hc : ∀ y : Fin (fineCount d b), (letterPn c b false)ᴴ *
      ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b e y) * letterPn c b false =
      ∑ z : Fin (fineCount d b), cutΓ c b e z ⊗ₖ sideLabelBlock b y z := fun y => conj_cutΓOn c (b, false) b e y
  simp only [hc, ← liftY_sum, liftY_kron', Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The numbered parts of two letters under the product, read with the labels of the side. -/
def myParts (a e : CutNum c b) : Matrix (Fin c.k × fineWire d b) (Fin c.k × fineWire d b) ℂ :=
  ∑ x : Fin (fineCount d b), ∑ y : Fin (fineCount d b), ∑ z : Fin (fineCount d b),
    (cutΓ c b a x * cutΓ c b e z) ⊗ₖ (Matrix.of fun u v => (fineLabel d b x * sideLabelBlock b y z) u v * fineLabel d b y u v)

theorem myParts_eq (a e : CutNum c b) : myParts c b a e = twoParts c b a e := by
  unfold myParts twoParts
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun x => Fintype.sum_equiv (Equiv.refl _) _ _ fun y =>
    Fintype.sum_equiv (Equiv.refl _) _ _ fun z => ?_
  congr 1
  ext u v
  rw [Matrix.conjTranspose_conjTranspose, copy_sandwich_apply]
  simp only [Matrix.of_apply, Equiv.refl_apply]
  rw [(((d.strandCarrier b).magic b).hermitian y z).eq]
  rfl

/-- **The fusion of the two copies of a letter, the second carried across the first**, beside a tail, on the
component: `μ (Θ_a ⊗ C(Θ_e)) μ^* = s⁻¹ Θ_{a+e}`. -/
theorem fusion_carried (a e : CutNum c b) :
    (dupMat c b Tl)ᴴ * ((liftTail (letterTheta c b false a) : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Tl)))
        (Fin c.k × (fineWire d b × (fineWire d b × Tl))) ℂ) *
      carryAcross (letterPn c b false) (liftTail (letterTheta c b false e) :
        Matrix (Fin c.k × (fineWire d b × Tl)) (Fin c.k × (fineWire d b × Tl)) ℂ)) * dupMat c b Tl *
      liftTail (cutP₁ c b) =
    ((fineCount d b : ℂ))⁻¹ • ((liftTail (letterTheta c b false (a + e)) :
      Matrix (Fin c.k × (fineWire d b × Tl)) (Fin c.k × (fineWire d b × Tl)) ℂ) * liftTail (cutP₁ c b)) := by
  have e1 : (dupMat c b Tl)ᴴ * ((liftTail (letterTheta c b false a) :
      Matrix (Fin c.k × (fineWire d b × (fineWire d b × Tl))) (Fin c.k × (fineWire d b × (fineWire d b × Tl))) ℂ) *
      carryAcross (letterPn c b false) (liftTail (letterTheta c b false e) :
        Matrix (Fin c.k × (fineWire d b × Tl)) (Fin c.k × (fineWire d b × Tl)) ℂ)) * dupMat c b Tl =
      liftTail (myParts c b a e) := by
    rw [carried_eq]
    simp only [Matrix.mul_sum, Matrix.sum_mul, dupMat_sandwich]
    unfold myParts
    rw [liftTail_sum']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [liftTail_sum']
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [liftTail_sum']
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [liftTail_kron]
  have hs : ∀ (r : ℂ) (M : Matrix (Fin c.k × fineWire d b) (Fin c.k × fineWire d b) ℂ),
      (liftTail (r • M) : Matrix (Fin c.k × (fineWire d b × Tl)) (Fin c.k × (fineWire d b × Tl)) ℂ) =
        r • liftTail M := fun r M => (liftY_smul r M 1).symm
  rw [e1, liftTail_mul, myParts_eq, fusion_twoParts, hs, ← liftTail_mul]

/-- **The passage of the numbering wire through a letter carries the coproduct**, in entries: passing two copies of
a coordinate in the column is passing it once, and dually in the row. -/
theorem letterPn_copy_entries :
    (∀ (k₁ : Fin c.k) (z y w : fineWire d b) (k₅ : Fin c.k),
      ∑ k₃, (letterPn c b false)ᴴ (k₁, z) (w, k₃) * (letterPn c b false)ᴴ (k₃, y) (w, k₅) =
        if z = y then (letterPn c b false)ᴴ (k₁, z) (w, k₅) else 0) ∧
    (∀ (k₂ : Fin c.k) (w z₁ y₁ : fineWire d b) (k₆ : Fin c.k),
      ∑ k₄, letterPn c b false (z₁, k₄) (k₂, w) * letterPn c b false (y₁, k₆) (k₄, w) =
        if z₁ = y₁ then letterPn c b false (z₁, k₆) (k₂, w) else 0) := by
  have nat := d.strandCarrier_copyNatural c.R b
  have hu := letterPn_unitary c b false
  set Q : Matrix (Fin c.k × fineWire d b) (fineWire d b × Fin c.k) ℂ := (letterPn c b false)ᴴ with hQ
  have hnat : successiveCablePassage Q Q * (coordinateCopy (C := fineWire d b) ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) =
      ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ coordinateCopy (C := fineWire d b)) * Q := nat
  have hQu : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 := by
    rw [hQ, Matrix.conjTranspose_conjTranspose]; exact ⟨hu.2, hu.1⟩
  have cab := successiveCablePassage_unitary Q Q hQu.1 hQu.2 hQu.1 hQu.2
  have hadj : (successiveCablePassage Q Q)ᴴ * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ coordinateCopy (C := fineWire d b)) =
      (coordinateCopy (C := fineWire d b) ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) * Qᴴ := by
    calc (successiveCablePassage Q Q)ᴴ * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ coordinateCopy (C := fineWire d b))
        = (successiveCablePassage Q Q)ᴴ * (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ coordinateCopy (C := fineWire d b)) *
            (Q * Qᴴ)) := by rw [hQu.2, Matrix.mul_one]
      _ = (successiveCablePassage Q Q)ᴴ * successiveCablePassage Q Q *
            (coordinateCopy (C := fineWire d b) ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) * Qᴴ := by
          rw [← Matrix.mul_assoc _ Q, ← hnat]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [cab.1, Matrix.one_mul]
  refine ⟨fun k₁ z y w k₅ => ?_, fun k₂ w z₁ y₁ k₆ => ?_⟩
  · have e := congrFun (congrFun hnat (k₁, (z, y))) (w, k₅)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, coordinateCopy, Matrix.one_apply,
      Prod.mk.injEq] at e
    simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one,
      mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_eq,
      ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
    refine e.trans ?_
    by_cases h : z = y
    · subst h; simp
    · simp [h, Ne.symm h]
  · have e := congrFun (congrFun hadj ((z₁, y₁), k₆)) (k₂, w)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, coordinateCopy, Matrix.one_apply,
      Prod.mk.injEq, Matrix.conjTranspose_apply] at e
    simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, mul_ite, mul_one,
      mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_eq,
      ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, star_sum, star_mul'] at e
    rw [hQ] at e
    simp only [Matrix.conjTranspose_apply, star_star] at e
    refine e.trans ?_
    by_cases h : z₁ = y₁
    · subst h; simp
    · simp [h, Ne.symm h]

/-- The blocks of the passage of the numbering wire through a letter. -/
def pnBlock (z₁ z : fineWire d b) : Matrix (Fin c.k) (Fin c.k) ℂ :=
  Matrix.of fun k k' => letterPn c b false (z₁, k) (k', z)

theorem conj_block_apply (W : Matrix (Fin c.k) (Fin c.k) ℂ) (k₁ k₂ : Fin c.k) (z z' : fineWire d b) :
    ((letterPn c b false)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ W) * letterPn c b false) (k₁, z) (k₂, z') =
      (∑ z₁, (pnBlock c b z₁ z)ᴴ * W * pnBlock c b z₁ z') k₁ k₂ := by
  rw [conj_one_kron_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  simp only [Matrix.mul_apply, pnBlock, Matrix.conjTranspose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem pnBlock_copy :
    (∀ w z y : fineWire d b, (pnBlock c b w z)ᴴ * (pnBlock c b w y)ᴴ = if z = y then (pnBlock c b w z)ᴴ else 0) ∧
    (∀ w z₁ y₁ : fineWire d b, pnBlock c b y₁ w * pnBlock c b z₁ w = if z₁ = y₁ then pnBlock c b z₁ w else 0) := by
  obtain ⟨N1, N2⟩ := letterPn_copy_entries c b
  refine ⟨fun w z y => ?_, fun w z₁ y₁ => ?_⟩
  · ext k₁ k₅
    have e := N1 k₁ z y w k₅
    simp only [Matrix.mul_apply, pnBlock, Matrix.conjTranspose_apply, Matrix.of_apply] at e ⊢
    rw [e]
    split_ifs <;> simp [Matrix.conjTranspose_apply, pnBlock]
  · ext k₆ k₂
    have e := N2 k₂ w z₁ y₁ k₆
    simp only [Matrix.mul_apply, pnBlock, Matrix.of_apply] at e ⊢
    rw [Finset.sum_congr rfl fun k₄ _ => mul_comm _ _, e]
    split_ifs <;> simp

/-- **Carrying across two copies is carrying across one**, for a single map of the numbering wire, read at the
two copies `y` and `w` of the second letter: `C(blocks of C(W) at (y, w)) (z, w) = [z = y] C(W) (z, w)`. -/
theorem conj_conj_copy (W : Matrix (Fin c.k) (Fin c.k) ℂ) (k₁ k₂ : Fin c.k) (z y w : fineWire d b) :
    ((letterPn c b false)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ
        Matrix.of fun k k' => ((letterPn c b false)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ W) *
          letterPn c b false) (k, y) (k', w)) * letterPn c b false) (k₁, z) (k₂, w) =
      if z = y then ((letterPn c b false)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ W) *
        letterPn c b false) (k₁, z) (k₂, w) else 0 := by
  obtain ⟨N1, N2⟩ := pnBlock_copy c b
  have hblk : (Matrix.of fun k k' => ((letterPn c b false)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ W) *
      letterPn c b false) (k, y) (k', w)) = ∑ y₁, (pnBlock c b y₁ y)ᴴ * W * pnBlock c b y₁ w := by
    ext k k'
    rw [Matrix.of_apply, conj_block_apply]
  rw [conj_block_apply, hblk, conj_block_apply]
  have e : ∑ z₁, (pnBlock c b z₁ z)ᴴ * (∑ y₁, (pnBlock c b y₁ y)ᴴ * W * pnBlock c b y₁ w) * pnBlock c b z₁ w =
      ∑ z₁, (pnBlock c b z₁ z)ᴴ * (pnBlock c b z₁ y)ᴴ * W * pnBlock c b z₁ w := by
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_eq_single z₁]
    · simp only [Matrix.mul_assoc]
      rw [N2, if_pos rfl]
    · intro y₁ _ hy
      simp only [Matrix.mul_assoc]
      rw [N2, if_neg (Ne.symm hy), Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [e]
  by_cases hzy : z = y
  · subst hzy
    simp only [N1, if_pos rfl, ite_true]
  · simp only [N1, if_neg hzy, Matrix.zero_mul, Finset.sum_const_zero, Matrix.zero_apply, ite_false]

theorem mul_dupMat_apply (M : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Tl)))
    (Fin c.k × (fineWire d b × (fineWire d b × Tl))) ℂ) (p : Fin c.k × (fineWire d b × (fineWire d b × Tl)))
    (k : Fin c.k) (w : fineWire d b) (u : Tl) :
    (M * dupMat c b Tl) p (k, (w, u)) = M p (k, (w, (w, u))) := by
  simp [Matrix.mul_apply, dupMat, Fintype.sum_prod_type, ite_and]

theorem dupMat_mul_apply (M : Matrix (Fin c.k × (fineWire d b × Tl)) (Fin c.k × (fineWire d b × Tl)) ℂ)
    (k : Fin c.k) (z y : fineWire d b) (u : Tl) (q : Fin c.k × (fineWire d b × Tl)) :
    (dupMat c b Tl * M) (k, (z, (y, u))) q = if z = y then M (k, (z, u)) q else 0 := by
  simp only [Matrix.mul_apply, dupMat, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : z = y
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **The coproduct passes the numbering wire**: carrying across the two copies after the coproduct is the coproduct
after carrying across the letter. -/
theorem carry_dup (A : Matrix (Fin c.k × Tl) (Fin c.k × Tl) ℂ) :
    carryAcross (letterPn c b false) (carryAcross (letterPn c b false) A) * dupMat c b Tl =
      dupMat c b Tl * carryAcross (letterPn c b false) A := by
  ext ⟨k₁, z, y, u⟩ ⟨k₂, w, u'⟩
  rw [mul_dupMat_apply, dupMat_mul_apply, carryAcross_apply_block, carryAcross_apply_block]
  have hb : tailBlock (carryAcross (letterPn c b false) A) (y, u) (w, u') =
      Matrix.of fun k k' => ((letterPn c b false)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ
        tailBlock A u u') * letterPn c b false) (k, y) (k', w) := by
    ext k k'
    simp only [tailBlock, Matrix.of_apply]
    exact carryAcross_apply_block _ _ _ _ _ _ _ _
  rw [hb, conj_conj_copy]

theorem dupMat_cut :
    (liftTail (cutP₁ c b) : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Tl)))
        (Fin c.k × (fineWire d b × (fineWire d b × Tl))) ℂ) * dupMat c b Tl = dupMat c b Tl * liftTail (cutP₁ c b) := by
  ext ⟨k, z, y, u⟩ ⟨k', w, u'⟩
  rw [mul_dupMat_apply, dupMat_mul_apply]
  simp only [liftY, cutP₁, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : z = y <;> by_cases h2 : z = w <;> by_cases h3 : y = w <;> by_cases h4 : u = u' <;>
    simp_all

theorem dupMat_adj_cut :
    (dupMat c b Tl)ᴴ * (liftTail (cutP₁ c b) : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Tl)))
        (Fin c.k × (fineWire d b × (fineWire d b × Tl))) ℂ) = liftTail (cutP₁ c b) * (dupMat c b Tl)ᴴ := by
  have h := congrArg Matrix.conjTranspose (dupMat_cut c b (Tl := Tl))
  simp only [Matrix.conjTranspose_mul, liftTail_conjTranspose, cutP₁, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose] at h
  exact h

theorem carry_dup_adj (A : Matrix (Fin c.k × Tl) (Fin c.k × Tl) ℂ) :
    (dupMat c b Tl)ᴴ * carryAcross (letterPn c b false) (carryAcross (letterPn c b false) A) =
      carryAcross (letterPn c b false) A * (dupMat c b Tl)ᴴ := by
  have h := congrArg Matrix.conjTranspose (carry_dup c b Aᴴ)
  simp only [Matrix.conjTranspose_mul, carryAcross_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
  exact h

/-- The tail blocks of the coproduct sandwich are tail blocks of the map at the diagonal of the two copies. -/
theorem tailBlock_dup_sandwich (M : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Tl)))
    (Fin c.k × (fineWire d b × (fineWire d b × Tl))) ℂ) (z z' : fineWire d b) (t t' : Tl) :
    tailBlock ((dupMat c b Tl)ᴴ * M * dupMat c b Tl) (z, t) (z', t') = tailBlock M (z, (z, t)) (z', (z', t')) := by
  ext k k'
  simp [tailBlock, Matrix.mul_apply, dupMat, Fintype.sum_prod_type, ite_and, Matrix.conjTranspose_apply,
    apply_ite (starRingEnd ℂ)]

theorem GBlocks.dup_sandwich {M : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Tl)))
    (Fin c.k × (fineWire d b × (fineWire d b × Tl))) ℂ} (hM : GBlocks c M) :
    GBlocks c ((dupMat c b Tl)ᴴ * M * dupMat c b Tl) := by
  rintro ⟨z, t⟩ ⟨z', t'⟩
  rw [tailBlock_dup_sandwich]
  exact hM _ _

end Fusion




section RingParts

variable {R : Type} [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι]

/-- Products of two commuting families of cut parts, cut by `E`, sort the two families apart. -/
theorem cut_sort3 (E : R) (hE : E * E = E) (A Θ : ι → R) (hA : ∀ g, E * A g = A g * E)
    (hΘ : ∀ g, E * Θ g = Θ g * E) (cAΘ : ∀ g h, E * (A g * Θ h) = E * (Θ h * A g)) (a₁ a₂ a₃ h₁ h₂ h₃ : ι) :
    E * (A a₁ * Θ h₁ * (A a₂ * Θ h₂) * (A a₃ * Θ h₃)) = E * (A a₁ * A a₂ * A a₃) * (Θ h₁ * Θ h₂ * Θ h₃) := by
  have sw : ∀ (X : R) g h, E * X = X * E → E * (X * Θ h * A g) = E * (X * A g * Θ h) := by
    intro X g h hX
    calc E * (X * Θ h * A g) = X * (E * (Θ h * A g)) := by
          rw [← mul_assoc, ← mul_assoc, hX]; simp only [mul_assoc]
      _ = X * (E * (A g * Θ h)) := by rw [cAΘ]
      _ = E * (X * A g * Θ h) := by rw [← mul_assoc, ← hX]; simp only [mul_assoc]
  have hAA : ∀ g g', E * (A g * A g') = A g * A g' * E := fun g g' => by
    rw [← mul_assoc, hA, mul_assoc, hA, mul_assoc]
  calc E * (A a₁ * Θ h₁ * (A a₂ * Θ h₂) * (A a₃ * Θ h₃))
      = E * (A a₁ * Θ h₁ * A a₂ * Θ h₂ * A a₃ * Θ h₃) := by simp only [mul_assoc]
    _ = E * (A a₁ * A a₂ * Θ h₁ * Θ h₂ * A a₃ * Θ h₃) := by
        have := sw (A a₁) a₂ h₁ (hA a₁)
        calc E * (A a₁ * Θ h₁ * A a₂ * Θ h₂ * A a₃ * Θ h₃) = E * (A a₁ * Θ h₁ * A a₂) * (Θ h₂ * A a₃ * Θ h₃) := by
              simp only [mul_assoc]
          _ = _ := by rw [this]; simp only [mul_assoc]
    _ = E * (A a₁ * A a₂ * Θ h₁ * A a₃ * Θ h₂ * Θ h₃) := by
        have := sw (A a₁ * A a₂ * Θ h₁) a₃ h₂ (by
          rw [← mul_assoc, hAA, mul_assoc, hΘ, ← mul_assoc])
        calc E * (A a₁ * A a₂ * Θ h₁ * Θ h₂ * A a₃ * Θ h₃) = E * (A a₁ * A a₂ * Θ h₁ * Θ h₂ * A a₃) * Θ h₃ := by
              simp only [mul_assoc]
          _ = _ := by rw [this]; simp only [mul_assoc]
    _ = E * (A a₁ * A a₂ * A a₃ * Θ h₁ * Θ h₂ * Θ h₃) := by
        have := sw (A a₁ * A a₂) a₃ h₁ (hAA a₁ a₂)
        calc E * (A a₁ * A a₂ * Θ h₁ * A a₃ * Θ h₂ * Θ h₃) = E * (A a₁ * A a₂ * Θ h₁ * A a₃) * (Θ h₂ * Θ h₃) := by
              simp only [mul_assoc]
          _ = _ := by rw [this]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem cut_three (E : R) (A : ι → R)
    (oA : ∀ g g', E * (A g * A g') = if g = g' then E * A g else 0) (a₁ a₂ a₃ : ι) :
    E * (A a₁ * A a₂ * A a₃) = if a₁ = a₂ ∧ a₂ = a₃ then E * A a₁ else 0 := by
  rw [← mul_assoc, oA]
  split_ifs with h1 h2 h2
  · rw [mul_assoc, oA, if_pos (h1.trans h2.2)]
  · rw [mul_assoc, oA, if_neg (fun h => h2 ⟨h1, h1 ▸ h⟩)]
  · exact absurd h2.1 h1
  · rw [zero_mul]

theorem cut_split (E X Y : R) (hE : E * E = E) (hX : E * X = X * E) : E * X * Y = (E * X) * (E * Y) := by
  rw [← mul_assoc (E * X) E, mul_assoc E X E, ← hX, ← mul_assoc, hE]

theorem sub_iff_add (γ h c : ι) : γ - h = 0 - c ↔ h = γ + c := by
  constructor
  · intro e
    have : h = γ - (0 - c) := by rw [← e]; abel
    rw [this]; abel
  · intro e; rw [e]; abel

/-- **The inner Gram**: `E N(γ) (Σ_c A(-c) Θ(γ+c)) N(γ) = E N(γ)` for `N(γ) = Σ_h A(γ-h) Θ(h)`. -/
theorem triple_parts (E : R) (hE : E * E = E) (A Θ : ι → R) (hA : ∀ g, E * A g = A g * E)
    (hΘ : ∀ g, E * Θ g = Θ g * E) (oA : ∀ g g', E * (A g * A g') = if g = g' then E * A g else 0)
    (oΘ : ∀ g g', E * (Θ g * Θ g') = if g = g' then E * Θ g else 0)
    (cAΘ : ∀ g h, E * (A g * Θ h) = E * (Θ h * A g)) (γ : ι) :
    E * ((∑ h, A (γ - h) * Θ h) * (∑ c, A (0 - c) * Θ (γ + c)) * (∑ h, A (γ - h) * Θ h)) =
      E * ∑ h, A (γ - h) * Θ h := by
  have hAAA : ∀ a₁ a₂ a₃, E * (A a₁ * A a₂ * A a₃) = A a₁ * A a₂ * A a₃ * E := fun a₁ a₂ a₃ => by
    rw [← mul_assoc, ← mul_assoc, hA, mul_assoc (A a₁) E (A a₂), hA, ← mul_assoc (A a₁) (A a₂) E,
      mul_assoc (A a₁ * A a₂) E (A a₃), hA, ← mul_assoc]
  have term : ∀ h c h', E * (A (γ - h) * Θ h * (A (0 - c) * Θ (γ + c)) * (A (γ - h') * Θ h')) =
      if h = γ + c ∧ h' = γ + c then E * (A (0 - c) * Θ (γ + c)) else 0 := by
    intro h c h'
    rw [cut_sort3 E hE A Θ hA hΘ cAΘ, cut_split E _ _ hE (hAAA _ _ _), cut_three E A oA, cut_three E Θ oΘ]
    have iffA : (γ - h = 0 - c ∧ 0 - c = γ - h') ↔ (h = γ + c ∧ h' = γ + c) :=
      ⟨fun ⟨h1, h2⟩ => ⟨(sub_iff_add γ h c).mp h1, (sub_iff_add γ h' c).mp h2.symm⟩,
        fun ⟨h1, h2⟩ => ⟨(sub_iff_add γ h c).mpr h1, ((sub_iff_add γ h' c).mpr h2).symm⟩⟩
    by_cases hh : h = γ + c ∧ h' = γ + c
    · obtain ⟨rfl, rfl⟩ := hh
      rw [if_pos (iffA.mpr ⟨rfl, rfl⟩), if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, (sub_iff_add γ (γ + c) c).mpr rfl,
        ← cut_split E _ _ hE (hA _), mul_assoc]
    · rw [if_neg (fun h0 => hh (iffA.mp h0)), if_neg hh, zero_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun h _ => term h c h']
  have e2 : ∀ h' c, (∑ h, if h = γ + c ∧ h' = γ + c then E * (A (0 - c) * Θ (γ + c)) else (0 : R)) =
      if h' = γ + c then E * (A (0 - c) * Θ (γ + c)) else 0 := by
    intro h' c
    by_cases h1 : h' = γ + c
    · simp only [h1, and_true]
      rw [Finset.sum_ite_eq']; simp
    · simp [h1]
  rw [Finset.sum_congr rfl (fun h' _ => Finset.sum_congr rfl (fun c _ => e2 h' c))]
  rw [Finset.sum_comm]
  have e3 : ∀ c, (∑ h', if h' = γ + c then E * (A (0 - c) * Θ (γ + c)) else (0 : R)) =
      E * (A (0 - c) * Θ (γ + c)) := by
    intro c; rw [Finset.sum_ite_eq']; simp
  rw [Finset.sum_congr rfl (fun c _ => e3 c)]
  refine Fintype.sum_equiv (Equiv.addLeft γ) _ _ fun c => ?_
  simp only [Equiv.coe_addLeft]
  congr 3
  abel

theorem cut_sort_el (E : R) (X₁ X₂ X₃ Θ₁ Θ₂ Θ₃ : R) (h₁ : E * X₁ = X₁ * E) (h₂ : E * X₂ = X₂ * E)
    (hT₁ : E * Θ₁ = Θ₁ * E) (c₁₂ : E * (X₂ * Θ₁) = E * (Θ₁ * X₂)) (c₁₃ : E * (X₃ * Θ₁) = E * (Θ₁ * X₃))
    (c₂₃ : E * (X₃ * Θ₂) = E * (Θ₂ * X₃)) :
    E * (X₁ * Θ₁ * (X₂ * Θ₂) * (X₃ * Θ₃)) = E * (X₁ * X₂ * X₃) * (Θ₁ * Θ₂ * Θ₃) := by
  have sw : ∀ (Y Θ X : R), E * Y = Y * E → E * (X * Θ) = E * (Θ * X) → E * (Y * Θ * X) = E * (Y * X * Θ) := by
    intro Y Θ X hY hc
    calc E * (Y * Θ * X) = Y * (E * (Θ * X)) := by rw [← mul_assoc, ← mul_assoc, hY]; simp only [mul_assoc]
      _ = Y * (E * (X * Θ)) := by rw [hc]
      _ = E * (Y * X * Θ) := by rw [← mul_assoc, ← hY]; simp only [mul_assoc]
  have h12 : E * (X₁ * X₂) = X₁ * X₂ * E := by rw [← mul_assoc, h₁, mul_assoc, h₂, mul_assoc]
  have hc13 : E * (X₃ * (Θ₁ * Θ₂)) = E * (Θ₁ * Θ₂ * X₃) := by
    calc E * (X₃ * (Θ₁ * Θ₂)) = E * (X₃ * Θ₁ * Θ₂) := by rw [mul_assoc]
      _ = E * (Θ₁ * X₃ * Θ₂) := by rw [← mul_assoc, c₁₃, mul_assoc]
      _ = Θ₁ * (E * (X₃ * Θ₂)) := by rw [mul_assoc, ← mul_assoc E, hT₁, mul_assoc]
      _ = Θ₁ * (E * (Θ₂ * X₃)) := by rw [c₂₃]
      _ = E * (Θ₁ * Θ₂ * X₃) := by rw [← mul_assoc, ← hT₁]; simp only [mul_assoc]
  calc E * (X₁ * Θ₁ * (X₂ * Θ₂) * (X₃ * Θ₃))
      = E * (X₁ * Θ₁ * X₂) * (Θ₂ * X₃ * Θ₃) := by simp only [mul_assoc]
    _ = E * (X₁ * X₂ * Θ₁) * (Θ₂ * X₃ * Θ₃) := by rw [sw X₁ Θ₁ X₂ h₁ c₁₂]
    _ = E * (X₁ * X₂ * (Θ₁ * Θ₂) * X₃) * Θ₃ := by simp only [mul_assoc]
    _ = E * (X₁ * X₂ * X₃ * (Θ₁ * Θ₂)) * Θ₃ := by rw [sw (X₁ * X₂) (Θ₁ * Θ₂) X₃ h12 hc13]
    _ = _ := by simp only [mul_assoc]

/-- **The outer Gram**: the parts `U`, `V` commute with the parts `Θ` of a first letter on `E`; when `E U(g) V(g) U(g)
= r E U(g)`, the sandwich of `Σ_a V(a) Θ(a)` by `Σ_g U(g) Θ(g)` is `r` times the latter. -/
theorem outer_parts (E : R) (hE : E * E = E) (U V Θ : ι → R) (hU : ∀ g, E * U g = U g * E)
    (hV : ∀ g, E * V g = V g * E) (hΘ : ∀ g, E * Θ g = Θ g * E)
    (oΘ : ∀ g g', E * (Θ g * Θ g') = if g = g' then E * Θ g else 0)
    (cUΘ : ∀ g h, E * (U g * Θ h) = E * (Θ h * U g)) (cVΘ : ∀ g h, E * (V g * Θ h) = E * (Θ h * V g))
    (r : R) (inner : ∀ g, E * (U g * V g * U g) = r * (E * U g)) :
    E * ((∑ g, U g * Θ g) * (∑ a, V a * Θ a) * (∑ g, U g * Θ g)) = r * (E * ∑ g, U g * Θ g) := by
  have term : ∀ g a g', E * (U g * Θ g * (V a * Θ a) * (U g' * Θ g')) =
      if g = a ∧ g' = a then r * (E * (U a * Θ a)) else 0 := by
    intro g a g'
    have hUVU : E * (U g * V a * U g') = U g * V a * U g' * E := by
      rw [← mul_assoc, ← mul_assoc, hU, mul_assoc (U g) E (V a), hV, ← mul_assoc (U g) (V a) E,
        mul_assoc (U g * V a) E (U g'), hU, ← mul_assoc]
    rw [cut_sort_el E _ _ _ _ _ _ (hU g) (hV a) (hΘ g) (cVΘ a g) (cUΘ g' g) (cUΘ g' a),
      cut_split E _ _ hE hUVU, cut_three E Θ oΘ]
    by_cases h : g = a ∧ g' = a
    · obtain ⟨rfl, rfl⟩ := h
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, inner, mul_assoc, ← cut_split E _ _ hE (hU _), mul_assoc]
    · rw [if_neg (fun h0 => h ⟨h0.1, h0.2.symm⟩), if_neg h, mul_zero]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ => term g a g']
  have e2 : ∀ g' a, (∑ g, if g = a ∧ g' = a then r * (E * (U a * Θ a)) else (0 : R)) =
      if g' = a then r * (E * (U a * Θ a)) else 0 := by
    intro g' a
    by_cases h1 : g' = a
    · simp only [h1, and_true]
      rw [Finset.sum_ite_eq']; simp
    · simp [h1]
  rw [Finset.sum_congr rfl (fun g' _ => Finset.sum_congr rfl (fun a _ => e2 g' a)), Finset.sum_comm]
  have e3 : ∀ a, (∑ g', if g' = a then r * (E * (U a * Θ a)) else (0 : R)) = r * (E * (U a * Θ a)) := by
    intro a; rw [Finset.sum_ite_eq']; simp
  rw [Finset.sum_congr rfl (fun a _ => e3 a)]

end RingParts

section Inner

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d) (b : Bool)

theorem CutParts.liftTail' {K Z Tl : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z] [Fintype Tl]
    [DecidableEq Tl] {ι : Type} [DecidableEq ι] {E₁ : Matrix (K × Z) (K × Z) ℂ} {Θ : ι → Matrix (K × Z) (K × Z) ℂ}
    (h : CutParts E₁ Θ) :
    CutParts (liftTail E₁ : Matrix (K × (Z × Tl)) (K × (Z × Tl)) ℂ) (fun g => liftTail (Θ g)) := by
  refine ⟨fun g => ?_, fun g g' => ?_, fun g => ?_⟩
  · rw [liftTail_mul, liftTail_mul, h.comm]
  · rw [liftTail_mul, liftTail_mul, h.orth]
    split_ifs
    · rw [liftTail_mul]
    · ext; simp [liftY]
  · rw [liftTail_mul, liftTail_conjTranspose, h.herm]

/-- A map of the numbered string `l L` carried across a first copy of `l`, in the coordinates of three factors. -/
abbrev carryP (L : List FineLetter)
    (M : Matrix (Fin c.k × stringWire d ((b, false) :: L)) (Fin c.k × stringWire d ((b, false) :: L)) ℂ) :
    Matrix (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L)))
      (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L))) ℂ :=
  carryAcross (K := Fin c.k) (Z := fineWire d b) (T := fineWire d b × stringWire d L) (letterPn c b false) M

/-- The numbered parts of `l L`, in the coordinates of two factors. -/
abbrev numPartsCons (L : List FineLetter) (γ : CutNum c b) :
    Matrix (Fin c.k × (fineWire d b × stringWire d L)) (Fin c.k × (fineWire d b × stringWire d L)) ℂ :=
  numPartsOn c b ((b, false) :: L) γ

theorem numPartsCons_eq (L : List FineLetter) (γ : CutNum c b) :
    numPartsCons c b L γ = ∑ h, carryAcross (letterPn c b false) (numPartsOn c b L (γ - h)) *
      liftTail (letterTheta c b false h) :=
  numPartsOn_cons_side c b false L γ

theorem liftTail_cutP₁_eq (L : List FineLetter) :
    (liftTail (cutP₁ c b) : Matrix (Fin c.k × (fineWire d b × stringWire d L))
      (Fin c.k × (fineWire d b × stringWire d L)) ℂ) = cutPk c ((b, false) :: L) := by
  rw [cutP₁, liftTail_kron, Matrix.one_kronecker_one]
  rfl

/-- **The inner Gram** (on the string `l L` of the side, `l` doubled): on the component,
`E N(γ) μ (Θ_γ ⊗ C(N_{l L}(0))) μ^* N(γ) = s⁻¹ E N(γ)`. -/
theorem inner_gram (L : List FineLetter) (γ : CutNum c b) :
    (liftTail (cutP₁ c b) : Matrix (Fin c.k × (fineWire d b × stringWire d L))
        (Fin c.k × (fineWire d b × stringWire d L)) ℂ) *
      (numPartsCons c b L γ *
        ((dupMat c b (stringWire d L))ᴴ * ((liftTail (letterTheta c b false γ) :
          Matrix (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L)))
            (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L))) ℂ) *
          carryP c b L (numPartsOn c b ((b, false) :: L) 0)) *
          dupMat c b (stringWire d L)) *
        numPartsCons c b L γ) =
      ((fineCount d b : ℂ))⁻¹ • ((liftTail (cutP₁ c b) : Matrix (Fin c.k × (fineWire d b × stringWire d L))
        (Fin c.k × (fineWire d b × stringWire d L)) ℂ) * numPartsCons c b L γ) := by
  set Tl := stringWire d L
  set Pn := letterPn c b false
  have hu := letterPn_unitary c b false
  set E : Matrix (Fin c.k × (fineWire d b × Tl)) (Fin c.k × (fineWire d b × Tl)) ℂ := liftTail (cutP₁ c b) with hEdef
  set E3 : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Tl))) (Fin c.k × (fineWire d b × (fineWire d b × Tl))) ℂ :=
    liftTail (cutP₁ c b) with hE3def
  set A : CutNum c b → Matrix (Fin c.k × (fineWire d b × Tl)) (Fin c.k × (fineWire d b × Tl)) ℂ :=
    fun g => carryAcross Pn (numPartsOn c b L g) with hAdef
  set Θ' : CutNum c b → Matrix (Fin c.k × (fineWire d b × Tl)) (Fin c.k × (fineWire d b × Tl)) ℂ :=
    fun h => liftTail (letterTheta c b false h) with hΘdef
  have hE : E * E = E := by rw [hEdef, liftTail_mul, cutP₁_idem]
  have hCE : carryAcross Pn (cutPk c L) = E := by
    rw [cutPk, carryAcross_kron, (letterShiftAt_all c b false).passV]
  have hCE3 : carryAcross Pn E = E3 := by
    rw [hEdef, hE3def, cutP₁, liftTail_kron, carryAcross_kron, (letterShiftAt_all c b false).passV,
      Matrix.one_kronecker_one]
  have cA : CutParts E A := CutParts.carry hu.2 (numPartsOn_cutParts c b L) hCE
  have cΘ : CutParts E Θ' := CutParts.liftTail' (cutParts_letterTheta c b false)
  have cAΘ : ∀ g h, E * (A g * Θ' h) = E * (Θ' h * A g) := fun g h => carry_numPartsOn_comm c b false L g h
  have hNP : ∀ g, numPartsCons c b L g = ∑ h, A (g - h) * Θ' h := fun g => numPartsCons_eq c b L g
  have hNE : ∀ g, E * numPartsCons c b L g = numPartsCons c b L g * E := fun g => by
    rw [hNP, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Matrix.mul_assoc, cA.comm, Matrix.mul_assoc, cΘ.comm, Matrix.mul_assoc]
  -- the middle factor, cut by `E`
  have hZ : E * ((dupMat c b Tl)ᴴ * (liftTail (letterTheta c b false γ) * carryP c b L (numPartsCons c b L 0)) *
      dupMat c b Tl) = ((fineCount d b : ℂ))⁻¹ • (E * ∑ c', A (0 - c') * Θ' (γ + c')) := by
    have e0 : carryP c b L (numPartsCons c b L 0) = ∑ c', carryAcross Pn (A (0 - c')) * carryAcross Pn (Θ' c') := by
      show carryAcross Pn (numPartsCons c b L 0) = _
      rw [hNP, carryAcross_sum]
      exact Finset.sum_congr rfl fun c' _ => carryAcross_mul hu.2 _ _
    have hE3A : ∀ g, E3 * carryAcross Pn (A g) = carryAcross Pn (A g) * E3 := fun g => by
      rw [← hCE3, ← carryAcross_mul hu.2, ← carryAcross_mul hu.2, cA.comm]
    have hE3W : ∀ c', E3 * (liftTail (letterTheta c b false γ) * carryAcross Pn (Θ' c')) =
        (liftTail (letterTheta c b false γ) * carryAcross Pn (Θ' c')) * E3 := fun c' => by
      have h1 : E3 * liftTail (letterTheta c b false γ) = liftTail (letterTheta c b false γ) * E3 := by
        rw [hE3def, liftTail_mul, liftTail_mul, (cutParts_letterTheta c b false).comm]
      have h2 : E3 * carryAcross Pn (Θ' c') = carryAcross Pn (Θ' c') * E3 := by
        rw [← hCE3, ← carryAcross_mul hu.2, ← carryAcross_mul hu.2, cΘ.comm]
      rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, Matrix.mul_assoc]
    have hcross : ∀ c', E3 * (liftTail (letterTheta c b false γ) * (carryAcross Pn (A (0 - c')) *
        carryAcross Pn (Θ' c'))) = carryAcross Pn (A (0 - c')) * (E3 * (liftTail (letterTheta c b false γ) *
          carryAcross Pn (Θ' c'))) := fun c' => by
      have hb := RightBlocksOn.carry_comm ((GBlocks.carry (b, false) (numPartsOn_gblocks b L (0 - c'))).rightBlocksOn
        (b, false) γ)
      have hb' : E3 * (liftTail (letterTheta c b false γ) * carryAcross Pn (A (0 - c'))) =
          E3 * (carryAcross Pn (A (0 - c')) * liftTail (letterTheta c b false γ)) := hb.symm
      calc E3 * (liftTail (letterTheta c b false γ) * (carryAcross Pn (A (0 - c')) * carryAcross Pn (Θ' c')))
          = E3 * (liftTail (letterTheta c b false γ) * carryAcross Pn (A (0 - c'))) * carryAcross Pn (Θ' c') := by
            simp only [Matrix.mul_assoc]
        _ = E3 * (carryAcross Pn (A (0 - c')) * liftTail (letterTheta c b false γ)) * carryAcross Pn (Θ' c') := by
            rw [hb']
        _ = _ := by rw [← Matrix.mul_assoc E3, hE3A]; simp only [Matrix.mul_assoc]
    simp only [e0, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    have hf := fusion_carried c b (Tl := Tl) γ c'
    calc E * ((dupMat c b Tl)ᴴ * (liftTail (letterTheta c b false γ) * (carryAcross Pn (A (0 - c')) *
          carryAcross Pn (Θ' c'))) * dupMat c b Tl)
        = (dupMat c b Tl)ᴴ * (E3 * (liftTail (letterTheta c b false γ) * (carryAcross Pn (A (0 - c')) *
            carryAcross Pn (Θ' c')))) * dupMat c b Tl := by
          rw [← Matrix.mul_assoc E, ← Matrix.mul_assoc E, ← dupMat_adj_cut]; simp only [Matrix.mul_assoc]; try rfl
      _ = carryAcross Pn (numPartsOn c b L (0 - c')) * ((dupMat c b Tl)ᴴ *
            (E3 * (liftTail (letterTheta c b false γ) * carryAcross Pn (Θ' c'))) * dupMat c b Tl) := by
          rw [hcross, ← Matrix.mul_assoc (dupMat c b Tl)ᴴ, carry_dup_adj]; simp only [Matrix.mul_assoc]; try rfl
      _ = carryAcross Pn (numPartsOn c b L (0 - c')) * ((dupMat c b Tl)ᴴ *
            (liftTail (letterTheta c b false γ) * carryAcross Pn (Θ' c')) * dupMat c b Tl * E) := by
          rw [hE3W, Matrix.mul_assoc (dupMat c b Tl)ᴴ, Matrix.mul_assoc _ E3, dupMat_cut]
          simp only [Matrix.mul_assoc]; try rfl
      _ = _ := by
          rw [hf, Matrix.mul_smul]
          show ((fineCount d b : ℂ))⁻¹ • (A (0 - c') * (Θ' (γ + c') * E)) =
            ((fineCount d b : ℂ))⁻¹ • (E * (A (0 - c') * Θ' (γ + c')))
          rw [← cΘ.comm, ← Matrix.mul_assoc, ← cA.comm, Matrix.mul_assoc]
  set Z := (dupMat c b Tl)ᴴ * (liftTail (letterTheta c b false γ) * carryP c b L (numPartsCons c b L 0)) * dupMat c b Tl
  calc E * (numPartsCons c b L γ * Z * numPartsCons c b L γ) = numPartsCons c b L γ * (E * Z) * numPartsCons c b L γ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hNE, Matrix.mul_assoc (numPartsCons c b L γ) E Z]
    _ = ((fineCount d b : ℂ))⁻¹ • (E * (numPartsCons c b L γ * (∑ c', A (0 - c') * Θ' (γ + c')) * numPartsCons c b L γ)) := by
        rw [hZ, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc (numPartsCons c b L γ) E, ← hNE]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hNP, triple_parts E hE A Θ' cA.comm cΘ.comm cA.orth cΘ.orth cAΘ γ]

end Inner

end SymPlGH.Paper.Section15Steps
