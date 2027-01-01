module

public import SymPlGH.Paper.Section15GradeZeroFusionCut
public import SymPlGH.Paper.Section15StepsNeutral
public import SymPlGH.Paper.Section15StepsComponentsClosure
public import SymPlGH.Evaluation.Odd.Fine.SecondFactor
public import SymPlGH.Even.Record.ActionReaderPoint
public import SymPlGH.Evaluation.Odd.Fine.CodeDataAtoms

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.29 (Step 4) at a component: the table `ϑ` read with the numbering adjoined

At a component `c` of the fine opening the numbered parts of a side are `Θ_γ = Σ_x Γ(γ, x) ⊗ P_x`,
`Γ(γ, x)` the right multiplication by the coordinate idempotent of the point `x` at the slot `γ`.
The product of the opened strand applied to two numbered parts, the second carried across the first
letter by the passage of the label wire, closes against a third numbered part to the table `ϑ` of
Step 4 with the numbering adjoined:

  `cl(Θ_ε N (Θ_α ⊗ Θ_β) N^*) = Σ_{a,b,e} tr(P_e μ ((P_a ⊗ 1) Q_b) μ^*) Γ(ε,e) Γ(α,a) Γ(β,b)`,

and the fusion rule of the component (`fineCut_fusion_flat`) evaluates the left side.

* `clo_kron`, `letterProduct_conj_kron3`, `opened_two_readers`: the closure of a tensor, the opened
  letter product on three factors, and the sandwich of the opened product with readers of actions on
  both factors.
* `rightActM_slotIdem`: the right action of a coordinate idempotent through the inverse passage of a
  carrier: `Σ_x Γ(γ, x) ⊗ (block)^*`, the blocks of the passage of the code of the slot.
* `fusion_unflatten`: the fusion rule of a corner product read back on the numbered wire.
* `cutGamma`, `cutN`, `cutAdd`: the numbers `Γ(γ, x)`, the opened product of a strand, and the group
  law of the grades on the slots of a side.
* `cutN_two_parts_reader`, `clo_cutTheta_parts`: the expansion of `N (Θ_α ⊗ Θ_β) N^*` and the closure
  against `Θ_ε`; `cut_flat_fusion`, `cutN_fusion`: the fusion rule of the component,
  `N (Θ_α ⊗ Θ_β) N^* (VVᴴ ⊗ 1) = s⁻¹ Θ_(α+β) (VVᴴ ⊗ 1)`; `clo_cutTheta`: `cl(Θ_ε) = r_𝒜`.
* `fineCut_gradeTable`: **the table `ϑ` with the numbering adjoined is the indicator of the group
  law**: `VVᴴ Σ_{a,b,e} ϑ(a,b,e) Γ(ε,e) Γ(α,a) Γ(β,b) = [ε = α + β] VVᴴ`;
  `fineCut_gradeTable_compressed`: the same compressed by `V`, `Vᴴ (Σ ...) V = [ε = α + β]`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair
  SymPlGH.Decision.Spaces.Pair.BalObj
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
attribute [local instance] SymPlGH.Evaluation.Odd.Fine.StrandComponent.positionGroup

section Generic

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- The closure is additive over finite sums. -/
theorem clo_sum {ι : Type} (s : Finset ι) (T : ι → Matrix (G × Y) (G × Y) ℂ) :
    clo (∑ i ∈ s, T i) = ∑ i ∈ s, clo (T i) := by
  ext a b
  simp only [clo, Matrix.of_apply, Matrix.sum_apply]
  exact Finset.sum_comm

private theorem sum_kron_left {ι A B C D : Type} (s : Finset ι) (M : ι → Matrix A B ℂ) (N : Matrix C D ℂ) :
    (∑ i ∈ s, M i) ⊗ₖ N = ∑ i ∈ s, M i ⊗ₖ N := by
  ext p q
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem sum_kron_right {ι A B C D : Type} (s : Finset ι) (M : Matrix A B ℂ) (N : ι → Matrix C D ℂ) :
    M ⊗ₖ (∑ i ∈ s, N i) = ∑ i ∈ s, M ⊗ₖ N i := by
  ext p q
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem sum3_reorder {ι M : Type} [Fintype ι] [AddCommMonoid M] (F : ι → ι → ι → M) :
    ∑ a, ∑ b, ∑ e, F a b e = ∑ e, ∑ a, ∑ b, F a b e := by
  calc ∑ a, ∑ b, ∑ e, F a b e = ∑ a, ∑ e, ∑ b, F a b e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem smul_sum3 {ι M : Type} [Fintype ι] [AddCommMonoid M] [Module ℂ M] (z : ℂ)
    (F : ι → ι → ι → M) : ∑ e, ∑ a, ∑ b, z • F e a b = z • ∑ e, ∑ a, ∑ b, F e a b := by
  simp only [Finset.smul_sum]

/-- The closure of a tensor `U ⊗ X` is `tr X • U`. -/
theorem clo_kron (U : Matrix G G ℂ) (X : Matrix Y Y ℂ) : clo (U ⊗ₖ X) = X.trace • U := by
  ext a b
  simp only [clo, Matrix.of_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The opened letter product on three factors**:
`F(μ) ((A ⊗ B) ⊗ C) F(μ)^* = A ⊗ μ (B ⊗ C) μ^*`. -/
theorem letterProduct_conj_kron3 (μ : Matrix Y (Y × Y) ℂ) (A : Matrix G G ℂ) (B C : Matrix Y Y ℂ) :
    openedLetterProduct (G := G) μ * ((A ⊗ₖ B) ⊗ₖ C) * (openedLetterProduct (G := G) μ)ᴴ =
      A ⊗ₖ (μ * (B ⊗ₖ C) * μᴴ) := by
  rw [openedLetterProduct_eq, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    mul_conj_assoc, perm_conj_kron, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- **The sandwich of the opened product with readers on both factors**: the reader of the first
factor passes the balance by its right law, that of the second as right actions on the first factor,
and the balance is a coisometry. -/
theorem opened_two_readers (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (μ : Matrix Y (Y × Y) ℂ) (special : m * mᴴ = 1) (unitary : c' * c'ᴴ = 1)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (hcm : ∀ t y₅ y b s₄, ∑ u, c' (t, y₅) (y, u) * m u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', m t (s, s₂) * c' (s, y') (y, b) * c' (s₂, y₅) (y', s₄))
    (Θ : Matrix (G × Y) (G × Y) ℂ)
    (hR : Θ * rightActThrough m c' = rightActThrough m c' * (Θ ⊗ₖ (1 : Matrix G G ℂ)))
    {X : Type} [Fintype X] (h : X → G → ℂ) (ρ : X → Matrix Y Y ℂ) :
    openedMul m c' μ * (Θ ⊗ₖ actionReader m h ρ) * (openedMul m c' μ)ᴴ =
      openedLetterProduct (G := G) μ *
        ((Θ ⊗ₖ (1 : Matrix Y Y ℂ)) * ∑ x, rightActM m c' (h x) ⊗ₖ ρ x) *
        (openedLetterProduct (G := G) μ)ᴴ := by
  have split : Θ ⊗ₖ actionReader m h ρ =
      (Θ ⊗ₖ (1 : Matrix (G × Y) (G × Y) ℂ)) * ((1 : Matrix (G × Y) (G × Y) ℂ) ⊗ₖ actionReader m h ρ) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have second : openedBalance m c' * ((1 : Matrix (G × Y) (G × Y) ℂ) ⊗ₖ actionReader m h ρ) =
      (∑ x, rightActM m c' (h x) ⊗ₖ ρ x) * openedBalance m c' := by
    have e : ((1 : Matrix (G × Y) (G × Y) ℂ) ⊗ₖ actionReader m h ρ) =
        ∑ x, (1 : Matrix (G × Y) (G × Y) ℂ) ⊗ₖ (rightMulM m (h x) ⊗ₖ ρ x) := by
      ext p q
      simp [actionReader, Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
    rw [e, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun x _ => openedBalance_mul_kron_right m c' hm hcm (h x) (ρ x)
  rw [openedMul_eq_balance, split, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (openedBalance m c') (Θ ⊗ₖ (1 : Matrix (G × Y) (G × Y) ℂ)),
    openedBalance_mul_kron m c' Θ hR, Matrix.mul_assoc (Θ ⊗ₖ (1 : Matrix Y Y ℂ)),
    ← Matrix.mul_assoc (openedBalance m c') ((1 : Matrix (G × Y) (G × Y) ℂ) ⊗ₖ actionReader m h ρ), second,
    Matrix.mul_assoc (∑ x, rightActM m c' (h x) ⊗ₖ ρ x), ← Matrix.mul_assoc (openedBalance m c'),
    openedBalance_coisometry m c' special unitary, Matrix.one_mul]

/-- **The fusion rule read back from the coordinates of a component**: if the corner product
`m_F = Wᴴ N (W ⊗ W)` satisfies `m_F (Π_a ⊗ Π_b) m_F^* = s Π_g` for the compressed parts
`Π = Wᴴ Θ W`, the maps `Θ` commuting with the projection `P = W Wᴴ` that `N` carries to both factors, then
`N (Θ_a ⊗ Θ_b) N^* P = s Θ_g P`, and `N (Θ_a ⊗ Θ_b) N^*` commutes with `P`. -/
theorem fusion_unflatten {Z Rr : Type} [Fintype Z] [DecidableEq Z] [Fintype Rr] [DecidableEq Rr]
    (W : Matrix Z Rr ℂ) (N : Matrix Z (Z × Z) ℂ) (Pm Θa Θb Θg : Matrix Z Z ℂ) (s : ℂ)
    (hW : Wᴴ * W = 1) (hP : W * Wᴴ = Pm) (hl : N * (Pm ⊗ₖ (1 : Matrix Z Z ℂ)) = Pm * N)
    (hr : N * ((1 : Matrix Z Z ℂ) ⊗ₖ Pm) = Pm * N)
    (ha : Θa * Pm = Pm * Θa) (hb : Θb * Pm = Pm * Θb) (hg : Θg * Pm = Pm * Θg)
    (h : Wᴴ * N * (W ⊗ₖ W) * ((Wᴴ * Θa * W) ⊗ₖ (Wᴴ * Θb * W)) * (Wᴴ * N * (W ⊗ₖ W))ᴴ =
      s • (Wᴴ * Θg * W)) :
    N * (Θa ⊗ₖ Θb) * Nᴴ * Pm = s • (Θg * Pm) ∧ N * (Θa ⊗ₖ Θb) * Nᴴ * Pm = Pm * (N * (Θa ⊗ₖ Θb) * Nᴴ) := by
  have hPh : Pmᴴ = Pm := by rw [← hP, conjTranspose_mul, conjTranspose_conjTranspose]
  have hPP : Pm * Pm = Pm := by
    rw [← hP, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
  have hPW : Pm * W = W := by rw [← hP, Matrix.mul_assoc, hW, Matrix.mul_one]
  have hWP : Wᴴ * Pm = Wᴴ := by rw [← hP, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hsplit : Pm ⊗ₖ Pm = (Pm ⊗ₖ (1 : Matrix Z Z ℂ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ Pm) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hNPP : N * (Pm ⊗ₖ Pm) = Pm * N := by
    rw [hsplit, ← Matrix.mul_assoc, hl, Matrix.mul_assoc, hr, ← Matrix.mul_assoc, hPP]
  have hPPN : (Pm ⊗ₖ Pm) * Nᴴ = Nᴴ * Pm := by
    have e := congrArg Matrix.conjTranspose hNPP
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, hPh] at e
  have hcomm : (Θa ⊗ₖ Θb) * (Pm ⊗ₖ Pm) = (Pm ⊗ₖ Pm) * (Θa ⊗ₖ Θb) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ha, hb]
  have hWW : (W ⊗ₖ W) * ((Wᴴ * Θa * W) ⊗ₖ (Wᴴ * Θb * W)) * (W ⊗ₖ W)ᴴ = (Θa ⊗ₖ Θb) * (Pm ⊗ₖ Pm) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
    have e : ∀ Θ : Matrix Z Z ℂ, Θ * Pm = Pm * Θ → W * (Wᴴ * Θ * W) * Wᴴ = Θ * Pm := by
      intro Θ hΘ
      calc W * (Wᴴ * Θ * W) * Wᴴ = Pm * Θ * Pm := by rw [← hP]; simp only [Matrix.mul_assoc]
        _ = Θ * Pm := by rw [← hΘ, Matrix.mul_assoc, hPP]
    rw [e Θa ha, e Θb hb]
  have hGP : N * (Θa ⊗ₖ Θb) * Nᴴ * Pm = Pm * (N * (Θa ⊗ₖ Θb) * Nᴴ) := by
    calc N * (Θa ⊗ₖ Θb) * Nᴴ * Pm = N * (Θa ⊗ₖ Θb) * (Nᴴ * Pm) := by rw [Matrix.mul_assoc]
      _ = N * ((Θa ⊗ₖ Θb) * (Pm ⊗ₖ Pm)) * Nᴴ := by rw [← hPPN]; simp only [Matrix.mul_assoc]
      _ = N * (Pm ⊗ₖ Pm) * (Θa ⊗ₖ Θb) * Nᴴ := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = Pm * (N * (Θa ⊗ₖ Θb) * Nᴴ) := by rw [hNPP]; simp only [Matrix.mul_assoc]
  have e1 : Nᴴ * W = Nᴴ * Pm * W := by rw [Matrix.mul_assoc, hPW]
  have hflat : Wᴴ * (N * (Θa ⊗ₖ Θb) * Nᴴ) * W = s • (Wᴴ * Θg * W) := by
    calc Wᴴ * (N * (Θa ⊗ₖ Θb) * Nᴴ) * W = Wᴴ * N * (Θa ⊗ₖ Θb) * (Nᴴ * W) := by
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * N * ((Θa ⊗ₖ Θb) * (Pm ⊗ₖ Pm)) * (Nᴴ * W) := by
          conv_lhs => rw [e1, ← hPPN]
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * N * ((W ⊗ₖ W) * ((Wᴴ * Θa * W) ⊗ₖ (Wᴴ * Θb * W)) * (W ⊗ₖ W)ᴴ) * (Nᴴ * W) := by
          rw [hWW]
      _ = s • (Wᴴ * Θg * W) := by
          rw [← h, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
  refine ⟨?_, hGP⟩
  calc N * (Θa ⊗ₖ Θb) * Nᴴ * Pm = Pm * (Pm * (N * (Θa ⊗ₖ Θb) * Nᴴ)) := by
        rw [← Matrix.mul_assoc, hPP, hGP]
    _ = Pm * (N * (Θa ⊗ₖ Θb) * Nᴴ) * Pm := by rw [Matrix.mul_assoc Pm (N * (Θa ⊗ₖ Θb) * Nᴴ) Pm, hGP]
    _ = W * (Wᴴ * (N * (Θa ⊗ₖ Θb) * Nᴴ) * W) * Wᴴ := by rw [← hP]; simp only [Matrix.mul_assoc]
    _ = s • (W * (Wᴴ * Θg * W) * Wᴴ) := by rw [hflat, Matrix.mul_smul, Matrix.smul_mul]
    _ = s • (Pm * Θg * Pm) := by rw [← hP]; simp only [Matrix.mul_assoc]
    _ = s • (Θg * Pm) := by rw [← hg, Matrix.mul_assoc, hPP]

end Generic

section Slot

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))

include full in
/-- **The right action of a coordinate idempotent through the inverse passage of a carrier**:
`R_act(h_(γ,b)) = Σ_x Γ(γ, x) ⊗ (c_s)_(b x)^*`, the blocks of the passage of the code of the slot. -/
theorem rightActM_slotIdem {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (s : σ)
    (i : Fin (F.slotCount sort s)) (b : F.X s) :
    rightActM (F.compMulOf sort R.ι) (F.compPass P sort R.ι)ᴴ (slotIdem R s i b) =
      ∑ x, rightMulM (F.compMulOf sort R.ι) (slotIdem R s i x) ⊗ₖ (passageBlock (P.pass s) b x)ᴴ := by
  have inv := (F.compPass_unitary P sort R.ι R.iso (R.comm P)).1
  have invD := (P.unitary s).2
  have h := (F.slotPointedAt R full b).rightAct_point inv invD (slotPointedAt_passes R full b P) i
  refine h.trans (Finset.sum_congr rfl fun x _ => ?_)
  rfl

end Slot

section Cut

open SymPlGH.TwoSorted MarkedRectangularOperator

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

/-- **The number `Γ(γ, x)` of the point `x` at the slot `γ`** at the component: the right
multiplication by its coordinate idempotent. -/
abbrev cutGamma (p : Bool) (γ : Fin (d.codeFamily.slotCount c.sort p)) (x : d.codeFamily.X p) :
    Matrix (Fin c.k) (Fin c.k) ℂ :=
  rightMulM (d.codeFamily.compMulOf c.sort c.R.ι) (slotIdem c.R p γ x)

/-- The opened product of the strand of the side `p` with the numbering adjoined. -/
abbrev cutN (p : Bool) :
    Matrix (Fin c.k × FineProbeLabel S T p) ((Fin c.k × FineProbeLabel S T p) × (Fin c.k × FineProbeLabel S T p)) ℂ :=
  openedMul (d.codeFamily.compMulOf c.sort c.R.ι) (d.codeFamily.compPass (d.strandCarrier p) c.sort c.R.ι)ᴴ
    (coordinateCopy (C := FineProbeLabel S T p))ᴴ

theorem cutN_eq (p : Bool) : (d.strandLetters c.R c.hV c.hp c.pass p).N = cutN c p := rfl

theorem cutN_two_parts_reader (p : Bool) (α β : Fin (d.codeFamily.slotCount c.sort p)) :
    cutN c p * (cutTheta c p α ⊗ₖ cutTheta c p β) * (cutN c p)ᴴ =
      ∑ a : d.codeFamily.X p, ∑ y : d.codeFamily.X p, ∑ b : d.codeFamily.X p,
        (cutGamma c p α a * cutGamma c p β b) ⊗ₖ
        ((coordinateCopy (C := FineProbeLabel S T p))ᴴ *
          (((d.strandReader p).proj a * (passageBlock ((d.strandCarrier p).pass p) y b)ᴴ) ⊗ₖ
            (d.strandReader p).proj y) * (coordinateCopy (C := FineProbeLabel S T p))ᴴᴴ) := by
  have u := c.R.compPass_unitary' (d.strandCarrier p)
  rw [opened_two_readers _ _ _ c.R.specialDaggerFrobenius.special
    (by rw [conjTranspose_conjTranspose]; exact u.1) c.R.compMulOf_assoc
    (inverse_productLaw _ _ _ u.1 u.2 (c.R.compPass_mul' _)) (cutTheta c p α)
    (openedActionReader_right c.R (d.strandReader p) α) (slotIdem c.R p β) (d.strandReader p).proj]
  simp only [rightActM_slotIdem c.R c.full]
  have hα : cutTheta c p α = ∑ a : d.codeFamily.X p, cutGamma c p α a ⊗ₖ (d.strandReader p).proj a := rfl
  rw [hα, sum_kron_left, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sum_kron_left, Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
  exact letterProduct_conj_kron3 _ _ _ _

/-- **The closure of a third numbered part against the two under the opened product**:
`cl(Θ_ε N (Θ_α ⊗ Θ_β) N^*) = Σ_{e,a,b} tr(P_e μ ((P_a ⊗ 1) Q_b) μ^*) Γ(ε,e) Γ(α,a) Γ(β,b)`. -/
theorem clo_cutTheta_parts (p : Bool) (α β ε : Fin (d.codeFamily.slotCount c.sort p)) :
    clo (cutTheta c p ε * (cutN c p * (cutTheta c p α ⊗ₖ cutTheta c p β) * (cutN c p)ᴴ)) =
      ∑ e : d.codeFamily.X p, ∑ a : d.codeFamily.X p, ∑ b : d.codeFamily.X p,
        ((d.strandReader p).proj e * ((coordinateCopy (C := FineProbeLabel S T p))ᴴ *
          (((d.strandReader p).proj a ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) *
            ∑ y : d.codeFamily.X p, (passageBlock ((d.strandCarrier p).pass p) y b)ᴴ ⊗ₖ (d.strandReader p).proj y) *
          (coordinateCopy (C := FineProbeLabel S T p))ᴴᴴ)).trace •
        (cutGamma c p ε e * cutGamma c p α a * cutGamma c p β b) := by
  have hε : cutTheta c p ε = ∑ e : d.codeFamily.X p, cutGamma c p ε e ⊗ₖ (d.strandReader p).proj e := rfl
  rw [cutN_two_parts_reader, hε, Matrix.sum_mul, clo_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_sum, clo_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, clo_sum]
  simp only [Matrix.mul_sum, clo_sum, ← mul_kronecker_mul, clo_kron]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.one_mul]
  rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.sum_smul,
    Matrix.mul_assoc (cutGamma c p ε e)]

/-- The slots of the side `p` as the numbers of its strand component. -/
def cutSlot : (p : Bool) → Fin (d.codeFamily.slotCount c.sort p) ≃ (cutStrand c p).ι
  | true => Equiv.refl _
  | false => Equiv.refl _

/-- **The group law of the grades of the side `p`**, on its slots: the sum in the group of the
strand component. -/
def cutAdd (p : Bool) (α β : Fin (d.codeFamily.slotCount c.sort p)) : Fin (d.codeFamily.slotCount c.sort p) :=
  (cutSlot c p).symm (cutSlot c p α + cutSlot c p β)

theorem cutStrand_s (p : Bool) : (cutStrand c p).s = (d.D p).blockCount := by
  cases p <;> rfl

/-- **The fusion rule in the flat coordinates of the component**, with the parts and the product
written through `W`: `m_F (Wᴴ Θ_α W ⊗ Wᴴ Θ_β W) m_F^* = s⁻¹ Wᴴ Θ_(α+β) W`, `m_F = Wᴴ N (W ⊗ W)`. -/
theorem cut_flat_fusion (p : Bool) (α β : Fin (d.codeFamily.slotCount c.sort p)) :
    (cutW c p)ᴴ * cutN c p * (cutW c p ⊗ₖ cutW c p) *
        (((cutW c p)ᴴ * cutTheta c p α * cutW c p) ⊗ₖ ((cutW c p)ᴴ * cutTheta c p β * cutW c p)) *
        ((cutW c p)ᴴ * cutN c p * (cutW c p ⊗ₖ cutW c p))ᴴ =
      (((d.D p).blockCount : ℂ))⁻¹ • ((cutW c p)ᴴ * cutTheta c p (cutAdd c p α β) * cutW c p) := by
  cases p
  · have h := fineCut_fusion_flat c false (cutSlot c false α) (cutSlot c false β)
    have e1 : bflat ((cutStrand c false).proj (cutSlot c false α)) = (cutW c false)ᴴ * cutTheta c false α * cutW c false :=
      bflat_cutProj c false α
    have e2 : bflat ((cutStrand c false).proj (cutSlot c false β)) = (cutW c false)ᴴ * cutTheta c false β * cutW c false :=
      bflat_cutProj c false β
    have e3 : bflat ((cutStrand c false).proj (cutSlot c false α + cutSlot c false β)) =
        (cutW c false)ᴴ * cutTheta c false (cutAdd c false α β) * cutW c false :=
      bflat_cutProj c false (cutAdd c false α β)
    have e4 : bflat (cutStrand c false).A.mul =
        (cutW c false)ᴴ * cutN c false * (cutW c false ⊗ₖ cutW c false) := bflat_cutMul c false
    have e5 : (((cutStrand c false).s : ℕ) : ℂ) = (((d.D false).blockCount : ℕ) : ℂ) := rfl
    rw [e1, e2, e3, e4, e5] at h
    exact h
  · have h := fineCut_fusion_flat c true (cutSlot c true α) (cutSlot c true β)
    have e1 : bflat ((cutStrand c true).proj (cutSlot c true α)) = (cutW c true)ᴴ * cutTheta c true α * cutW c true :=
      bflat_cutProj c true α
    have e2 : bflat ((cutStrand c true).proj (cutSlot c true β)) = (cutW c true)ᴴ * cutTheta c true β * cutW c true :=
      bflat_cutProj c true β
    have e3 : bflat ((cutStrand c true).proj (cutSlot c true α + cutSlot c true β)) =
        (cutW c true)ᴴ * cutTheta c true (cutAdd c true α β) * cutW c true :=
      bflat_cutProj c true (cutAdd c true α β)
    have e4 : bflat (cutStrand c true).A.mul =
        (cutW c true)ᴴ * cutN c true * (cutW c true ⊗ₖ cutW c true) := bflat_cutMul c true
    have e5 : (((cutStrand c true).s : ℕ) : ℂ) = (((d.D true).blockCount : ℕ) : ℂ) := rfl
    rw [e1, e2, e3, e4, e5] at h
    exact h

/-- **The fusion rule of the component with the numbering adjoined**:
`N (Θ_α ⊗ Θ_β) N^* (VVᴴ ⊗ 1) = s⁻¹ Θ_(α+β) (VVᴴ ⊗ 1)`, and `N (Θ_α ⊗ Θ_β) N^*` commutes with
`VVᴴ ⊗ 1`. -/
theorem cutN_fusion (p : Bool) (α β : Fin (d.codeFamily.slotCount c.sort p)) :
    cutN c p * (cutTheta c p α ⊗ₖ cutTheta c p β) * (cutN c p)ᴴ *
        ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) =
      (((d.D p).blockCount : ℂ))⁻¹ • (cutTheta c p (cutAdd c p α β) *
        ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ))) ∧
    cutN c p * (cutTheta c p α ⊗ₖ cutTheta c p β) * (cutN c p)ᴴ *
        ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) =
      ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) *
        (cutN c p * (cutTheta c p α ⊗ₖ cutTheta c p β) * (cutN c p)ᴴ) := by
  set D := d.strandLetters c.R c.hV c.hp c.pass p
  have hl := D.proj_left
  have hr := D.proj_right
  rw [D.W_proj] at hl hr
  have hΘ : ∀ γ, cutTheta c p γ * ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) =
      ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) * cutTheta c p γ :=
    fun γ => actionReader_left_comm c.R.specialDaggerFrobenius _ _ c.hp
  have h := cut_flat_fusion c p α β
  exact fusion_unflatten (cutW c p) (cutN c p) _ _ _ _ _ D.W_iso D.W_proj hl hr (hΘ α) (hΘ β) (hΘ _) h

/-- The closure of a numbered part: `cl(Θ_ε) = r_𝒜`. -/
theorem clo_cutTheta (p : Bool) (ε : Fin (d.codeFamily.slotCount c.sort p)) :
    clo (cutTheta c p ε) = ((fineRank d p : ℕ) : ℂ) • (1 : Matrix (Fin c.k) (Fin c.k) ℂ) := by
  have hε : cutTheta c p ε = ∑ e : d.codeFamily.X p, cutGamma c p ε e ⊗ₖ (d.strandReader p).proj e := rfl
  rw [hε, clo_sum]
  simp only [clo_kron]
  have htr : ∀ e : d.codeFamily.X p, ((d.strandReader p).proj e).trace = ((fineRank d p : ℕ) : ℂ) :=
    fun e => d.codeAtom_trace_eq p e
  simp only [htr]
  rw [← Finset.smul_sum, sum_points_slotIdem' c.R ε]

/-- **Lemma 15.29 (Step 4), the table `ϑ` with the numbering adjoined**: at a component of the fine
opening, for all slots `α`, `β`, `ε` of a side,
`VVᴴ Σ_{a,b,e} ϑ(a,b,e) Γ(ε,e) Γ(α,a) Γ(β,b) = [ε = α + β] VVᴴ`, the sum of the grades of the
component. -/
theorem fineCut_gradeTable (p : Bool) (α β ε : Fin (d.codeFamily.slotCount c.sort p)) :
    c.V * c.Vᴴ * ∑ a, ∑ b, ∑ e, gradeTable d p a b e •
        (cutGamma c p ε e * cutGamma c p α a * cutGamma c p β b) =
      if ε = cutAdd c p α β then c.V * c.Vᴴ else 0 := by
  set Pk := c.V * c.Vᴴ with hPk
  set Pm := Pk ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) with hPm
  set G := cutN c p * (cutTheta c p α ⊗ₖ cutTheta c p β) * (cutN c p)ᴴ with hG
  obtain ⟨hF, hGP⟩ := cutN_fusion c p α β
  rw [← hPk, ← hPm, ← hG] at hF hGP
  have hεP : cutTheta c p ε * Pm = Pm * cutTheta c p ε :=
    actionReader_left_comm c.R.specialDaggerFrobenius _ _ c.hp
  have hs : ((d.D p).blockCount : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (d.atoms_pos p).ne'
  have hr : ((fineRank d p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((d.D p).size_pos _).ne'
  -- the closure of `Pm Θ_ε G` in two ways
  have hclo : clo (cutTheta c p ε * G) =
      ∑ e : Fin (fineCount d p), ∑ a : Fin (fineCount d p), ∑ b : Fin (fineCount d p),
        (fineLabel d p e * (fineMul d p * ((fineLabel d p a ⊗ₖ (1 : Matrix (fineWire d p) (fineWire d p) ℂ)) *
          secondLabel d p p b) * (fineMul d p)ᴴ)).trace •
        (cutGamma c p ε e * cutGamma c p α a * cutGamma c p β b) :=
    clo_cutTheta_parts c p α β ε
  have hval : Pm * (cutTheta c p ε * G) = (((d.D p).blockCount : ℂ))⁻¹ •
      ((if ε = cutAdd c p α β then cutTheta c p ε else 0) * Pm) := by
    rw [← Matrix.mul_assoc, ← hεP, Matrix.mul_assoc, ← hGP, hF, Matrix.mul_smul, ← Matrix.mul_assoc,
      carrierSlotReader_mul c.R (d.strandCarrier p) (d.strandReader p) c.full]
  have key := congrArg clo hval
  rw [(clo_mul_kron _ _).2, hclo] at key
  have hite : clo ((if ε = cutAdd c p α β then cutTheta c p ε else 0) * Pm) =
      if ε = cutAdd c p α β then ((fineRank d p : ℕ) : ℂ) • Pk else 0 := by
    rw [(clo_mul_kron _ _).1]
    split_ifs
    · rw [clo_cutTheta, Matrix.smul_mul, Matrix.one_mul]
    · have h0 : clo (0 : Matrix (Fin c.k × FineProbeLabel S T p) (Fin c.k × FineProbeLabel S T p) ℂ) = 0 := by
        ext a b
        simp [clo]
      rw [h0, Matrix.zero_mul]
  have hcs : ∀ (z : ℂ) (M : Matrix (Fin c.k × FineProbeLabel S T p) (Fin c.k × FineProbeLabel S T p) ℂ),
      clo (z • M) = z • clo M := by
    intro z M
    ext a b
    simp only [clo, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [hcs, hite] at key
  -- reorder the sum and insert the normalisation of `ϑ`
  have hsum : ∑ a, ∑ b, ∑ e, gradeTable d p a b e • (cutGamma c p ε e * cutGamma c p α a * cutGamma c p β b) =
      (((d.D p).blockCount : ℂ) / ((fineRank d p : ℕ) : ℂ)) •
        ∑ e : Fin (fineCount d p), ∑ a : Fin (fineCount d p), ∑ b : Fin (fineCount d p),
        (fineLabel d p e * (fineMul d p * ((fineLabel d p a ⊗ₖ (1 : Matrix (fineWire d p) (fineWire d p) ℂ)) *
          secondLabel d p p b) * (fineMul d p)ᴴ)).trace •
        (cutGamma c p ε e * cutGamma c p α a * cutGamma c p β b) := by
    calc _ = ∑ a : Fin (fineCount d p), ∑ b : Fin (fineCount d p), ∑ e : Fin (fineCount d p),
          (((d.D p).blockCount : ℂ) / ((fineRank d p : ℕ) : ℂ)) •
          ((fineLabel d p e * (fineMul d p * ((fineLabel d p a ⊗ₖ (1 : Matrix (fineWire d p) (fineWire d p) ℂ)) *
            secondLabel d p p b) * (fineMul d p)ᴴ)).trace •
          (cutGamma c p ε e * cutGamma c p α a * cutGamma c p β b)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by
            rw [gradeTable, mul_smul]
      _ = _ := by rw [sum3_reorder, smul_sum3]

  rw [hsum, Matrix.mul_smul, key]
  split_ifs
  · rw [smul_smul, smul_smul]
    convert one_smul ℂ Pk using 2
    field_simp
  · rw [smul_zero, smul_zero]

/-- **The compressed form**: `Vᴴ (Σ_{a,b,e} ϑ(a,b,e) Γ(ε,e) Γ(α,a) Γ(β,b)) V = [ε = α + β]`. -/
theorem fineCut_gradeTable_compressed (p : Bool) (α β ε : Fin (d.codeFamily.slotCount c.sort p)) :
    c.Vᴴ * (∑ a, ∑ b, ∑ e, gradeTable d p a b e •
        (cutGamma c p ε e * cutGamma c p α a * cutGamma c p β b)) * c.V =
      if ε = cutAdd c p α β then 1 else 0 := by
  have h := fineCut_gradeTable c p α β ε
  have hiso : c.Vᴴ * c.V = 1 := c.hV.iso
  calc c.Vᴴ * (∑ a, ∑ b, ∑ e, gradeTable d p a b e •
          (cutGamma c p ε e * cutGamma c p α a * cutGamma c p β b)) * c.V =
        c.Vᴴ * (c.V * c.Vᴴ * ∑ a, ∑ b, ∑ e, gradeTable d p a b e •
          (cutGamma c p ε e * cutGamma c p α a * cutGamma c p β b)) * c.V := by
        rw [← Matrix.mul_assoc c.Vᴴ, ← Matrix.mul_assoc c.Vᴴ, hiso, Matrix.one_mul]
    _ = c.Vᴴ * (if ε = cutAdd c p α β then c.V * c.Vᴴ else 0) * c.V := by rw [h]
    _ = _ := by
        split_ifs
        · rw [← Matrix.mul_assoc, hiso, Matrix.one_mul, hiso]
        · rw [Matrix.mul_zero, Matrix.zero_mul]

end Cut

end SymPlGH.Paper.Section15Steps
