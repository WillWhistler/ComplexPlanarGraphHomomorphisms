module

public import SymPlGH.Evaluation.Odd.Fine.FineCutStrands
public import SymPlGH.Evaluation.Odd.Fine.FineNatural
public import SymPlGH.Evaluation.Odd.Fine.SHostAssembly
public import SymPlGH.Evaluation.Frames.CarrierHomOpened

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host product is the opening of the product of the fine host (Lemma 15.16)

Lemma 15.16 (the fine host `C = D_R ⊗ D_L` with the product through the passage `τ`),
Lemma 13.19 (the opening is strong monoidal and opens the maps natural for the
codes).

The middle exchange through `U` followed by the two products is the product `(μ_D ⊗ μ_A)(I ⊗ U ⊗ I)` of
`D ⊗ A` (`twist_comp_tensorHom`). The product `(m ⊗ μ)(I ⊗ c' ⊗ I)` of an opened algebra
(`Structure.openedMul`) is the middle exchange of carriers through `c'` followed by `m ⊗ I` and `I ⊗ μ`
(`openedMul_eq_chain`).

At the fine data the product of the fine host `D_R ⊗ D_L` is `(μ_R ⊗ μ_L)(1 ⊗ τ ⊗ 1)` with the COPY
products and the passage `τ` of `D_L` through `D_R` (`FineCodeData.hostProductMat`, entries
`[a = a₁][b = b₂] τ((a, b), (b₁, a₂))`, natural for the codes by `Carrier.hom_openedMul`). The product of
the host of the two opened strands, `twist τ ≫ (m_R ⊗ m_L)`, is the opening of it through the tensor
comparisons (`FineCodeData.cutStrands_hostMul`): the opened products are the opened COPY products after the
comparisons (`FineCodeData.codeMul_eq`), and the middle exchange of the opened `τ` is carried through the
comparisons of the words of four letters (`hostProd_comp_tensorIso`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open SymPlGH.Even.Record SymPlGH.Evaluation.Symmetric
open scoped Kronecker

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D A : C}

/-- **The middle exchange followed by the two products is the host product**
`(μ_D ⊗ μ_A)(I ⊗ U ⊗ I)` of `D ⊗ A`. -/
theorem twist_comp_tensorHom (mD : D ⊗ D ⟶ D) (mA : A ⊗ A ⟶ A) (U : A ⊗ D ⟶ D ⊗ A) :
    twist D A U ≫ (mD ⊗ₘ mA) = hostProd mD mA U := by
  simp only [twist, hostProd, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [MonoidalCategory.tensorHom_def']

end Generic

section Chain

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The product of an opened algebra as a product of matrices of carriers** Lemma 13.19, Lemma 15.17:
`(m ⊗ μ)(I ⊗ c' ⊗ I)` is the middle exchange of carriers through `c'` followed by `I ⊗ μ` and `m ⊗ I`. -/
theorem openedMul_eq_chain (m : Matrix X (X × X) ℂ) (c' : Matrix (X × Y) (Y × X) ℂ)
    (μ : Matrix Y (Y × Y) ℂ) :
    openedMul m c' μ = (m ⊗ₖ (1 : Matrix Y Y ℂ)) * (((1 : Matrix (X × X) (X × X) ℂ) ⊗ₖ μ) *
      (Carrier.assocMat X X (Y × Y) * (((1 : Matrix X X ℂ) ⊗ₖ (Carrier.assocMat X Y Y)ᴴ) *
        (((1 : Matrix X X ℂ) ⊗ₖ (c' ⊗ₖ (1 : Matrix Y Y ℂ))) *
          (((1 : Matrix X X ℂ) ⊗ₖ Carrier.assocMat Y X Y) * (Carrier.assocMat X Y (X × Y))ᴴ))))) := by
  rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  ext ⟨g, y⟩ ⟨⟨g₁, y₁⟩, ⟨g₂, y₂⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Carrier.assocMat_mul_apply,
    Carrier.one_kron_assocAdj_mul_apply, Carrier.one_kron_kron_one_mul_apply,
    Carrier.one_kron_assoc_mul_apply, Carrier.assocMat_adj_apply, Prod.mk.injEq]
  simp only [openedMul, of_apply]
  have inner : ∀ (x : X) (x₁ : X) (x₂ : Y) (x₃ : Y), (∑ x₄, ∑ x₅, c' (x₁, x₂) (x₄, x₅) *
      if (g₁ = x ∧ y₁ = x₄) ∧ g₂ = x₅ ∧ y₂ = x₃ then (1 : ℂ) else 0) =
      if g₁ = x ∧ y₂ = x₃ then c' (x₁, x₂) (y₁, g₂) else 0 := by
    intro x x₁ x₂ x₃
    rw [Finset.sum_eq_single y₁, Finset.sum_eq_single g₂]
    · by_cases h : g₁ = x ∧ y₂ = x₃
      · simp [h]
      · rw [ite_eq_right_iff.mpr fun h' => absurd ⟨h'.1.1, h'.2.2⟩ h]
        rw [ite_eq_right_iff.mpr fun h' => absurd h' h, mul_zero]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun c _ => by simp [Ne.symm hb]
    · simp
  simp only [inner]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_eq_single g₁ (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero
    fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.sum_eq_single y₂ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [and_self, ite_true]
  try ring

end Chain

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **The product of the fine host** `D_R ⊗ D_L` (Lemma 15.16): `(μ_R ⊗ μ_L)(1 ⊗ τ ⊗ 1)` with the COPY
products and the passage `τ` of `D_L` through `D_R`. -/
abbrev hostProductMat : Matrix (FineProbeLabel S T true × FineProbeLabel S T false)
    ((FineProbeLabel S T true × FineProbeLabel S T false) ×
      (FineProbeLabel S T true × FineProbeLabel S T false)) ℂ :=
  openedMul (coordinateCopy (C := FineProbeLabel S T true))ᴴ (d.exch false true)
    (coordinateCopy (C := FineProbeLabel S T false))ᴴ
/-- The entries of the product of the fine host: `[a = a₁][b = b₂] τ((a, b), (b₁, a₂))`. -/
theorem hostProductMat_apply (a a₁ a₂ : FineProbeLabel S T true) (b b₁ b₂ : FineProbeLabel S T false) :
    d.hostProductMat (a, b) ((a₁, b₁), (a₂, b₂)) =
      if a = a₁ ∧ b = b₂ then d.exch false true (a, b) (b₁, a₂) else 0 := by
  simp only [hostProductMat, openedMul, of_apply, copyAdj_apply]
  rw [Fintype.sum_eq_single a (fun s hs => Finset.sum_eq_zero fun y' _ => by simp [hs])]
  rw [Fintype.sum_eq_single b (fun y' hy => by simp [hy])]
  by_cases h₁ : a = a₁
  · subst h₁
    by_cases h₂ : b = b₂
    · subst h₂
      simp
    · simp [h₂, Ne.symm h₂]
  · simp [h₁, Ne.symm h₁]


/-- **The product of the fine host is natural for the codes** (Lemma 15.16). -/
theorem hostProduct_hom :
    CodeFamily.Carrier.Hom (((d.strandCarrier true).tensor (d.strandCarrier false)).tensor
        ((d.strandCarrier true).tensor (d.strandCarrier false)))
      ((d.strandCarrier true).tensor (d.strandCarrier false)) d.hostProductMat :=
  CodeFamily.Carrier.hom_openedMul (d.strand_hom_copy true) (d.strand_hom_copy false)
    (d.exch_hom false true)

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

include hV hp pass in
/-- **The component passes every word of the host product** in the two strands and the unit carrier. -/
theorem hostPasses : SHostPasses R (V := V) (d.strandCarrier true) (d.strandCarrier false) where
  pP := pass true
  pQ := pass false
  pPQ := passesCarrier_tensor R hV hp _ _ (pass true) (pass false)
  pQP := passesCarrier_tensor R hV hp _ _ (pass false) (pass true)
  pPP := passesCarrier_tensor R hV hp _ _ (pass true) (pass true)
  pQQ := passesCarrier_tensor R hV hp _ _ (pass false) (pass false)
  pP_PP := passesCarrier_tensor R hV hp _ _ (pass true)
    (passesCarrier_tensor R hV hp _ _ (pass true) (pass true))
  pPP_P := passesCarrier_tensor R hV hp _ _
    (passesCarrier_tensor R hV hp _ _ (pass true) (pass true)) (pass true)
  pP_PQ := passesCarrier_tensor R hV hp _ _ (pass true)
    (passesCarrier_tensor R hV hp _ _ (pass true) (pass false))
  pPP_Q := passesCarrier_tensor R hV hp _ _
    (passesCarrier_tensor R hV hp _ _ (pass true) (pass true)) (pass false)
  pP_QP := passesCarrier_tensor R hV hp _ _ (pass true)
    (passesCarrier_tensor R hV hp _ _ (pass false) (pass true))
  pPQ_P := passesCarrier_tensor R hV hp _ _
    (passesCarrier_tensor R hV hp _ _ (pass true) (pass false)) (pass true)
  pQ_PP := passesCarrier_tensor R hV hp _ _ (pass false)
    (passesCarrier_tensor R hV hp _ _ (pass true) (pass true))
  pQP_P := passesCarrier_tensor R hV hp _ _
    (passesCarrier_tensor R hV hp _ _ (pass false) (pass true)) (pass true)
  pP_QQ := passesCarrier_tensor R hV hp _ _ (pass true)
    (passesCarrier_tensor R hV hp _ _ (pass false) (pass false))
  pPQ_Q := passesCarrier_tensor R hV hp _ _
    (passesCarrier_tensor R hV hp _ _ (pass true) (pass false)) (pass false)
  pQ_PQ := passesCarrier_tensor R hV hp _ _ (pass false)
    (passesCarrier_tensor R hV hp _ _ (pass true) (pass false))
  pQP_Q := passesCarrier_tensor R hV hp _ _
    (passesCarrier_tensor R hV hp _ _ (pass false) (pass true)) (pass false)
  pQ_QP := passesCarrier_tensor R hV hp _ _ (pass false)
    (passesCarrier_tensor R hV hp _ _ (pass false) (pass true))
  pQQ_P := passesCarrier_tensor R hV hp _ _
    (passesCarrier_tensor R hV hp _ _ (pass false) (pass false)) (pass true)
  pU := d.passes_unitC R hV
  pUP := passesCarrier_tensor R hV hp _ _ (d.passes_unitC R hV) (pass true)
  pPU := passesCarrier_tensor R hV hp _ _ (pass true) (d.passes_unitC R hV)
  pUQ := passesCarrier_tensor R hV hp _ _ (d.passes_unitC R hV) (pass false)
  pQU := passesCarrier_tensor R hV hp _ _ (pass false) (d.passes_unitC R hV)

variable (hk : 0 < (cornerRefFrobenius hV).k)
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
  (vacR : Fin (d.codeFamily.slotCount sort true)) (vacL : Fin (d.codeFamily.slotCount sort false))
  (hzR : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R true vacR (d.root true)) = Vᴴ)
  (hzL : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R false vacL (d.root false)) = Vᴴ)
  (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)

/-- **The host product is the opening of the product of the fine host** (Lemma 15.16,
Lemma 13.19): through the tensor comparison `Φ : F(D_R) ⊗ F(D_L) ≅ F(D_R ⊗ D_L)` and the comparison
`Φ₂` of the two copies of `D_R ⊗ D_L`, the product `twist τ ≫ (m_R ⊗ m_L)` of the host of the two opened
strands is `(Φ ⊗ Φ) Φ₂ F(μ₀) Φ⁻¹`, with `μ₀ = (μ_R ⊗ μ_L)(1 ⊗ τ ⊗ 1)` the product of the fine host. -/
theorem cutStrands_hostMul :
    (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).hostMul =
      ((carrierTensorIso R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true) (pass false)
          (d.pass_strands R hV hp pass true false)).hom ⊗ₘ
        (carrierTensorIso R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true) (pass false)
          (d.pass_strands R hV hp pass true false)).hom) ≫
      (carrierTensorIso R ((d.strandCarrier true).tensor (d.strandCarrier false))
          ((d.strandCarrier true).tensor (d.strandCarrier false)) hV hp
          (d.pass_strands R hV hp pass true false) (d.pass_strands R hV hp pass true false)
          (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass true false)
            (d.pass_strands R hV hp pass true false))).hom ≫
      carrierHom R hV hp d.hostProduct_hom
        (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass true false)
          (d.pass_strands R hV hp pass true false)) (d.pass_strands R hV hp pass true false) ≫
      (carrierTensorIso R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true) (pass false)
          (d.pass_strands R hV hp pass true false)).inv := by
  have hR : (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).KR.A.mul =
      openedCarrierProd (R := R) (hV := hV) (hp := hp) (d.strandCarrier true) (d.strand_hom_copy true)
        (pass true) (passesCarrier_tensor R hV hp _ _ (pass true) (pass true)) :=
    d.codeMul_eq R hV hp pass true
  have hL : (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).KL.A.mul =
      openedCarrierProd (R := R) (hV := hV) (hp := hp) (d.strandCarrier false) (d.strand_hom_copy false)
        (pass false) (passesCarrier_tensor R hV hp _ _ (pass false) (pass false)) :=
    d.codeMul_eq R hV hp pass false
  unfold CutStrands.hostMul
  rw [hR, hL]
  change Fine.twist (FO R hV hp (d.strandCarrier true) (pass true))
      (FO R hV hp (d.strandCarrier false) (pass false))
      (tensorOpened R hV hp (d.exch_hom false true) (pass false) (pass true)
        (d.pass_strands R hV hp pass false true) (pass true) (pass false)
        (d.pass_strands R hV hp pass true false)) ≫
      (openedCarrierProd (R := R) (hV := hV) (hp := hp) (d.strandCarrier true) (d.strand_hom_copy true)
          (pass true) (passesCarrier_tensor R hV hp _ _ (pass true) (pass true)) ⊗ₘ
        openedCarrierProd (R := R) (hV := hV) (hp := hp) (d.strandCarrier false) (d.strand_hom_copy false)
          (pass false) (passesCarrier_tensor R hV hp _ _ (pass false) (pass false))) = _
  rw [twist_comp_tensorHom]
  apply (cancel_mono (carrierTensorIso R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true)
    (pass false) (d.pass_strands R hV hp pass true false)).hom).mp
  rw [hostProd_comp_tensorIso (d.strand_hom_copy true) (d.strand_hom_copy false) (d.exch_hom false true)
    (d.hostPasses R hV hp pass)
    (passesCarrier_tensor R hV hp _ _ (passesCarrier_tensor R hV hp _ _ (pass true) (pass true))
      (passesCarrier_tensor R hV hp _ _ (pass false) (pass false)))
    (passesCarrier_tensor R hV hp _ _ (pass true) (passesCarrier_tensor R hV hp _ _ (pass true)
      (passesCarrier_tensor R hV hp _ _ (pass false) (pass false))))
    (passesCarrier_tensor R hV hp _ _ (pass true) (passesCarrier_tensor R hV hp _ _ (pass false)
      (passesCarrier_tensor R hV hp _ _ (pass true) (pass false))))
    (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass true false)
      (d.pass_strands R hV hp pass true false))
    (passesCarrier_tensor R hV hp _ _ (pass true) (passesCarrier_tensor R hV hp _ _
      (d.pass_strands R hV hp pass true false) (pass false)))
    (passesCarrier_tensor R hV hp _ _ (pass true) (passesCarrier_tensor R hV hp _ _
      (d.pass_strands R hV hp pass false true) (pass false)))]
  unfold tripleL
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← MonoidalCategory.tensorHom_def'_assoc]
  congr 2
  apply carrierHom_congr
  rw [hostProductMat, openedMul_eq_chain]

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
