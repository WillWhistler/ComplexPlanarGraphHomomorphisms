module

public import SymPlGH.Paper.Section15CentreTowerAt
public import SymPlGH.Evaluation.Frames.CarrierHomOpened

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host passes the centre naturally

Let a cable `U` (the centre) be passed by carriers through passages `p : X ⊗ U → U ⊗ X`. A matrix
`M : Y ← X` is natural for two such passages (`PassNatural p q M`) when it intertwines their blocks,
`B^q_(a b) M = M B^p_(a b)`, the blockwise form of `q (1 ⊗ M) = (M ⊗ 1) p`. As for the passages of a
code family, natural maps compose, tensor (the blocks of the successive passage are
`Σ_h B^p_(h b) ⊗ B^q_(a h)`), and the associator and its inverse are natural; so the opened product
`(m ⊗ μ)(I ⊗ c' ⊗ I)` of natural maps is natural (`PassNatural.openedMul`).

At a component of the fine opening: if the passages of the two fine strands through the centre are
natural for their coordinate products and the successive passage is natural for the exchange `τ` of
the strands, the successive passage carries the product of the fine host, and its adjoint the
coproduct (`host_natLetter_of_exch`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily.Carrier SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record
open scoped Kronecker

section Generic

variable {U : Type} [Fintype U] [DecidableEq U]
  {X Y Z W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- **A matrix natural for two passages through a cable**: it intertwines their blocks. -/
def PassNatural (p : Matrix (X × U) (U × X) ℂ) (q : Matrix (Y × U) (U × Y) ℂ) (M : Matrix Y X ℂ) : Prop :=
  ∀ a b, passageBlock q a b * M = M * passageBlock p a b

namespace PassNatural

variable {p : Matrix (X × U) (U × X) ℂ} {q : Matrix (Y × U) (U × Y) ℂ} {r : Matrix (Z × U) (U × Z) ℂ}
  {t : Matrix (W × U) (U × W) ℂ}

theorem comp {M : Matrix Y X ℂ} {N : Matrix Z Y ℂ} (h₁ : PassNatural p q M) (h₂ : PassNatural q r N) :
    PassNatural p r (N * M) := fun a b => by
  rw [← Matrix.mul_assoc, h₂, Matrix.mul_assoc, h₁, Matrix.mul_assoc]

theorem id (p : Matrix (X × U) (U × X) ℂ) : PassNatural p p 1 := fun _ _ => by
  rw [Matrix.mul_one, Matrix.one_mul]

theorem kron {M : Matrix Z X ℂ} {N : Matrix W Y ℂ} (h₁ : PassNatural p r M) (h₂ : PassNatural q t N) :
    PassNatural (successiveCarrierPassage p q) (successiveCarrierPassage r t) (M ⊗ₖ N) := fun a b => by
  simp only [passageBlock_successiveCarrierPassage]
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, h₁, h₂]

theorem assoc (p : Matrix (X × U) (U × X) ℂ) (q : Matrix (Y × U) (U × Y) ℂ) (r : Matrix (Z × U) (U × Z) ℂ) :
    PassNatural (successiveCarrierPassage p (successiveCarrierPassage q r))
      (successiveCarrierPassage (successiveCarrierPassage p q) r) (CodeFamily.Carrier.assocMat X Y Z) := fun a b => by
  ext ⟨⟨x, y⟩, z⟩ ⟨x', ⟨y', z'⟩⟩
  rw [CodeFamily.Carrier.mul_assocMat_apply, CodeFamily.Carrier.assocMat_mul_apply]
  simp only [passageBlock_successiveCarrierPassage, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  ring

theorem assoc_inv (p : Matrix (X × U) (U × X) ℂ) (q : Matrix (Y × U) (U × Y) ℂ)
    (r : Matrix (Z × U) (U × Z) ℂ) :
    PassNatural (successiveCarrierPassage (successiveCarrierPassage p q) r)
      (successiveCarrierPassage p (successiveCarrierPassage q r)) (CodeFamily.Carrier.assocMat X Y Z)ᴴ := fun a b => by
  ext ⟨x, ⟨y, z⟩⟩ ⟨⟨x', y'⟩, z'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [CodeFamily.Carrier.assocMat_adj_apply]
  have e : ∀ w : X × (Y × Z), (CodeFamily.Carrier.assocMat X Y Z)ᴴ w ((x', y'), z') = if w = (x', (y', z')) then 1 else 0 := by
    rintro ⟨x₁, ⟨y₁, z₁⟩⟩
    simp only [conjTranspose_apply, CodeFamily.Carrier.assocMat, of_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  simp only [e, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [passageBlock_successiveCarrierPassage, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  ring

/-- **The opened product of natural maps is natural**: for natural `m : G ⊗ G → G`, `μ : Y ⊗ Y → Y`
and `c' : Y ⊗ G → G ⊗ Y`, the product `(m ⊗ μ)(I ⊗ c' ⊗ I)` of `G ⊗ Y`. -/
theorem openedMul {G : Type} [Fintype G] [DecidableEq G] {pG : Matrix (G × U) (U × G) ℂ}
    {pY : Matrix (Y × U) (U × Y) ℂ} {m : Matrix G (G × G) ℂ} {μ : Matrix Y (Y × Y) ℂ}
    {c' : Matrix (G × Y) (Y × G) ℂ} (hm : PassNatural (successiveCarrierPassage pG pG) pG m)
    (hμ : PassNatural (successiveCarrierPassage pY pY) pY μ)
    (hc : PassNatural (successiveCarrierPassage pY pG) (successiveCarrierPassage pG pY) c') :
    PassNatural (successiveCarrierPassage (successiveCarrierPassage pG pY) (successiveCarrierPassage pG pY))
      (successiveCarrierPassage pG pY) (SymPlGH.Evaluation.Odd.Structure.openedMul m c' μ) := by
  have h := ((((assoc_inv pG pY (successiveCarrierPassage pG pY)).comp
    (kron (id pG) (assoc pY pG pY))).comp
    (kron (id pG) (kron hc (id pY)))).comp
    (kron (id pG) (assoc_inv pG pY pY))).comp (assoc pG pG (successiveCarrierPassage pY pY))
  have h2 := h.comp (kron hm hμ)
  convert h2 using 1
  ext ⟨g, y⟩ ⟨⟨g₁, y₁⟩, ⟨g₂, y₂⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, CodeFamily.Carrier.assocMat_mul_apply,
    one_kron_assocAdj_mul_apply, one_kron_kron_one_mul_apply, one_kron_assoc_mul_apply,
    CodeFamily.Carrier.assocMat_adj_apply, Prod.mk.injEq]
  simp only [SymPlGH.Evaluation.Odd.Structure.openedMul, of_apply]
  have inner : ∀ (x : G) (x₁ : G) (x₂ : Y) (x₃ : Y), (∑ x₄, ∑ x₅, c' (x₁, x₂) (x₄, x₅) *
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

end PassNatural

/-- A product natural in carrier form from the naturality of the adjoint passage for the coproduct. -/
theorem passNatural_of_coproduct {p : Matrix (Y × U) (U × Y) ℂ} {μ : Matrix Y (Y × Y) ℂ}
    (h : MatrixPassNatural pᴴ (successiveCablePassage pᴴ pᴴ) μᴴ) :
    PassNatural (successiveCarrierPassage p p) p μ := by
  rw [PassNatural, ← matrixCarrierNaturality_iff_block]
  have e := congrArg conjTranspose h
  unfold MatrixPassNatural at e
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] at e
  rw [successiveCarrierPassage]
  exact e.symm

/-- The adjoint passage is natural for the coproduct of a natural product. -/
theorem coproduct_of_passNatural {p : Matrix (Y × U) (U × Y) ℂ} {μ : Matrix Y (Y × Y) ℂ}
    (h : PassNatural (successiveCarrierPassage p p) p μ) :
    MatrixPassNatural pᴴ (successiveCablePassage pᴴ pᴴ) μᴴ := by
  rw [PassNatural, ← matrixCarrierNaturality_iff_block] at h
  have e := congrArg conjTranspose h
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at e
  unfold MatrixPassNatural
  rw [successiveCarrierPassage, conjTranspose_conjTranspose] at e
  exact e.symm

end Generic

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL}

/-- **The host passes the centre naturally**: if the passages of the two fine strands through the
centre are natural for their coordinate coproducts and their successive passage is natural for the
exchange of the strands, the adjoint of the successive passage is natural for the coproduct of the
fine host. -/
theorem host_natLetter_of_exch {U : Type} [Fintype U] [DecidableEq U]
    (s : ∀ p : Bool, Matrix (FineProbeLabel S T p × U) (U × FineProbeLabel S T p) ℂ)
    (hs : ∀ p, MatrixPassNatural (s p)ᴴ (successiveCablePassage (s p)ᴴ (s p)ᴴ)
      (coordinateCopy (C := FineProbeLabel S T p)))
    (hx : PassNatural (successiveCarrierPassage (s false) (s true)) (successiveCarrierPassage (s true) (s false))
      (d.exch false true)) :
    MatrixPassNatural (successiveCarrierPassage (s true) (s false))ᴴ
      (successiveCablePassage (successiveCarrierPassage (s true) (s false))ᴴ
        (successiveCarrierPassage (s true) (s false))ᴴ) d.hostProductMatᴴ := by
  have h : ∀ p, PassNatural (successiveCarrierPassage (s p) (s p)) (s p)
      (coordinateCopy (C := FineProbeLabel S T p))ᴴ := fun p => by
    refine passNatural_of_coproduct ?_
    rw [conjTranspose_conjTranspose]
    exact hs p
  exact coproduct_of_passNatural (PassNatural.openedMul (h true) (h false) hx)

end SymPlGH.Paper.Section15
