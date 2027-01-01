module

public import SymPlGH.Evaluation.Frames.CarrierHom
public import SymPlGH.Evaluation.Odd.Structure.OpenedAlgebra
public import SymPlGH.Evaluation.Odd.Fine.FrameCopy
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Core.Native.NativeSameClassProduct

/-!
# Natural products of carriers (Lemmas 13.19 and 13.4)

See Lemmas 13.19 and 13.4 (a passage natural for the COPY of a
carrier), Lemma 15.16 (the product `m = (μ_(D_L) ⊗ μ_(A_R))(I ⊗ T^* ⊗ I)`
of the S-host is natural for the passages of the old reference).

* `Carrier.hom_copy_of_carrierMagic`: a carrier whose code passages have the carrier column law has
  a natural COPY product `P ⊗ P → P`;
* `Carrier.carrierRowUnit_tensor`: the carrier row sums of a tensor carrier;
* `Carrier.hom_openedMul`: if `m : G ⊗ G → G`, `μ : Y ⊗ Y → Y` and `c' : Y ⊗ G → G ⊗ Y` are natural,
  so is the opened product `(m ⊗ μ)(I ⊗ c' ⊗ I) : (G ⊗ Y) ⊗ (G ⊗ Y) → G ⊗ Y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily.Carrier

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- **A carrier with the carrier column law has a natural COPY product.** -/
theorem hom_copy_of_carrierMagic (P : F.Carrier Y) (hM : ∀ t, CarrierMagic (P.pass t)) :
    Hom (P.tensor P) P (coordinateCopy (C := Y))ᴴ := by
  intro s w u
  ext x ⟨a, c⟩
  rw [coordinateCopy_adjoint_mul_apply, tensor_pass, passageBlock_successiveCarrierPassage]
  simp only [Matrix.sum_apply, kroneckerMap_apply]
  rw [hM s u w x a c, Matrix.mul_apply]
  by_cases e : a = c
  · subst e
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [coordinateCopy, Ne.symm hb]) (by simp)]
    simp [coordinateCopy]
  · rw [ite_eq_right e]
    exact Finset.sum_eq_zero fun b _ => by
      by_cases h : (a, c) = (b, b)
      · exact absurd (((Prod.mk.injEq _ _ _ _).mp h).1.trans ((Prod.mk.injEq _ _ _ _).mp h).2.symm) e
      · simp [coordinateCopy, h]

/-- **The carrier row sums of a tensor carrier.** -/
theorem carrierRowUnit_tensor (P : F.Carrier G) (Q : F.Carrier Y) (hP : ∀ t, CarrierRowUnit (P.pass t))
    (hQ : ∀ t, CarrierRowUnit (Q.pass t)) (t : σ) : CarrierRowUnit ((P.tensor Q).pass t) := by
  intro u w ⟨a₁, a₂⟩
  rw [tensor_pass, passageBlock_successiveCarrierPassage]
  simp only [Matrix.sum_apply, kroneckerMap_apply, Fintype.sum_prod_type]
  have key : ∀ h, (∑ x₁, passageBlock (P.pass t) h u x₁ a₁) *
      (∑ x₂, passageBlock (Q.pass t) w h x₂ a₂) = if u = h then (if h = w then 1 else 0) else 0 := by
    intro h
    rw [hP t u h a₁, hQ t h w a₂]
    split_ifs <;> simp
  calc ∑ x₁, ∑ x₂, ∑ h, passageBlock (P.pass t) h u x₁ a₁ * passageBlock (Q.pass t) w h x₂ a₂
      = ∑ x₁, ∑ h, ∑ x₂, passageBlock (P.pass t) h u x₁ a₁ * passageBlock (Q.pass t) w h x₂ a₂ :=
        Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
    _ = ∑ h, ∑ x₁, ∑ x₂, passageBlock (P.pass t) h u x₁ a₁ * passageBlock (Q.pass t) w h x₂ a₂ :=
        Finset.sum_comm
    _ = ∑ h, (∑ x₁, passageBlock (P.pass t) h u x₁ a₁) *
          (∑ x₂, passageBlock (Q.pass t) w h x₂ a₂) := by simp only [Finset.sum_mul_sum]
    _ = if u = w then 1 else 0 := by
        simp only [key]
        rw [Finset.sum_eq_single u (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp

section Entries

variable {A X Z W W' V : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- The entries of the adjoint of the associator matrix: it sends `((x, y), z)` to `(x, (y, z))`
    and has no other nonzero entries. -/
theorem assocMat_adj_apply (x : G) (y : Y) (z : Z) (w : (G × Y) × Z) :
    (assocMat G Y Z)ᴴ (x, (y, z)) w = if w = ((x, y), z) then 1 else 0 := by
  obtain ⟨⟨x', y'⟩, z'⟩ := w
  simp only [conjTranspose_apply, assocMat, of_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- Entrywise formula for left multiplication by `1 ⊗ₖ M`. -/
theorem one_kron_mul_apply' (M : Matrix W W' ℂ) (N : Matrix (A × W') V ℂ) (a : A) (w : W)
    (v : V) : (((1 : Matrix A A ℂ) ⊗ₖ M) * N) (a, w) v = ∑ w', M w w' * N (a, w') v := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single a (fun b _ hb => by simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb])
      (by simp)]
  simp [kroneckerMap_apply]

/-- Left multiplication by `1 ⊗ₖ (assocMat)ᴴ` reindexes the row `(a, (x, (y, z)))` as `(a, ((x, y),
    z))`. -/
theorem one_kron_assocAdj_mul_apply (N : Matrix (A × ((G × Y) × Z)) V ℂ) (a : A) (x : G) (y : Y)
    (z : Z) (v : V) :
    (((1 : Matrix A A ℂ) ⊗ₖ (assocMat G Y Z)ᴴ) * N) (a, (x, (y, z))) v = N (a, ((x, y), z)) v := by
  rw [one_kron_mul_apply']
  simp only [assocMat_adj_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- Left multiplication by `1 ⊗ₖ assocMat` reindexes the row `(a, ((x, y), z))` as `(a, (x, (y,
    z)))`. -/
theorem one_kron_assoc_mul_apply (N : Matrix (A × (G × (Y × Z))) V ℂ) (a : A) (x : G) (y : Y)
    (z : Z) (v : V) :
    (((1 : Matrix A A ℂ) ⊗ₖ assocMat G Y Z) * N) (a, ((x, y), z)) v = N (a, (x, (y, z))) v := by
  rw [one_kron_mul_apply']
  have e : ∀ w : G × (Y × Z), assocMat G Y Z ((x, y), z) w = if w = (x, (y, z)) then 1 else 0 := by
    rintro ⟨x', ⟨y', z'⟩⟩
    simp only [assocMat, of_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Entrywise formula for left multiplication by `1 ⊗ₖ (M ⊗ₖ 1)`: the middle index is summed
    against `M`. -/
theorem one_kron_kron_one_mul_apply (M : Matrix W W' ℂ) (N : Matrix (A × (W' × Z)) V ℂ) (a : A)
    (w : W) (z : Z) (v : V) :
    (((1 : Matrix A A ℂ) ⊗ₖ (M ⊗ₖ (1 : Matrix Z Z ℂ))) * N) (a, (w, z)) v =
      ∑ w', M w w' * N (a, (w', z)) v := by
  rw [one_kron_mul_apply', Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Finset.sum_eq_single z (fun b _ hb => by simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb])
    (by simp)]
  simp [kroneckerMap_apply]

end Entries

/-- **A point passed literally by both factors is passed literally by the tensor carrier.** -/
theorem passageBlock_tensor_point (P : F.Carrier G) (Q : F.Carrier Y) (s : σ) (p : F.X s)
    (hP₁ : passageBlock (P.pass s) p p = 1) (hP₀ : ∀ h, h ≠ p → passageBlock (P.pass s) h p = 0)
    (x' : F.X s) :
    passageBlock ((P.tensor Q).pass s) x' p = 1 ⊗ₖ passageBlock (Q.pass s) x' p := by
  rw [tensor_pass, passageBlock_successiveCarrierPassage, Finset.sum_eq_single p]
  · rw [hP₁]
  · intro h _ hh
    rw [hP₀ h hh, zero_kronecker]
  · simp

/-- **The opened product of natural maps is natural**: for natural `m : G ⊗ G → G`,
`μ : Y ⊗ Y → Y` and `c' : Y ⊗ G → G ⊗ Y`, the product `(m ⊗ μ)(I ⊗ c' ⊗ I)` of `G ⊗ Y`. -/
theorem hom_openedMul {PG : F.Carrier G} {PY : F.Carrier Y} {m : Matrix G (G × G) ℂ}
    {μ : Matrix Y (Y × Y) ℂ} {c' : Matrix (G × Y) (Y × G) ℂ} (hm : Hom (PG.tensor PG) PG m)
    (hμ : Hom (PY.tensor PY) PY μ) (hc : Hom (PY.tensor PG) (PG.tensor PY) c') :
    Hom ((PG.tensor PY).tensor (PG.tensor PY)) (PG.tensor PY)
      (SymPlGH.Evaluation.Odd.Structure.openedMul m c' μ) := by
  have h := ((((Hom.assoc PG PY (PG.tensor PY)).adjoint.comp
    (Hom.kron (Hom.id PG) (Hom.assoc PY PG PY))).comp
    (Hom.kron (Hom.id PG) (Hom.kron hc (Hom.id PY)))).comp
    (Hom.kron (Hom.id PG) (Hom.assoc PG PY PY).adjoint)).comp (Hom.assoc PG PG (PY.tensor PY))
  have h2 := h.comp (Hom.kron hm hμ)
  convert h2 using 1
  ext ⟨g, y⟩ ⟨⟨g₁, y₁⟩, ⟨g₂, y₂⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, assocMat_mul_apply,
    one_kron_assocAdj_mul_apply, one_kron_kron_one_mul_apply, one_kron_assoc_mul_apply,
    assocMat_adj_apply, Prod.mk.injEq]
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

end SymPlGH.Evaluation.Frames.CodeFamily.Carrier
