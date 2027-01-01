module

public import SymPlGH.Evaluation.Odd.Fine.ChainTwist
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotTies
public import SymPlGH.Evaluation.Odd.Record.RecordRealizeL
public import SymPlGH.Evaluation.Odd.Structure.OuterHostDual

/-!
# The maps of the openings over the old reference read on new coordinates of the carriers (Lemma 13.19)

Lemma 13.19, Lemma 15.17 (the pairs of the leg
expansion fused into letters, whose coordinates are those of the pair).

A carrier read on new coordinates `Y' ≃ Y` (`CodeFamily.Carrier.ofEquiv`) has the compressed passage of the carrier
read on them (`compPass_ofEquiv`), so the right action of the old reference on its opening is the right action on the
opening of the carrier, read on the new coordinates (`oldRight_ofEquiv`), and the same for the extended reference
(`extRight_ofEquiv`). Hence every map of the openings over the old reference is a map of the openings of the carriers
on new coordinates (`bimReindex`), with the matrix read on them. The reading keeps composites, adjoints, the fields of
definition of the entries, the slot twists, the cuts by left multiplications, the realization along the extension and
the naturality for the passages of the new codes (`fmat_bimReindex_comp`, `fmat_bimReindex_adj`,
`matOverL_bimReindex`, `slotTwistBim_bimReindex`, `bimReindex_cut`, `realizeMat_bimReindex`,
`newNatural_bimReindex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

section Carriers

variable {X X' Y Y' U : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y'] [Fintype U]

/-- **Successive passages through carriers read on new coordinates** are read on the product coordinates. -/
theorem successiveCarrierPassage_reindexCarrier (e : X' ≃ X) (e' : Y' ≃ Y) (p : Matrix (X × U) (U × X) ℂ)
    (q : Matrix (Y × U) (U × Y) ℂ) :
    successiveCarrierPassage (reindexCarrierPassage e p) (reindexCarrierPassage e' q) =
      reindexCarrierPassage (e.prodCongr e') (successiveCarrierPassage p q) := by
  ext ⟨⟨x₁, y₁⟩, u₁⟩ ⟨u₀, x₀, y₀⟩
  rw [successiveCarrierPassage_apply]
  change _ = successiveCarrierPassage p q ((e x₁, e' y₁), u₁) (u₀, (e x₀, e' y₀))
  rw [successiveCarrierPassage_apply]
  rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The tensor product of carriers read on new coordinates** is the tensor product read on the product
coordinates. -/
theorem Carrier.ofEquiv_tensor (e : X' ≃ X) (e' : Y' ≃ Y) (P : F.Carrier X) (Q : F.Carrier Y) :
    (P.ofEquiv e).tensor (Q.ofEquiv e') = (P.tensor Q).ofEquiv (e.prodCongr e') :=
  Carrier.ext_pass (funext fun s => successiveCarrierPassage_reindexCarrier e e' (P.pass s) (Q.pass s))

/-- The unit carrier on its own coordinates. -/
theorem Carrier.unitC_ofEquiv_refl : (Carrier.unitC F).ofEquiv (Equiv.refl Unit) = Carrier.unitC F :=
  Carrier.ext_pass (funext fun _ => Matrix.submatrix_id_id _)

end Carriers

section Kron

variable {X : Type} [Fintype X] [DecidableEq X] {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y']

/-- The identity on the carrier factor, read on new coordinates. -/
theorem kron_one_reindex (ε : Y' ≃ Y) (A : Matrix X X ℂ) :
    (A ⊗ₖ (1 : Matrix Y' Y' ℂ)) = (A ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Prod.map id ε) (Prod.map id ε) := by
  ext ⟨i, y⟩ ⟨j, y'⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ε.injective.eq_iff]

/-- Along a bijection `ε : Y' ≃ Y`, the identity on `Y'` tensored with `A` is the reindexed
    identity on `Y` tensored with `A`. -/
theorem one_kron_reindex (ε : Y' ≃ Y) (A : Matrix X X ℂ) :
    ((1 : Matrix Y' Y' ℂ) ⊗ₖ A) = ((1 : Matrix Y Y ℂ) ⊗ₖ A).submatrix (Prod.map ε id) (Prod.map ε id) := by
  ext ⟨y, i⟩ ⟨y', j⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ε.injective.eq_iff]

/-- The product map `id × ε` is the product equivalence. -/
theorem prodMap_id_eq (ε : Y' ≃ Y) :
    (Prod.map id ε : X × Y' → X × Y) = (Equiv.prodCongr (Equiv.refl X) ε) := rfl

variable {Z Z' : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']

/-- The conjugate by a matrix on the first factor, read on new coordinates of the second. -/
theorem kronConj_submatrix (εY : Y' ≃ Y) (εZ : Z' ≃ Z) (α : Matrix X X ℂ) (G : Matrix (X × Z) (X × Y) ℂ) :
    kronConj α (G.submatrix (Prod.map id εZ) (Prod.map id εY)) =
      (kronConj α G).submatrix (Prod.map id εZ) (Prod.map id εY) := by
  unfold kronConj
  rw [kron_one_reindex εZ, kron_one_reindex εY, conjTranspose_submatrix, prodMap_id_eq, prodMap_id_eq,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

end Kron

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {M : ℕ} {new : Fin M → σ'} {k k' : ℕ}
  (R' : F.SlotResolution (extSort (e ∘ old) M new) k') (R : (F.restrictSorts e).SlotResolution old k)
  {Y Y' Z Z' W W' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Z] [DecidableEq Z]
  [Fintype Z'] [DecidableEq Z'] [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- **The opened right action read on new coordinates**: for a passage read on new coordinates. -/
theorem openedRight_reindex {G : Type} [Fintype G] [DecidableEq G] (m : Matrix G (G × G) ℂ) (η : Matrix G Unit ℂ)
    (ε : Y' ≃ Y) (c : Matrix (Y × G) (G × Y) ℂ) (T : Matrix G G ℂ) :
    openedRight m η (c.submatrix (ε.prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr ε)) T =
      (openedRight m η c T).submatrix (Prod.map id ε) (Prod.map id ε) := by
  unfold openedRight
  rw [one_kron_reindex ε, conjTranspose_submatrix]
  change (cᴴ.submatrix ((Equiv.refl G).prodCongr ε) (ε.prodCongr (Equiv.refl G)) *
      ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight m (T * η)).submatrix (ε.prodCongr (Equiv.refl G))
        (ε.prodCongr (Equiv.refl G))) * c.submatrix (ε.prodCongr (Equiv.refl G)) ((Equiv.refl G).prodCongr ε) = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

end SymPlGH.Evaluation.Odd.Fine
