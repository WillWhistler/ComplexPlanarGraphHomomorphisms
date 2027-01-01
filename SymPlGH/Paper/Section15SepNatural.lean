module

public import SymPlGH.Evaluation.Frames.CarrierHom
public import SymPlGH.Evaluation.Frames.CarrierUnit

/-!
# The separability projection of natural maps is natural

For a carrier `P` of a code family with a product `m : Y ⊗ Y → Y`, a unit `u : ℂ → Y` and a passage
`s : Y ⊗ Y → Y ⊗ Y`, the separability projection

  `Z = m (1 ⊗ m s) α⁻¹ ((m^* u) ⊗ 1) λ⁻¹`

(the flat form of `sepMorW m u s`: the cup `m^* u` on the left, the passage and the product on the last two
legs, and the product) is a natural map of `P` when `m`, `u` and `s` are (`CodeFamily.Carrier.Hom.sepFlat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The inverse of the left unitor `Y → ℂ ⊗ Y`. -/
def leftUnitorInv (Y : Type) [DecidableEq Y] : Matrix (Unit × Y) Y ℂ :=
  Matrix.of fun q y => if q.2 = y then 1 else 0

/-- **The left unitor of a carrier is natural.** -/
theorem hom_leftUnitorInv (P : F.Carrier Y) :
    CodeFamily.Carrier.Hom P ((CodeFamily.Carrier.unitC F).tensor P) (leftUnitorInv Y) := by
  intro s a b
  rw [CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
  simp only [CodeFamily.Carrier.unitC_block]
  rw [Finset.sum_eq_single b]
  · ext ⟨w, y⟩ z
    simp [leftUnitorInv, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]
  · intro h _ hh
    simp [hh]
  · exact fun hb => absurd (Finset.mem_univ b) hb

/-- **The flat separability projection** `m (1 ⊗ m s) α⁻¹ ((m^* u) ⊗ 1) λ⁻¹`. -/
def sepFlat (m : Matrix Y (Y × Y) ℂ) (u : Matrix Y Unit ℂ) (s : Matrix (Y × Y) (Y × Y) ℂ) : Matrix Y Y ℂ :=
  m * (((1 : Matrix Y Y ℂ) ⊗ₖ (m * s)) * ((CodeFamily.Carrier.assocMat Y Y Y)ᴴ *
    (((mᴴ * u) ⊗ₖ (1 : Matrix Y Y ℂ)) * leftUnitorInv Y)))

/-- **The separability projection of a natural product, unit and passage is natural.** -/
theorem hom_sepFlat (P : F.Carrier Y) {m : Matrix Y (Y × Y) ℂ} {u : Matrix Y Unit ℂ}
    {s : Matrix (Y × Y) (Y × Y) ℂ} (hm : CodeFamily.Carrier.Hom (P.tensor P) P m)
    (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P u)
    (hs : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) s) :
    CodeFamily.Carrier.Hom P P (sepFlat m u s) := by
  have h1 := hom_leftUnitorInv P
  have h2 := (hu.comp hm.adjoint).kron (CodeFamily.Carrier.Hom.id P)
  have h3 := (CodeFamily.Carrier.Hom.assoc P P P).adjoint
  have h4 := (CodeFamily.Carrier.Hom.id P).kron (hs.comp hm)
  exact (((h1.comp h2).comp h3).comp h4).comp hm

end SymPlGH.Paper.Section15
