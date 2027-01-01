module

public import SymPlGH.Paper.Section14StepsSquareClassLeft

/-!
# Finitely many passages of the wire of the square classes (Lemma 14.24, Step B)

An element of `𝒱` (`IsClassPassage`) is a realisable unitary at the boundary made of the wire `𝔻` and one
left colour leg, in and out. At finite type at that boundary these lie on finitely many lines
(`finite_passage_rays`), and an element of `𝒱` is determined by its line, because it carries
`∑_J e_J ⊗ 𝟙` to `𝟙 ⊗ ∑_J e_J` (`classPassage_eq_of_smul`). So `𝒱` is finite (`classPassages_finite`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsClassPassagesFinite

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsSquareClassWire
open SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "Colour" => Fin q ⊕ Fin q

/-- **Finitely many lines of the realisable maps at a boundary**, for any two isometric charts: finite
type at the boundary `(u, v)`, in and out, gives finitely many lines of the realisable maps. -/
theorem finite_passage_rays {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {I J : Type} [Fintype I]
    [DecidableEq I] [Fintype J] [DecidableEq J] (A : Matrix (Fin a → Colour) I ℂ)
    (B : Matrix (Fin b → Colour) J ℂ) (isoA : Aᴴ * A = 1) (isoB : Bᴴ * B = 1)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette (operatorContour u v)).Finite) :
    (projectiveRay ℂ '' D.neutralCodeMapBank u v A B).Finite := by
  let entries : ((Fin (a + b) → Colour) → D.presentation.field.K) →ₗ[D.presentation.field.K]
      ((Fin b → Colour) × (Fin a → Colour) → D.presentation.field.K) :=
    { toFun := fun f p => f (operatorContour p.2 p.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have reads := ResidueBoundaryGadget.finite_linearRead_rays
    (fun G : MarkedRectangularOperator D.residuePalette u v (fun _ => 0) (fun _ => 0) => G.gadget) entries finite
  have embedded := SymPlGH.finite_projectiveRays_coefficientMap D.presentation.field.complexEmbedding _ reads
  let L : ((Fin b → Colour) × (Fin a → Colour) → ℂ) →ₗ[ℂ] Matrix J I ℂ :=
    { toFun := fun f => Bᴴ * (Matrix.of fun y x => f (y, x)) * A
      map_add' := fun f g => by
        rw [← Matrix.add_mul, ← Matrix.mul_add]; congr 2
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← Matrix.smul_mul, ← Matrix.mul_smul]; congr 2 }
  apply (SymPlGH.finite_projectiveRay_image ℂ L _ embedded).subset
  rintro _ ⟨T, ⟨G, s, live, tab⟩, rfl⟩
  refine ⟨L (D.presentation.field.complexEmbedding ∘ entries G.gadget.tensor),
    ⟨_, ⟨_, ⟨G, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  have e : L (D.presentation.field.complexEmbedding ∘ entries G.gadget.tensor) = s • T := by
    have m : (Matrix.of fun y x => (D.presentation.field.complexEmbedding ∘ entries G.gadget.tensor) (y, x)) =
        G.table.map D.presentation.field.complexEmbedding := by
      ext y x; rfl
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, m]
    rw [tab, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [← Matrix.mul_assoc, isoB, Matrix.one_mul]
    rw [Matrix.mul_assoc, isoA, Matrix.mul_one]
  rw [e, SymPlGH.projectiveRay_smul_nonzero ℂ s live T]

variable {Cl ι : Type} [Fintype Cl] [DecidableEq Cl] [Fintype ι] [DecidableEq ι]

/-- **An element of `𝒱` is determined by its line**: it carries `e_J ⊗ 𝟙` to `𝟙 ⊗ e_J`. -/
theorem classPassage_eq_of_smul [Nonempty Cl] {V : FramedWire D Cl} {W : FramedWire D ι}
    {c c' : Matrix (ι × Cl) (Cl × ι) ℂ} (hc : IsClassPassage D V W c) (hc' : IsClassPassage D V W c')
    (t : ℂ) (h : t • c = c') : c = c' := by
  obtain ⟨J⟩ := ‹Nonempty Cl›
  have e1 := hc.unitColours J
  have e2 := hc'.unitColours J
  rw [← h, Matrix.smul_mulVec, e1] at e2
  by_cases hι : Nonempty ι
  · obtain ⟨x⟩ := hι
    have := congrFun e2 (x, J)
    simp only [Pi.smul_apply, if_true, smul_eq_mul, mul_one] at this
    rw [← h, this, one_smul]
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    ext p q
    exact isEmptyElim p.1

/-- **Step B: the passages of the wire of the square classes through the left colour are finitely
many**, at finite type at the boundary made of the wire `𝔻` and one left colour leg, in and out. -/
theorem classPassages_finite [Nonempty Cl] (V : FramedWire D Cl) (W : FramedWire D ι)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (Fin.append V.word W.word) (Fin.append W.word V.word))).Finite) :
    {c : Matrix (ι × Cl) (Cl × ι) ℂ | IsClassPassage D V W c}.Finite := by
  have rays := finite_passage_rays (orderedProductChart V.chart W.chart)
    (orderedProductChart W.chart V.chart) (orderedProductChart_isometry _ _ V.iso W.iso)
    (orderedProductChart_isometry _ _ W.iso V.iso) finite
  refine Set.Finite.of_finite_image (f := projectiveRay ℂ) (rays.subset ?_) ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨c, hc.realisable, rfl⟩
  · intro c hc c' hc' hcc
    obtain ⟨t, ht⟩ := (projectiveRay_eq_iff ℂ _ _).mp hcc
    exact classPassage_eq_of_smul hc hc' t ht

end SymPlGH.Paper.StepsClassPassagesFinite
