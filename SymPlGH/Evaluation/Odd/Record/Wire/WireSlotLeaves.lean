module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireLines
public import SymPlGH.Decision.Spaces.Pair.SlotLeaves

/-!
# The slot leaves of a family of columns over the words of the wires (Section 44)

Section 44 (at a leaf the columns of the slot leaves sum to the column `j(σ)`; the category whose objects are
the products of `W` and `Wᵛ`, `K` included, and the orthogonal ranges of projections on finite sums of them).

For twisted lines over a chain datum, elements `e g` of `K ⊗ K` twisted by the lines and columns `v ρ` on the words of
the chain datum, the slot leaves of the columns (`TwistLines.slotLeaves`) read over the words of the wires
(`wireLeaves`):

* `wireLeaves_slotLeaves_unit`: the value at the unit of a leaf over the words of the wires is the slot part of its
  column read through the adjoint of `wireRead`;
* `wireLeaves_slotLeaves_sum`: **the columns of the leaves of a row over the words of the wires sum to its column
  read through the adjoint of `wireRead`** when the elements `e g` sum to `1 ⊗ 1`;
* `wireLeaves_slotLeaves_sum_read`: for the columns `wireRead w` of given vectors `w` of the realized words of the
  wires, **the columns of the leaves of a row over the words of the wires sum to `w`** (`wireRead` is unitary).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped TensorProduct Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x))) (kP kQ : Pk)
  {G : BimFunctor d F} (Tl : TwistLines D G) [Fintype Tl.Gl]
  (e : Tl.Gl → K ⊗[ℂ] K)
  (he : ∀ g k, TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ k) (e g) =
    TensorProduct.map (LinearMap.mulLeft ℂ (Tl.aut g k)) LinearMap.id (e g))
  (ι : Type) [Fintype ι] [DecidableEq ι] (wd : ι → List Bool) (vc : ∀ ρ, (G.obj (D.wordObj (wd ρ))).bim.ι → ℂ)

/-- **The value at the unit of a slot leaf over the words of the wires** is the slot part of its column read through
the adjoint of `wireRead`, carried to any equal row. -/
theorem wireLeaves_slotLeaves_unit {ρ : ι} (i : Fin (Fintype.card (ι × Tl.Gl)))
    (h : TwistLines.slotLeafRow Tl ι i = ρ) :
    mat (wireLeaves X kP kQ Tl (TwistLines.slotLeaves Tl e he ι wd vc) i ≫
      eqToHom (congrArg (fun r => (aWordsRealization G (lobj X)).obj ((wireWordsChainData X kP kQ).wordObj (wd r)))
        h)) *ᵥ unitVec F =
      mat (G.map (d.adjoint (wireRead X kP kQ (wd ρ)))) *ᵥ
        (slotPart _ (e (TwistLines.slotLeafLine Tl ι i)) *ᵥ vc ρ) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  change (mat (G.map (d.adjoint (wireRead X kP kQ (wd (TwistLines.slotLeafRow Tl ι i))))) *
    mat (TwistLines.slotLeaves Tl e he ι wd vc i)) *ᵥ unitVec F = _
  first | rw [← Matrix.mulVec_mulVec, TwistLines.slotLeaves, TwistLines.slotLeaf, lineMap_unit] | (rw [← Matrix.mulVec_mulVec, TwistLines.slotLeaves]; dsimp only; rw [TwistLines.slotLeaf, lineMap_unit])

/-- **The columns of the slot leaves of a row over the words of the wires sum to its column read through the adjoint
of `wireRead`** (Section 44), when the elements `e g` sum to `1 ⊗ 1`. -/
theorem wireLeaves_slotLeaves_sum (hsum : ∑ g, e g = 1 ⊗ₜ 1) (ρ : ι) :
    ∑ i : {i : Fin (Fintype.card (ι × Tl.Gl)) // TwistLines.slotLeafRow Tl ι i = ρ},
      mat (wireLeaves X kP kQ Tl (TwistLines.slotLeaves Tl e he ι wd vc) i.1 ≫
        eqToHom (congrArg (fun r => (aWordsRealization G (lobj X)).obj ((wireWordsChainData X kP kQ).wordObj (wd r)))
          i.2)) *ᵥ unitVec F =
      mat (G.map (d.adjoint (wireRead X kP kQ (wd ρ)))) *ᵥ vc ρ :=
  calc _ = ∑ i : {i : Fin (Fintype.card (ι × Tl.Gl)) // TwistLines.slotLeafRow Tl ι i = ρ},
        mat (G.map (d.adjoint (wireRead X kP kQ (wd ρ)))) *ᵥ
          (slotPart _ (e (TwistLines.slotLeafLine Tl ι i.1)) *ᵥ vc ρ) :=
        Finset.sum_congr rfl fun i _ => wireLeaves_slotLeaves_unit X kP kQ Tl e he ι wd vc i.1 i.2
    _ = mat (G.map (d.adjoint (wireRead X kP kQ (wd ρ)))) *ᵥ
          ∑ i : {i : Fin (Fintype.card (ι × Tl.Gl)) // TwistLines.slotLeafRow Tl ι i = ρ},
            slotPart _ (e (TwistLines.slotLeafLine Tl ι i.1)) *ᵥ vc ρ := (Matrix.mulVec_sum _ _ _).symm
    _ = mat (G.map (d.adjoint (wireRead X kP kQ (wd ρ)))) *ᵥ vc ρ := by
        rw [TwistLines.sum_slotPart_row Tl e ι hsum ρ]

/-- **The columns of the slot leaves of a row over the words of the wires sum to a given vector `w` of the realized
word of the wires** when the column of the row is `w` read through `wireRead` (`wireRead` is unitary,
`wireRead_iso`). -/
theorem wireLeaves_slotLeaves_sum_read (hsum : ∑ g, e g = 1 ⊗ₜ 1)
    (w : ∀ ρ, ((aWordsRealization G (lobj X)).obj ((wireWordsChainData X kP kQ).wordObj (wd ρ))).bim.ι → ℂ) (ρ : ι) :
    ∑ i : {i : Fin (Fintype.card (ι × Tl.Gl)) // TwistLines.slotLeafRow Tl ι i = ρ},
      mat (wireLeaves X kP kQ Tl (TwistLines.slotLeaves Tl e he ι wd
          (fun ρ' => mat (G.map (wireRead X kP kQ (wd ρ'))) *ᵥ w ρ')) i.1 ≫
        eqToHom (congrArg (fun r => (aWordsRealization G (lobj X)).obj ((wireWordsChainData X kP kQ).wordObj (wd r)))
          i.2)) *ᵥ unitVec F = w ρ := by
  rw [wireLeaves_slotLeaves_sum X kP kQ Tl e he ι wd _ hsum ρ, Matrix.mulVec_mulVec, ← mat_comp, ← G.map_comp,
    wireRead_iso, G.map_id, mat_id, Matrix.one_mulVec]

end SymPlGH.Evaluation.Odd.Detectors.Alpha
