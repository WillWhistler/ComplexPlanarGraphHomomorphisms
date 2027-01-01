module

public import SymPlGH.Evaluation.Odd.Record.PhaseTablesAt

/-!
# The corner of a concatenation absorbs the corners of its halves at a member

Lemma 15.24 (for consecutive intervals I, J, D_(I J) <= D_I (x) D_J as
operators on the physical word too; the desired orthogonal projection $P$ satisfies
$P\le P_V$, which for physical and spin spaces is subgroup inclusion).

At a member `C` of the phase calculation over an abstract action:

* `PhaseComp.NMor.siteEven_ω`: the fibre image of an actual map is even.
* `PhaseComp.ω_tensor_corners`: for a class map `cls` of a word `A₁ ++ B₁` refining the letters, the tensor product
  of corner states `D₁`, `D₂` of the halves (for the restricted class maps) reads as the average over the block group
  of the pairs of class-even permutations of the halves.
* `PhaseComp.wordProd_corner_tensor`: on a word of read pieces the corner state `D` of `A₁ ++ B₁` absorbs
  `D₁ ⊗ D₂` on both sides, `D (D₁ ⊗ D₂) = D = (D₁ ⊗ D₂) D`, since the class average absorbs the average over a
  subgroup of class-even permutations.
* `PhaseComp.corner_chainOn`: with the product law, the action of `D` on chain composites only sees the actions of
  `D₁` and `D₂`: `𝔇 (X₁ ⋆ X₂) = 𝔇 (𝔇₁ X₁ ⋆ 𝔇₂ X₂)` for right-linear `X₁`, `X₂`, given the chain form of the action of
  `D₁ ⊗ D₂`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (siteKron)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerShared (blockGroup blockGroup_subset blockGroup_nonempty classAverageOp classAverageOp_mul_average clsL clsR
  heven_of_opCoords kron_classAverageOp opCoords permOp siteKron_opCoords chainOn)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **The fibre image of an actual map is even** (Lemma 15.17: `ω` is an even functor). -/
theorem NMor.siteEven_ω {U W : List (Fin V.pieces)} (f : C.NMor U W) : SiteEven f.ω :=
  siteEven_of_comm (C.omega_even f.1 f.2)

/-- **The fibre image of the tensor product of the corners of the halves** is the average over the block group
(Section 15). -/
theorem ω_tensor_corners (A₁ B₁ : List (Fin V.pieces)) {Cl : Type} [DecidableEq Cl]
    (cls : Fin (A₁ ++ B₁).length → Cl) (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D₁ : C.NMor [] A₁) (D₂ : C.NMor [] B₁)
    (hD₁ : D₁.ω = opCoords A₁ (V.classAverageOp A₁ (clsL A₁ B₁ cls)))
    (hD₂ : D₂.ω = opCoords B₁ (V.classAverageOp B₁ (clsR A₁ B₁ cls))) :
    (D₁.tensor D₂).ω = opCoords (A₁ ++ B₁)
      (((blockGroup A₁ B₁ cls).card : ℂ)⁻¹ • ∑ h ∈ blockGroup A₁ B₁ cls, V.permOp (A₁ ++ B₁) h) := by
  rw [NMor.ω_tensor, hD₁, hD₂,
    siteKron_opCoords A₁ B₁ _ _ (heven_of_opCoords B₁ _ (hD₂ ▸ NMor.siteEven_ω D₂)),
    kron_classAverageOp A₁ B₁ cls hcls]

/-- **The corner of `A₁ ++ B₁` absorbs the tensor product of the corners of the halves** (Section 15), on a word of
read pieces. -/
theorem wordProd_corner_tensor (A₁ B₁ : List (Fin V.pieces)) {Cl : Type} [DecidableEq Cl]
    (cls : Fin (A₁ ++ B₁).length → Cl) (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (hU : C.LiveWord (A₁ ++ B₁))
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (D₁ : C.NMor [] A₁) (D₂ : C.NMor [] B₁)
    (hD₁ : D₁.ω = opCoords A₁ (V.classAverageOp A₁ (clsL A₁ B₁ cls)))
    (hD₂ : D₂.ω = opCoords B₁ (V.classAverageOp B₁ (clsR A₁ B₁ cls))) :
    wordProd D (D₁.tensor D₂) = D ∧ wordProd (D₁.tensor D₂) D = D := by
  have ht := ω_tensor_corners A₁ B₁ cls hcls D₁ D₂ hD₁ hD₂
  have hav := classAverageOp_mul_average (A₁ ++ B₁) cls hcls (blockGroup A₁ B₁ cls)
    (blockGroup_subset A₁ B₁ cls) (blockGroup_nonempty A₁ B₁ cls)
  refine ⟨NMor.ω_injective ?_, NMor.ω_injective ?_⟩
  · rw [ω_wordProd hU hD ht, hav.1, hD]
  · rw [ω_wordProd hU ht hD, hav.2, hD]

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
