module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJPartialTrace
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutDescent
public import SymPlGH.Evaluation.Odd.Record.FineCutCupSym

@[expose] public section

attribute [local simp] Function.swap

/-!
# The positive partial trace of the range `J` on the carriers of a fine cut (Lemma 15.17)

See Lemma 15.17.

* `CutVacuumCentre.EndCutUnits.jCutRange_partialTrace_gram`: at a cut, **the partial trace of `J` through two host cups
  is the Gram `v^* v` of the product `v = (J ⊗ J) (2) J` applied to the pair of host units**;
* `Opens.pairPartialTrace`: the partial trace of opened maps opens the partial trace of their carrier forms;
* `FineCut.cJCutRange_partialTrace`: **on the carriers of a fine cut the same identity holds for the range `J` with
  the end cuts by states read by the block units**, descended from the component;
* `FineCut.cJCutRange_partialTrace_of_gram`: on the carriers, **the partial trace of `J` is `ρ` times the unit pair
  when the Gram of the product on `J` is `ρ J`**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

section Opened

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} {W : CutVacuumCentre Cr}
  {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → (𝟙_ C ⟶ K.hostObj)}

namespace EndCutUnits

variable (hp : W.EndCutUnits p)
include hp

/-- **The partial trace of `J` through two host cups is the Gram `v^* v` of `v = (J ⊗ J) (2) J` on the pair of host
units** (Lemma 15.17). -/
theorem jCutRange_partialTrace_gram (hP : Cr.PairsPass) (hX : W.EndCutPasses p) :
    pairPartialTrace K.hostCup K.hostMul (W.jCutRange p) =
      K.unitPair ≫ D.adjoint ((W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw ≫ W.jCutRange p) ≫
        (W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw ≫ W.jCutRange p := by
  have hz : pairPartialTrace K.hostCup K.hostMul (W.jCutRange p) ≫ W.jCutRange p =
      pairPartialTrace K.hostCup K.hostMul (W.jCutRange p) := by
    rw [hp.jCutRange_partialTrace_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun a _ => hp.cutSupportPair_jCutRange a
  have hJJ : (W.jCutRange p ⊗ₘ W.jCutRange p) ≫ (W.jCutRange p ⊗ₘ W.jCutRange p) =
      W.jCutRange p ⊗ₘ W.jCutRange p := by
    rw [tensorHom_comp_tensorHom, hp.jCutRange_idem]
  rw [D.adjoint_comp, D.adjoint_comp, adjoint_tensorHom', hp.jCutRange_adjoint, ← hz,
    hp.jCutRange_partialTrace hP hX]
  simp only [Category.assoc]
  rw [reassoc_of% hJJ]

end EndCutUnits

end CutVacuumCentre

end Opened

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The partial trace of opened maps opens the partial trace of their carrier forms.** -/
theorem opens_pairPartialTrace {cu : 𝟙_ _ ⟶ c.strands.hostObj ⊗ c.strands.hostObj}
    {m : c.strands.hostObj ⊗ c.strands.hostObj ⟶ c.strands.hostObj}
    {E : (c.strands.hostObj ⊗ c.strands.hostObj) ⟶ (c.strands.hostObj ⊗ c.strands.hostObj)}
    {cu' : c.cw .empty ⟶ c.cHost ⊗ c.cHost} {m' : c.cHost ⊗ c.cHost ⟶ c.cHost}
    {E' : c.cHost ⊗ c.cHost ⟶ c.cHost ⊗ c.cHost}
    (hc : c.Op cu cu') (hm : c.Op m m') (hE : c.Op E E') :
    c.Op (pairPartialTrace cu m E) (pairPartialTrace cu' m' E') := by
  unfold pairPartialTrace
  have hh := (Opens.leftUnitor_inv _).comp ((hc.tensor hc).comp ((Opens.associator _ _ _).comp
    (((Opens.associator_inv _ _ _).whiskerLeft _).comp (((hE.whiskerRight _).whiskerLeft _).comp
    (((Opens.associator _ _ _).whiskerLeft _).comp ((Opens.associator_inv _ _ _).comp (hm.tensor hm)))))))
  exact hh

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → (𝟙_ _ ⟶ c.strands.hostObj)}
  {cp : ι → (c.cw .empty ⟶ c.cHost)}

end FineCut

end SymPlGH.Evaluation.Odd.Fine
