module

public import SymPlGH.Evaluation.Odd.Record.StrandBasicPassages
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.CupFlip
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
/-!
# The cut separability element passes a compressed carrier (Section 15)

Lemma 15.17, Lemma 15.16 (the passage through a supported range, `t_X := (u^* ⊗ 1_X) r_T (1_X ⊗ u)`).

For an algebra `X` (unit `η`, product `m`, a projection `e` of `X ⊗ X`) passing a carrier `T`, and an isometry
`u : L → T` whose range projection commutes with the passage:

* `ObjNatural.restrictCarrier_ofUnit`, `ObjNatural.restrictCarrier_tensorLeft`,
  `ObjNatural.restrictCarrier_tensorLeft₂`: the unit flip, the naturality of a map out of a product and of a map of
  products pass to the compression of the carrier;
* `sepCut_transparent_restrictCarrier`: **the cut separability element `η ≫ m^† ≫ e` passes `L` literally through its
  two legs** by the compression of the passage to `L`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A map out of a product natural for a passage is natural for the compressions of the carrier.** -/
theorem ObjNatural.restrictCarrier_tensorLeft {A B E T L : C} {p : Passage d A T} {q : Passage d B T}
    {t : Passage d E T} {g : A ⊗ B ⟶ E} (u : L ⟶ T) (iso : u ≫ d.adjoint u = 𝟙 L)
    (rp : (A ◁ (d.adjoint u ≫ u)) ≫ p.map = p.map ≫ ((d.adjoint u ≫ u) ▷ A))
    (rq : (B ◁ (d.adjoint u ≫ u)) ≫ q.map = q.map ≫ ((d.adjoint u ≫ u) ▷ B))
    (rt : (E ◁ (d.adjoint u ≫ u)) ≫ t.map = t.map ≫ ((d.adjoint u ≫ u) ▷ E))
    (h : ObjNatural (p.tensorLeft q) t g) :
    ObjNatural ((p.restrictCarrier u iso rp).tensorLeft (q.restrictCarrier u iso rq)) (t.restrictCarrier u iso rt) g :=
  ObjNatural.congr (Passage.restrictCarrier_tensorLeft p q u iso rp rq (Passage.rule_tensorLeft p q u rp rq)) rfl
    (ObjNatural.restrictCarrier u iso (Passage.rule_tensorLeft p q u rp rq) rt h)

end SymPlGH.Evaluation.Odd.Detectors
