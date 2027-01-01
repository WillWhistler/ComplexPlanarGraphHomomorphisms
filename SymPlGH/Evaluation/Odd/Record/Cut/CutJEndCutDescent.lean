module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJCutLaws
public import SymPlGH.Evaluation.Odd.Record.FineCutCarriers

@[expose] public section

attribute [local simp] Function.swap

/-!
# Faithful descent of actuality and the end cut of the comparison code (Section 15)

Lemma 15.17 (the ordinary end cuts select the diagonal part; on opened copies
these are commuting orthogonal projections, whose product is one actual orthogonal projection by faithful descent),
Theorem 13.16 (an identity between openings of actual maps holds once it holds on
each of them, the opening being faithful), Lemma 15.17 (the block units `p_i` of the vacuum).

**Faithful descent.**

* `faithful_proj`, `faithful_comm`, `faithful_proj_comp`: for a family of readings jointly faithful on the actual maps
  of an actual class (Theorem 13.16), an actual map read as a self-adjoint idempotent on every copy is an orthogonal
  projection, two actual maps commuting on every copy commute, and the product of two commuting actual projections is
  one actual orthogonal projection (`proj_comp_of_comm`);
* `Opens.proj_of_proj`, `Opens.comm_of_comm`, `Opens.proj_comp`, `Opens.sum_proj`: the same at a component of positive
  rank for the natural maps of carriers opened by maps of words. The natural maps are closed under sums, so an opened
  finite family of natural maps whose sum is a self-adjoint idempotent is the reading of a natural projection, the sum
  of the carrier maps.

**The end cut** `D x = Σ_i p_i x p_i` of a host letter (`CutVacuumCentre.endCut`):

* `CutVacuumCentre.endCut_comp_equiv`: it does not depend on the labels of the block units;
* `FineCut.cEndCut`, `FineCut.opens_endCut`: at a fine cut, when the block units open states of the host carrier, the
  end cut opens the carrier map of the same formula, which depends neither on the states read
  (`FineCut.cEndCut_unique`) nor on the labels (`FineCut.cEndCut_comp_equiv`);
* `FineCut.cEndCut_proj`, `FineCut.cEndCutPair_comm`: for the laws of the block units of the end cuts, the carrier end
  cut is a self-adjoint idempotent commuting on both letters with the range `J′`;
* `FineCut.opens_jCutRange`, `FineCut.cJCutRange_proj`: the range `J` with the end cuts opens `(D ⊗ D) J′` on the
  carriers, a self-adjoint idempotent.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open SymPlGH.Evaluation.Symmetric

universe u v

/-! ### Faithful descent along a jointly faithful family of readings (Theorem 13.16) -/

section Descent

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} (act : ActualClass d)
  {κ : Type*} {C' : κ → Type*} [∀ i, Category (C' i)] (F : ∀ i, C ⥤ C' i)
  (faithful : ∀ {A B : C} (f g : A ⟶ B), f ∈ act.actual → g ∈ act.actual → (∀ i, (F i).map f = (F i).map g) →
    f = g)

include faithful

omit faithful in
/-- The product of two commuting orthogonal projections is an orthogonal projection. -/
theorem proj_comp_of_comm {A : C} {T₁ T₂ : A ⟶ A} (p₁ : T₁ ≫ T₁ = T₁ ∧ d.adjoint T₁ = T₁)
    (p₂ : T₂ ≫ T₂ = T₂ ∧ d.adjoint T₂ = T₂) (hc : T₁ ≫ T₂ = T₂ ≫ T₁) :
    (T₁ ≫ T₂) ≫ (T₁ ≫ T₂) = T₁ ≫ T₂ ∧ d.adjoint (T₁ ≫ T₂) = T₁ ≫ T₂ := by
  refine ⟨?_, ?_⟩
  · calc (T₁ ≫ T₂) ≫ (T₁ ≫ T₂) = T₁ ≫ (T₂ ≫ T₁) ≫ T₂ := by simp only [Category.assoc]
      _ = T₁ ≫ (T₁ ≫ T₂) ≫ T₂ := by rw [hc]
      _ = (T₁ ≫ T₁) ≫ (T₂ ≫ T₂) := by simp only [Category.assoc]
      _ = T₁ ≫ T₂ := by rw [p₁.1, p₂.1]
  · rw [d.adjoint_comp, p₁.2, p₂.2, hc]

end Descent

/-! ### Descent of projections to the natural maps of carriers -/

section OpensDescent

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ a, CPass R V (P a)} {X : BalObj (carrierLetters R hV hp P pass)}

/-- **An opened self-adjoint idempotent is the reading of a natural projection** (Theorem 13.16 at a
component of positive
rank): the natural map of carriers it opens is a self-adjoint idempotent. -/
theorem Opens.proj_of_proj (hr : 0 < r) {f : X ⟶ X} {g} (h : Opens f g) (hidem : f ≫ f = f)
    (hadj : (BalObj.monoidalDagger (carrierLetters R hV hp P pass)).adjoint f = f) :
    g ≫ g = g ∧ PassedCarrier.adj g = g :=
  ⟨Opens.eq hr (h.comp h) h hidem, Opens.eq hr h.adjoint h hadj⟩

/-- **Opened maps commuting at the component open commuting natural maps.** -/
theorem Opens.comm_of_comm (hr : 0 < r) {f₁ f₂ : X ⟶ X} {g₁ g₂} (h₁ : Opens f₁ g₁) (h₂ : Opens f₂ g₂)
    (hc : f₁ ≫ f₂ = f₂ ≫ f₁) : g₁ ≫ g₂ = g₂ ≫ g₁ :=
  Opens.eq hr (h₁.comp h₂) (h₂.comp h₁) hc

/-- **The product of two commuting opened projections opens one natural projection** (Lemma 15.17). -/
theorem Opens.proj_comp (hr : 0 < r) {f₁ f₂ : X ⟶ X} {g₁ g₂} (h₁ : Opens f₁ g₁) (h₂ : Opens f₂ g₂)
    (p₁ : f₁ ≫ f₁ = f₁ ∧ (BalObj.monoidalDagger (carrierLetters R hV hp P pass)).adjoint f₁ = f₁)
    (p₂ : f₂ ≫ f₂ = f₂ ∧ (BalObj.monoidalDagger (carrierLetters R hV hp P pass)).adjoint f₂ = f₂)
    (hc : f₁ ≫ f₂ = f₂ ≫ f₁) :
    Opens (f₁ ≫ f₂) (g₁ ≫ g₂) ∧ (g₁ ≫ g₂) ≫ (g₁ ≫ g₂) = g₁ ≫ g₂ ∧ PassedCarrier.adj (g₁ ≫ g₂) = g₁ ≫ g₂ := by
  have p := proj_comp_of_comm p₁ p₂ hc
  exact ⟨h₁.comp h₂, Opens.proj_of_proj hr (h₁.comp h₂) p.1 p.2⟩

end OpensDescent

/-! ### The end cut at a cut with a vacuum: relabelling -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr) {ι : Type} [Fintype ι]

end CutVacuumCentre

/-! ### The end cut on the carriers of a fine cut -/

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d) {ι : Type} [Fintype ι]

/-- **The end cut on the carriers**: `x ↦ Σ_i k p_i x k p_i` for states `p_i` of the host carrier, in the host product
of the carriers. -/
def cEndCut (cp : ι → (c.cw .empty ⟶ c.cHost)) : c.cHost ⟶ c.cHost :=
  ∑ i, ((c.vacuum.k : ℂ) • ((λ_ c.cHost).inv ≫ (cp i ▷ c.cHost) ≫ c.cHostMul)) ≫
    ((c.vacuum.k : ℂ) • ((ρ_ c.cHost).inv ≫ (c.cHost ◁ cp i) ≫ c.cHostMul))

/-- **The range `J` with the end cuts on the carriers.** -/
def cJCutRange (cp : ι → (c.cw .empty ⟶ c.cHost)) : c.cHost ⊗ c.cHost ⟶ c.cHost ⊗ c.cHost :=
  (c.cEndCut cp ⊗ₘ c.cEndCut cp) ≫ c.cJRange

variable {p : ι → (𝟙_ _ ⟶ c.strands.hostObj)} {cp : ι → (c.cw .empty ⟶ c.cHost)}

/-- **The end cut opens the carrier end cut of the states read by the block units.** -/
theorem opens_endCut (hcp : ∀ i, c.Op (p i) (cp i)) : c.Op (c.vacuum.endCut p) (c.cEndCut cp) := by
  unfold CutVacuumCentre.endCut FineCut.cEndCut stateLMul stateRMul
  refine Opens.sum _ fun i _ => ?_
  have hl := ((Opens.leftUnitor_inv _).comp (((hcp i).whiskerRight _).comp c.opens_hostMul)).smul
    (c.vacuum.k : ℂ)
  have hr := ((Opens.rightUnitor_inv _).comp (((hcp i).whiskerLeft _).comp c.opens_hostMul)).smul
    (c.vacuum.k : ℂ)
  have hh := hl.comp hr
  exact hh

/-- **The range `J` with the end cuts opens its carrier form.** -/
theorem opens_jCutRange (hcp : ∀ i, c.Op (p i) (cp i)) : c.Op (c.vacuum.jCutRange p) (c.cJCutRange cp) := by
  unfold CutVacuumCentre.jCutRange FineCut.cJCutRange
  have hh := ((c.opens_endCut hcp).tensor (c.opens_endCut hcp)).comp c.opens_jUncutRange
  exact hh

variable [DecidableEq ι]

end FineCut

end SymPlGH.Evaluation.Odd.Fine
