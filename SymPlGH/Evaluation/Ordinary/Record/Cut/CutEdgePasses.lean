module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgeSourceFields
public import SymPlGH.Evaluation.Symmetric.NeutralPointPass

/-!
# The passages of the neutral vectors of the strand past the odd letters at the cut

Lemma 17.16 (`F'(c_(f,X)) iota_X(x) = (-1)^|x| iota'_X(x)`);
Lemma 17.20 (the sign comes from the passage of the neutral coefficient).

A family of vectors of the strand passes the crossing past the odd letter with the parity to the power `t`
(`CutPassesX`) when it is a combination of components of points of the strand of degree `t`: the component of an even
point passing the crossing literally passes with `t = 0` (`cutPassesX_evenComp`), the component of an odd point
passing the crossing with the half-braiding of a fermion half-braiding passes with `t = 1` (`cutPassesX_oddComp`), and
the passages are closed under sums and scalar multiples (`cutPassesX_sum`, `cutPassesX_smul`). So a combination of the
components of even and odd points supported on the points of degree `t` passes with `t` (`cutPassesX_frame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette stateZPalette stateZReading PLetter stateGenH codeFree)
open SymPlGH.Algebra.Super (gradingOp)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε) (o : Bool)

/-- **The component of an even point of the strand** at a label, as a vector of the fibre at the cut. -/
def cutEvenComp (g : 𝟙_ _ ⟶ (stateZReading pd.Z R).w (.letter qStrandL)) (a : J₀) :
    (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ := by
  have v := (stateZReading pd.Z R).evenComp Mv g a
  exact v

/-- **The component of an odd point of the strand** at a label for the left action of the fermion given by a fermion
half-braiding, as a vector of the fibre at the cut. -/
def cutOddComp (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (qo : fo ⟶ (stateZReading pd.Z R).w (.letter qStrandL)) (a : J₀) :
    (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ := by
  have v := (stateZReading pd.Z R).oddComp Mv (B.leftFermion Mv) qo a
  exact v

/-- **The passages past the odd letter are closed under finite sums.** -/
theorem cutPassesX_sum (t : ZMod 2) {κ : Type} (s : Finset κ)
    (y : κ → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)
    (h : ∀ k ∈ s, CutPassesX pd R Mv o t (y k)) :
    CutPassesX pd R Mv o t (fun a => ∑ k ∈ s, y k a) := by
  intro a e z
  beta_reduce
  erw [RegularFermionFibre.relTensorVec_sum_left, RegularFermionFibre.relTensorVec_sum_right]
  simp only [Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun k hk => h k hk a e z

/-- **The passages past the odd letter are closed under scalar multiples.** -/
theorem cutPassesX_smul (t : ZMod 2) (w : ℂ) {y : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ}
    (h : CutPassesX pd R Mv o t y) : CutPassesX pd R Mv o t (fun a => w • y a) := by
  intro a e z
  beta_reduce
  erw [RegularFermionFibre.relTensorVec_smul_left, RegularFermionFibre.relTensorVec_smul_right]
  rw [Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, h a e z]

/-- **The zero multiple of any family passes with every power of the parity.** -/
theorem cutPassesX_zero_smul (t : ZMod 2) (y : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ) :
    CutPassesX pd R Mv o t (fun a => (0 : ℂ) • y a) := by
  intro a e z
  beta_reduce
  erw [RegularFermionFibre.relTensorVec_smul_left, RegularFermionFibre.relTensorVec_smul_right]
  rw [zero_smul, zero_smul,
    Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- **The components of an even point of the strand passing the crossing literally pass with the parity to the power
zero** (Lemmas 17.16 and 17.20). -/
theorem cutPassesX_evenComp {g : 𝟙_ _ ⟶ (stateZReading pd.Z R).w (.letter qStrandL)}
    (hg : (stateZReading pd.Z R).PointPasses g
      ((stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o))))) :
    CutPassesX pd R Mv o 0 (cutEvenComp pd R Mv g) := by
  intro a e z
  have h := (stateZReading pd.Z R).map_J_evenComp Mv (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o))) hg a e z
  simp only [zParPowX, ↓reduceIte, Matrix.one_mulVec]
  exact h

/-- **The components of an odd point of the strand passing the crossing with the half-braiding of a fermion
half-braiding pass with the parity** (Section 17), for the left action of the fermion
given by the half-braiding. -/
theorem cutPassesX_oddComp (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    {qo : fo ⟶ (stateZReading pd.Z R).w (.letter qStrandL)}
    (hq : (stateZReading pd.Z R).OddPointPasses B.toHalfBraiding qo
      ((stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o))))) :
    CutPassesX pd R Mv o 1 (cutOddComp pd R Mv B qo) := by
  intro a e z
  have h := (stateZReading pd.Z R).map_J_oddComp Mv B (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o))) hq a e z
  simp only [zParPowX, one_ne_zero, ↓reduceIte]
  exact h

/-- **A combination of the components of even and odd points of the strand supported on the points of degree `t`
passes with the parity to the power `t`** (Lemma 17.16): the even points pass the crossing literally and
the odd points with the half-braiding of a fermion half-braiding. -/
theorem cutPassesX_frame (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε) {m m' : ℕ}
    {gs : Fin m → (𝟙_ _ ⟶ (stateZReading pd.Z R).w (.letter qStrandL))}
    {qs : Fin m' → (fo ⟶ (stateZReading pd.Z R).w (.letter qStrandL))}
    (hg : ∀ i, (stateZReading pd.Z R).PointPasses (gs i)
      ((stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    (hq : ∀ j, (stateZReading pd.Z R).OddPointPasses B.toHalfBraiding (qs j)
      ((stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    (t : ZMod 2) (w : Fin m ⊕ Fin m' → ℂ) (hw : ∀ k, w k ≠ 0 → Sum.elim (fun _ => 0) (fun _ => 1) k = t) :
    CutPassesX pd R Mv o t (fun a => ∑ k, w k •
      Sum.elim (fun i => cutEvenComp pd R Mv (gs i) a) (fun j => cutOddComp pd R Mv B (qs j) a) k) := by
  refine cutPassesX_sum pd R Mv o t Finset.univ _ fun k _ => ?_
  by_cases hk : w k = 0
  · rw [hk]
    exact cutPassesX_zero_smul pd R Mv o t _
  · have ht := hw k hk
    rcases k with i | j
    · subst ht
      exact cutPassesX_smul pd R Mv o 0 (w (.inl i)) (cutPassesX_evenComp pd R Mv o (hg i))
    · subst ht
      exact cutPassesX_smul pd R Mv o 1 (w (.inr j)) (cutPassesX_oddComp pd R Mv o B (hq j))

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
