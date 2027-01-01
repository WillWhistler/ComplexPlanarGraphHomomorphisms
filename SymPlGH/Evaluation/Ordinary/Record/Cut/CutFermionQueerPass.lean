module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgePasses
public import SymPlGH.Evaluation.Symmetric.FermionQueerFibre

/-!
# The odd central involution passes the crossings at the fermionic cut

Lemma 17.16;
Lemma 17.20.

The component `superComp x` of a coordinate vector is a combination of the components of the points with the
coefficients of `x` (`cutEvenComp_eq`, `cutOddComp_eq` identify the components of the reading at the cut with those of
the reading of the palette of the record). When the even points pass the crossing past an odd letter literally and the
odd points pass it with the half-braiding of a fermion half-braiding giving the left action of the fermion, the
component of a vector supported on the points of degree `t` passes with the parity to the power `t`
(`cutPassesX_superComp`); so even vectors pass literally and odd ones with the parity (`cutPassesX_superComp_even`,
`cutPassesX_superComp_odd`).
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
open SymPlGH.Evaluation.Ordinary.Palette (statePalette stateZReading PLetter)
open SymPlGH.Algebra.SuperStar
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε) (o : Bool)

/-- **The component of an even point at the cut is that of the reading of the palette of the record.** -/
theorem cutEvenComp_eq (g : 𝟙_ _ ⟶ (cutReadingB pd R).w (.letter qStrandL)) (a : J₀) :
    cutEvenComp pd R Mv g a = (cutReadingB pd R).evenComp Mv g a := by
  funext i
  rcases i with ⟨_ | _, i⟩
  · rfl
  · rfl

/-- **The component of an odd point at the cut is that of the reading of the palette of the record.** -/
theorem cutOddComp_eq (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (g : fo ⟶ (cutReadingB pd R).w (.letter qStrandL)) (a : J₀) :
    cutOddComp pd R Mv B g a = (cutReadingB pd R).oddComp Mv (B.leftFermion Mv) g a := by
  funext i
  rcases i with ⟨_ | _, i⟩
  · rfl
  · rfl

variable (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε) {m m' : ℕ}
  {U : Fin m → (𝟙_ _ ⟶ (cutReadingB pd R).w (.letter qStrandL))}
  {V : Fin m' → (fo ⟶ (cutReadingB pd R).w (.letter qStrandL))}
  (hg : ∀ i, (stateZReading pd.Z R).PointPasses (U i)
    ((stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
  (hq : ∀ j, (stateZReading pd.Z R).OddPointPasses B.toHalfBraiding (V j)
    ((stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = SymPlGH.Algebra.Super.sgn (GeneratedReading.ptPar k) * x (eqv k))

include hg hq in
/-- **The component of a coordinate vector supported on the points of degree `t` passes the crossing past an odd
letter with the parity to the power `t`** (Lemmas 17.16 and 17.20): when the even points pass the
crossing literally and the odd points pass it with the half-braiding of a fermion half-braiding `B`, whose left action
of the fermion reads the odd components. -/
theorem cutPassesX_superComp (t : ZMod 2) {x : Fin A.N → ℂ}
    (hx : ∀ k, x (eqv k) ≠ 0 → GeneratedReading.ptPar k = t) :
    CutPassesX pd R Mv o t fun a => (cutReadingB pd R).superComp Mv (B.leftFermion Mv) U V eqv s x a := by
  have h := cutPassesX_frame pd R Mv o B (gs := U) (qs := V) hg hq t (fun k => s * x (eqv k)) fun k hk =>
    hx k (right_ne_zero_of_mul hk)
  have e : (fun a => (cutReadingB pd R).superComp Mv (B.leftFermion Mv) U V eqv s x a) = fun a => ∑ k,
      (s * x (eqv k)) • Sum.elim (fun i => cutEvenComp pd R Mv (U i) a) (fun j => cutOddComp pd R Mv B (V j) a) k := by
    funext a
    unfold GeneratedReading.superComp
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases k with i | j
    · exact congrArg _ (cutEvenComp_eq pd R Mv (U i) a).symm
    · exact congrArg _ (cutOddComp_eq pd R Mv B (V j) a).symm
  rw [e]
  exact h

include hg hq hγ in
/-- **The component of an even coordinate vector passes the crossing literally** (Lemma 17.16). -/
theorem cutPassesX_superComp_even {x : Fin A.N → ℂ} (hx : A.γ *ᵥ x = x) :
    CutPassesX pd R Mv o 0 fun a => (cutReadingB pd R).superComp Mv (B.leftFermion Mv) U V eqv s x a := by
  refine cutPassesX_superComp pd R Mv o B hg hq eqv s 0 fun k hk => ?_
  rcases k with i | j
  · rfl
  · exfalso
    have h := hγ x (.inr j)
    have h1 : SymPlGH.Algebra.Super.sgn (GeneratedReading.ptPar (m := m) (m' := m') (.inr j)) = -1 := by
      simp [SymPlGH.Algebra.Super.sgn, GeneratedReading.ptPar]
    rw [hx, h1] at h
    exact hk (by linear_combination (1 / 2 : ℂ) * h)

include hg hq hγ in
/-- **The component of an odd coordinate vector passes the crossing with the parity** (Lemmas 17.16 and 17.20,
(6.6)). -/
theorem cutPassesX_superComp_odd {x : Fin A.N → ℂ} (hx : A.γ *ᵥ x = -x) :
    CutPassesX pd R Mv o 1 fun a => (cutReadingB pd R).superComp Mv (B.leftFermion Mv) U V eqv s x a := by
  refine cutPassesX_superComp pd R Mv o B hg hq eqv s 1 fun k hk => ?_
  rcases k with i | j
  · exfalso
    have h := hγ x (.inl i)
    have h1 : SymPlGH.Algebra.Super.sgn (GeneratedReading.ptPar (m := m) (m' := m') (.inl i)) = 1 := by
      simp [SymPlGH.Algebra.Super.sgn, GeneratedReading.ptPar]
    rw [hx, Pi.neg_apply, h1, one_mul] at h
    exact hk (by linear_combination (-1 / 2 : ℂ) * h)
  · rfl

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
