module

public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperBlockState
public import SymPlGH.Evaluation.Ordinary.Palette.GradeFactors
public import SymPlGH.Evaluation.Ordinary.Record.PhysWordPalette
public import SymPlGH.Evaluation.Ordinary.Record.PhysWordGen
public import SymPlGH.Evaluation.Symmetric.PairGradeSupport
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The spanned corners and the pair supports of the grades at the fermionic cut

See Lemmas 17.27 and 17.16.

A family of endomorphisms whose members step every label to a label over the pair of its grade has the pair support of
its grades (`PointedLabels.pairGradeSupport_of_labelSupport`). The corners of the points of two diagonal units of the
blocks of the neutral algebra are spanned over the pairs by families of total size at most the multiplicity
(`superCorner_pairSpans`); at matrix units whose diagonal coordinates are those of the diagonal units this is the
spanning of the corners of the tags (`cutCorner_strandSpans`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric.PointedLabels

open CategoryTheory MonoidalCategory

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} {J₀ : Type} (P : PointedLabels d (J₀ × Bool))

end SymPlGH.Evaluation.Symmetric.PointedLabels

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter GradedMulR statePinA mulReadA unitReadA lmulA rmulA
  superEvenPt GradeFactorsA)
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn)
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

/-- **The corners of the tags at the fermionic cut are spanned by the multiplicity**
(Lemmas 17.27 and 17.16): at matrix units of the blocks whose diagonal coordinates are those of the
diagonal units of the blocks by
their type, every corner `P_t L_e R_f` of the grade pins and two diagonal units is spanned at `(a, false) → (c, false)`
and `(a, false) → (c, true)` by families of total size at most `μ`. -/
theorem cutCorner_strandSpans {J₀ : Type} {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
    {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
    {Mv : FermionMove Pl fo ε} (Lc : LeftFermion Mv) {m m' : ℕ}
    {U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {V : Fin m' → (fo ⟶ R.w αA)}
    {Pr : R.w αA ⟶ R.w αA}
    (htot : Pr = ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (U i) ≫ U i +
      ∑ j, (DaggerKaroubi.monoidalDagger d).adjoint (V j) ≫ V j)
    (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)
    (horthU : ∀ i i', U i' ≫ (DaggerKaroubi.monoidalDagger d).adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
    (hee : ∀ i j, (λ_ _).inv ≫ (U i ⊗ₘ U j) ≫ mulReadA _ _ R = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
    (heo : ∀ i j, (λ_ fo).inv ≫ (U i ⊗ₘ V j) ≫ mulReadA _ _ R = ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
    (hoe : ∀ i j, (ρ_ fo).inv ≫ (V i ⊗ₘ U j) ≫ mulReadA _ _ R = ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
    (hη : unitReadA _ _ R = ∑ k, e (.inl k) • U k)
    {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) {s : ℂ} (hs : s ≠ 0)
    (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))
    (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (Sum.elim (fun _ => 0) (fun _ => 1) k) * x (eqv k))
    (hst : ∀ x a, A.sstar x (eqv a) =
      (star s * s⁻¹) * ∑ b, (∑ k, e (.inl k) * star (M a b (.inl k))) * star (x (eqv b)))
    {D : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    (cg : ℂ) (HF : GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t))
    {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
    {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
    (hunit : unitReadA _ _ R ≫ (cg • statePinA _ _ R O₀ t₀) = unitReadA _ _ R) {inv : Fin D → Fin D}
    (hinvl : ∀ t, mulIdx (inv t) t = t₀) (hinvr : ∀ t, mulIdx t (inv t) = t₀)
    (huniq : ∀ h t, mulIdx h t = t₀ → h = inv t)
    (hgt : cg • statePinA _ _ R O₀ t₀ = Pr) (hU : ∀ i, U i ≫ Pr = U i)
    {Zb : A.EvenBlocks} {B μ : ℕ} (Du : FinSuperStarAlgebra.SuperDiagonalUnits A Zb B) (hμ : μ = 1 ∨ μ = 2)
    (hodd : μ = 1 → ∀ l p x, A.γ *ᵥ x = -x → A.mul (A.mul (Du.y l p) x) (Du.y l p) = 0)
    (cc : Fin Zb.r × Fin B × Fin B → Fin m → ℂ) (hcc : ∀ l p, cc (l, p, p) = fun i => s * Du.y l p (eqv (.inl i)))
    (w : Fin (D * (Zb.r * Zb.r))) (a c : J₀) (pq : Fin B × Fin B) :
    ∃ n₀ n₁ : ℕ, n₀ + n₁ ≤ μ ∧
      Palette.CornerSpan (R := R) Pl ((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        lmulA _ _ R (coordPt U (cc ((finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1, pq.1, pq.1))) ≫
          rmulA _ _ R (coordPt U (cc ((finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2, pq.2, pq.2))))
        (a, false) (c, false) n₀ ∧
      Palette.CornerSpan (R := R) Pl ((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        lmulA _ _ R (coordPt U (cc ((finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1, pq.1, pq.1))) ≫
          rmulA _ _ R (coordPt U (cc ((finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2, pq.2, pq.2))))
        (a, false) (c, true) n₁ := by
  have e : ∀ l p, coordPt U (cc (l, p, p)) = superEvenPt U eqv s (Du.y l p) := fun l p => by
    rw [hcc, Palette.superEvenPt_eq_coordPt]
  have h := Palette.superCorner_pairSpans Lc htot h₁f horthU hee heo hoe hη eqv s hmulA hγ hst HF.idem HF.orth
    HF.adj HF.total hgm hl hr hunit hinvl hinvr huniq hgt hU hs Du hμ hodd (finProdFinEquiv.symm w).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2
    pq.1 pq.2 a c
  rw [e, e]
  exact h

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
