module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionOddActs
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZTagsXOdd
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The pins of the controlled projectors of the typed `X` commute with the multiplications by the neutral points

Theorem 17.23 (the total grade reader `E_k` and the two centre readers), Lemma 17.27 (the components of the
controlled projectors commute with the matrix units), Lemmas 17.16 and 17.19. At the product points
of the opened points of the code and the block points, a pin of
the controlled projector of a typed `X` is the component of the blocks `E_k L(z_i)† S(z_j)†` moved into the range
(`recordZReadX_pinned_compX`). In the ranges of the letters, the left (right) multiplication by a neutral point read
in the range of `A` is the conjugate of the left (split) action of the point on the odd strand (`pointLMul_actLX`,
`lmulW_actLX`, and their right mirrors). So a pin commutes with the multiplication by the point when the total grade
readers pinned at the code commute with the action of the point and the block states are central against the point
(`cutPinX_hEL`, `cutPinX_hER`, `cutPinX_hWL`, `cutPinX_hWR`): the inputs of `cutVecUnits_hRQmX` and
`cutVecUnits_hRQu`.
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
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter leftActX splitActX leftActXW splitActXW prodStates
  prodWS prodSW stateReadX starState starStateR stateLetterCross recordZPointsOf readXNorm)
open PlanarCounting.Statement SymPlGH.GHStatement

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
  {D m : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
  (z : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
  (zr : ∀ i, z i ≫ R.G pd.Z.proj = z i)
  (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G pd.Z.proj)

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA Notation.Oz_2

section Conj

variable (o : Bool)
  (hpass : ∀ b, R.PointPasses (z b)
    (R.G (stateLetterCross (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
  {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w αA)) (hbs : ∀ i, bs i = σ • z i)
  (hbstar : ∀ i, starStateR _ _ R (bs i) = bs i) (hbstarL : ∀ i, starState _ _ R (bs i) = bs i)
  (cA cc a cV : ℂ)

include hpass hσ hbs hbstar hbstarL in
/-- **A pin of the controlled projector of a letter equal to the typed `X` commutes with the conjugate of an
endomorphism of the odd strand** commuting with the pinned total grade readers and the two actions of the block
states. -/
theorem cutPinX_comm_conj (c : CompiledLetter Lf.period) (hc : c = .odd o)
    (hB : cutRQc _ _ pd.Z cA (readXNorm cc a σ) cV c ∈
      (cutPalB pd).homSpan (.letter (some c)) (.tensor (.letter none) (.letter (some c))))
    (f : R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))))
    (hE : ∀ k, R.pinned O₀ (stateReadX _ _ o) k ≫ f = f ≫ R.pinned O₀ (stateReadX _ _ o) k)
    (hzL : ∀ i, leftActX _ _ R o (bs i) ≫ f = f ≫ leftActX _ _ R o (bs i))
    (hz : ∀ i, splitActX _ _ R o (bs i) ≫ f = f ≫ splitActX _ _ R o (bs i)) (v : Fin (D * (m * m))) :
    (cutReadingB pd R).pinned Oz ⟨_, hB⟩ v ≫ (cutInclTo pd R c _ hc ≫ f ≫ cutOutFrom pd R c _ hc) =
      (cutInclTo pd R c _ hc ≫ f ≫ cutOutFrom pd R c _ hc) ≫ (cutReadingB pd R).pinned Oz ⟨_, hB⟩ v := by
  subst hc
  exact Palette.recordZReadX_pinned_comm pd.Z R o O₀ z zr zo zs hpass hσ bs hbs hbstar hbstarL cc a f hE hzL hz v

include hpass hσ hbs hbstar hbstarL in
/-- **A pin of the controlled projector of a letter equal to the typed `X` commutes with the conjugate of a left
action from an object** commuting with the pinned total grade readers and the two actions of the block states. -/
theorem cutPinX_comm_conjW {W : DaggerKaroubi d.toComplexDagger} (c : CompiledLetter Lf.period) (hc : c = .odd o)
    (hB : cutRQc _ _ pd.Z cA (readXNorm cc a σ) cV c ∈
      (cutPalB pd).homSpan (.letter (some c)) (.tensor (.letter none) (.letter (some c))))
    (A : W ⊗ R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))))
    (hE : ∀ k, (W ◁ R.pinned O₀ (stateReadX _ _ o) k) ≫ A = A ≫ R.pinned O₀ (stateReadX _ _ o) k)
    (hzL : ∀ i, (W ◁ leftActX _ _ R o (bs i)) ≫ A = A ≫ leftActX _ _ R o (bs i))
    (hzS : ∀ i, (W ◁ splitActX _ _ R o (bs i)) ≫ A = A ≫ splitActX _ _ R o (bs i)) (v : Fin (D * (m * m))) :
    (W ◁ (cutReadingB pd R).pinned Oz ⟨_, hB⟩ v) ≫ ((W ◁ cutInclTo pd R c _ hc) ≫ A ≫ cutOutFrom pd R c _ hc) =
      ((W ◁ cutInclTo pd R c _ hc) ≫ A ≫ cutOutFrom pd R c _ hc) ≫ (cutReadingB pd R).pinned Oz ⟨_, hB⟩ v := by
  subst hc
  exact Palette.recordZReadX_pinned_commW pd.Z R O₀ z o zr zo zs hpass hσ bs hbs hbstar hbstarL cc a A hE hzL hzS v

include hpass hσ hbs hbstar hbstarL in
/-- **A pin of the controlled projector of a letter equal to the typed `X` commutes with the conjugate of a right
action from an object** commuting with the pinned total grade readers and the two actions of the block states. -/
theorem cutPinX_comm_conjWR {W : DaggerKaroubi d.toComplexDagger} (c : CompiledLetter Lf.period) (hc : c = .odd o)
    (hB : cutRQc _ _ pd.Z cA (readXNorm cc a σ) cV c ∈
      (cutPalB pd).homSpan (.letter (some c)) (.tensor (.letter none) (.letter (some c))))
    (A : R.w (.letter (some (CompiledLetter.odd o))) ⊗ W ⟶ R.w (.letter (some (CompiledLetter.odd o))))
    (hE : ∀ k, (R.pinned O₀ (stateReadX _ _ o) k ▷ W) ≫ A = A ≫ R.pinned O₀ (stateReadX _ _ o) k)
    (hzL : ∀ i, (leftActX _ _ R o (bs i) ▷ W) ≫ A = A ≫ leftActX _ _ R o (bs i))
    (hzS : ∀ i, (splitActX _ _ R o (bs i) ▷ W) ≫ A = A ≫ splitActX _ _ R o (bs i)) (v : Fin (D * (m * m))) :
    ((cutReadingB pd R).pinned Oz ⟨_, hB⟩ v ▷ W) ≫ ((cutInclTo pd R c _ hc ▷ W) ≫ A ≫ cutOutFrom pd R c _ hc) =
      ((cutInclTo pd R c _ hc ▷ W) ≫ A ≫ cutOutFrom pd R c _ hc) ≫ (cutReadingB pd R).pinned Oz ⟨_, hB⟩ v := by
  subst hc
  exact Palette.recordZReadX_pinned_commWR pd.Z R O₀ z o zr zo zs hpass hσ bs hbs hbstar hbstarL cc a A hE hzL hzS v

end Conj

section Points

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
  (Rf : PhysRecordField P (physCover T extra))
  {cA cc a cV : ℂ} {σ : ℂ}
  (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z cA (readXNorm cc a σ) cV ((compiledLetterIdx Lf.period).symm x))
  (hpass : ∀ (o : Bool) b, R.PointPasses (z b)
    (R.G (stateLetterCross (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
  (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w αA)) (hbs : ∀ i, bs i = σ • z i)
  (hbstar : ∀ i, starStateR _ _ R (bs i) = bs i) (hbstarL : ∀ i, starState _ _ R (bs i) = bs i)

set_option hygiene false in
local notation "kX[" o ", " v "]" =>
  (cutReadingB pd R).pinned Oz ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ v

open scoped Notation.wX

/-- The controlled projector of a typed `X` at the cut, as the reader of the record. -/
theorem cutRQX_eq_mk
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z cA (readXNorm cc a σ) cV ((compiledLetterIdx Lf.period).symm x)) (o : Bool)
    (hB : cutRQc _ _ pd.Z cA (readXNorm cc a σ) cV ((compiledLetterIdx Lf.period).symm
      (compiledLetterIdx Lf.period (.odd o))) ∈ (cutPalB pd).homSpan (.letter (cutL (.odd o)))
        (.tensor (.letter none) (.letter (cutL (.odd o))))) :
    (⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ : (cutPalB pd).homSpan _ _) = ⟨_, hB⟩ :=
  Subtype.ext (h_rq _)

include T Rf h_rq hpass hσ hbs hbstar hbstarL in
/-- **The pins of the controlled projectors of the typed `X` commute with the left multiplications by the even
neutral points** read in the range of `A`, when the pinned total grade readers commute with the left actions of the
states and the block states are central against them. -/
theorem cutPinX_hEL {m₁ : ℕ} (e : Fin m₁ → (𝟙_ _ ⟶ R.w αA))
    (hE : ∀ o k i, R.pinned O₀ (stateReadX _ _ o) k ≫ leftActX _ _ R o (e i) =
      leftActX _ _ R o (e i) ≫ R.pinned O₀ (stateReadX _ _ o) k)
    (hcent : ∀ j i, prodStates _ _ R (bs j) (e i) = prodStates _ _ R (e i) (bs j)) :
    ∀ (o : Bool) (v : Fin (D * (m * m))) i,
      (cutReadingB pd R).pointLMul (actLX pd o) (e i ≫ cutOutEven pd R _ cutL_even_eq) ≫ kX[o, v] =
        kX[o, v] ≫ (cutReadingB pd R).pointLMul (actLX pd o) (e i ≫ cutOutEven pd R _ cutL_even_eq) := by
  intro o v i
  have hB := pd.RQ_memB (compiledLetterIdx Lf.period (.odd o))
  rw [h_rq] at hB
  rw [cutRQX_eq_mk pd h_rq o hB, pointLMul_actLX pd R T Rf o]
  exact (cutPinX_comm_conj pd R O₀ z zr zo zs o (hpass o) hσ bs hbs hbstar hbstarL cA cc a cV _ (cutL_eq _) hB _
    (fun k => hE o k i) (fun j => by rw [Palette.leftActX_comp, Palette.leftActX_comp, hcent j i])
    (fun j => (Palette.leftActX_comm_splitActX _ _ R o (e i) (bs j)).symm) v).symm

include T Rf h_rq hpass hσ hbs hbstar hbstarL in
/-- **The pins of the controlled projectors of the typed `X` commute with the right multiplications by the even
neutral points** read in the range of `A`. -/
theorem cutPinX_hER {m₁ : ℕ} (e : Fin m₁ → (𝟙_ _ ⟶ R.w αA))
    (hE : ∀ o k i, R.pinned O₀ (stateReadX _ _ o) k ≫ splitActX _ _ R o (e i) =
      splitActX _ _ R o (e i) ≫ R.pinned O₀ (stateReadX _ _ o) k)
    (hcent : ∀ j i, prodStates _ _ R (bs j) (e i) = prodStates _ _ R (e i) (bs j)) :
    ∀ (o : Bool) (v : Fin (D * (m * m))) i,
      (cutReadingB pd R).pointRMul (actRX pd o) (e i ≫ cutOutEven pd R _ cutL_even_eq) ≫ kX[o, v] =
        kX[o, v] ≫ (cutReadingB pd R).pointRMul (actRX pd o) (e i ≫ cutOutEven pd R _ cutL_even_eq) := by
  intro o v i
  have hB := pd.RQ_memB (compiledLetterIdx Lf.period (.odd o))
  rw [h_rq] at hB
  rw [cutRQX_eq_mk pd h_rq o hB, pointRMul_actRX pd R T Rf o]
  exact (cutPinX_comm_conj pd R O₀ z zr zo zs o (hpass o) hσ bs hbs hbstar hbstarL cA cc a cV _ (cutL_eq _) hB _
    (fun k => hE o k i) (fun j => Palette.leftActX_comm_splitActX _ _ R o (bs j) (e i))
    (fun j => by rw [Palette.splitActX_comp, Palette.splitActX_comp, hcent j i]) v).symm

include T Rf h_rq hpass hσ hbs hbstar hbstarL in
/-- **The pins of the controlled projectors of the typed `X` commute with the left multiplications by the odd
neutral points** `f → A` read in the range of `A`, when the pinned total grade readers commute with the left
actions of the points and the block states are central against them. -/
theorem cutPinX_hWL {fo : DaggerKaroubi d.toComplexDagger} {m₂ : ℕ} (zw : Fin m₂ → (fo ⟶ R.w αA))
    (hE : ∀ o k j, (fo ◁ R.pinned O₀ (stateReadX _ _ o) k) ≫ leftActXW _ _ R o (zw j) =
      leftActXW _ _ R o (zw j) ≫ R.pinned O₀ (stateReadX _ _ o) k)
    (hcent : ∀ i j, prodWS _ _ R (zw j) (bs i) = prodSW _ _ R (bs i) (zw j)) :
    ∀ (o : Bool) (v : Fin (D * (m * m))) j,
      (fo ◁ kX[o, v]) ≫ ((zw j ≫ cutOutEven pd R _ cutL_even_eq) ▷ wX[o]) ≫ ((cutReadingB pd R).e _ _).inv ≫
          (cutReadingB pd R).G (actLX pd o) =
        ((zw j ≫ cutOutEven pd R _ cutL_even_eq) ▷ wX[o]) ≫ ((cutReadingB pd R).e _ _).inv ≫
          (cutReadingB pd R).G (actLX pd o) ≫ kX[o, v] := by
  intro o v j
  have hB := pd.RQ_memB (compiledLetterIdx Lf.period (.odd o))
  rw [h_rq] at hB
  have hL := lmulW_actLX pd R T Rf o (zw j)
  rw [cutRQX_eq_mk pd h_rq o hB, reassoc_of% hL, hL]
  simpa only [Category.assoc] using cutPinX_comm_conjW pd R O₀ z zr zo zs o (hpass o) hσ bs hbs hbstar hbstarL
    cA cc a cV _ (cutL_eq _) hB _ (fun k => hE o k j)
    (fun i => Palette.leftActX_comm_leftActXW _ _ R o (bs i) (zw j) (hcent i j))
    (fun i => Palette.splitActX_comm_leftActXW _ _ R o (bs i) (zw j)) v

include T Rf h_rq hpass hσ hbs hbstar hbstarL in
/-- **The pins of the controlled projectors of the typed `X` commute with the right multiplications by the odd
neutral points** `f → A` read in the range of `A`. -/
theorem cutPinX_hWR {fo : DaggerKaroubi d.toComplexDagger} {m₂ : ℕ} (zw : Fin m₂ → (fo ⟶ R.w αA))
    (hE : ∀ o k j, (R.pinned O₀ (stateReadX _ _ o) k ▷ fo) ≫ splitActXW _ _ R o (zw j) =
      splitActXW _ _ R o (zw j) ≫ R.pinned O₀ (stateReadX _ _ o) k)
    (hcent : ∀ i j, prodWS _ _ R (zw j) (bs i) = prodSW _ _ R (bs i) (zw j)) :
    ∀ (o : Bool) (v : Fin (D * (m * m))) j,
      (kX[o, v] ▷ fo) ≫ (wX[o] ◁ (zw j ≫ cutOutEven pd R _ cutL_even_eq)) ≫ ((cutReadingB pd R).e _ _).inv ≫
          (cutReadingB pd R).G (actRX pd o) =
        (wX[o] ◁ (zw j ≫ cutOutEven pd R _ cutL_even_eq)) ≫ ((cutReadingB pd R).e _ _).inv ≫
          (cutReadingB pd R).G (actRX pd o) ≫ kX[o, v] := by
  intro o v j
  have hB := pd.RQ_memB (compiledLetterIdx Lf.period (.odd o))
  rw [h_rq] at hB
  have hR := rmulW_actRX pd R T Rf o (zw j)
  rw [cutRQX_eq_mk pd h_rq o hB, reassoc_of% hR, hR]
  simpa only [Category.assoc] using cutPinX_comm_conjWR pd R O₀ z zr zo zs o (hpass o) hσ bs hbs hbstar hbstarL
    cA cc a cV _ (cutL_eq _) hB _ (fun k => hE o k j)
    (fun i => Palette.leftActX_comm_splitActXW _ _ R o (bs i) (zw j))
    (fun i => Palette.splitActX_comm_splitActXW _ _ R o (bs i) (zw j) (hcent i j)) v

end Points

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
