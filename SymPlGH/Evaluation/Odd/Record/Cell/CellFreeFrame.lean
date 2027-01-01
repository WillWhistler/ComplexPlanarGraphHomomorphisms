module

public import SymPlGH.Evaluation.Odd.Record.TwoPairFrameRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairReadAt
public import SymPlGH.Evaluation.Odd.Fine.SecondPairReflect
public import SymPlGH.Evaluation.Odd.Fine.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The squares over two slot pairs at a cell from its frame (Lemma 15.17)

Lemma 15.17 (the relative crossing of two lifts at independent slot pairs; `K := A ⊗ B` with the old symmetry
ordering the factors), Lemma 15.16 and its completion for lifts of one sort (reflection through the erased
exchanges).

In the frame of the cell take a second slot pair (`Fine.SecondPair`) and let `S` be the exchange of its slots with
the slots of the cell. For a square `(U ◁ h) ≫ x′ = x ≫ (h ▷ U)` of the words of the cell, the expression
`FM(x′) · S FM(U ◁ h) S* − S FM(h ▷ U) S* · FM(x)` of the full members (`Fine.frameDiff`) restricts to two pairs of
points as the same expression read on the pairs, `S` becoming the passage of the pins through the pins
(`pairs_of_frameDiff`). So when that expression vanishes (by the reflection through the erased exchanges,
`Fine.SecondPair.frameDiff_eq_zero`), the square holds over two independent slot pairs in the free openings
(`RNatCell.twoPairRead_sq_of_frame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- The tuples of two slots of the sorts `false`, `true` of a pair of outer points. -/
theorem sectorEmb_pairTupEquivAt {t : Fin 2 → Bool} (ht : t = ![false, true]) (c : oneSlotPt S) (j : Fin 2) :
    S.outer.sectorEmb t (pairTupEquivAt ht c) j = (![⟨false, c.1⟩, ⟨true, c.2⟩] : Fin 2 → S.outer.Pt) j := by
  subst ht
  fin_cases j
  · rfl
  · rfl

section Bridge

variable {m : ℕ} {w : Fin (m + 2) → Bool} (Dp : Fine.SecondPair (F := S.outer) w) (ρ : S.outer.Tup w)
  (hlit : ∀ s t, s ≠ t → ∀ a b : S.outer.X s,
    passageBlock (S.outer.cross s t) a b = if a = b then 1 else 0)

open scoped Notation.C₀_C₁

include hlit in
/-- **The exchange of the second slot pair with the cell restricts to two pairs as the passage of the pins through the
pins.** -/
theorem exchange_frameEmb (W : Type) [Fintype W] [DecidableEq W] :
    ((S.outer.swapExchange w Dp.P₀ C₀ * S.outer.swapExchange w Dp.P₁ C₁) ⊗ₖ (1 : Matrix W W ℂ)) *
        Dp.frameEmb ρ W = Dp.frameEmb ρ W * (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix W W ℂ)) := by
  rw [Fine.kron_one_mul', Fine.intertwine_mul (Dp.swapExchange₀_frameEmb ρ W hlit) (Dp.swapExchange₁_frameEmb ρ W hlit),
    ← Fine.kron_one_mul', ← pairPassage_pin_eq_cross]

include hlit in
/-- The adjoint of the two swap exchanges, beside an identity, carries the frame embedding to the
    frame embedding followed by the pair passage of the pin carrier. -/
theorem exchange_adj_frameEmb (W : Type) [Fintype W] [DecidableEq W] :
    ((S.outer.swapExchange w Dp.P₀ C₀ * S.outer.swapExchange w Dp.P₁ C₁)ᴴ ⊗ₖ (1 : Matrix W W ℂ)) *
        Dp.frameEmb ρ W = Dp.frameEmb ρ W * (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix W W ℂ)) := by
  rw [Matrix.conjTranspose_mul, Fine.SecondPair.swapExchange_conjTranspose, Fine.SecondPair.swapExchange_conjTranspose,
    Fine.kron_one_mul', Fine.intertwine_mul (Dp.swapExchange₁_frameEmb ρ W hlit) (Dp.swapExchange₀_frameEmb ρ W hlit),
    ← Fine.kron_one_mul', ← pairPassage_pin_eq_cross']

include hlit in
/-- **The expression of a square in the frame restricts to the same expression read on two pairs of points**, the
exchange of the second slot pair with the cell becoming the passage of the pins through the pins: when it vanishes
in the frame it vanishes on the pairs. -/
theorem pairs_of_frameDiff {Ya Yb Yb' Yc : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
    [Fintype Yb'] [DecidableEq Yb'] [Fintype Yc] [DecidableEq Yc]
    {A₁ : Matrix (S.outer.Tup w × Yc) (S.outer.Tup w × Yb) ℂ} {A₂ : Matrix (S.outer.Tup w × Yb) (S.outer.Tup w × Ya) ℂ}
    {A₃ : Matrix (S.outer.Tup w × Yc) (S.outer.Tup w × Yb') ℂ}
    {A₄ : Matrix (S.outer.Tup w × Yb') (S.outer.Tup w × Ya) ℂ}
    {g₁ : Matrix (oneSlotPt S × Yc) (oneSlotPt S × Yb) ℂ} {g₂ : Matrix (oneSlotPt S × Yb) (oneSlotPt S × Ya) ℂ}
    {g₃ : Matrix (oneSlotPt S × Yc) (oneSlotPt S × Yb') ℂ} {g₄ : Matrix (oneSlotPt S × Yb') (oneSlotPt S × Ya) ℂ}
    (h₁ : A₁ * Dp.frameEmb ρ Yb = Dp.frameEmb ρ Yc * Fine.SecondPair.pairLift g₁)
    (h₂ : A₂ * Dp.frameEmb ρ Ya = Dp.frameEmb ρ Yb * Fine.SecondPair.pairLift g₂)
    (h₃ : A₃ * Dp.frameEmb ρ Yb' = Dp.frameEmb ρ Yc * Fine.SecondPair.pairLift g₃)
    (h₄ : A₄ * Dp.frameEmb ρ Ya = Dp.frameEmb ρ Yb' * Fine.SecondPair.pairLift g₄)
    (hz : Fine.frameDiff (S.outer.swapExchange w Dp.P₀ C₀ * S.outer.swapExchange w Dp.P₁ C₁) A₁ A₂ A₃ A₄ = 0) :
    Fine.SecondPair.pairLift (F := S.outer) g₁ *
        ((pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * Fine.SecondPair.pairLift (F := S.outer) g₂ *
          (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix Ya Ya ℂ))) -
      ((pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix Yc Yc ℂ)) * Fine.SecondPair.pairLift (F := S.outer) g₃ *
          (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix Yb' Yb' ℂ))) *
        Fine.SecondPair.pairLift (F := S.outer) g₄ = 0 := by
  have t₂ := Fine.intertwine_mul (Fine.intertwine_mul (exchange_frameEmb Dp ρ hlit Yb) h₂)
    (exchange_adj_frameEmb Dp ρ hlit Ya)
  have t₃ := Fine.intertwine_mul (Fine.intertwine_mul (exchange_frameEmb Dp ρ hlit Yc) h₃)
    (exchange_adj_frameEmb Dp ρ hlit Yb')
  have t := Fine.intertwine_sub (Fine.intertwine_mul h₁ t₂) (Fine.intertwine_mul t₃ h₄)
  exact Fine.eq_zero_of_intertwine (Dp.frameEmb_iso ρ Yc) t hz

end Bridge

namespace RNatCell

open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.CRY

/-- **The full member at the cell of a map of the words of the letters `W`, `Wᵛ`**: the opening by the slots before
the cell of its reading at the cell. -/
abbrev wireFM {U V : (onePairRead Y).𝒜} (g : U ⟶ V) :
    Matrix (S.outer.Tup Y.O.sort × (onePairRead Y).idx V) (S.outer.Tup Y.O.sort × (onePairRead Y).idx U) ℂ :=
  Fine.lastPairOpen Y.O.sort ((CRY) g.hom)

open scoped Notation.RngY Notation.AlphY

/-- **The full member of an actual map commutes with the regular projection.** -/
theorem wireFM_regular {U V : (onePairRead Y).𝒜} {g : U ⟶ V} (hg : (onePairRead Y).act g) :
    RegularMat Y.O.sort (wireFM Y g) := by
  have hφ := ReadWords.extHom_actual (fun a => ((RngY) a).iso) (fun a => ((RngY) a).proj) _
    (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hg)
  obtain ⟨M, -, hf, rM, -⟩ := Fine.pairReads_pairRead hφ
  have r := (regularMat_iff_regular Y.O.res).2 rM
  rw [hf.eq_lastPairOpen] at r
  exact r

/-- The full member restricts to two pairs of points as the reading on the second pair. -/
theorem wireFM_frameEmb (Dp : Fine.SecondPair (F := S.outer) Y.O.sort) (ρ : S.outer.Tup Y.O.sort)
    {U V : (onePairRead Y).𝒜} (g : U ⟶ V) :
    wireFM Y g * Dp.frameEmb ρ ((onePairRead Y).idx U) =
      Dp.frameEmb ρ ((onePairRead Y).idx V) * Fine.SecondPair.pairLift ((onePairRead Y).read g) :=
  Dp.pairOpened_frameEmb ρ (Fine.pairOpened_lastPairOpen Y.O.sort _) (cellPairEquiv Y)
    (sectorEmb_pairTupEquivAt (cell_last_two Y))

/-- **A square of the words of the cell holds over two independent slot pairs in the free openings** (Lemma 15.17),
when the maps placed at the first pair are natural for the outer codes passing the pins and the word, and the
expression of the square with the exchange of a second slot pair with the cell inserted vanishes in the frame; that
expression vanishes by the reflection through the erased exchanges once its regular readings with zero, one or two
exchanges erased vanish and the erased expression vanishes (`Fine.SecondPair.frameDiff_eq_zero`). -/
theorem twoPairRead_sq_of_frame (Dp : Fine.SecondPair (F := S.outer) Y.O.sort) (ρ : S.outer.Tup Y.O.sort)
    (U : (onePairRead Y).𝒜) {T T' : (onePairRead Y).𝒜} {h : T ⟶ T'} (hh : (onePairRead Y).act h)
    (x : U ⊗ T ⟶ T ⊗ U) (x' : U ⊗ T' ⟶ T' ⊗ U)
    (hn : (onePairRead Y).pinWordPass (T ⊗ U) *
        ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ (onePairRead Y).read x) =
      ((onePairRead Y).read x ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) * (onePairRead Y).pinWordPass (U ⊗ T))
    (hn' : (onePairRead Y).pinWordPass (T' ⊗ U) *
        ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ (onePairRead Y).read x') =
      ((onePairRead Y).read x' ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) * (onePairRead Y).pinWordPass (U ⊗ T'))
    (hz : Fine.frameDiff (S.outer.swapExchange Y.O.sort Dp.P₀ (Fin.natAdd _ 0) *
        S.outer.swapExchange Y.O.sort Dp.P₁ (Fin.natAdd _ 1)) (wireFM Y x') (wireFM Y (U ◁ h)) (wireFM Y (h ▷ U))
        (wireFM Y x) = 0) :
    (onePairRead Y).twoPairRead.beside U h ≫ (onePairRead Y).twoPairRead.place x' =
      (onePairRead Y).twoPairRead.place x ≫ (onePairRead Y).twoPairRead.beside' U h := by
  refine (onePairRead Y).twoPairRead_sq_of_pairs U hh x x'
    (fun Z => ⟨cellPairPassMat_unitary' Y Z.obj, cellPairPassMat_unitary Y Z.obj⟩) hn hn' ?_
  exact pairs_of_frameDiff Dp ρ (fun s t hst a b => outer_cross_block (Ne.symm hst) a b)
    (wireFM_frameEmb Y Dp ρ x') (wireFM_frameEmb Y Dp ρ (U ◁ h)) (wireFM_frameEmb Y Dp ρ (h ▷ U))
    (wireFM_frameEmb Y Dp ρ x) hz

end RNatCell

end SymPlGH.Evaluation.Odd.Record
