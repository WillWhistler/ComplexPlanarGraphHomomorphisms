module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCastSupport
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegLMul
public import SymPlGH.Evaluation.Odd.Codes.CoordMidSupport
public import SymPlGH.Evaluation.Odd.Codes.CoordMidReindex
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action of a new code at the cell carries the product (Lemma 15.17)

Lemma 15.17 (the product; one position at both ends of a letter), Lemma 15.17.

On an opened word `w = keptWord (X₁ X₂)` the coordinates split as the pin and the coordinates of `X₁` and `X₂`
(`cellPinProdE`). When the right leg is read at the copied point pair only, the action with the pin moved lives at that
pair, `δ_(t t₀) R̂_a ⊗ L_b` (`cellPinAct_cast_of_legSupport`). It carries the product of a code with isometry `i`
(`cellPinAct_carries_of_support`) when `R̂` represents `μ₁`, the left leg represents `μ₂` twisted by a matrix `Q`
which fixes the code at the copied pair, and the product collapsed to the copied pair is the nested product of
the collapsed factors. For the legs of the chart of the host letters on the wire twin, `R̂` and `L` are those of
`jHostChartW_supportLeg_mul` and `jHostChartW_cellMidL_mul_twisted`, with `μ₁ = μ₂ = jHostMulRd` and `Q` the cut of the
passage of the copied point through the wire twin (`jHostChartW_carries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

/-- An action at one pin, the pin and the coordinates given by equal spellings. -/
theorem ite_kron_congr {P A B m n : Type} [DecidableEq P] [Fintype m] [Fintype n] {p p' : P} {a a' : A} {b b' : B}
    (hp : p = p') (ha : a = a') (hb : b = b') (t₀ : P) (S : A → Matrix m m ℂ) (L : B → Matrix n n ℂ) :
    (if p = t₀ then S a else 0) ⊗ₖ L b = if p' = t₀ then S a' ⊗ₖ L b' else 0 := by
  subst hp ha hb
  split_ifs <;> simp

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.PBY
  Notation.ExtCY_2 Notation.RngY

/-- **The coordinates of an opened word equal to that of `X₁ X₂`** as the pin and the coordinates of `X₁` and `X₂`. -/
abbrev cellPinProdE {w : List (Fin (Charged.dLetters period))} {X₁ X₂ : Detectors.Alpha.AWords (LObjY)}
    (hw : w = keptWord Y (X₁ ⊗ X₂)) :
    openedIdx S w ≃ oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) X₁) × Fine.wordTy (YB) ((CBaseY) X₂)) :=
  ((Equiv.cast (congrArg (openedIdx S) hw)).trans (cellMidE Y X₁ X₂)).trans (Equiv.prodAssoc _ _ _)

/-- **The action with the pin moved on the split coordinates lives at the copied point pair** (Lemma 15.17). -/
theorem cellPinAct_prodE_of_legSupport {w : List (Fin (Charged.dLetters period))}
    {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (hw : w = keptWord Y (X₁ ⊗ X₂)) (h₁ : cellWireWords Y X₁)
    (h₂ : cellWireWords Y X₂) {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y}
    (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hz : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom)
    (X : Fine.wordTy (YB) ((CBaseY) X₁) → Matrix (Fin q) (Fin q) ℂ)
    (hR : ∀ t a, cellMidR Y r (t, a) = cellWvPinBlock Y (cellPairPt S) t *
      (cellWvPinBlock Y (cellPairPt S) t * (X a * cellWvPinBlock Y (cellPairPt S) t)))
    (x' : oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) X₁) × Fine.wordTy (YB) ((CBaseY) X₂))) :
    cellPinAct Y r l (Equiv.cast (congrArg (openedIdx S) hw) ((cellPinProdE Y hw).symm x')) =
      if x'.1 = cellPairPt S then supportLeg (cellWvB Y) (cellPairPt S) X x'.2.1 ⊗ₖ cellMidL Y l x'.2.2 else 0 := by
  have h := cellPinAct_cast_of_legSupport Y hw h₁ h₂ hr hl hz X hR ((cellPinProdE Y hw).symm x')
  have hE : cellMidE Y X₁ X₂ (Equiv.cast (congrArg (openedIdx S) hw) ((cellPinProdE Y hw).symm x')) =
      ((x'.1, x'.2.1), x'.2.2) := by
    have e1 := (cellPinProdE Y hw).apply_symm_apply x'
    simp only [cellPinProdE, Equiv.trans_apply] at e1
    rw [← e1]
    simp
  have h1 : (Equiv.cast (congrArg (openedIdx S) hw) ((cellPinProdE Y hw).symm x')).1 = x'.1 :=
    congrArg (fun p => p.1.1) hE
  have h2 : (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂)
      (Equiv.cast (congrArg (openedIdx S) hw) ((cellPinProdE Y hw).symm x')).2)).1 = x'.2.1 :=
    congrArg (fun p => p.1.2) hE
  have h3 : (cellMidE Y X₁ X₂ (Equiv.cast (congrArg (openedIdx S) hw) ((cellPinProdE Y hw).symm x'))).2 = x'.2.2 :=
    congrArg (fun p => p.2) hE
  have k := Codes.ite_kron_congr h1 h2 h3 (cellPairPt S) (supportLeg (cellWvB Y) (cellPairPt S) X) (cellMidL Y l)
  exact h.trans k

/-- **The action with the pin moved carries the product of a code** (Lemma 15.17): it lives at the copied
point pair, `R̂` represents `μ₁`, the left leg represents `μ₂` twisted by `Q`, `Q` fixes the code at the copied pair
and the product collapsed to the copied pair is the nested product of the collapsed factors. -/
theorem cellPinAct_carries_of_support {w : List (Fin (Charged.dLetters period))}
    {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (hw : w = keptWord Y (X₁ ⊗ X₂)) (h₁ : cellWireWords Y X₁)
    (h₂ : cellWireWords Y X₂) {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y}
    (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hz : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom)
    (X : Fine.wordTy (YB) ((CBaseY) X₁) → Matrix (Fin q) (Fin q) ℂ)
    (hR : ∀ t a, cellMidR Y r (t, a) = cellWvPinBlock Y (cellPairPt S) t *
      (cellWvPinBlock Y (cellPairPt S) t * (X a * cellWvPinBlock Y (cellPairPt S) t)))
    {H : Type} [Fintype H] [DecidableEq H] (i : Matrix (openedIdx S w) H ℂ)
    (qJ : Matrix (openedIdx S w × H) (H × openedIdx S w) ℂ) (m : Matrix H (H × H) ℂ)
    (μ₁ : Matrix (Fine.wordTy (YB) ((CBaseY) X₁)) (Fine.wordTy (YB) ((CBaseY) X₁) × Fine.wordTy (YB) ((CBaseY) X₁)) ℂ)
    (μ₂ : Matrix (Fine.wordTy (YB) ((CBaseY) X₂)) (Fine.wordTy (YB) ((CBaseY) X₂) × Fine.wordTy (YB) ((CBaseY) X₂)) ℂ)
    (Q : Matrix (Fine.wordTy (YB) ((CBaseY) X₂)) (Fine.wordTy (YB) ((CBaseY) X₂)) ℂ)
    (hRm : ∀ a a', supportLeg (cellWvB Y) (cellPairPt S) X a * supportLeg (cellWvB Y) (cellPairPt S) X a' =
      ∑ c, μ₁ c (a', a) • supportLeg (cellWvB Y) (cellPairPt S) X c)
    (hLt : ∀ b b', ∑ b₁, Q b₁ b • (cellMidL Y l b₁ * cellMidL Y l b') = ∑ d, μ₂ d (b, b') • cellMidL Y l d)
    (hQi : ∀ a b₁ y, ∑ b, Q b₁ b * i ((cellPinProdE Y hw).symm (cellPairPt S, (a, b))) y =
      i ((cellPinProdE Y hw).symm (cellPairPt S, (a, b₁))) y)
    (hκ : ∀ y₁ y₂ c d, ∑ t, ∑ a, (if t = cellPairPt S then (if c = a then (1 : ℂ) else 0) else 0) *
        (∑ g, m g (y₁, y₂) * i ((cellPinProdE Y hw).symm (t, (a, d))) g) =
      ∑ y, ∑ v, ∑ w', ∑ w₁, i ((cellPinProdE Y hw).symm v) y * i ((cellPinProdE Y hw).symm w') y₂ *
        qJ ((cellPinProdE Y hw).symm w₁, y) (y₁, (cellPinProdE Y hw).symm w') *
        ∑ a', ∑ a'', (if v.1 = cellPairPt S then (if a' = v.2.1 then (1 : ℂ) else 0) else 0) *
          (if w₁.1 = cellPairPt S then (if a'' = w₁.2.1 then (1 : ℂ) else 0) else 0) * μ₁ c (a'', a') *
            μ₂ d (v.2.2, w₁.2.2))
    (y₁ y₂ : H) :
    ∑ y, ∑ v, ∑ w', ∑ w₁, (i v y * i w' y₂ * qJ (w₁, y) (y₁, w')) •
        (cellPinAct Y r l (Equiv.cast (congrArg (openedIdx S) hw) v) *
          cellPinAct Y r l (Equiv.cast (congrArg (openedIdx S) hw) w₁)) =
      ∑ w', (∑ g, m g (y₁, y₂) * i w' g) • cellPinAct Y r l (Equiv.cast (congrArg (openedIdx S) hw) w') := by
  refine coordMidAct_of_reindex (cellPinProdE Y hw) i
    (fun x => cellPinAct Y r l (Equiv.cast (congrArg (openedIdx S) hw) x)) qJ m y₁ y₂ ?_
  exact coordMidAct_of_support (fun x' g => i ((cellPinProdE Y hw).symm x') g)
    (fun x' => cellPinAct Y r l (Equiv.cast (congrArg (openedIdx S) hw) ((cellPinProdE Y hw).symm x')))
    (fun p r' => qJ ((cellPinProdE Y hw).symm p.1, p.2) (r'.1, (cellPinProdE Y hw).symm r'.2)) m
    (supportLeg (cellWvB Y) (cellPairPt S) X) (cellMidL Y l) μ₁ μ₂ (cellPairPt S) Q
    (cellPinAct_prodE_of_legSupport Y hw h₁ h₂ hr hl hz X hR) hRm hLt hQi hκ y₁ y₂

/-- **The action of the legs of the chart of the host letters on the wire twin carries the product of a code**
(Lemma 15.17), given the range of the code literal for the passage of the copied point through the second wire
twin and the product collapsed to the copied pair. -/
theorem jHostChartW_carries {w : List (Fin (Charged.dLetters period))}
    (hw : w = keptWord Y ((Y.jRealWord ⊗ Y.jRealWord) ⊗ (Y.jRealWord ⊗ Y.jRealWord)))
    (hχ : Y.jHostChartW.hom ∈ (EActY).actual) (hμ : Y.jHostMulW.hom ∈ (EActY).actual)
    {H : Type} [Fintype H] [DecidableEq H] (i : Matrix (openedIdx S w) H ℂ)
    (qJ : Matrix (openedIdx S w × H) (H × openedIdx S w) ℂ) (m : Matrix H (H × H) ℂ)
    (hQi : ∀ a b₁ y, ∑ b, (cellPtRead Y).passCut (Y.jRealWord ⊗ Y.jRealWord) (cellPairPt S) (cellPairPt S) b₁ b *
        i ((cellPinProdE Y hw).symm (cellPairPt S, (a, b))) y =
      i ((cellPinProdE Y hw).symm (cellPairPt S, (a, b₁))) y)
    (hκ : ∀ y₁ y₂ c d, ∑ t, ∑ a, (if t = cellPairPt S then (if c = a then (1 : ℂ) else 0) else 0) *
        (∑ g, m g (y₁, y₂) * i ((cellPinProdE Y hw).symm (t, (a, d))) g) =
      ∑ y, ∑ v, ∑ w', ∑ w₁, i ((cellPinProdE Y hw).symm v) y * i ((cellPinProdE Y hw).symm w') y₂ *
        qJ ((cellPinProdE Y hw).symm w₁, y) (y₁, (cellPinProdE Y hw).symm w') *
        ∑ a', ∑ a'', (if v.1 = cellPairPt S then (if a' = v.2.1 then (1 : ℂ) else 0) else 0) *
          (if w₁.1 = cellPairPt S then (if a'' = w₁.2.1 then (1 : ℂ) else 0) else 0) * jHostMulRd Y c (a'', a') *
            jHostMulRd Y d (v.2.2, w₁.2.2))
    (y₁ y₂ : H) :
    ∑ y, ∑ v, ∑ w', ∑ w₁, (i v y * i w' y₂ * qJ (w₁, y) (y₁, w')) •
        (cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
            (Equiv.cast (congrArg (openedIdx S) hw) v) *
          cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
            (Equiv.cast (congrArg (openedIdx S) hw) w₁)) =
      ∑ w', (∑ g, m g (y₁, y₂) * i w' g) •
        cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
          (Equiv.cast (congrArg (openedIdx S) hw) w') :=
  cellPinAct_carries_of_support Y hw (jRealWord_pair_wire Y) (jRealWord_pair_wire Y) (cellLegR_actual Y hχ)
    (cellLegL_actual Y hχ) (cellLegL_cut Y Y.jHostChartW) (cellLegRChart Y Y.jHostChartW)
    (cellMidR_legR_jHostChartW Y hχ) i qJ m (jHostMulRd Y) (jHostMulRd Y)
    ((cellPtRead Y).passCut (Y.jRealWord ⊗ Y.jRealWord) (cellPairPt S) (cellPairPt S))
    (fun a a' => jHostChartW_supportLeg_mul Y hχ hμ a' a)
    (fun b b' => jHostChartW_cellMidL_mul_twisted Y hχ hμ b b') hQi hκ y₁ y₂

end RNatCell

end SymPlGH.Evaluation.Odd.Record
