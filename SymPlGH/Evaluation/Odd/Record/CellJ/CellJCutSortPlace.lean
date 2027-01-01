module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPlaceGram
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSourcesBridges
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActDef
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagLiteral
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMulPinPass
public import SymPlGH.Evaluation.Odd.Record.CompJCellHalfSquare
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPinUnit
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPairMid
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPassB2
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsB2
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutPair3Keep
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutCompInputs
public import SymPlGH.Evaluation.Odd.Record.CompJCoordGram
public import SymPlGH.Evaluation.Odd.Codes.CoordMidCopyBasis
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The action by places of the comparison code on the cut range, by the scaled legs of the chart (Lemma 15.17)

Lemma 15.17 (the product: the first pair passes the first letter of the second;
the unit `ι ⊗ ι`), Lemma 15.17 (`v v^* = n I`), Lemma 15.17 (the two legs act on the pair in the middle; the point acts
by the orthogonal averaging projection), Lemma 15.17.

* `coordAct_mul_smul`, `coordAct_halfSquare_smul`: the product and the half square of an action of coordinates
  scaled by `s`, from those of the action with the passage scaled by `s` (product) or unchanged (half square);
* `jCutPlace_scale_norm`: the scale `s = n^(-1/2) d_B k² c_S⁻²` satisfies `s s̄ c_S⁴ n (k⁻² d_B⁻¹)² = 1`;
* `RNatCell.jCutSort_placeAction_at`: **at the comparison code on the cut range of an end-cut map `D` of either fused
  letter, the action by the legs of the chart of the host letters scaled by `s` is an action by places**: the
  coordinates and the points of the opened code are those of the code on the cut range; the product comes from the
  form of the product at the copied pair (`mulW_jWord_pinForm`) with the passage restricting at the copied pin, the
  half square from the cut squares of the right leg, the unit law of the scaled action, the code COPY in a unitary, and
  the coisometry from the partial trace of the cut range read from the end cut of a fine cut (`JCutLawFacts`);
* `RNatCell.jCutSort_scaledPlaceActions_of_first`, `RNatCell.jCutSort_scaledPlaceActions`: both fused letters, in the
  form `JScaledPlaceActionsAt`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Generic

variable {X H Z : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H] [Fintype Z] [DecidableEq Z]

/-- **The product of a scaled action of coordinates** (Lemma 15.17): if the action `A` carries the product
through the passage `s q`, then `s A` carries it through `q`. -/
theorem coordAct_mul_smul (i : Matrix X H ℂ) (m : Matrix H (H × H) ℂ) (A : X → Matrix Z Z ℂ)
    (qJ : Matrix (X × H) (H × X) ℂ) (s : ℂ)
    (h : ∀ y₁ y₂, ∑ y, ∑ v, ∑ w, ∑ w₁, (i v y * i w y₂ * (s • qJ) (w₁, y) (y₁, w)) • (A v * A w₁) =
      ∑ w', (∑ g, m g (y₁, y₂) * i w' g) • A w') (y₁ y₂ : H) :
    ∑ y, ∑ v, ∑ w, ∑ w₁, (i v y * i w y₂ * qJ (w₁, y) (y₁, w)) • ((s • A v) * (s • A w₁)) =
      ∑ w', (∑ g, m g (y₁, y₂) * i w' g) • (s • A w') := by
  have e1 : ∀ y v w w₁, (i v y * i w y₂ * qJ (w₁, y) (y₁, w)) • ((s • A v) * (s • A w₁)) =
      s • ((i v y * i w y₂ * (s • qJ) (w₁, y) (y₁, w)) • (A v * A w₁)) := fun y v w w₁ => by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    ring
  have e2 : ∀ w', (∑ g, m g (y₁, y₂) * i w' g) • (s • A w') = s • ((∑ g, m g (y₁, y₂) * i w' g) • A w') :=
    fun w' => smul_comm _ _ _
  simp only [e1, e2, ← Finset.smul_sum]
  exact congrArg (s • ·) (h y₁ y₂)

/-- **The half square of a scaled action of coordinates** (Lemma 15.17). -/
theorem coordAct_halfSquare_smul {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (B : H → H → Matrix Y₁ Y₁ ℂ) (A : X → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (qJ : Matrix (X × H) (H × X) ℂ) (s : ℂ)
    (h : ∀ y k w, (B y k ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * A w =
      ∑ y₂, ∑ w₁, qJ (w₁, y) (y₂, w) • (A w₁ * (B y₂ k ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)))) (y k : H) (w : X) :
    (B y k ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * (s • A w) =
      ∑ y₂, ∑ w₁, qJ (w₁, y) (y₂, w) • ((s • A w₁) * (B y₂ k ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) := by
  rw [Matrix.mul_smul, h y k w, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  rw [Matrix.smul_mul, smul_comm]

/-- **The scale of the action by places of the comparison code on the cut range** (Lemma 15.17): for real `k`, `c`,
`s = n^(-1/2) d_B k² c⁻²` satisfies `s s̄ c⁴ n (k⁻² d_B⁻¹)² = 1`. -/
theorem jCutPlace_scale_norm (n : ℕ) (hn : 0 < n) (dB : ℝ) (hd : dB ≠ 0) (k c : ℂ) (hk : k ≠ 0) (hc : c ≠ 0)
    (hks : star k = k) (hcs : star c = c) :
    ((((Real.sqrt n : ℝ) : ℂ))⁻¹ * ((dB : ℂ) * k ^ 2) * (c * c)⁻¹) *
        star ((((Real.sqrt n : ℝ) : ℂ))⁻¹ * ((dB : ℂ) * k ^ 2) * (c * c)⁻¹) *
      (c * c * ((n : ℂ) * (k⁻¹ ^ 2 * (dB : ℂ)⁻¹) ^ 2) * (c * c)) = 1 := by
  have hst : star ((((Real.sqrt n : ℝ) : ℂ))⁻¹ * ((dB : ℂ) * k ^ 2) * (c * c)⁻¹) =
      (((Real.sqrt n : ℝ) : ℂ))⁻¹ * ((dB : ℂ) * k ^ 2) * (c * c)⁻¹ := by
    simp only [star_mul', star_inv₀, star_pow, hks, hcs, Complex.star_def, Complex.conj_ofReal]
  rw [hst]
  have hsq : (((Real.sqrt n : ℝ) : ℂ)) ^ 2 = (n : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp
  have hs0 : (((Real.sqrt n : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hd0 : (dB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
  rw [← hsq]
  field_simp

/-- **An action by places conjugated by a unitary is an action by places** (Lemma 13.19). -/
theorem placeAction_conj {K : FrobCode} {Y : Type} [Fintype Y] [DecidableEq Y] {ρ ρ' : Matrix Y (K.H × Y) ℂ}
    (U : Matrix Y Y ℂ) (hU : U * Uᴴ = 1) (hρ : ∀ h, placeSlice ρ' h = Uᴴ * placeSlice ρ h * U)
    (H : K.PlaceAction ρ) : K.PlaceAction ρ' := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have hsum : ∀ (f : K.H → ℂ), Uᴴ * (∑ g, f g • placeSlice ρ g) * U = ∑ g, f g • placeSlice ρ' g := fun f => by
    simp only [hρ, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨fun h h' => ?_, ?_, fun h => ?_⟩
  · rw [hρ, hρ, ← hsum, ← H.mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU, Matrix.one_mul]
  · rw [← hsum, H.unit, Matrix.mul_one, hU']
  · rw [hρ, ← hsum, ← H.dagger, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]

/-- **A passed partition of actions conjugated by `U ⊗ V` through a passage conjugated by `U`** is the conjugate. -/
theorem refPassedPartition_conj {Y₁ Y₂ Λ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    [Fintype Λ] (S₀ S₁ : Matrix (Y₁ × H) (H × Y₁) ℂ) (U : Matrix Y₁ Y₁ ℂ) (V : Matrix Y₂ Y₂ ℂ) (hU : U * Uᴴ = 1)
    (hS : ∀ y x, passageBlock S₁ y x = Uᴴ * passageBlock S₀ y x * U) (ι : Λ → H)
    (Q : Λ → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (x : H) :
    refPassedPartition S₁ ι (fun l => (U ⊗ₖ V)ᴴ * Q l * (U ⊗ₖ V)) x =
      (U ⊗ₖ V)ᴴ * refPassedPartition S₀ ι Q x * (U ⊗ₖ V) := by
  unfold refPassedPartition
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : (U ⊗ₖ V) * (passageBlock S₁ (ι l) x ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) =
      (passageBlock S₀ (ι l) x ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * (U ⊗ₖ V) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hS, Matrix.mul_one, Matrix.one_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [Matrix.mul_assoc ((U ⊗ₖ V)ᴴ * Q l), e]
  simp only [Matrix.mul_assoc]

/-- **The product of an action of coordinates depends on the passage only through its contractions against the
isometry on both code indices**: if for all coordinates `v, w₁` the contractions of `qA` and `qS` agree after
`A v * A w₁`, the product with `qA` gives that with `qS`. -/
theorem coordAct_mul_congr_two (i : Matrix X H ℂ) (m : Matrix H (H × H) ℂ) (A : X → Matrix Z Z ℂ)
    (qA qS : Matrix (X × H) (H × X) ℂ)
    (hq : ∀ v w₁ y₁ y₂, ∑ y, (i v y * ∑ w, i w y₂ * qA (w₁, y) (y₁, w)) • (A v * A w₁) =
      ∑ y, (i v y * ∑ w, i w y₂ * qS (w₁, y) (y₁, w)) • (A v * A w₁))
    (h : ∀ y₁ y₂, ∑ y, ∑ v, ∑ w, ∑ w₁, (i v y * i w y₂ * qA (w₁, y) (y₁, w)) • (A v * A w₁) =
      ∑ w', (∑ g, m g (y₁, y₂) * i w' g) • A w') (y₁ y₂ : H) :
    ∑ y, ∑ v, ∑ w, ∑ w₁, (i v y * i w y₂ * qS (w₁, y) (y₁, w)) • (A v * A w₁) =
      ∑ w', (∑ g, m g (y₁, y₂) * i w' g) • A w' := by
  have e : ∀ q : Matrix (X × H) (H × X) ℂ, ∑ y, ∑ v, ∑ w, ∑ w₁, (i v y * i w y₂ * q (w₁, y) (y₁, w)) • (A v * A w₁) =
      ∑ v, ∑ w₁, ∑ y, (i v y * ∑ w, i w y₂ * q (w₁, y) (y₁, w)) • (A v * A w₁) := fun q => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    conv_lhs =>
      arg 2
      ext y
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_assoc]
  rw [e qS, ← h y₁ y₂, e qA]
  simp only [hq]

/-- **The contracted passages agree on the support of the action, on both code indices**: if the action vanishes
off a set of coordinates and on it the contractions of `qA` and `s qS` against the isometry on both code indices
agree, then those of `s⁻¹ qA` and `qS` agree after the action. -/
theorem contract_congr_two_of_supp (i : Matrix X H ℂ) (A : X → Matrix Z Z ℂ) (qA qS : Matrix (X × H) (H × X) ℂ)
    (s : ℂ) (hs : s ≠ 0) (pin : X → Prop) (hsupp : ∀ w₁, ¬ pin w₁ → A w₁ = 0)
    (hb : ∀ v w₁, pin v → pin w₁ → ∀ y₁ y₂, ∑ y, i v y * ∑ w, i w y₂ * qA (w₁, y) (y₁, w) =
      ∑ y, i v y * ∑ w, i w y₂ * (s • qS) (w₁, y) (y₁, w))
    (v w₁ : X) (y₁ y₂ : H) :
    ∑ y, (i v y * ∑ w, i w y₂ * (s⁻¹ • qA) (w₁, y) (y₁, w)) • (A v * A w₁) =
      ∑ y, (i v y * ∑ w, i w y₂ * qS (w₁, y) (y₁, w)) • (A v * A w₁) := by
  by_cases hv : pin v
  · by_cases hw : pin w₁
    · rw [← Finset.sum_smul, ← Finset.sum_smul]
      refine congrArg (fun t => t • _) ?_
      have e := hb v w₁ hv hw y₁ y₂
      simp only [Matrix.smul_apply, smul_eq_mul] at e ⊢
      have e1 : ∀ y, i v y * ∑ w, i w y₂ * (s⁻¹ * qA (w₁, y) (y₁, w)) =
          s⁻¹ * (i v y * ∑ w, i w y₂ * qA (w₁, y) (y₁, w)) := fun y => by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
      have e2 : ∀ y, i v y * ∑ w, i w y₂ * (s * qS (w₁, y) (y₁, w)) =
          s * (i v y * ∑ w, i w y₂ * qS (w₁, y) (y₁, w)) := fun y => by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
      simp only [e1, e2, ← Finset.mul_sum] at e ⊢
      rw [e, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    · simp only [hsupp w₁ hw, Matrix.mul_zero, smul_zero]
  · simp only [hsupp v hv, Matrix.zero_mul, smul_zero]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF Notation.CERY_kY Notation.HvY Notation.JCabY
  Notation.JCRY Notation.JCMY SymPlGH.Evaluation.Odd.Record.Notation.dBY Notation.CoY Notation.Pair3Y Notation.RawY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (hE : Y.JCutWireNat Dm) (hper : 2 < period)

/-- **The scale of the action of the comparison code on the cut range by the legs**: `s = jScale n · c_S⁻²`. -/
abbrev jCutPlaceScale : ℂ := Y.jScale n * ((cSY) ^ 2)⁻¹

/-- The place scale on the cut range is nonzero. -/
theorem jCutPlaceScale_ne (hn : 0 < n) : Y.jCutPlaceScale n ≠ 0 :=
  mul_ne_zero (Y.jScale_ne hn) (inv_ne_zero (by rw [sq]; exact chartScale_sq_ne_zero Y))

/-- The normalisation of the scale against the coisometry constant of the cut range. -/
theorem jCutPlaceScale_norm (hn : 0 < n) :
    Y.jCutPlaceScale n * star (Y.jCutPlaceScale n) *
      ((cSY) * (cSY) * ((n : ℂ) * ((kY)⁻¹ ^ 2 * (((dBY) : ℝ) : ℂ)⁻¹) ^ 2) * ((cSY) * (cSY))) = 1 := by
  have hc : (cSY) ≠ 0 := fun h0 => chartScale_sq_ne_zero Y (by rw [h0, zero_mul])
  have hk : (kY) ≠ 0 := by
    intro h0
    have e := Y.jScale_ne hn
    unfold jScale at e
    rw [h0] at e
    simp at e
  have hd : ((dBY) : ℝ) ≠ 0 := by
    intro h0
    have e := Y.jScale_ne hn
    unfold jScale at e
    rw [h0] at e
    simp at e
  have hks : star (kY) = (kY) := by
    simp only [cellJk, RangeClosure.k, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hcs : star (cSY) = (cSY) := by
    simp only [hadamardClassScale, chartUnitScale, star_mul', Complex.star_def, Complex.conj_ofReal,
      map_natCast]
  have e := jCutPlace_scale_norm n hn _ hd _ _ hk hc hks hcs
  unfold jCutPlaceScale
  rw [sq]
  exact e

open scoped Notation.RgY Notation.DtC_KC

/-- **The action of both comparison codes on the cut range by the scaled legs of the chart is an action by places**
(Lemma 15.17), in the form `JScaledPlaceActionsAt` at the scale `s = jScale n · c_S⁻²`: at the first fused
letter it is the action on the first letter of the pair (`jCutSort_placeAction_at`); at the second it is that action
read along the unitaries of the source (`openedActOne`), whose pair carrier is the first one conjugated by them. -/
theorem jCutSort_scaledPlaceActions_of_first (L : CrossLaws (DtC))
    (hw : ∀ j, ((DtC) (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW)))
    (hV : ∀ t m, ((DtC) t).passV m = restrictProbePassage (srcMat D m) (((DtC) t).passW m))
    (h0 : ∀ i : Fin 2, ((openedNewCodes (DtC) L).family.code (Sum.inr (RNatSort.comp i))).PlaceAction
      ((openedCodeOpening (DtC) L (RNatSort.comp i)).pointAction 0 (fun w => Y.jCutPlaceScale n •
        cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
          (Equiv.cast (congrArg (openedIdx S) (hw i)) w)))) :
    ∀ j, ((openedNewCodes (DtC) L).family.code (Sum.inr (RNatSort.comp j))).PlaceAction
      (openedPointAction (DtC) L (fun j x => Y.jCutPlaceScale n • Y.cellLegsAct (DtC) Y.jHostChartW hw j x) j) := by
  intro j
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj with rfl | rfl
  · have hact : (fun x : openedIdx S ((DtC) (RNatSort.comp 0)).word =>
        Y.jCutPlaceScale n • Y.cellLegsAct (DtC) Y.jHostChartW hw 0 x) = fun w =>
        Y.jCutPlaceScale n • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
          (Equiv.cast (congrArg (openedIdx S) (hw 0)) w) :=
      funext fun x => congrArg (Y.jCutPlaceScale n • ·) (ite_eq_left_of_eq_true _ _ (eq_self _))
    change ((openedNewCodes (DtC) L).family.code (Sum.inr (RNatSort.comp 0))).PlaceAction
      ((openedCodeOpening (DtC) L (RNatSort.comp 0)).pointAction 0
        (fun x => Y.jCutPlaceScale n • Y.cellLegsAct (DtC) Y.jHostChartW hw 0 x))
    rw [hact]
    exact h0 0
  · have hP := pairOneSrc_unitary (period := period) Y.M
    have hact : (fun x : openedIdx S ((DtC) (RNatSort.comp 1)).word =>
        Y.jCutPlaceScale n • Y.cellLegsAct (DtC) Y.jHostChartW hw 1 x) = fun w =>
        (pairOneSrc (period := period) D)ᴴ * (Y.jCutPlaceScale n • cellPinAct Y (cellLegR Y Y.jHostChartW)
          (cellLegL Y Y.jHostChartW) (Equiv.cast (congrArg (openedIdx S) (hw 1)) w)) *
            pairOneSrc (period := period) D := by
      funext x
      have e : Y.cellLegsAct (DtC) Y.jHostChartW hw 1 x = (pairOneSrc (period := period) D)ᴴ *
          cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
            (Equiv.cast (congrArg (openedIdx S) (hw 1)) x) * pairOneSrc (period := period) D :=
        ite_eq_right_of_eq_false _ _ (eq_false (by decide))
      refine (congrArg (Y.jCutPlaceScale n • ·) e).trans ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    have hmid : ∀ y, middleAction (openedCodeOpening (DtC) L (RNatSort.comp 1)).emb (fun w =>
        (pairOneSrc (period := period) D)ᴴ * (Y.jCutPlaceScale n • cellPinAct Y (cellLegR Y Y.jHostChartW)
          (cellLegL Y Y.jHostChartW) (Equiv.cast (congrArg (openedIdx S) (hw 1)) w)) *
            pairOneSrc (period := period) D) y =
        (pairOneSrc (period := period) D)ᴴ * middleAction (openedCodeOpening (DtC) L (RNatSort.comp 1)).emb
          (fun w => Y.jCutPlaceScale n • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
            (Equiv.cast (congrArg (openedIdx S) (hw 1)) w)) y * pairOneSrc (period := period) D := fun y => by
      unfold middleAction
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine placeAction_conj (pairOneSrc (period := period) D) hP (fun k => ?_) (h0 1)
    change refPassedPartition ((pairFirstCarrier period (openedNewCodes (DtC) L).V' (openedNewCodes (DtC) L).W' 1).pass
        (Sum.inr (RNatSort.comp 1))) id (middleAction (openedCodeOpening (DtC) L (RNatSort.comp 1)).emb
          (fun x => Y.jCutPlaceScale n • Y.cellLegsAct (DtC) Y.jHostChartW hw 1 x)) k = _
    rw [hact, funext hmid]
    exact refPassedPartition_conj _ _ _ _ (srcMat_unitary Y.M _) (fun y x => pairOneFirst_block L Y.M hV _ y x) id
      _ k

end RNatCell

end SymPlGH.Evaluation.Odd.Record
