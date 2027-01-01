module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPinnedSquareLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegRSupport
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegUnitR
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinAct
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitPinK3
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Evaluation.Odd.Codes.PinSplitImageLaws
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCrossedRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The pins of the turned action of the centre: outputs at the junction of their pin, inputs moved past the host word
Lemmas 15.17 and 13.19

Lemma 15.17 (the right leg acts on `Sᵛ` at the matching cut), Lemma 15.17 (the pins passing
the host word: the transported index), Lemma 13.19.

The turned action `ℓ` of the centre ends in the position of the cell on `Wᵛ` (`centreTurn_out`), and it absorbs the
position on `Wᵛ` beside the host word on its input (`centreTurn_in`: the leg of the uncut chart absorbs it, and the
passage of the host through `Wᵛ` is natural for it, `hostPass_natural_posR`). Read at the pins, the position at the
pin `t` is the junction block `Q_t = B_(t₀ t)` of the passage of the pins through `Wᵛ` (`pairReadAll_cellPosR_block`),
the blocks of one row of a magic unitary are orthogonal, and the input of `ℓ` at the pin `s` and the coordinate `z` of
the host word is cut by `∑_m B^H_(m s) ⊗ Q_m`. Hence the product of the action at `s` with the action at `t` carries
the block `B^H_(t s)` of the passage of the pins through the host word (`centreTurn_pinSupp`):
`∑ k, c̄((z, t), (s, k)) • (ℓ_(s, k) ℓ_t) = ℓ_(s, z) ℓ_t`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition

variable {P K L W X : Type} [Fintype P] [DecidableEq P] [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
  [Fintype X]

/-- The pin kernel at equal pins of a passage with magic blocks is the conjugate entry of the passage. -/
theorem pinKernel_eq_block {c : Matrix (K × P) (P × K) ℂ} (hc : CheckerboardBlockProjections c)
    (s t : P) (a z : K) : pinKernel c s s t a z = star (c (z, t) (s, a)) := by
  have hh := (hc.hermitian t s).eq
  have hi := hc.rowProduct t s s
  simp only [ite_true] at hi
  have e1 : pinKernel c s s t a z = ((passageBlock c t s)ᴴ * passageBlock c t s) a z := by
    unfold pinKernel
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]
  have e2 : star (c (z, t) (s, a)) = (passageBlock c t s)ᴴ a z := by
    simp only [Matrix.conjTranspose_apply, passageBlock]
  rw [e1, e2, hh, hi]

/-- **A map cut on its input by the pin kernels and the orthogonal junction blocks carries the block of the
passage**: for `Gs` absorbing `∑_m K_(s s m) ⊗ Q_m` on its input at every pin and `Θ` fixed by `Q_t` on its output,
`∑ k, c̄((z, t), (s, k)) • (Gs_(s, k) Θ) = Gs_(s, z) Θ`. -/
theorem sum_pinKernel_block_supp {c : Matrix (K × P) (P × K) ℂ} (hc : CheckerboardBlockProjections c)
    (Q : P → Matrix L L ℂ) (hQ : ∀ m t, Q m * Q t = if m = t then Q t else 0)
    (Gs : Matrix (P × W) (P × (K × L)) ℂ)
    (hin : ∀ s w z y, Gs (s, w) (s, (z, y)) =
      ∑ a, ∑ y', Gs (s, w) (s, (a, y')) * ∑ m, pinKernel c s s m a z * Q m y' y)
    (Θ : Matrix L X ℂ) (t : P) (hout : Q t * Θ = Θ) (s : P) (z : K) :
    ∑ k, star (c (z, t) (s, k)) • ((Matrix.of fun w y => Gs (s, w) (s, (k, y))) * Θ) =
      (Matrix.of fun w y => Gs (s, w) (s, (z, y))) * Θ := by
  have hQΘ : ∀ m, Q m * Θ = if m = t then Θ else 0 := by
    intro m
    rw [← hout, ← Matrix.mul_assoc, hQ m t]
    split_ifs <;> simp
  ext w x
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul]
  have hr : ∑ y, Gs (s, w) (s, (z, y)) * Θ y x =
      ∑ a, pinKernel c s s t a z * ∑ y', Gs (s, w) (s, (a, y')) * Θ y' x := by
    calc ∑ y, Gs (s, w) (s, (z, y)) * Θ y x
        = ∑ y, (∑ a, ∑ y', Gs (s, w) (s, (a, y')) * ∑ m, pinKernel c s s m a z * Q m y' y) * Θ y x := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← hin]
      _ = ∑ a, ∑ y', Gs (s, w) (s, (a, y')) * ∑ m, pinKernel c s s m a z * (Q m * Θ) y' x := by
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ a, pinKernel c s s t a z * ∑ y', Gs (s, w) (s, (a, y')) * Θ y' x := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y' _ => ?_
          simp only [hQΘ]
          rw [Finset.sum_eq_single t]
          · simp only [ite_true]; ring
          · intro m _ hm; simp [hm]
          · intro h; exact absurd (Finset.mem_univ t) h
  rw [hr]
  exact Finset.sum_congr rfl fun k _ => by rw [pinKernel_eq_block hc]

open CategoryTheory in
/-- A chain ending in an idempotent absorbs it once more. -/
theorem comp_idem_absorb {C : Type*} [Category C] {A B₁ B₂ B₃ E : C} (a : A ⟶ B₁) (b : B₁ ⟶ B₂) (c : B₂ ⟶ B₃)
    (d : B₃ ⟶ E) (p : E ⟶ E) (hp : p ≫ p = p) : (a ≫ b ≫ c ≫ d ≫ p) ≫ p = a ≫ b ≫ c ≫ d ≫ p := by
  simp only [Category.assoc, hp]

open CategoryTheory MonoidalCategory in
/-- A map absorbing `q ▷ H` on its input, after a passage natural for `q`, absorbs `H ◁ q`. -/
theorem absorb_in_of_natural {C : Type*} [Category C] [MonoidalCategory C] {H Wv : C} (e : H ⟶ H)
    (pass : H ⊗ Wv ⟶ Wv ⊗ H) (leg : Wv ⊗ H ⟶ Wv) (q : Wv ⟶ Wv) (hnat : (H ◁ q) ≫ pass = pass ≫ (q ▷ H))
    (habs : (q ▷ H) ≫ leg = leg) : (H ◁ q) ≫ (e ▷ Wv) ≫ pass ≫ leg = (e ▷ Wv) ≫ pass ≫ leg := by
  rw [whisker_exchange_assoc, reassoc_of% hnat, habs]

open CategoryTheory MonoidalCategory in
/-- The right action of an idempotent closed arrow is idempotent. -/
theorem ract_conj_idem {C : Type*} [Category C] [MonoidalCategory C] (X : C) (p : 𝟙_ C ⟶ 𝟙_ C) (hp : p ≫ p = p) :
    ((ρ_ X).inv ≫ (X ◁ p) ≫ (ρ_ X).hom) ≫ ((ρ_ X).inv ≫ (X ◁ p) ≫ (ρ_ X).hom) =
      (ρ_ X).inv ≫ (X ◁ p) ≫ (ρ_ X).hom := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hp]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.PosEY Notation.VIY Notation.WY Notation.padIncl_2 Notation.BraidedY
  Notation.HostY Notation.YB Notation.CBaseY Notation.ExtCY_2 Notation.CrossEY Notation.MuCY Notation.padιY Notation.sY
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.EDagY
  Notation.ιP Notation.MP Notation.CentreNY Notation.CentreY Notation.ExtY Notation.PassY Notation.PosLY

/-! ### The position on `Wᵛ` at the two ends of the turned action -/

/-- The position of the cell on `Wᵛ` is idempotent. -/
theorem cellPosR_idem : cellPosR Y ≫ cellPosR Y = cellPosR Y := by
  have hp : cellPosAW Y ≫ cellPosAW Y = cellPosAW Y := InducedCategory.hom_ext (posE_idem Y)
  have e0 : cellPosR Y = (ρ_ (cellWv Y)).inv ≫ (cellWv Y ◁ cellPosAW Y) ≫ (ρ_ (cellWv Y)).hom := rfl
  rw [e0]
  exact Fine.ract_conj_idem (cellWv Y) (cellPosAW Y) hp

/-- **The strand of every vacuum lift is natural for the position of the cell**: it acts equally on both sides of the
letters of the lifts. -/
theorem strand_natural_posAW (p : Bool) : (Chains.StrandPassages.X (PassY) p).Natural (cellPosAW Y) := by
  have h := Detectors.Alpha.liftStrand_natural_of_comm (D := ExtY) (S := (ExtY).side) (side := id)
    (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
    (FixY) (HutY) Y.vacLaw (PosEY) (PosLY) p
  exact h

/-- **The strand of every vacuum lift is natural for the position of the cell on `Wᵛ`.** -/
theorem strand_natural_posR (p : Bool) : (Chains.StrandPassages.X (PassY) p).Natural (cellPosR Y) := by
  have e : cellPosR Y = (ρ_ (cellWv Y)).inv ≫ (cellWv Y ◁ cellPosAW Y) ≫ (ρ_ (cellWv Y)).hom := rfl
  refine (congrArg (fun t => (Chains.StrandPassages.X (PassY) p).Natural t) e).mpr ?_
  exact DetectorPassage.natural_comp (DetectorPassage.natural_rightUnitor_inv _)
    (DetectorPassage.natural_comp (DetectorPassage.natural_whiskerLeft _ (strand_natural_posAW Y p))
      (DetectorPassage.natural_rightUnitor _))

/-- **The passage of the host through `Wᵛ` is natural for the position of the cell on `Wᵛ`**: the passage of the host
is the cable of the strands, each natural for the position. -/
theorem hostPass_natural_posR : (BraidedY).hostDetector.Natural (cellPosR Y) :=
  (BraidedY).hostDetector_natural (strand_natural_posR Y)

set_option maxHeartbeats 1600000 in
/-- **The turned action absorbs the position of the cell on `Wᵛ` beside the host word on its input.** -/
theorem centreTurn_in (e : (HostY).obj ⟶ (HostY).obj) :
    ((HostY).obj ◁ cellPosR Y) ≫ centreTurn Y e = centreTurn Y e := by
  have hnat := hostPass_natural_posR Y
  unfold DetectorPassage.Natural at hnat
  have habs : (cellPosR Y ▷ (HostY).obj) ≫ cellLegR Y (hostChartU Y) = cellLegR Y (hostChartU Y) :=
    Chains.legR_ract_absorb (hostChartU Y) (cellCapWvW Y) (cellPosR Y) (cellPosAW Y) (hostChartU_cut Y)
      (cellPosR Y) (cellPosR_eq_ract Y)
  exact Fine.absorb_in_of_natural e ((BraidedY).hostDetector.pass (cellWv Y)) (cellLegR Y (hostChartU Y))
    (cellPosR Y) hnat habs

set_option maxHeartbeats 1600000 in
/-- **The turned action ends in the position of the cell on `Wᵛ`.** -/
theorem centreTurn_out (e : (HostY).obj ⟶ (HostY).obj) : centreTurn Y e ≫ cellPosR Y = centreTurn Y e := by
  have hl : cellLegR Y (hostChartU Y) ≫ cellPosR Y = cellLegR Y (hostChartU Y) :=
    Fine.comp_idem_absorb (cellWv Y ◁ hostChartU Y) (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv
      (cellCapWvW Y ▷ cellWv Y) (λ_ (cellWv Y)).hom (cellPosR Y) (cellPosR_idem Y)
  change ((e ▷ cellWv Y) ≫ (BraidedY).hostDetector.pass (cellWv Y) ≫ cellLegR Y (hostChartU Y)) ≫ cellPosR Y =
    (e ▷ cellWv Y) ≫ (BraidedY).hostDetector.pass (cellWv Y) ≫ cellLegR Y (hostChartU Y)
  exact (Category.assoc _ _ _).trans (congrArg ((e ▷ cellWv Y) ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg ((BraidedY).hostDetector.pass (cellWv Y) ≫ ·) hl)))

/-! ### Read at the pins -/

/-- **The position of the cell on `Wᵛ` at the pin `t` reads as the junction block `B_(t₀ t)`.** -/
theorem pairReadAll_cellPosR_block (t : oneSlotPt S) (y y' : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) :
    pairReadAll Y (cellPosR Y) (t, y) (t, y') =
      passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) t y y' :=
  (pairReadAll_cellPosR Y t t y y').trans
    (congrFun (congrFun (Codes.pinKernel_eq_passageBlock (cellPairPassMat_magic Y (cellWv Y)) t (cellPairPt S)) y) y')

set_option maxHeartbeats 1600000 in
/-- **The turned action read at a pin ends in the junction block of its pin**: `Q_p ℓ_p = ℓ_p`,
`Q_p = B_(t₀ p)`. -/
theorem centreTurn_read_out {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) (p : oneSlotPt S)
    (y' : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) (u : Fine.wordTy (YB) ((CBaseY) ((HostY).obj ⊗ cellWv Y))) :
    ∑ y₁, passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) p y' y₁ *
        pairReadAll Y (centreTurn Y e) (p, y₁) (p, u) = pairReadAll Y (centreTurn Y e) (p, y') (p, u) := by
  have hℓ := centreTurn_actual Y he
  have hP := cellPosR_actual Y
  have hc := (congrArg (pairReadAll Y) (centreTurn_out Y e)).symm.trans (pairReadAll_comp Y hℓ hP)
  have h1 := (congrFun (congrFun hc (p, y')) (p, u)).trans
    (Fine.mul_apply_pinDiag _ _ (pairReadAll_pinDiag' Y hP) p p y' u)
  exact (Finset.sum_congr rfl fun y₁ _ => by rw [pairReadAll_cellPosR_block]).trans h1.symm

set_option maxHeartbeats 1600000 in
/-- **The turned action absorbs the passage of the position beside the host word, read at the pins**:
`ℓ · ltensorMat c Q = ℓ`, on the split coordinates of `H ⊗ Wᵛ`. -/
theorem centreTurn_absorb_read {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) :
    ((pairReadAll Y (centreTurn Y e)).submatrix id
        (Prod.map id (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm)) * Fine.ltensorMat (cellPairPassMat Y
        (HostY).obj) (pairReadAll Y (cellPosR Y)) =
      (pairReadAll Y (centreTurn Y e)).submatrix id (Prod.map id (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm) := by
  have hℓ := centreTurn_actual Y he
  have hWv : cellWireWords Y (cellWv Y) := rfl
  have hP := cellPosR_actual Y
  have hId : (𝟙 (HostY).obj : (HostY).obj ⟶ (HostY).obj).hom ∈ (EActY).actual :=
    (EActY).id_mem (Detectors.Alpha.aread (LObjY) (HostY).obj)
  have hA := (pairReadAll_whiskerLeft_comp_lift Y hP (Wm := centreTurn Y e) hℓ).trans
    (congrArg (fun f => (pairReadAll Y f).submatrix id (Prod.map id (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm))
      (centreTurn_in Y e))
  have hB := pairReadAll_mul_rtensor_id_lift Y hWv hℓ
  have hcomm := Fine.rtensorMat_mul_ltensorMat_comm (cellPairPassMat Y (HostY).obj) (pairReadAll Y (cellPosR Y))
    (pairReadAll Y (𝟙 (HostY).obj)) (pairReadAll_pinDiag' Y hP) (pairReadAll_pinDiag' Y hId)
    (pairReadAll_pinKernel_comm Y hId)
  exact Fine.mul_eq_of_absorb _ _ _ _ _ hB hcomm hA

set_option maxHeartbeats 1600000 in
/-- **The input of the turned action at a pin is cut by the passage of the position beside the host word**:
`ℓ_s(w | z, y) = Σ_(a, y') ℓ_s(w | a, y') Σ_m K_(s s m)(a, z) Q_m(y', y)`. -/
theorem centreTurn_read_in {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) (s' : oneSlotPt S)
    (w : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) (z' : Fine.wordTy (YB) ((CBaseY) (HostY).obj))
    (y : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) :
    ((pairReadAll Y (centreTurn Y e)).submatrix id
        (Prod.map id (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm)) (s', w) (s', (z', y)) =
      ∑ a, ∑ y', ((pairReadAll Y (centreTurn Y e)).submatrix id
          (Prod.map id (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm)) (s', w) (s', (a, y')) *
          ∑ m, pinKernel (cellPairPassMat Y (HostY).obj) s' s' m a z' *
            passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) m y' y := by
  have hℓ := centreTurn_actual Y he
  have hP := cellPosR_actual Y
  have h1 := (Fine.mul_apply_pinDiag ((pairReadAll Y (centreTurn Y e)).submatrix id
      (Prod.map id (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm))
    (Fine.ltensorMat (cellPairPassMat Y (HostY).obj) (pairReadAll Y (cellPosR Y)))
    (fun p p' a b h => pairReadAll_pinDiag' Y hℓ p p' a _ h) s' s' w (z', y)).symm.trans
    (congrFun (congrFun (centreTurn_absorb_read Y he) (s', w)) (s', (z', y)))
  have h1' := (Fintype.sum_prod_type _).symm.trans h1
  refine h1'.symm.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y' _ => ?_)
  exact congrArg (((pairReadAll Y (centreTurn Y e)).submatrix id
      (Prod.map id (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm)) (s', w) (s', (a, y')) * ·)
    ((Fine.ltensorMat_apply_pinDiag (cellPairPassMat Y (HostY).obj) (pairReadAll Y (cellPosR Y))
      (pairReadAll_pinDiag' Y hP) s' s' a z' y' y).trans (Finset.sum_congr rfl fun m _ =>
        congrArg (pinKernel (cellPairPassMat Y (HostY).obj) s' s' m a z' * ·) (pairReadAll_cellPosR_block Y m y' y)))

set_option maxHeartbeats 1600000 in
/-- **The product of the turned action at the pin `s` with the action at the pin `t` carries the block of the passage
of the pins through the host word** (Lemma 15.17): `∑ k, c̄((z, t), (s, k)) • (ℓ_(s, k) ℓ_t) = ℓ_(s, z) ℓ_t`
for `ℓ = centreTurn e`, `e` actual. -/
theorem centreTurn_pinSupp {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) (s t : oneSlotPt S)
    (z : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) :
    ∑ k, star (cellPairPassMat Y (HostY).obj (z, t) (s, k)) •
        ((Matrix.of fun w y' => pairReadAll Y (centreTurn Y e) (s, w)
            (s, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (k, y'))) *
          Matrix.of fun y' y => pairReadAll Y (centreTurn Y e) (t, y') (t, y) :
            Matrix (Fine.wordTy (YB) ((CBaseY) (cellWv Y))) (Fine.wordTy (YB) ((CBaseY) ((HostY).obj ⊗ cellWv Y)))
              ℂ) =
      (Matrix.of fun w y' => pairReadAll Y (centreTurn Y e) (s, w)
          (s, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (z, y'))) *
        Matrix.of fun y' y => pairReadAll Y (centreTurn Y e) (t, y') (t, y) := by
  have hout : (passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) t *
      Matrix.of fun y' y => pairReadAll Y (centreTurn Y e) (t, y') (t, y)) =
      Matrix.of fun y' y => pairReadAll Y (centreTurn Y e) (t, y') (t, y) := by
    ext y' y
    exact centreTurn_read_out Y he t y' y
  have hQ : ∀ m t', passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) m *
      passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) t' =
        if m = t' then passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) t' else 0 := by
    intro m t'
    rw [(cellPairPassMat_magic Y (cellWv Y)).rowProduct]
    split_ifs with h
    · rw [h]
    · rfl
  exact Fine.sum_pinKernel_block_supp (cellPairPassMat_magic Y (HostY).obj)
    (fun m => passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) m) hQ _ (centreTurn_read_in Y he) _ t hout
    s z

set_option maxHeartbeats 1600000 in
/-- **The turned action of the coordinates at the pin `p` ends in the junction block of `p`**:
`B_(t₀ p) A_(p, v) = A_(p, v)` on `Fin q`. -/
theorem centreTurnAct_out {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) (κ : ℂ)
    (p : oneSlotPt S) (v : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (HostY).obj)) :
    cellWvPinBlock Y (cellPairPt S) p * centreTurnAct Y κ e (p, v) = centreTurnAct Y κ e (p, v) := by
  ext y' y
  delta centreTurnAct Codes.pinReadAct
  simp only [Matrix.mul_apply]
  have h := centreTurn_read_out Y he p ((cellWireLetterEquiv Y true).symm y')
    ((cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (cellKeptEquiv Y (HostY).obj v,
      (cellWireLetterEquiv Y true).symm y))
  have h2 := (Equiv.sum_comp (cellWireLetterEquiv Y true).symm (fun y₁ =>
    passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) p ((cellWireLetterEquiv Y true).symm y') y₁ *
      pairReadAll Y (centreTurn Y e) (p, y₁) (p, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm
        (cellKeptEquiv Y (HostY).obj v, (cellWireLetterEquiv Y true).symm y)))).trans h
  exact (Finset.sum_congr rfl fun j _ => by beta_reduce; rw [cellWvPinBlock, Matrix.submatrix_apply]; ring).trans
    ((Finset.mul_sum _ _ _).symm.trans (congrArg (κ * ·) h2))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
