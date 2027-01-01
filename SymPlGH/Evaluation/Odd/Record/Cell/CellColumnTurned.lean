module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnColumn
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnPinRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSideHostTurn
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRightRecord
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinLeftUnitor
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitPinK3
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPtReadBase
public import SymPlGH.Evaluation.Odd.Record.StateActPinned
public import SymPlGH.Evaluation.Odd.Codes.OpenedLeftAction
public import SymPlGH.Evaluation.Odd.Codes.PinnedColumnTurned
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedScale
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockRoot
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostDBPos
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnPinScalar
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned column of the centre is the scaled turned action of its range vector (Lemma 15.17)

Lemma 15.17 (the centre point acts on the pair word by the host product), Lemma 15.17.

* `RNatCell.pairReadAll_cellSideRU_apply`: the left action `cellSideRU` of the host on `d = Wᵛ ⊗ 𝟙`, read at the pins
  with the columns split into host and letter, is `c_S` times the turned host action `hostTurn` read the same way: the
  unitors of `Wᵛ` and of `H Wᵛ` and the inverse associator read as reindexings (`cellSideRU_eq_hostTurn`).
* `RNatCell.cellQv_eq_turnCol`: **the pinned column `Q_(h, s) = P_s (ζ_(s, h) ⊗ 1)` of the centre, `P_s` the pinned
  reading of `cellSideRU` and `ζ_(s, h)` the column `h` of the range of the code, is `c_S a⁻¹` times the combination
  `Σ_v embR((s, v), h) A_(s, v)` of the turned actions `A = centreTurnAct a e`**, renumbered on the letter
  (`centreTurnAct_column`: the centre projection drops out on its range).
* `RNatCell.cellQv_colScalar`, `RNatCell.cellQv_colScalar_pin`: the premise `M A P = s (A P)` of the left column
  reading for `M = ξ Q_(h, s)` (`Codes.colScalar_of_scaled`), from the combination acting on `A P` by `s₀`, or from the
  pin scalars `A_x = c_x Q_(x.1)` of the turned action and `Q_s A P = A P`.
* `RNatCell.cellTurned_root_scale`: the scale identity `ξ · √d_B · c_S² = a` of the turned scale `ξ`, the root
  `√d_B` and the scale `a = √d_B k_t k_f` of the product of the code of the centre (`c_S² = q / (n m)`, `cS_sq`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Even.Record
open scoped Kronecker

section Generic

/-- A scaled conjugate by the right unitor of `Wᵛ`, with the unitor beside `H` written through the inverse
associator and the right unitor of `H Wᵛ`. -/
theorem side_assoc_form {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] {H Wv : 𝒞}
    (S : H ⊗ (Wv ⊗ 𝟙_ 𝒞) ⟶ Wv ⊗ 𝟙_ 𝒞) (T : H ⊗ Wv ⟶ Wv) (c : ℂ)
    (h : S = c • ((H ◁ (ρ_ Wv).hom) ≫ T ≫ (ρ_ Wv).inv)) :
    S = c • ((α_ H Wv (𝟙_ 𝒞)).inv ≫ (ρ_ (H ⊗ Wv)).hom ≫ T ≫ (ρ_ Wv).inv) := by
  rw [h]
  simp only [MonoidalCategory.rightUnitor_tensor_hom, Category.assoc, Iso.inv_hom_id_assoc]

end Generic

namespace RNatCell

open scoped Notation.cSY Notation.HostY Notation.LObjY Notation.AlphY Notation.EActY Notation.YB Notation.CBaseY
  Notation.HB Notation.wT Notation.Eb Notation.Rb_2 Notation.cw Notation.dW_3 Notation.PbS Notation.QvK Notation.eWv

section Side

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

variable (hcup : cupWire Y ∈ (EActY).actual)

set_option maxHeartbeats 3200000 in
include hcup in
/-- **The left action of the host on `d`, read with the columns split, is `c_S` times the turned host action**
(Lemma 15.17): `cellSideRU (p, y') (p', (a, b)) = c_S hostTurn (p, y') (p', (a, b))`. -/
theorem pairReadAll_cellSideRU_apply (p p' : oneSlotPt S) (y' : Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
    (a : Fine.wordTy (YB) ((CBaseY) (HB))) (b : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) :
    pairReadAll Y (cellSideRU Y) (p, y') (p', (cellAppendEquiv Y (HB) (wT)).symm (a, b)) =
      (cSY) * pairReadAll Y (hostTurn Y) (p, y') (p', (cellAppendEquiv Y (HB) (cellWv Y)).symm (a, b)) := by
  have hT := hostTurn_actual Y
  have hri : (ρ_ (cellWv Y)).inv.hom ∈ (EActY).actual :=
    ActualClass.rightUnitor_inv_mem (act := EActY) (Detectors.Alpha.aread (LObjY) (cellWv Y))
  have hrh : (ρ_ ((HB) ⊗ cellWv Y)).hom.hom ∈ (EActY).actual :=
    (EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) ((HB) ⊗ cellWv Y))
  have h2 : (hostTurn Y ≫ (ρ_ (cellWv Y)).inv).hom ∈ (EActY).actual := (EActY).comp_mem hT hri
  have h1 : ((ρ_ ((HB) ⊗ cellWv Y)).hom ≫ hostTurn Y ≫ (ρ_ (cellWv Y)).inv).hom ∈ (EActY).actual :=
    (EActY).comp_mem hrh h2
  have hG0 : ((α_ (HB) (cellWv Y) (𝟙_ _)).inv ≫ (ρ_ ((HB) ⊗ cellWv Y)).hom ≫
      hostTurn Y ≫ (ρ_ (cellWv Y)).inv).hom ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY)
      (Detectors.Alpha.aread (LObjY) (HB)) (Detectors.Alpha.aread (LObjY) (cellWv Y))
      (Detectors.Alpha.aread (LObjY) (𝟙_ _))) h1
  have hG : cellSideRU Y = (cSY) • ((α_ (HB) (cellWv Y) (𝟙_ _)).inv ≫ (ρ_ ((HB) ⊗ cellWv Y)).hom ≫
      hostTurn Y ≫ (ρ_ (cellWv Y)).inv) := by
    set_option synthInstance.maxHeartbeats 400000 in
    exact side_assoc_form (cellSideRU Y) (hostTurn Y) (cSY) (cellSideRU_eq_hostTurn Y hcup)
  have hcg : ((cSY) • ((α_ (HB) (cellWv Y) (𝟙_ _)).inv ≫ (ρ_ ((HB) ⊗ cellWv Y)).hom ≫
      hostTurn Y ≫ (ρ_ (cellWv Y)).inv)).hom ∈ (EActY).actual := hG ▸ cellSideRU_actual Y hcup
  have e1 := congrArg (fun M => M (p, y') (p', (cellAppendEquiv Y (HB) (wT)).symm (a, b)))
    (congrArg (pairReadAll Y) hG)
  refine e1.trans ((pairReadAll_smul Y hG0 hcg _ _).trans (congrArg ((cSY) * ·) ?_))
  have m1 := pairReadAll_associator_inv_comp Y h1
  have m2 := pairReadAll_rightUnitor_hom_comp Y h2
  have m3 := pairReadAll_comp Y hT hri
  refine (Codes.read_chain_apply _ _ _ _ _ _ ((Equiv.refl _).prodCongr
    ((cellAppendEquiv Y ((HB) ⊗ cellWv Y) (𝟙_ _)).trans (((cellAppendEquiv Y (HB) (cellWv Y)).prodCongr
      (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))) rfl _ _ m1 m2 m3 (pairReadAll_rho_cellWvW Y).1 _ _).trans ?_
  congr 1

end Side

section Scale

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => q)} {letterSort : Fin (2 * period) → σ}
  {reader : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort reader)

/-- **The square of the chart scale** `c_S² = q / (n m)`. -/
theorem cS_sq (hq0 : q ≠ 0) (hn : turnedClassCount pair ≠ 0) :
    (cSY) ^ 2 = (q : ℂ) / ((turnedClassCount pair : ℕ) : ℂ) := by
  have hnm := hn
  unfold turnedClassCount at hnm
  have h1 : q / pair.rightSupport.card ≠ 0 := left_ne_zero_of_mul hnm
  have h2 : q / pair.leftSupport.card ≠ 0 := right_ne_zero_of_mul hnm
  have r1 : ((q / pair.rightSupport.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1
  have r2 : ((q / pair.leftSupport.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2
  simp only [chartUnitScale, hadamardClassScale, Fintype.card_fin, turnedClassCount]
  push_cast
  rw [show ∀ x y z w : ℂ, (x * (y * z * w)) ^ 2 = x ^ 2 * y ^ 2 * z ^ 2 * w ^ 2 from fun x y z w => by ring]
  simp only [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  push_cast
  have c1 : ((q / pair.rightSupport.card : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h1
  have c2 : ((q / pair.leftSupport.card : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h2
  have c0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  field_simp

/-- **The scale identity** `ξ · √d_B · c_S² = a` (Lemma 15.17). -/
theorem cellTurned_root_scale (hn : turnedClassCount pair ≠ 0) :
    X.L.complexEmbedding (cellTurnedScale Y X) * X.L.complexEmbedding (cellBlockRoot Y X) * (cSY) ^ 2 = za Y := by
  rw [cellTurnedScale_emb, cellBlockRoot_spec, cS_sq Y.positive.ne' hn]
  have c0 : (q : ℂ) ≠ 0 := by exact_mod_cast Y.positive.ne'
  have cn : ((turnedClassCount pair : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn
  show _ = ((Real.sqrt (hostDB Y : ℝ) : ℝ) : ℂ) * hostScaleA Y
  field_simp

end Scale

section Column

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

variable (hcup : cupWire Y ∈ (EActY).actual) (hv : [dW] = cellWord Y N R' X (Eb) (wT))
  (hu : List.append (((AlphY).rword (HostY).obj).map (cw)) [dW] = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)))
  {e : (HostY).obj ⟶ (HostY).obj} {mu : (HostY).obj ⊗ (HostY).obj ⟶ (HostY).obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (HostY).obj} (K : CellWordCode Y (HostY).obj e mu u)

set_option maxHeartbeats 3200000 in
include hcup in
/-- **The pinned column of the centre is the scaled turned action of its range vector**
(Lemma 15.17): `Q_(h, s) = c_S a⁻¹ Σ_v embR((s, v), h) A_(s, v)` on the letter, `A = centreTurnAct a e`. -/
theorem cellQv_eq_turnCol (a : ℂ) (ha : a ≠ 0) (h' : K.codeR.H) (s : oneSlotPt S) :
    (QvK) h' s = ((cSY) * a⁻¹) • (∑ v, K.embR (s, v) h' • centreTurnAct Y a e (s, v)).submatrix (eWv) (eWv) := by
  have hZ : ∀ x : WordIdx (Rb).letterDim (List.append (((AlphY).rword (HostY).obj).map (cw)) [dW]),
      cellWordEquiv Y N R' X (Eb) ((HB) ⊗ (wT)) (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hu) x) =
        (cellAppendEquiv Y (HB) (wT)).symm
          (cellWordEquiv Y N R' X (Eb) (HB)
            (appendEquiv (Rb).letterDim (((AlphY).rword (HostY).obj).map (cw)) [dW] x).1,
           cellWordEquiv Y N R' X (Eb) (wT) (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hv)
             (appendEquiv (Rb).letterDim (((AlphY).rword (HostY).obj).map (cw)) [dW] x).2)) := fun x =>
    Equiv.congr_fun (cellWordEquiv_cast_append Y N R' X (Eb) (U := HB) (U' := wT) rfl hv hu) x
  kernel_exact Codes.pinnedColumn_eq_turned (Pt := oneSlotPt S) (Wr := WordIdx (Rb).letterDim [dW])
    (Wr' := WordIdx (Rb).letterDim (cellWord Y N R' X (Eb) (wT))) (Lb := Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
    (Wap := WordIdx (Rb).letterDim (List.append (((AlphY).rword (HostY).obj).map (cw)) [dW]))
    (Zr := WordIdx (Rb).letterDim (cellWord Y N R' X (Eb) ((HB) ⊗ (wT))))
    (Zs := Fine.wordTy (YB) ((CBaseY) ((HB) ⊗ (wT)))) (Zt := Fine.wordTy (YB) ((CBaseY) ((HB) ⊗ cellWv Y)))
    (Hr := WordIdx (Rb).letterDim (((AlphY).rword (HostY).obj).map (cw))) (Hb := Fine.wordTy (YB) ((CBaseY) (HB)))
    (Vk := WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period ((AlphY).rword (HostY).obj)))
    (Fq := Fin q) (Cc := K.codeR.H) (Tp := S.outer.Tup (Fine.lastTwo Y.O.sort))
    (pairReadAll (U := (HB) ⊗ (wT)) (W := wT) Y (cellSideRU Y))
    (pairReadAll (U := (HB) ⊗ cellWv Y) (W := cellWv Y) Y (hostTurn Y))
    (cellAppendEquiv Y (HB) (wT)) (cellAppendEquiv Y (HB) (cellWv Y)) (cSY)
    (fun p y' x b => pairReadAll_cellSideRU_apply Y hcup p p y' x b)
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hv)) (cellWordEquiv Y N R' X (Eb) (wT))
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hu)) (cellWordEquiv Y N R' X (Eb) ((HB) ⊗ (wT)))
    (appendEquiv (Rb).letterDim (((AlphY).rword (HostY).obj).map (cw)) [dW]) (cellWordEquiv Y N R' X (Eb) (HB)) hZ
    (cellWireLetterEquiv Y true) (cellPairEquiv Y) K.rangeIso (cellKeptEquiv Y (HostY).obj) K.embR
    (fun p v c => embR_apply Y K (p, v) c) (centreTurnAct Y a e) a ha s h' (centreTurnAct_column K a s h')

end Column

end RNatCell

end SymPlGH.Evaluation.Odd.Record
