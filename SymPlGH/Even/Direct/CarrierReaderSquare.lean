module

public import SymPlGH.Problem.Native.NativeLetterEndProbe
public import SymPlGH.Problem.Native.NativeLetterFirstTrace
public import SymPlGH.Problem.NativePacket.NativePacketAdjoint
public import SymPlGH.Problem.Marked.MarkedSupportedSerialPowers
public import SymPlGH.Core.CableRangeRestriction
public import SymPlGH.Core.PassageEvaluationSquare
public import SymPlGH.Problem.Native.NativeTransportedExchangeRigidity

/-!
# The reader square of a letter

Lemmas 13.12 and 14.24 (Sections 13 and 14): let `L` be a signed letter, `E = L ⊗ L^v`
its doubled cut (the matrix host `End(L)`), and `θ: D → End(L)` a placed isometry (the reader of the
letter: on the carrier `W` the diagonal embedding of the class code `D_R`, `θ(e_J) = E_J`), with `θ θ*`
fixing the identity. For a code `Q` with a paid passage `f` through `L` natural for its COPY, the
cable `c` of `f` through `End(L)` (`letterEndProbe`) has the two transparent anchors `I` and the unit of
`Q`; at whole finite type it therefore commutes with `θ θ*` (the transported projection is placed by
`c* (θ θ* ⊗ I) c` and the normalized trace over the code), so it restricts to a passage
`r = (θ* ⊗ I) c (I ⊗ θ)` of `Q` through `D`, and the action `m(e_j ⊗ v) = θ(j) v` satisfies the square
`f_{ka} θ(j) = ∑_{j', b} r_{(j', b), (a, j)} θ(j') f_{kb}` (`passage_action_square`).

* `FramedProductData.letterReader_cableCommutes`, `letterReaderSquare`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Frames
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I U X Y : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {t : Fin b → D.residuePalette.PortCurrent} {s : Fin c → D.residuePalette.PortCurrent}


omit [Fintype I] [DecidableEq I] [Nonempty U] [Nonempty X] in
/-- A Kronecker product acts on a tensor of vectors factor by factor. -/
theorem kron_mulVec_tensorVec {m n p s : Type} [Fintype n] [Fintype s] (M : Matrix m n ℂ) (N : Matrix p s ℂ)
    (u : n → ℂ) (v : s → ℂ) : (M ⊗ₖ N) *ᵥ tensorVec u v = tensorVec (M *ᵥ u) (N *ᵥ v) := by
  funext ij
  simp only [Matrix.mulVec, dotProduct, tensorVec, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {Q : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding u 0 U}
    {L : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding v t X}
  {Dc : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding w s Y}
  {f : Matrix (X × U) (U × X) ℂ} {θ : Matrix (X × X) Y ℂ}

/-- **The cable of a code passage commutes with the reader projection** (Section 13):
the cable of `f` through `End(L)` commutes with `θ θ*` on the matrix host, at whole finite type. -/
theorem letterReader_cableCommutes
    (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    (F : (Q.tensor L).PaidMap (L.tensor Q) f) (blocks : CheckerboardBlockProjections f)
    (projector : (L.tensor L.dual).PaidMap (L.tensor L.dual) (θ * θᴴ))
    (θiso : θᴴ * θ = 1) (identity : (θ * θᴴ) *ᵥ entries (1 : Matrix X X ℂ) = entries (1 : Matrix X X ℂ))
    (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite) :
    mixedProbePassage f f * ((1 : Matrix U U ℂ) ⊗ₖ (θ * θᴴ)) =
      ((θ * θᴴ) ⊗ₖ (1 : Matrix U U ℂ)) * mixedProbePassage f f := by
  let E := L.tensor L.dual
  let cab := mixedProbePassage f f
  let cPaid : (Q.tensor E).PaidMap (E.tensor Q) cab := F.letterEndProbe control blocks
  have gauges : (E.tensor Q).gauge = (Q.tensor E).gauge := mul_comm _ _
  have square : D.presentation.field.complexEmbedding (1 : D.presentation.field.K) =
      star (((E.tensor Q).gauge / (Q.tensor E).gauge : ℂˣ) : ℂ) *
        (((E.tensor Q).gauge / (Q.tensor E).gauge : ℂˣ) : ℂ) := by
    simp [gauges]
  let cBack := cPaid.adjointOfGauge control.mirror control.conjugate control.compatible control.edge
    control.left control.right 1 square
  let middle := projector.tensor (NativePacketCut.PaidMap.identity Q)
  let sandwich := (cPaid.series middle).series cBack
  let traced := sandwich.normalizedTraceFirst control
  have cUnit := mixedProbePassage_unitary f f blocks.unitary.1 blocks.unitary.2 blocks.unitary.1
    blocks.unitary.2
  have projection : IsOrthProjection (θ * θᴴ) := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc θᴴ, θiso, Matrix.one_mul]
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have ηLive : entries (1 : Matrix X X ℂ) ≠ 0 := by
    obtain ⟨x⟩ := ‹Nonempty X›
    intro zero
    have := congrFun zero (x, x)
    simp [entries] at this
  have ξLive : (fun _ : U => (1 : ℂ)) ≠ 0 := by
    obtain ⟨y⟩ := ‹Nonempty U›
    intro zero
    have := congrFun zero y
    simp at this
  have powers : FinitePowerRays ((Fintype.card U : ℂ)⁻¹ •
      traceFirstFactor (cabᴴ * ((θ * θᴴ) ⊗ₖ (1 : Matrix U U ℂ)) * cab)) := by
    have read := traced.read
    have scaleRead : E.multiplier E traced.scale = D.presentation.field.complexEmbedding (traced.scale :
        D.presentation.field.K) := by
      simp [NativePacketCut.multiplier]
    rw [scaleRead] at read
    have read' : traced.placed.table.map D.presentation.field.complexEmbedding = D.presentation.field.complexEmbedding (traced.scale : D.presentation.field.K) •
        (E.chart * ((Fintype.card U : ℂ)⁻¹ •
          traceFirstFactor (cabᴴ * ((θ * θᴴ) ⊗ₖ (1 : Matrix U U ℂ)) * cab)) * E.chartᴴ) := by
      rw [read]
      simp only [Matrix.mul_assoc]
    exact traced.placed.finite_serialPowerRays_of_supportedRead D.presentation.field.complexEmbedding E.chart E.isometry
      ((Fintype.card U : ℂ)⁻¹ • traceFirstFactor (cabᴴ * ((θ * θᴴ) ⊗ₖ (1 : Matrix U U ℂ)) * cab)) _
      ((map_ne_zero D.presentation.field.complexEmbedding).mpr (Units.ne_zero _)) read' (finite _ _)
  exact passage_commutes_of_twoAnchors_inverse cab cUnit.1 cUnit.2 (entries (1 : Matrix X X ℂ)) ηLive
    (fun _ => 1) ξLive (mixedCable_identityAnchor blocks) (mixedCable_unitAnchor blocks) (θ * θᴴ)
    projection identity powers

/-- The restriction of the cable of `f` to the reader. -/
def readerRestriction (f : Matrix (X × U) (U × X) ℂ) (θ : Matrix (X × X) Y ℂ) : Matrix (Y × U) (U × Y) ℂ :=
  (θᴴ ⊗ₖ (1 : Matrix U U ℂ)) * mixedProbePassage f f * ((1 : Matrix U U ℂ) ⊗ₖ θ)

/-- The restriction passes the vacuum point of the code when `f` does. -/
theorem readerRestriction_point (blocks : CheckerboardBlockProjections f) (θiso : θᴴ * θ = 1)
    (root : U) (fPoint : ∀ k, passageBlock f k root = if k = root then 1 else 0) (d : Y) :
    readerRestriction f θ *ᵥ (Pi.single (root, d) 1 : U × Y → ℂ) = (Pi.single (d, root) 1 : Y × U → ℂ) := by
  have rowPoint : ∀ j, passageBlock f root j = if j = root then 1 else 0 := by
    intro j
    by_cases e : j = root
    · rw [e, fPoint root]
    · have h := blocks.rowProduct root j root
      rw [fPoint root] at h
      simp only [↓reduceIte, Matrix.mul_one, e] at h
      simpa [e] using h
  have blockRoot : ∀ (j : U) (z : X × X → ℂ),
      passageBlock (mixedProbePassage f f) j root *ᵥ z = if j = root then z else 0 := by
    intro j z
    have hz : z = entries (Matrix.of fun a b => z (a, b)) := by
      funext ⟨a, b⟩
      rfl
    rw [hz, mixedProbePassage_block_mulVec, mixedProbeBlock_apply]
    rw [Finset.sum_eq_single root]
    · rw [fPoint root, rowPoint j]
      by_cases e : j = root
      · simp [e]
      · simp only [↓reduceIte, Matrix.one_mul, e, Matrix.mul_zero]
        rfl
    · intro k _ hk
      rw [fPoint k]
      simp [hk]
    · simp
  have cable : ∀ z : X × X → ℂ, mixedProbePassage f f *ᵥ tensorVec (Pi.single root 1) z =
      tensorVec z (Pi.single root 1) := by
    intro z
    funext ⟨y, j⟩
    have split : (mixedProbePassage f f *ᵥ tensorVec (Pi.single root 1) z) (y, j) =
        ∑ i, (passageBlock (mixedProbePassage f f) j i *ᵥ fun w => tensorVec (Pi.single root 1) z (i, w)) y := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, passageBlock]
    rw [split, Finset.sum_eq_single root]
    · have fun_eq : (fun w => tensorVec (Pi.single root 1) z (root, w)) = z := by
        funext w
        simp [tensorVec]
      rw [fun_eq, blockRoot]
      by_cases e : j = root
      · simp [e, tensorVec]
      · simp [e, tensorVec]
    · intro i _ hi
      have fun_eq : (fun w => tensorVec (Pi.single root 1) z (i, w)) = 0 := by
        funext w
        simp [tensorVec, hi]
      rw [fun_eq, Matrix.mulVec_zero]
      rfl
    · simp
  have single : (Pi.single (root, d) 1 : U × Y → ℂ) = tensorVec (Pi.single root 1) (Pi.single d 1) := by
    funext ⟨a, b⟩
    by_cases ea : a = root <;> by_cases eb : b = d <;> simp [tensorVec, ea, eb]
  have single' : (Pi.single (d, root) 1 : Y × U → ℂ) = tensorVec (Pi.single d 1) (Pi.single root 1) := by
    funext ⟨a, b⟩
    by_cases ea : a = d <;> by_cases eb : b = root <;> simp [tensorVec, ea, eb]
  rw [single, single', readerRestriction, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    kron_mulVec_tensorVec, Matrix.one_mulVec, cable, kron_mulVec_tensorVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, θiso, Matrix.one_mulVec]

/-- **The restriction of the cable to the reader is the family's crossing** (Section 13): a placed
exchange `S` of the code `Q` with the reader code `D`, natural for the COPYs with both unit flips, agreeing
with the restriction at one anchor per colour of `D` (the vacuum point of `Q`, or the copied diagonal), is
the restriction. -/
theorem readerRestriction_eq_exchange {Dc : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding w 0
    Y} [Nonempty Y]
    (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    (F : (Q.tensor L).PaidMap (L.tensor Q) f) (blocks : CheckerboardBlockProjections f)
    (θIn : Dc.PaidMap (L.tensor L.dual) θ) (θOut : (L.tensor L.dual).PaidMap Dc θᴴ)
    (θiso : θᴴ * θ = 1) (unitD : θ *ᵥ (fun _ => 1) = entries (1 : Matrix X X ℂ))
    (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (S : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding u w Q.chart Dc.chart)
    (code : NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side u Q.chart)
    (anchor : Y → U)
    (agree : ∀ d, readerRestriction f θ *ᵥ (Pi.single (anchor d, d) 1 : U × Y → ℂ) =
      S.exchange *ᵥ (Pi.single (anchor d, d) 1 : U × Y → ℂ)) :
    readerRestriction f θ = S.exchange := by
  let E := L.tensor L.dual
  let cab := mixedProbePassage f f
  have identity : (θ * θᴴ) *ᵥ entries (1 : Matrix X X ℂ) = entries (1 : Matrix X X ℂ) := by
    rw [← unitD, Matrix.mulVec_mulVec, Matrix.mul_assoc, θiso, Matrix.mul_one]
  have commute := D.letterReader_cableCommutes control F blocks (θOut.series θIn) θiso identity finite
  have cUnit := mixedProbePassage_unitary f f blocks.unitary.1 blocks.unitary.2 blocks.unitary.1
    blocks.unitary.2
  set rr := readerRestriction f θ with hrr
  have restrict : cab * ((1 : Matrix U U ℂ) ⊗ₖ θ) = (θ ⊗ₖ (1 : Matrix U U ℂ)) * rr :=
    restriction_of_commuting cab θ θiso commute
  have kθ : (θ ⊗ₖ (1 : Matrix U U ℂ))ᴴ * (θ ⊗ₖ (1 : Matrix U U ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, θiso,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have kθ' : ((1 : Matrix U U ℂ) ⊗ₖ θ)ᴴ * ((1 : Matrix U U ℂ) ⊗ₖ θ) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, θiso,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have rIso : rrᴴ * rr = 1 := by
    have h1 : (θ ⊗ₖ (1 : Matrix U U ℂ)) * rr = cab * ((1 : Matrix U U ℂ) ⊗ₖ θ) := restrict.symm
    calc rrᴴ * rr = ((θ ⊗ₖ (1 : Matrix U U ℂ)) * rr)ᴴ * ((θ ⊗ₖ (1 : Matrix U U ℂ)) * rr) := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ rr, kθ, Matrix.one_mul]
      _ = 1 := by
          rw [h1, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc cabᴴ, cUnit.1, Matrix.one_mul,
            kθ']
  have rCoiso : rr * rrᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm _ _)).mp rIso
  have units : ProbeExchangeUnits rr := by
    refine ⟨fun y v b => ?_, fun y v a => ?_⟩
    · have h : rr *ᵥ tensorVec (fun _ : U => (1 : ℂ)) (Pi.single b 1) =
          tensorVec (Pi.single b 1) (fun _ : U => (1 : ℂ)) := by
        rw [hrr, readerRestriction, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_tensorVec,
          Matrix.one_mulVec, mixedCable_unitAnchor blocks, kron_mulVec_tensorVec, Matrix.one_mulVec,
          Matrix.mulVec_mulVec, θiso, Matrix.one_mulVec]
      have e := congrFun h (y, v)
      simp only [Matrix.mulVec, dotProduct, tensorVec, Fintype.sum_prod_type, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
      exact e
    · have h : rr *ᵥ tensorVec (Pi.single a 1) (fun _ : Y => (1 : ℂ)) =
          tensorVec (fun _ : Y => (1 : ℂ)) (Pi.single a 1) := by
        have back : θᴴ *ᵥ entries (1 : Matrix X X ℂ) = fun _ => 1 := by
          rw [← unitD, Matrix.mulVec_mulVec, θiso, Matrix.one_mulVec]
        rw [hrr, readerRestriction, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_tensorVec,
          Matrix.one_mulVec, unitD, mixedCable_identityAnchor blocks, kron_mulVec_tensorVec,
          Matrix.one_mulVec, back]
      have e := congrFun h (y, v)
      simp only [Matrix.mulVec, dotProduct, tensorVec, Fintype.sum_prod_type, Pi.single_apply, mul_ite,
        mul_one, mul_zero] at e
      rw [Finset.sum_comm] at e
      simpa [eq_comm] using e
  let cPaid : (Q.tensor E).PaidMap (E.tensor Q) cab := F.letterEndProbe control blocks
  let rPaid₀ := (((NativePacketCut.PaidMap.identity Q).tensor θIn).series cPaid).series
    (θOut.tensor (NativePacketCut.PaidMap.identity Q))
  have value : (θᴴ ⊗ₖ (1 : Matrix U U ℂ)) * (cab * ((1 : Matrix U U ℂ) ⊗ₖ θ)) = rr := by
    rw [hrr, readerRestriction, Matrix.mul_assoc]
  let rPaid : (Q.tensor Dc).PaidMap (Dc.tensor Q) rr := value ▸ rPaid₀
  let out := rPaid.unitaryExchangePlacement rIso rCoiso units
  exact (out.eq_of_cofacialPlacedAnchors S.unitaryPlacement Q.isometry Dc.isometry code.reversedWord
    code.chartDual code.copy code.copyScale code.copyLive code.copyRead control.mirror control.conjugate
    control.compatible control.edge control.left control.right (finite _ _) anchor agree).1

end SymPlGH.TwoSorted.FramedProductData
