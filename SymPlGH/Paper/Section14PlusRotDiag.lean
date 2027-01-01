module

public import SymPlGH.Paper.Section14PlusKeyGateDiag
public import SymPlGH.Paper.Section14PlusWrapBandSlotsOf

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hr : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {ι : Type} (fa fb : ι → Fin n)

/-- Read a diagonal on the two front selections at a single letter of the band. -/
theorem gateSlotDiag_front (φ : R.Perms) (w : List (Fin n)) :
    ∀ (xs : List ι) (fL fR : ℕ → ∀ a, Fin (readers a)) (ρ : H),
    GateSlotDiag T readers hr φ w (frontOfNums (xs.map fa) fL) (frontOfNums (xs.map fb) fR) ρ →
    ∀ k x, xs[k]? = some x →
      let l := leftLift T.σ ((xs.drop k).map fa) (leftLift T.σ (w ++ bandRightW fb xs) ρ)
      (R.readerAct φ⁻¹ (T.lo l (fa x)) (finCongr (hr l (fa x)).symm (fL k (fa x)))).val =
        (fR k (fb x)).val
  | [], _, _, _, _, _, _, h => by simp at h
  | x :: xs, fL, fR, ρ, h, k, b, hb => by
    rw [List.map_cons, List.map_cons, frontOfNums, frontOfNums, GateSlotDiag] at h
    dsimp only at h ⊢
    cases k with
    | zero =>
      have he : x = b := Option.some.inj hb
      subst b
      have hv : TSel.letters (frontOfNums (xs.map fb) (fun k => fR (k+1))).reverse = bandRightW fb xs := by
        rw [bandRightW_eq_reverse, TSel.letters, List.map_reverse, ← TSel.letters, frontOfNums_letters]
      rw [hv, frontOfNums_letters] at h
      have hl : leftLift T.σ (((x :: xs).drop 0).map fa) (leftLift T.σ (w ++ bandRightW fb (x :: xs)) ρ) =
          leftLift T.σ [fa x] (leftLift T.σ ((bandLeftW fa xs ++ (w ++ bandRightW fb xs)) ++ [fb x]) ρ) := by
        simp only [List.drop_zero, List.map_cons, bandLeftW, bandRightW, ← leftLift_append,
          List.append_assoc, List.cons_append, List.nil_append]
      rw [hl]
      exact h.1
    | succ k =>
      have hl : leftLift T.σ (((x :: xs).drop (k + 1)).map fa) (leftLift T.σ (w ++ bandRightW fb (x :: xs)) ρ) =
          leftLift T.σ ((xs.drop k).map fa) (leftLift T.σ (w ++ bandRightW fb xs) (leftLift T.σ [fb x] ρ)) := by
        simp only [List.drop_succ_cons, bandRightW, ← List.append_assoc, leftLift_append]
      rw [hl]
      exact gateSlotDiag_front φ w xs (fun k => fL (k+1)) (fun k => fR (k+1)) (leftLift T.σ [fb x] ρ) h.2 k b hb


end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The left letter of a band. -/
local notation "𝐟𝐚" => plusLo X R ex
/-- The right letter of a band. -/
local notation "𝐟𝐛" => fun x => plusLo X R ex (dualLetter x)
/-- The typed datum. -/
local notation "𝐓𝐃" => plusTDatum X R ex
/-- The wrap by a band in the signature with mirrors. -/
local notation "𝐁" => bandX (fa := plusLo X R ex) (fb := fun x => plusLo X R ex (dualLetter x)) (plusBandRC X R ex)


attribute [local irreducible] routeKeyData plusCore plusTD

/-- The diagonal of the gate at the inner top supplies every moved reader of the band. -/
theorem plusBandSlots_of_gateSlotDiag {w : List (Fin (plusRD X R ex).letters)}
    (Y : Expr (plusRD X R ex).withMirrors.signature [] w) :
    ∀ (Xs : List Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (fL fR : ℕ → ∀ a, Fin ((𝐫𝐝) a))
      (c : Fin (plusML X R ex).blocks) (μ : Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (𝐁 Xs Y)),
      BandChain (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := plusML X R ex) (frontOfNums (Xs.map (𝐟𝐛)) fR) ρ c →
      BandCupsTop (plusBandRC X R ex) Xs μ.2.1.2.2 →
      GateSlotDiag (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (Expr.top Y (bandInner (plusBandRC X R ex) Xs Y μ)) w
        (frontOfNums (Xs.map (𝐟𝐚)) fL) (frontOfNums (Xs.map (𝐟𝐛)) fR) ρ →
      (∀ (i : ℕ) (x : Letter), Xs[i]? = some x →
        (bandCupLetterVals (plusBandRC X R ex) Xs μ.2.1.2.2 i).getD 10 0 = (fR i (𝐟𝐛 x)).val ∧
        (bandCupLetterVals (plusBandRC X R ex) Xs μ.2.1.2.2 i).getD 13 0 = (fR i (𝐟𝐛 x)).val) →
      PlusBandSlots X R ex Y Xs ρ fL fR c μ := by
  intro Xs ρ fL fR c μ hchain htop hdiag hvals
  exact plusBandSlots_of_letters X R ex Y Xs ρ fL fR c μ hchain htop
    (gateSlotDiag_front (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐟𝐚) (𝐟𝐛) _ w Xs fL fR ρ hdiag) hvals

end SymPlGH.Paper.Section14Record
