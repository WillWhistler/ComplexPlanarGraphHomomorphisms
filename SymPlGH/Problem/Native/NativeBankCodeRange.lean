module

public import SymPlGH.Problem.Native.NativeMixedLetterProbe
public import SymPlGH.Problem.Native.NativeSaturatedProbePlacement
public import SymPlGH.Problem.NativePacket.NativePacketCompletionPay

/-!
# The original bank cut is invariant under the two source rails

The actual anchored channel of the selected bank current bounds the
Kraus span of the native twirl. Its chart is the same one used by
the paid bank label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I C : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype C] [DecidableEq C] [Nonempty C]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {emb : P.field.K →+* ℂ}
  {Q : NativeUniformCodeModel R side colour emb} (B : NativeBankShoreData Q)
  {word : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) C ℂ}

local notation "Atom" => Fin Q.split.blockCount
local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "H" => physicalPinChart pins

/-- The invariant range is the one used by the selected original
bank label, including when the two source passages differ. -/
theorem label_mixedSourceProbe_keeps (x : B.Label)
    (A D : NativeProbePlacement R colour emb side word J) :
    ∀ j i (v : Atom → ℂ), ∃ w : Atom → ℂ,
      passageBlock (mixedProbePassage A.passage D.passage) j i *ᵥ
        (Q.carriedAtomProbeChart x.selected.representative B.root *ᵥ v) =
      Q.carriedAtomProbeChart x.selected.representative B.root *ᵥ w := by
  let K := Q.carriedAtomProbeChart x.selected.representative B.root
  let U := leftKrausFactor x.selected.representative (Q.codeAtomMatrix.submatrix Prod.swap id)
  have factor : krausColumnFactor U = Q.codeAtomLength B.root • K := by
    ext ⟨i,j⟩ a
    exact congrFun (Q.carriedAtomProbeChart_scaled x.selected.representative B.root a) (i,j)
  have chart (v : I × I → ℂ) : v ∈ krausColumnSpan U ↔ ∃ w : Atom → ℂ, K *ᵥ w = v := by
    rw [krausColumnSpan,factor,← Matrix.range_mulVecLin]
    have scaled : (Q.codeAtomLength B.root • K).mulVecLin = Q.codeAtomLength B.root • K.mulVecLin := by
      apply LinearMap.ext
      intro y
      exact Matrix.smul_mulVec _ K y
    rw [scaled, LinearMap.range_smul _ _ (Q.atomChartLength_live B.root)]
    rfl
  let W := B.control
  let t := (W.wireScale : P.field.K)
  let s := t^2 * A.placementScale * D.placementScale
  have sLive : s ≠ 0 := mul_ne_zero
    (mul_ne_zero (pow_ne_zero 2 W.wireScale.ne_zero) A.placementLive) D.placementLive
  obtain ⟨L, readL⟩ := A.exists_nativeMixedMatrixProbe D W.complete W.wire t W.readWire
  have edge i j := emb.injective ((W.edge i j).trans (W.compatible _).symm)
  have left m i := emb.injective ((W.left m i).trans (W.compatible _).symm)
  have right m j := emb.injective ((W.right m j).trans (W.compatible _).symm)
  obtain ⟨jBar,eBar,sBar,L',E',eRead,lRead'⟩ :=
    exists_conjugatedMixedProbeResources colour J A.chartIso A.passage D.passage L A.identity W.mirror
      emb W.conjugate W.compatible edge left right A.identityScale s A.identityLive sLive A.identityRead readL
  have image := (Q.nativeSaturatedProbeCable_of_placement W.complete B.finiteHost A.passage D.passage
    A.iso A.coiso D.iso D.coiso A.hermitian_block A.hostUnit D.hostUnit A.probeUnit D.probeUnit
    U Nat.zero_lt_one x.selected.channel
    (Q.carriedCurrent_absorption x.selected.representative) (J.map (starRingEnd ℂ)) jBar E' L'
    W.mirror W.conjugate W.compatible
    W.edge W.left W.right
    (W.conjugate A.identityScale) (W.conjugate s) eBar sBar eRead lRead').2.2
  exact mixedProbePassage_restrict_keeps (krausColumnSpan U) K chart A.passage D.passage image

end SymPlGH.TwoSorted.NativeBankShoreData
