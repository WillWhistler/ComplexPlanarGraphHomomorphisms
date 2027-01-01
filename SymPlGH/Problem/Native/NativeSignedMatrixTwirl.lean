module

public import SymPlGH.Problem.Native.NativeSignedSameShoreEnd
public import SymPlGH.Problem.Native.NativeSignedPartialTrace
public import SymPlGH.Problem.Native.NativeMixedProbeChannel
public import SymPlGH.Problem.NativeSource.NativeSourcePacketConjugate

/-!
# Anchored channel from the same-shore passage of a signed packet

The original signed packet is closed with its own opposite
currents. On the retained two-site host the result is the
normalized Choi twirl with its exact field multiplier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketPassage

open SymPlGH CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X] [Nonempty X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {word : Fin b → Bool} {p : Fin b → R.PortCurrent}
  {A : NativePacketCut R emb word p X} (W : NativePacketPassage A side colour)
  (control : CheckerboardEncoderControl R side colour emb)

local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "H" => (control.hostPacketCut.tensor control.hostPacketCut)
local notation "χ" => starRingEnd ℂ

private theorem hostWord :
    Fin.append (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) = host := by
  funext z
  fin_cases z <;> rfl

private theorem host_currents :
    Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) = 0 := by
  funext z
  fin_cases z <;> rfl

omit [DecidableEq I] [Fintype I] [Nonempty I] in
private theorem hostChart :
    orderedProductChart (physicalPinChart (singleHostNumbering colour))
        (physicalPinChart (singleHostNumbering colour)) =
      physicalPinChart pins := by
  ext x ⟨i,j⟩
  obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv 1 1).surjective x
  have pinnumber : physicalChannelNumbering colour (i,j) =
      Fin.append (singleHostNumbering colour i) (singleHostNumbering colour j) := by
    funext z
    fin_cases z <;> rfl
  change (physicalPinChart (singleHostNumbering colour) ⊗ₖ physicalPinChart (singleHostNumbering colour))
      ((Fin.appendEquiv 1 1).symm ((Fin.appendEquiv 1 1) (u,v))) (i,j) =
    physicalPinChart pins (Fin.append u v) (i,j)
  rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]
  simp only [physicalPinChart,Matrix.of_apply,pinnumber]
  have compare : Fin.append u v = Fin.append (singleHostNumbering colour i) (singleHostNumbering colour j) ↔
      u = singleHostNumbering colour i ∧ v = singleHostNumbering colour j := by
    change Fin.appendEquiv 1 1 (u,v) =
      Fin.appendEquiv 1 1 (singleHostNumbering colour i,singleHostNumbering colour j) ↔ _
    rw [(Fin.appendEquiv 1 1).injective.eq_iff,Prod.mk.injEq]
  simp only [compare]
  by_cases e : u = singleHostNumbering colour i <;>
    by_cases f : v = singleHostNumbering colour j <;> simp [e,f]

omit [Nonempty X] [Nonempty I] in
private theorem sameShoreEnd_conjugate : (W.conjugate control).sameShoreEnd = W.sameShoreEnd.map χ := by
  ext ⟨⟨i,j⟩,u⟩ ⟨v,⟨k,m⟩⟩
  simp only [sameShoreEnd,Matrix.conjTranspose_apply,successiveCablePassage,Matrix.mul_apply,
    Matrix.map_apply,starRingEnd_apply,star_sum,star_mul,star_star]
  apply Finset.sum_congr rfl
  intro t _
  change star (star (W.operator (t,m) (j,u))) * star (star (W.operator (v,k) (i,t))) =
    W.operator (v,k) (i,t) * W.operator (t,m) (j,u)
  rw [star_star,star_star,mul_comm]

variable {Z : Type} [Fintype Z]

include control in
/-- Both anchor covariances follow from the two actual shore
resolutions. Closing the probe produces the channel on the
same physical matrix cut, with its genuine adjoint. -/
theorem native_signed_matrix_twirl (U : Matrix (I × I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (source : NativeAnchoredChannel R host pins emb (normalizedGramChannel U mass)) :
    let V := mixedProbeFactor W.operatorᴴ W.sameShoreCompanion U
    let m := mass * Fintype.card X
    NativeAnchoredChannel R host pins emb (normalizedGramChannel V m) ∧
      NativeAnchoredChannel R host pins emb (normalizedGramChannel V m)ᴴ := by
  intro V m
  let C₀ := adjacentChoiOperator (normalizedGramChannel U mass)
  let F₀ := W.sameShoreEnd.map χ
  let T := W.conjugate control
  let G := T.sameShoreEndPaid control
  have fMap : T.sameShoreEnd = F₀ := sameShoreEnd_conjugate W control
  let G' : ((A.conjugate control).tensor H).PaidMap ((H).tensor (A.conjugate control)) F₀ :=
    ⟨G.placed,G.scale,G.read.trans (congrArg (fun u =>
      ((A.conjugate control).tensor H).multiplier ((H).tensor (A.conjugate control)) G.scale •
        (((H).tensor (A.conjugate control)).chart * u * ((A.conjugate control).tensor H).chartᴴ)) fMap)⟩
  have gauge : emb (1 : P.field.K) =
      star ((((H).tensor (A.conjugate control)).gauge / ((A.conjugate control).tensor H).gauge : ℂˣ) : ℂ) *
        ((((H).tensor (A.conjugate control)).gauge / ((A.conjugate control).tensor H).gauge : ℂˣ) : ℂ) := by
    change emb (1 : P.field.K) = star (↑((1*1*(A.conjugate control).gauge) /
      ((A.conjugate control).gauge*(1*1)) : ℂˣ) : ℂ) * (↑((1*1*(A.conjugate control).gauge) /
      ((A.conjugate control).gauge*(1*1)) : ℂˣ) : ℂ)
    simp
  let reverse := G'.adjointOfGauge control.mirror control.conjugate control.compatible
    control.edge control.left control.right 1 gauge
  obtain ⟨Q,s,sLive,qRead⟩ := source.placement
  have physical : Q.rotateNeutralChannel.table.map emb =
      emb s • ((H).chart * C₀ * (H).chartᴴ) := by
    have read := nativeChannelTable_support colour emb control.complete Q.rotateNeutralChannel C₀ s
      (neutralPhysicalChannel_rotate_read colour emb Q _ s qRead)
    rw [show (H).chart = physicalPinChart pins from hostChart]
    exact read
  let Q' := Q.rotateNeutralChannel.castWordsAndCurrents
    (hostWord (side := side)).symm (hostWord (side := side)).symm
    (host_currents (R := R)).symm (host_currents (R := R)).symm
  let qScale := Units.mk0 s sLive
  let placedQ : (H).PaidMap H C₀ := ⟨Q',qScale,by
    rw [show Q'.table = Q.rotateNeutralChannel.table from table_castWordsAndCurrents _ _ _ _ _,physical]
    simp [NativePacketCut.multiplier,qScale]⟩
  let before := (NativePacketCut.PaidMap.identity (A.conjugate control)).tensor placedQ
  let middle := (reverse.series before).series G'
  let wrapped := (H).partialTraceLast (A.conjugate control) control middle
  have normalize : traceSecondFactor (F₀ * ((1 : Matrix X X ℂ) ⊗ₖ C₀ * F₀ᴴ)) =
      (Fintype.card X : ℂ) • adjacentChoiOperator (normalizedGramChannel V m) := by
    dsimp only [F₀]
    rw [W.sameShoreEnd_eq_mixed,← Matrix.mul_assoc]
    exact mixedProbeTwirlTrace_eq_choi W.operatorᴴ W.sameShoreCompanion U mass
  let ch := wrapped.placed.castWordsAndCurrents (hostWord (side := side)) (hostWord (side := side))
    (host_currents (R := R)) (host_currents (R := R))
  let t := (wrapped.scale : P.field.K) * (Fintype.card X : P.field.K)
  have cardLive : (Fintype.card X : P.field.K) ≠ 0 := (map_ne_zero emb).mp (by
    rw [map_natCast]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have tLive : t ≠ 0 := mul_ne_zero wrapped.scale.ne_zero cardLive
  let K := physicalPinChart pins
  have chRead : ch.table.map emb = emb t • (K * adjacentChoiOperator (normalizedGramChannel V m) * Kᴴ) := by
    rw [show ch.table = wrapped.placed.table from table_castWordsAndCurrents _ _ _ _ _]
    have read := wrapped.read
    change _ = (H).multiplier H wrapped.scale •
      ((H).chart * traceSecondFactor (F₀ * ((1 : Matrix X X ℂ) ⊗ₖ C₀ * F₀ᴴ)) * (H).chartᴴ) at read
    rw [read]
    have value : (H).chart = K := hostChart
    have scale : (H).multiplier H wrapped.scale = emb (wrapped.scale : P.field.K) := by
      simp [NativePacketCut.multiplier]
    first | rw [scale,value] | (rw [scale]; dsimp only; rw [value])
    have moved := congrArg (fun z => emb (wrapped.scale : P.field.K) • (K * z * Kᴴ)) normalize
    refine moved.trans ?_
    rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,show t = _ from rfl,map_mul,map_natCast]
  have support := supportedHostTable_to_physicalRead colour emb ch K (physicalPinChart_read pins)
    (adjacentChoiOperator (normalizedGramChannel V m)) t chRead
  have ⟨identity,trace,uniform⟩ := normalizedGramChannel_mixedProbe_anchors_of_companion
    W.operatorᴴ W.sameShoreCompanion W.sameShoreCompanion
    W.sameShoreCompanion_unitary.1 W.sameShoreCompanion_unitary.2
    W.sameShoreCompanion_unitary.1 W.sameShoreCompanion_unitary.2
    W.sameShoreCompanion_adjointBlock W.sameShoreEnd_firstUnit W.sameShoreEnd_companionUnit
    U positive source.identity source.traceIdentity source.uniform
  have native := NativeAnchoredChannel.of_nativeChoi colour emb V
    (Nat.mul_pos positive Fintype.card_pos) identity trace uniform ch t tLive support
  exact ⟨native,native.mate control.mirror control.conjugate control.compatible control.edge control.left control.right⟩

end SymPlGH.TwoSorted.NativePacketPassage
