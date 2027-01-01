module

public import SymPlGH.Problem.Marked.MarkedProbeChoiRead
public import SymPlGH.Problem.Native.NativePhysicalHostChart
public import SymPlGH.Problem.NativeField.NativeFieldExpectation
public import SymPlGH.Core.MixedProbeChannelAnchors

/-!
# The actual anchored mixed probe channel

Rotate the original native channel, sandwich it with the placed
probe and passage, and close the probe on its own side. Return
through the inverse rotation to the original neutral host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeAnchoredChannel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D Z : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype Z] {side : Bool}
  (colour : I ↪ (Fin l ⊕ Fin r)) (embed : P.field.K →+* ℂ)
  {probe : Fin b → Bool}

local notation "hostWord" => MarkedRectangularOperator.neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "K" => physicalPinChart (physicalChannelNumbering colour)
local notation "η" => (fun _ : I => (1 : ℂ))

/-- Actual supported probe resources give the normalized twirl
and its genuine mate. A unitary companion supplies the adjoints
of the first-rail blocks. -/
theorem mixedProbeChannel_of_companion
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (A B C : Matrix (I×D) (D×I) ℂ)
    (cIso : Cᴴ*C = 1) (cCoiso : C*Cᴴ = 1) (bIso : Bᴴ*B = 1) (bCoiso : B*Bᴴ = 1)
    (companion : ∀ k i, (passageBlock C k i)ᴴ = passageBlock A k i)
    (aUnit : ∀ k i, passageBlock A k i *ᵥ η = if k = i then η else 0)
    (bUnit : ∀ k j, passageBlock B k j *ᵥ η = if k = j then η else 0)
    (U : Matrix (I×I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (source : NativeAnchoredChannel R hostWord pins embed (normalizedGramChannel U mass))
    (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ) (jIso : Jᴴ*J = 1)
    (E : MarkedRectangularOperator R probe probe (fun _ => 0) (fun _ => 0))
    (L : MarkedRectangularOperator R (Fin.append probe hostWord) (Fin.append hostWord probe)
      (fun _ => 0) (fun _ => 0))
    (mirror : MarkedMirrorPlacement R) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (e s : P.field.K) (eLive : e ≠ 0) (sLive : s ≠ 0)
    (readE : E.table.map embed = embed e • (J * Jᴴ))
    (readL : L.table.map embed = embed s • (orderedProductChart K J *
      (mixedProbePassage A B).map (starRingEnd ℂ) * (orderedProductChart J K)ᴴ)) :
    let T := normalizedGramChannel (mixedProbeFactor A B U) (mass * Fintype.card D)
    NativeAnchoredChannel R hostWord pins embed T ∧ NativeAnchoredChannel R hostWord pins embed Tᴴ := by
  let T := normalizedGramChannel U mass
  let V := mixedProbeFactor A B U
  let m := mass * Fintype.card D
  obtain ⟨G,g,gLive,gEntry⟩ := source.placement
  let Q := G.rotateNeutralChannel
  have readG := nativeChannelTable_support colour embed complete Q (adjacentChoiOperator T) g
    (neutralPhysicalChannel_rotate_read colour embed G T g gEntry)
  let scale := s * (e*g) * conjugate s * (Fintype.card D : P.field.K)
  obtain ⟨scaleLive,H,readH⟩ := exists_nativeMixedProbeChoi K J A B U mass
    (physicalPinChart_isometry pins) jIso Q E L mirror embed conjugate compatible edge left right
    g e s gLive eLive sLive readG readE readL
  have hRead := supportedHostTable_to_physicalRead colour embed H K (physicalPinChart_read pins)
    (adjacentChoiOperator (normalizedGramChannel V m)) scale readH
  obtain ⟨entry,trace,uniform⟩ := normalizedGramChannel_mixedProbe_anchors_of_companion A B C
    cIso cCoiso bIso bCoiso companion aUnit bUnit U positive source.identity source.traceIdentity source.uniform
  have native := of_nativeChoi colour embed V (Nat.mul_pos positive Fintype.card_pos) entry trace uniform
    H scale scaleLive hRead
  exact ⟨native,native.mate mirror conjugate compatible edge left right⟩

/-- The Hermitian first-rail blocks may themselves supply the
unitary companion for the original native twirl. -/
theorem mixed_probe_channel
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (A B : Matrix (I×D) (D×I) ℂ)
    (aIso : Aᴴ*A = 1) (aCoiso : A*Aᴴ = 1) (bIso : Bᴴ*B = 1) (bCoiso : B*Bᴴ = 1)
    (aHerm : ∀ k i, (passageBlock A k i).IsHermitian)
    (aUnit : ∀ k i, passageBlock A k i *ᵥ η = if k = i then η else 0)
    (bUnit : ∀ k j, passageBlock B k j *ᵥ η = if k = j then η else 0)
    (U : Matrix (I×I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (source : NativeAnchoredChannel R hostWord pins embed (normalizedGramChannel U mass))
    (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ) (jIso : Jᴴ*J = 1)
    (E : MarkedRectangularOperator R probe probe (fun _ => 0) (fun _ => 0))
    (L : MarkedRectangularOperator R (Fin.append probe hostWord) (Fin.append hostWord probe)
      (fun _ => 0) (fun _ => 0))
    (mirror : MarkedMirrorPlacement R) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (e s : P.field.K) (eLive : e ≠ 0) (sLive : s ≠ 0)
    (readE : E.table.map embed = embed e • (J * Jᴴ))
    (readL : L.table.map embed = embed s • (orderedProductChart K J *
      (mixedProbePassage A B).map (starRingEnd ℂ) * (orderedProductChart J K)ᴴ)) :
    let T := normalizedGramChannel (mixedProbeFactor A B U) (mass * Fintype.card D)
    NativeAnchoredChannel R hostWord pins embed T ∧ NativeAnchoredChannel R hostWord pins embed Tᴴ :=
  mixedProbeChannel_of_companion colour embed complete A B A aIso aCoiso bIso bCoiso aHerm
    aUnit bUnit U positive source J jIso E L mirror conjugate compatible edge left right e s eLive
    sLive readE readL

end SymPlGH.TwoSorted.NativeAnchoredChannel
