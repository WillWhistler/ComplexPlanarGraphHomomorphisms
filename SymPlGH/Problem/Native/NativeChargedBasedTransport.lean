module

public import SymPlGH.Problem.Native.NativeChargedMixedProbeChannel
public import SymPlGH.Problem.Native.NativeBasedCurrentTwirlResult

/-!
# Transport a based current through a carrier with port currents

The word of the carrier may carry port currents, as a carry of the
replay table does. The currents enter only the probe of the native
twirl, where the two occurrences of each probe port cancel; the
anchored channel, its Kraus range and the transported current are
those of the zero-current transport.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype D] [DecidableEq D] [Nonempty D] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "K" => physicalPinChart pins
local notation "η" => (1 : I → ℂ)
local notation "Φ[" V "]" => leftKrausFactor V (C.codeAtomMatrix.submatrix Prod.swap id)

/-- A whole two-rail cable with its actual reflected placement
transports a based current to another based current, when the word
of the carrier carries port currents `d` (Section 14). Both
currents remain on the original physical shore. -/
theorem exists_nativeBasedCurrentTransportCharged
    (root : Atom) (line : ∀ a, C.split.codeAtom a *ᵥ η = if a = root then η else 0)
    (typed : ∀ i, shoreSide (colour i) = side)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finiteHost : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (finiteSite : (ResidueBoundaryGadget.rays R host).Finite)
    (V : Matrix I I ℂ) (vIso : Vᴴ*V = 1) (vCoiso : V*Vᴴ = 1) (vUnit : V *ᵥ η = η)
    (source : NativeAnchoredChannel R host pins embed (C.carriedCurrentChannel V))
    (classes : Setoid I) (size : ℕ) (sizeLive : 0 < size)
    (sizes : ∀ i, (matrixAverageClass classes i).card = size)
    (average : C.split.codeAtom root = (matrixClassAverage classes).map Complex.ofReal)
    (p : Equiv.Perm (Quotient classes))
    (component : ∀ i j, Quotient.mk classes i ≠ p (Quotient.mk classes j) → V i j = 0)
    (A : Matrix (I × D) (D × I) ℂ)
    (iso : Aᴴ*A = 1) (coiso : A*Aᴴ = 1)
    (hermitian : ∀ z i, (oldCarrierPassageBlock A z i).IsHermitian)
    (idempotent : ∀ z i, IsIdempotentElem (oldCarrierPassageBlock A z i))
    (rows : ∀ z, ∑ i, oldCarrierPassageBlock A z i = 1)
    (columns : ∀ i, ∑ z, oldCarrierPassageBlock A z i = 1)
    (copy : MatrixPassNatural (successiveCablePassage (secondProbeExchange A)
      (secondProbeExchange A)) (secondProbeExchange A) (coordinateCopy (C := I))ᴴ)
    (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ) (jIso : Jᴴ*J = 1)
    (d : Fin b → R.PortCurrent)
    (E : MarkedRectangularOperator R probe probe d d)
    (L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe)
      (Fin.append d 0) (Fin.append 0 d))
    (mirror : MarkedMirrorPlacement R) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (e s : P.field.K) (eLive : e ≠ 0) (sLive : s ≠ 0)
    (readE : E.table.map embed = embed e • (J * Jᴴ))
    (readL : L.table.map embed = embed s • (orderedProductChart K J *
      (mixedProbePassage A (oppositeProbePassage A)).map (starRingEnd ℂ) * (orderedProductChart J K)ᴴ)) :
    ∃ (W : Matrix I I ℂ) (beta : Matrix (Atom × D) (D × Atom) ℂ),
      let J₀ := C.carriedAtomProbeChart V root
      let J₁ := C.carriedAtomProbeChart W root
      let cable := mixedProbePassage A (oppositeProbePassage A)
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ W *ᵥ η = η ∧
      (∃ p : Equiv.Perm Atom, ∀ a, W * C.split.codeAtom a * Wᴴ = C.split.codeAtom (p a)) ∧
      NativeAnchoredChannel R host pins embed (C.carriedCurrentChannel W) ∧
      (∃ π : Equiv.Perm (Quotient classes), ∀ i j,
        Quotient.mk classes i ≠ π (Quotient.mk classes j) → W i j = 0) ∧
      (∃ G : MarkedRectangularOperator R host host 0 0, ∃ u : P.field.K, u ≠ 0 ∧
        G.table.map embed =
          embed u • (C.physicalCarriedAtomChart W root * (C.physicalCarriedAtomChart W root)ᴴ)) ∧
      cable * ((1 : Matrix D D ℂ) ⊗ₖ J₀) = (J₁ ⊗ₖ (1 : Matrix D D ℂ)) * beta ∧
      betaᴴ * beta = 1 ∧ beta * betaᴴ = 1 ∧
      cableᴴ * (J₁ ⊗ₖ (1 : Matrix D D ℂ)) = ((1 : Matrix D D ℂ) ⊗ₖ J₀) * betaᴴ ∧
      beta * cornerRegisterEmbedding (sourceVacuum (X := D) root) =
        cornerRegisterEmbedding (targetVacuum (X := D) root) ∧
      A * ((1 : Matrix D D ℂ) ⊗ₖ ((coordinateCopy (C := I))ᴴ * J₀)) =
        (((coordinateCopy (C := I))ᴴ * J₁) ⊗ₖ (1 : Matrix D D ℂ)) * beta := by
  obtain ⟨bIso,bCoiso⟩ := oppositeProbePassage_unitary A iso coiso
  obtain ⟨twirl,twirlMate⟩ := NativeAnchoredChannel.mixedProbeChannel_of_companionCharged colour embed
    complete A (oppositeProbePassage A) (oppositeProbePassage A) bIso bCoiso bIso bCoiso
    (oppositeProbe_companion A hermitian) (oldCarrierPassage_hostUnit A rows)
    (oldCarrierPassage_turnedHostUnit A columns) Φ[V] Nat.one_pos source J jIso d E L
    mirror conjugate compatible edge left right e s eLive sLive readE readL
  exact C.exists_nativeBasedCurrentTransport_of_twirl root line typed complete finiteHost finiteSite
    V vIso vCoiso vUnit classes size sizeLive sizes average p component A iso coiso hermitian
    idempotent rows columns copy twirl twirlMate mirror conjugate compatible edge left right

end SymPlGH.TwoSorted.NativeUniformCodeModel
