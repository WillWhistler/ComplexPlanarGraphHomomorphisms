module

public import SymPlGH.Problem.Native.NativeCurrentBankSupport
public import SymPlGH.Problem.Native.NativeTransportedCurrentComponents
public import SymPlGH.Problem.Native.NativeWholeCarrierTwirl
public import SymPlGH.Problem.Native.NativeCarriedAtomProjector
public import SymPlGH.Core.OldCarrierCurrentDecoder

/-!
# Transport a based current through an actual carrier

The input and output are currents of the same native common
code. The cable and its inverse are read in their physical
charts. The output gets a placed support projection and
retains the marked vacuum and diagonal decoder.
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

omit [DecidableEq I] [Nonempty I] [Fintype D] [DecidableEq D] [Nonempty D] in
private theorem matrixClassAverage_setoid_injective {S T : Setoid I}
    (read : matrixClassAverage S = matrixClassAverage T) : S = T := by
  classical
  have support (S : Setoid I) (i j : I) : matrixClassAverage S i j ≠ 0 ↔ S.r i j := by
    unfold matrixClassAverage
    by_cases rel : S.r i j
    · rw [ite_eq_left rel]
      have positive := Finset.card_pos.mpr ⟨i,(mem_matrixAverageClass S).mpr (S.refl i)⟩
      exact iff_of_true (inv_ne_zero (Nat.cast_ne_zero.mpr positive.ne')) rel
    · rw [ite_eq_right rel]
      simp [rel]
  ext i j
  rw [← support S, ← support T, read]

/-- A whole two-rail cable with its actual reflected placement
transports a based current to another based current. Both remain
on the original physical shore, even for a carrier without a
distinguished state. -/
theorem exists_nativeBasedCurrentTransport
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
    (E : MarkedRectangularOperator R probe probe 0 0)
    (L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0)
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
  let U := Φ[V]
  obtain ⟨inputRank,inputChart⟩ := C.carriedCurrent_fullRank root V vIso vCoiso
  obtain ⟨nonnegative,inputSupport⟩ := C.carriedCurrent_support_of_components root V vUnit
    finiteSite classes size sizeLive sizes average p component
  obtain ⟨twirl,twirlMate,outputRank,cIso,_,image⟩ := C.native_whole_carrier_twirl complete finiteHost
    A iso coiso hermitian rows columns U inputRank Nat.one_pos source J jIso E L
    mirror conjugate compatible edge left right e s eLive sLive readE readL
  obtain ⟨W,wIso,wCoiso,wUnit,⟨permutation,atoms⟩,placed,output_chart,beta,slide,bIso,bCoiso,inverse,vac⟩ :=
    C.exists_nativeWholeCarrierRestriction complete finiteHost root line A rows columns U V
      vIso vCoiso vUnit inputChart (Nat.mul_pos Nat.one_pos Fintype.card_pos)
      outputRank twirl twirlMate cIso image
  have member (a : Atom) : (C.carriedAtomProbeChart W root).col a ∈
      krausColumnSpan (mixedProbeFactor A (oppositeProbePassage A) U) := by
    apply (output_chart _).mpr
    exact ⟨Pi.single a 1, Matrix.mulVec_single_one _ _⟩
  obtain ⟨outClasses,_,outPerm,_,_,outAverage,outSupport⟩ := C.transportedCurrent_components root line
    typed complete finiteSite A hermitian idempotent U V W wIso wUnit permutation atoms beta
    nonnegative inputSupport member slide vac
  have sameClasses : outClasses = classes := matrixClassAverage_setoid_injective
    (Matrix.map_injective Complex.ofReal_injective (outAverage.symm.trans average))
  subst outClasses
  obtain ⟨G,scale,live,projector⟩ := C.exists_nativeCarriedAtomProjector complete ‹Nonempty I›
    finiteHost Φ[W] Nat.one_pos placed W wIso wCoiso root (C.mem_carriedAtomKrausSpan W)
    mirror conjugate compatible edge left right
  refine ⟨W,beta,wIso,wCoiso,wUnit,⟨permutation,atoms⟩,placed,⟨outPerm,outSupport⟩,
    ⟨G,scale,live,projector⟩,slide,bIso,bCoiso,inverse,vac,?_⟩
  exact oldCarrierCurrentDecoder_of_copyNatural A iso coiso copy _ _ beta slide

end SymPlGH.TwoSorted.NativeUniformCodeModel
