module

public import SymPlGH.Problem.Native.NativeLetterFirstTrace
public import SymPlGH.Problem.Native.NativeLetterEndHalfBraid
public import SymPlGH.Core.ProbeEndBraidFactorization
public import SymPlGH.Core.ProbeExchangeAdjointCopy
public import SymPlGH.Core.SuccessivePassageMatrixPlacement

/-!
# Transport the original exchange through its whole signed letter

The original two code orders determine two native cables. The
normalized trace of their exchange conjugation places the
transported exchange at the same retained cuts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH CopyPartition Matrix
open scoped Matrix Kronecker

variable {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I A B X : Type} [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin n → Bool}

local notation "palette" => D.residuePalette
local notation "embed" => D.presentation.field.complexEmbedding
local notation "Id[" T "]" => (1 : Matrix T T ℂ)

variable {p : Fin a → D.residuePalette.PortCurrent} {q : Fin b → D.residuePalette.PortCurrent}
  {t : Fin n → D.residuePalette.PortCurrent}
  {Q : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding u p A}
  {S : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding v q B}
  {L : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding w t X}
  {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ}
  {C : Matrix (B × A) (A × B) ℂ}
  (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)

namespace NativePacketCut.PaidMap

/-- Place the right code passage first and the left code passage
second. The actual shared chart is the intermediate cut. -/
def throughCodePair
    (F : (Q.tensor L).PaidMap (L.tensor Q) f) (G : (S.tensor L).PaidMap (L.tensor S) g) :
    ((Q.tensor S).tensor L).PaidMap (L.tensor (Q.tensor S)) (successiveCablePassage f g) := by
  let right : ((Q.tensor S).tensor L).PaidMap (Q.tensor (L.tensor S))
      ((Id[A] ⊗ₖ g).submatrix id (Equiv.prodAssoc A B X)) :=
    ((identity Q).tensor G).associateInputLeft
  let left : (Q.tensor (L.tensor S)).PaidMap (L.tensor (Q.tensor S))
      ((f ⊗ₖ Id[B]).submatrix (Equiv.prodAssoc X A B).symm (Equiv.prodAssoc A X B).symm) :=
    ((F.tensor (identity S)).associateInputRight).associateOutputRight
  let cable := right.series left
  exact ⟨cable.placed,cable.scale,cable.read.trans (congrArg (fun m =>
    ((Q.tensor S).tensor L).multiplier (L.tensor (Q.tensor S)) cable.scale •
      ((L.tensor (Q.tensor S)).chart * m * ((Q.tensor S).tensor L).chartᴴ))
    (successiveCablePassage_eq_placements f g).symm)⟩

end NativePacketCut.PaidMap

namespace FramedProductData

include control in
/-- Trace the physical conjugation of the original exchange. The
inverse End-space braid supplies the analytic factorization
on exactly the same carrier. -/
theorem exists_paidTransportedCodeExchange_of_inverseBraid [Nonempty X]
    (F : (Q.tensor L).PaidMap (L.tensor Q) f) (G : (S.tensor L).PaidMap (L.tensor S) g)
    (H : (Q.tensor S).PaidMap (S.tensor Q) C) (lawsF : CheckerboardBlockProjections f)
    (lawsG : CheckerboardBlockProjections g) (iso : Cᴴ * C = 1) (coiso : C * Cᴴ = 1)
    (reflect : ∀ y x, C y x = C x.swap y.swap)
    (braid : ProbeHalfBraid Cᴴ (mixedProbePassage g g) (mixedProbePassage f f)) :
    let M := successiveCablePassage g f * (C ⊗ₖ Id[X]) * (successiveCablePassage f g)ᴴ
    let T := (Fintype.card X : ℂ)⁻¹ • traceFirstFactor M
    Nonempty ((Q.tensor S).PaidMap (S.tensor Q) T) ∧ Tᴴ * T = 1 ∧ T * Tᴴ = 1 ∧
      successiveCablePassage g f * (C ⊗ₖ Id[X]) = (Id[X] ⊗ₖ T) * successiveCablePassage f g := by
  intro M T
  let U := successiveCablePassage f g
  let V := successiveCablePassage g f
  let c := C ⊗ₖ Id[X]
  let entering := F.throughCodePair D G
  let leaving := G.throughCodePair D F
  have gauges : (L.tensor (Q.tensor S)).gauge = ((Q.tensor S).tensor L).gauge := mul_comm _ _
  have square : embed (1 : D.presentation.field.K) =
      star (((L.tensor (Q.tensor S)).gauge / ((Q.tensor S).tensor L).gauge : ℂˣ) : ℂ) *
        (((L.tensor (Q.tensor S)).gauge / ((Q.tensor S).tensor L).gauge : ℂˣ) : ℂ) := by
    simp [gauges]
  let entered := entering.adjointOfGauge control.mirror control.conjugate control.compatible
    control.edge control.left control.right 1 square
  let exchanged := (entered.series (H.tensor (NativePacketCut.PaidMap.identity L))).series leaving
  let physical : (L.tensor (Q.tensor S)).PaidMap (L.tensor (S.tensor Q)) M :=
    ⟨exchanged.placed,exchanged.scale,exchanged.read.trans (congrArg (fun m =>
      (L.tensor (Q.tensor S)).multiplier (L.tensor (S.tensor Q)) exchanged.scale •
        ((L.tensor (S.tensor Q)).chart * m * (L.tensor (Q.tensor S)).chartᴴ))
      (Matrix.mul_assoc V c Uᴴ).symm)⟩
  have factor : M = Id[X] ⊗ₖ T := wholeHostExchange_factorization f g C lawsF lawsG reflect braid
  have unitU : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := successiveCablePassage_unitary f g
    lawsF.unitary.1 lawsF.unitary.2 lawsG.unitary.1 lawsG.unitary.2
  have unitV : Vᴴ * V = 1 ∧ V * Vᴴ = 1 := successiveCablePassage_unitary g f
    lawsG.unitary.1 lawsG.unitary.2 lawsF.unitary.1 lawsF.unitary.2
  have unitC : cᴴ * c = 1 ∧ c * cᴴ = 1 := by
    simp only [c,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,iso,coiso,Matrix.one_mul,Matrix.one_kronecker_one,and_self]
  have minv : Mᴴ * M = 1 := calc
    _ = U * (cᴴ * (Vᴴ * V) * c) * Uᴴ := by
      simp only [M,U,V,c,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    _ = _ := by simp only [unitV.1,Matrix.mul_one,unitC.1,unitU.2]
  have mout : M * Mᴴ = 1 := calc
    _ = V * (c * (Uᴴ * U) * cᴴ) * Vᴴ := by
      simp only [M,U,V,c,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    _ = _ := by simp only [unitU.1,Matrix.mul_one,unitC.2,unitV.2]
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨⟨physical.normalizedTraceFirst control⟩,?_,?_,?_⟩
  · rw [factor,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul] at minv
    ext j i
    simpa only [Matrix.kronecker_apply,Matrix.one_apply_eq,one_mul,Matrix.one_apply,
      Prod.mk.injEq,true_and] using congrFun (congrFun minv (x,j)) (x,i)
  · rw [factor,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul] at mout
    ext j i
    simpa only [Matrix.kronecker_apply,Matrix.one_apply_eq,one_mul,Matrix.one_apply,
      Prod.mk.injEq,true_and] using congrFun (congrFun mout (x,j)) (x,i)
  · have slide := congrArg (· * U) factor
    change (V * c * Uᴴ) * U = _ at slide
    simpa only [Matrix.mul_assoc,unitU.1,Matrix.mul_one] using slide

include control in
/-- A finite ray set at the reversed doubled-letter contour gives
the genuine inverse half-braid. Its exchange is the reflected
original placement, with the two original code factors swapped. -/
theorem paidCodeExchange_inverseEndBraid [Nonempty A] [Nonempty B] [Nonempty X]
    (F : (Q.tensor L).PaidMap (L.tensor Q) f) (G : (S.tensor L).PaidMap (L.tensor S) g)
    (H : (Q.tensor S).PaidMap (S.tensor Q) C) (lawsF : CheckerboardBlockProjections f)
    (lawsG : CheckerboardBlockProjections g) (iso : Cᴴ * C = 1) (coiso : C * Cᴴ = 1)
    (copyFirst : MatrixPassNatural (successiveCablePassage C C) C (coordinateCopy (C := A))ᴴ)
    (copySecond : MatrixPassNatural (successiveCablePassage (secondProbeExchange C) (secondProbeExchange C))
      (secondProbeExchange C) (coordinateCopy (C := B))ᴴ)
    (units : ProbeExchangeUnits C)
    (copyQ : Q.PaidMap (Q.tensor Q) (coordinateCopy (C := A)))
    (copyS : S.PaidMap (S.tensor S) (coordinateCopy (C := B)))
    (gaugeQ : Q.gauge = 1) (gaugeS : S.gauge = 1)
    (finite : (ResidueBoundaryGadget.rays palette
      (operatorContour (fiveRailWord v u (Fin.append w (w ∘ Fin.rev)))
        (fiveRailWord v u (Fin.append w (w ∘ Fin.rev))))).Finite) :
    ProbeHalfBraid Cᴴ (mixedProbePassage g g) (mixedProbePassage f f) := by
  have swapGauge : (S.tensor Q).gauge = (Q.tensor S).gauge := mul_comm _ _
  have square : embed (1 : D.presentation.field.K) =
      star (((S.tensor Q).gauge / (Q.tensor S).gauge : ℂˣ) : ℂ) *
        (((S.tensor Q).gauge / (Q.tensor S).gauge : ℂˣ) : ℂ) := by
    simp [swapGauge]
  let reversed := H.adjointOfGauge control.mirror control.conjugate control.compatible
    control.edge control.left control.right 1 square
  have reversedIso : (Cᴴ)ᴴ * Cᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose,coiso]
  have reversedCoiso : Cᴴ * (Cᴴ)ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose,iso]
  have firstUnit (j : A) : ∑ i, passageBlock C j i = 1 := by
    ext x y
    simpa only [passageBlock,Matrix.sum_apply,Matrix.one_apply] using units.first x j y
  have secondUnit (j : B) : ∑ i, passageBlock (secondProbeExchange C) j i = 1 := by
    ext x y
    rw [Matrix.sum_apply,Matrix.one_apply]
    exact units.second j x y
  have secondIso : (secondProbeExchange C)ᴴ * secondProbeExchange C = 1 ∧
      secondProbeExchange C * (secondProbeExchange C)ᴴ = 1 :=
    reindexPassage_unitary (Equiv.prodComm A B) (Equiv.prodComm B A) C iso coiso
  have back : secondProbeExchange (secondProbeExchange C)ᴴ = Cᴴ := by
    ext ⟨j,i⟩ ⟨v,u⟩
    rfl
  have copyInvFirst : MatrixPassNatural (successiveCablePassage Cᴴ Cᴴ) Cᴴ (coordinateCopy (C := B))ᴴ := by
    simpa only [back] using secondProbeExchange_adjoint_copyNatural
      (secondProbeExchange C) secondIso.1 secondIso.2 copySecond secondUnit
  exact D.probeHalfBraid_of_paidLetterEnd control G F reversed lawsG lawsF reversedIso reversedCoiso
    copyInvFirst (secondProbeExchange_adjoint_copyNatural C iso coiso copyFirst firstUnit)
    (units.adjoint (probeExchange_reflection C iso coiso copyFirst copySecond))
    copyS copyQ gaugeS gaugeQ finite

end FramedProductData
end SymPlGH.TwoSorted
