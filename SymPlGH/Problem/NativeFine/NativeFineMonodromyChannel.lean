module

public import SymPlGH.Problem.SupportedUnitaryHostExpectation
public import SymPlGH.Problem.Native.NativeNeutralProbeFamily
public import SymPlGH.Core.SplitExpectationCodeAtoms

/-!
# Self monodromy has both coefficient families in the fine code

The same placed exchange is used twice. Closing the ancillary
factor at either side gives an actual anchored expectation.
The common expectation places its coefficients in the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open Matrix
open scoped Classical Matrix Kronecker

namespace SymPlGH.CopyPartition

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {R : Matrix (J × I) (I × J) ℂ}

/-- The two coefficient unit sums flip arbitrary columns on
the original single-factor uniform subspaces. -/
theorem ProbeExchangeUnits.mulVec_flips (laws : ProbeExchangeUnits R) :
    (∀ x : J → ℂ, R *ᵥ (fun p => x p.2) = fun p => x p.1) ∧
    (∀ x : I → ℂ, R *ᵥ (fun p => x p.1) = fun p => x p.2) := by
  constructor
  · intro x
    funext ⟨a,b⟩
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,laws.first,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  · intro x
    funext ⟨a,b⟩
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,← Finset.sum_mul,
      laws.second,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end SymPlGH.CopyPartition

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "emb" => P.field.complexEmbedding

/-- The Kraus coefficients of every actual expectation fixing
both anchors belong to the commutant of the common one. -/
theorem SupportedAnchoredExpectation.kraus_mem_commonCode
    {n : ℕ} {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    {word : Fin n → Bool} {current : Fin n → R.PortCurrent}
    {J : Matrix (Fin n → Fin l ⊕ Fin r) (I × I) ℂ}
    {E : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I E)
    (common : ∀ B, SupportedAnchoredExpectation (I := I) R word current J B → B * E = E)
    (U : Matrix (I × I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (placed : SupportedAnchoredExpectation (I := I) R word current J (normalizedGramChannel U mass))
    (z : Z) :
    D.commutantChannel *ᵥ entries (adjacentKraus U z) = entries (adjacentKraus U z) := by
  let B := normalizedGramChannel U mass
  apply D.commutantChannel_fixes_of_commutes
  intro X fixed
  have transport : B *ᵥ entries X = entries X := by
    calc
      _ = B *ᵥ (E *ᵥ entries X) := by rw [fixed]
      _ = _ := by rw [Matrix.mulVec_mulVec,common B placed,fixed]
  have backward : Bᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1 := by
    rw [show Bᴴ = B from placed.hermitian.eq]
    exact placed.identity
  exact ((normalizedGramChannel_fixed_iff_commutes_of_identities U positive placed.identity backward X).mp
    transport z).1

namespace NativeNeutralProbeFamily

variable {Z : Type} {V : Z → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Nonempty (V i)] (F : NativeNeutralProbeFamily R V)

set_option backward.isDefEq.respectTransparency.types false in
/-- The two native host channels of a self-monodromy use the
same fine chart and both belong to its anchored family. -/
theorem selfMonodromy_expectations (i : Z)
    (real : ∀ x a, star (F.chart i x a) = F.chart i x a)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ j a, emb (P.leftFields.get (M.leftLabel j) a) = star (emb (P.leftFields.get j a)))
    (right : ∀ j b, emb (P.rightFields.get (M.rightLabel j) b) = star (emb (P.rightFields.get j b)))
    (finite : (ResidueBoundaryGadget.rays R
      (operatorContour (neutralChannelWord (F.shore i)) (neutralChannelWord (F.shore i)))).Finite) :
    let W := neutralChannelWord (F.shore i)
    let J := orderedProductChart (F.chart i) (F.chart i)
    let A := (F.exchange i i).exchange
    let T := A * A
    let swap := Equiv.prodComm (V i) (V i)
    SupportedAnchoredExpectation (I := V i) R W 0 J (unitaryHostChannel T) ∧
    SupportedAnchoredExpectation (I := V i) R W 0 J (unitaryHostChannel (T.submatrix swap swap)) := by
  intro W J A T swap
  let X := F.exchange i i
  have leg : A ∈ R.currentCodeMapBank W W 0 0 J J :=
    ⟨X.placement,X.scale,X.scaleLive,X.read⟩
  have pairIso := orderedProductChart_isometry _ _ (F.isometry i) (F.isometry i)
  have actual : T ∈ R.currentCodeMapBank W W 0 0 J J :=
    R.currentCodeMapBank_series (B := J) (by convert pairIso) leg leg
  have turnRead : (adjacentChoiOperator (adjacentChoiOperator T))ᵀ = T.submatrix swap swap := by
    ext p q
    rfl
  have swapped : T.submatrix swap swap ∈ R.currentCodeMapBank W W 0 0 J J := by
    rw [← turnRead]
    exact R.currentCodeMapBank_transposeNeutral (F.chart i) real
      (R.currentCodeMapBank_adjacentChoi (F.chart i) real
        (R.currentCodeMapBank_adjacentChoi (F.chart i) real actual))
  have hT : Tᴴ * T = 1 ∧ T * Tᴴ = 1 := by
    constructor
    · change (A*A)ᴴ * (A*A) = 1
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A,
        X.iso,Matrix.one_mul,X.iso]
    · change (A*A) * (A*A)ᴴ = 1
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc A Aᴴ,
        X.coiso,Matrix.one_mul,X.coiso]
  have hS := reindexPassage_unitary swap swap T hT.1 hT.2
  have flip := X.units.mulVec_flips
  have uniformL (w : V i → ℂ) : T *ᵥ (fun p => w p.2) = fun p => w p.2 := by
    change (A*A) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec,flip.1,flip.2]
  have uniformR (w : V i → ℂ) : T *ᵥ (fun p => w p.1) = fun p => w p.1 := by
    change (A*A) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec,flip.2,flip.1]
  have uniformSL (w : V i → ℂ) : T.submatrix swap swap *ᵥ (fun p => w p.2) = fun p => w p.2 := by
    rw [Matrix.submatrix_mulVec_equiv]
    change (T *ᵥ (fun p => w p.1)) ∘ swap = _
    rw [uniformR]
    rfl
  have uniformSR (w : V i → ℂ) : T.submatrix swap swap *ᵥ (fun p => w p.1) = fun p => w p.1 := by
    rw [Matrix.submatrix_mulVec_equiv]
    change (T *ᵥ (fun p => w p.2)) ∘ swap = _
    rw [uniformL]
    rfl
  let eta : V i → ℂ := 1
  have live : eta ≠ 0 := by
    intro zero
    obtain ⟨a⟩ := (inferInstance : Nonempty (V i))
    exact one_ne_zero (congrFun zero a)
  have oneLeft (v : V i → ℂ) :
      T *ᵥ (fun p => v p.1 * eta p.2) = fun p => v p.1 * eta p.2 := by
    simpa only [eta,Pi.one_apply,mul_one] using uniformR v
  have oneRight (v : V i → ℂ) :
      T.submatrix swap swap *ᵥ (fun p => v p.1 * eta p.2) = fun p => v p.1 * eta p.2 := by
    simpa only [eta,Pi.one_apply,mul_one] using uniformSR v
  exact ⟨SupportedAnchoredExpectation.of_paidUnitary (side := F.shore i) (F.chart i)
    M conj keep edge left right (F.isometry i) real actual hT.1 hT.2 uniformL eta live oneLeft finite,
    SupportedAnchoredExpectation.of_paidUnitary (side := F.shore i) (F.chart i)
    M conj keep edge left right (F.isometry i) real swapped hS.1 hS.2 uniformSL eta live oneRight finite⟩

end NativeNeutralProbeFamily
end SymPlGH.TwoSorted
