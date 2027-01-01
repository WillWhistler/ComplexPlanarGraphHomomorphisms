module

public import SymPlGH.Problem.Native.NativeAnchoredProjections
public import SymPlGH.Problem.Marked.MarkedChannelRotation
public import SymPlGH.Core.RotatedGramChannel

/-!
# Native Choi rotation and its normalized range projection

A literal four-port neutral channel may be cut at the next
boundary position. Its turn is the Kraus Gram, and finite type
on the same physical word forces a single positive eigenvalue.
The range projection retains an exact field multiplier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Matrix Classical ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {I : Type}

local notation "twoSites[" s "]" => MarkedRectangularOperator.neutralChannelWord s

/-- Two consecutive physical pins, in matrix-entry order. -/
def physicalChannelNumbering (colour : I ↪ (Fin l ⊕ Fin r)) :
    (I × I) ↪ (Fin 2 → Fin l ⊕ Fin r) where
  toFun p := ![colour p.1,colour p.2]
  inj' := by
    intro a b h
    exact Prod.ext (colour.injective (congrFun h 0)) (colour.injective (congrFun h 1))

/-- The physical channel numbering covers every colour on its side. -/
theorem physicalChannelNumbering_complete (colour : I ↪ (Fin l ⊕ Fin r)) {side : Bool}
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (p : Fin 2 → Fin l ⊕ Fin r) (typed : ∀ j, shoreSide (p j) = twoSites[side] j) :
    p ∈ Set.range (physicalChannelNumbering colour) := by
  obtain ⟨a,ha⟩ := complete (p 0) (typed 0)
  obtain ⟨b,hb⟩ := complete (p 1) (typed 1)
  refine ⟨(a,b),funext fun i => ?_⟩
  fin_cases i
  · exact ha
  · exact hb

variable {R : ResiduePalette P} {side : Bool}
  (colour : I ↪ (Fin l ⊕ Fin r)) (embed : P.field.K →+* ℂ)

/-- The rotated neutral physical channel reads as the Choi rotation of the channel. -/
theorem neutralPhysicalChannel_rotate_read
    (G : MarkedRectangularOperator R twoSites[side] twoSites[side] (fun _ => 0) (fun _ => 0))
    (A : Matrix (I × I) (I × I) ℂ) (scale : P.field.K)
    (read : (G.table.submatrix (physicalChannelNumbering colour) (physicalChannelNumbering colour)).map embed =
      embed scale • A) :
    (G.rotateNeutralChannel.table.submatrix (physicalChannelNumbering colour) (physicalChannelNumbering colour)).map embed =
      embed scale • adjacentChoiOperator A := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change embed (G.rotateNeutralChannel.table ![colour a,colour b] ![colour c,colour d]) = _
  rw [G.table_rotateNeutralChannel]
  exact congrArg (fun M : Matrix (I × I) (I × I) ℂ => M (c,a) (d,b)) read

private theorem exactFieldScale_of_projectionRead {J : Type} [Fintype J]
    (V : Matrix J J P.field.K) (Q : Matrix J J ℂ) (scalar : ℂ) (live : scalar ≠ 0)
    (nonzero : Q ≠ 0) (projection : IsIdempotentElem Q)
    (read : V.map embed = scalar • Q) :
    ∃ s : P.field.K, s ≠ 0 ∧ V.map embed = embed s • Q := by
  obtain ⟨i,j,h⟩ : ∃ i j, Q i j ≠ 0 := by
    by_contra! zero
    apply nonzero
    ext i j
    exact zero i j
  have entryLive : embed (V i j) ≠ 0 := by
    have value := congrArg (fun A : Matrix J J ℂ => A i j) read
    change embed (V i j) = scalar * Q i j at value
    rw [value]
    exact mul_ne_zero live h
  let s := (V*V) i j / V i j
  have square : (V*V).map embed = scalar • V.map embed := by
    rw [Matrix.map_mul,read,Matrix.smul_mul,Matrix.mul_smul,projection.eq]
  have squareEntry : embed ((V*V) i j) = scalar * embed (V i j) :=
    congrArg (fun A : Matrix J J ℂ => A i j) square
  have scaleRead : embed s = scalar := by
    change embed ((V*V) i j / V i j) = _
    rw [map_div₀,squareEntry,mul_div_cancel_right₀ _ entryLive]
  exact ⟨s,(map_ne_zero embed).mp (scaleRead.symm ▸ live),by rwa [scaleRead]⟩

variable [Fintype I] [DecidableEq I]
  (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
  (finite : (ResidueBoundaryGadget.rays R (operatorContour twoSites[side] twoSites[side])).Finite)

include complete finite in
/-- The literal rotated Kraus Gram has one positive eigenvalue.
Normalize on the same gadget using an exact coefficient-field
scalar determined by one nonzero entry of its square. -/
theorem exists_nativeChoiProjection_of_actualKraus
    (A : Matrix (I × I) (I × I) ℂ)
    (placement : ∃ G : MarkedRectangularOperator R twoSites[side] twoSites[side]
        (fun _ => 0) (fun _ => 0),
      ∃ scalar : P.field.K, scalar ≠ 0 ∧
        (G.table.submatrix (physicalChannelNumbering colour) (physicalChannelNumbering colour)).map embed =
          embed scalar • A)
    (kraus : ∃ (J : Type) (_ : Fintype J) (U : Matrix (I × I) J ℂ) (mass : ℕ),
      A = normalizedGramChannel U mass)
    (nonzero : A ≠ 0) :
    ∃ mu : ℝ, 0 < mu ∧ ∃ Q : Matrix (I × I) (I × I) ℂ,
      Q.IsHermitian ∧ IsIdempotentElem Q ∧ Q ≠ 0 ∧ adjacentChoiOperator A = (mu : ℂ) • Q ∧
      ∃ G : MarkedRectangularOperator R twoSites[side] twoSites[side] (fun _ => 0) (fun _ => 0),
        ∃ scale : P.field.K, scale ≠ 0 ∧
          (G.table.submatrix (physicalChannelNumbering colour) (physicalChannelNumbering colour)).map embed =
            embed scale • Q := by
  obtain ⟨G,s,sLive,h⟩ := placement
  have turn := neutralPhysicalChannel_rotate_read colour embed G A s h
  have rays := G.rotateNeutralChannel.finite_serialPowerRays_of_typedRead (physicalChannelNumbering colour)
    (physicalChannelNumbering_complete colour complete) embed _ _ ((map_ne_zero embed).mpr sLive) turn finite
  have nonzeroChoi : adjacentChoiOperator A ≠ 0 := by
    intro zero
    apply nonzero
    exact adjacentChoiOperator_injective (zero.trans
      (show adjacentChoiOperator (0 : Matrix (I × I) (I × I) ℂ) = 0 by rfl).symm)
  have positiveChoi : (adjacentChoiOperator A).PosSemidef := by
    obtain ⟨J,_,V,m,read⟩ := kraus
    rw [read]
    exact adjacentChoiOperator_normalizedGramChannel_posSemidef V m
  obtain ⟨mu,positive,Q,hermitian,projection,live,read⟩ :=
    exists_projector_of_finite_psd_powerRays (adjacentChoiOperator A) positiveChoi nonzeroChoi rays
  have normalized : (G.rotateNeutralChannel.table.submatrix
      (physicalChannelNumbering colour) (physicalChannelNumbering colour)).map embed =
        (embed s * (mu : ℂ)) • Q := by rw [turn,read,smul_smul]
  refine ⟨mu,positive,Q,hermitian,projection,live,read,G.rotateNeutralChannel,?_⟩
  exact exactFieldScale_of_projectionRead embed _ Q _
    (mul_ne_zero ((map_ne_zero embed).mpr sLive) (Complex.ofReal_ne_zero.mpr positive.ne'))
    live projection normalized

namespace NativeAnchoredChannel

include complete finite in
/-- The uniform anchor supplies nonvanishing for the Choi
calibration of a native anchored channel. -/
theorem exists_nativeChoiProjection (A : Matrix (I × I) (I × I) ℂ)
    (native : NativeAnchoredChannel R twoSites[side] (physicalChannelNumbering colour) embed A)
    (inhabited : Nonempty I) :
    ∃ mu : ℝ, 0 < mu ∧ ∃ Q : Matrix (I × I) (I × I) ℂ,
      Q.IsHermitian ∧ IsIdempotentElem Q ∧ Q ≠ 0 ∧ adjacentChoiOperator A = (mu : ℂ) • Q ∧
      ∃ G : MarkedRectangularOperator R twoSites[side] twoSites[side] (fun _ => 0) (fun _ => 0),
        ∃ scale : P.field.K, scale ≠ 0 ∧
          (G.table.submatrix (physicalChannelNumbering colour) (physicalChannelNumbering colour)).map embed =
            embed scale • Q := by
  refine exists_nativeChoiProjection_of_actualKraus colour embed complete finite A native.placement ?_ ?_
  · obtain ⟨J,hasFinite,U,m,_,read⟩ := native.kraus
    exact ⟨J,hasFinite,U,m,read⟩
  · obtain ⟨i⟩ := inhabited
    intro zero
    have fixed := native.uniform
    rw [zero,Matrix.zero_mulVec] at fixed
    exact zero_ne_one (congrFun fixed (i,i))

end NativeAnchoredChannel

end SymPlGH.TwoSorted
