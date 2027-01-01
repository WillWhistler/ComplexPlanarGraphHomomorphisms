module

public import SymPlGH.Problem.Native.NativeRestrictedMatrixProbe
public import SymPlGH.Problem.Native.NativePhysicalSaturationSpan
public import SymPlGH.Problem.Native.NativeAtomProbeChart

/-!
# The original probe passage on the common atom code

The common anchored expectation contributes its own saturated
physical span. Its native atom projector and the original
probe cable then place the exchange on the common code cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype D] [DecidableEq D] [Nonempty D]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "host" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)
local notation "pins" => physicalChannelNumbering colour
local notation "pin" => singleHostNumbering colour

/-- The actual partner passage restricts to the common code,
with its literal atom projector and its original probe identity. -/
theorem exists_nativeCommonCodeProbe
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (vacuum : Atom) (V : NativeProbePlacement R colour embed side probe J)
    (wire : MarkedRectangularOperator R site site 0 0) (t : P.field.K) (tLive : t ≠ 0)
    (identity : ∀ i j : I, wire.table (pin i) (pin j) = if i = j then t else 0)
    (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m x, P.rightFields.get (mirror.rightLabel m) x = conj (P.rightFields.get m x)) :
    ∃ s : P.field.K, NativeRestrictedProbe R embed host probe (C.physicalCodeAtomProbeChart vacuum) J s
      (restrictProbePassage (C.codeAtomProbeChart vacuum) V.matrixPassage) := by
  let B := C.codeAtomProbeChart vacuum
  have bIso : Bᴴ*B=1 := C.codeAtomProbeChart_isometry vacuum
  have native := C.member.1
  have mate : NativeAnchoredChannel R host pins embed C.expectationᴴ := by
    rw [show C.expectationᴴ = C.expectation from C.member.2.1]
    exact native
  obtain ⟨c,positive,Q,herm,projection,_,read,_⟩ :=
    native.exists_nativeChoiProjection colour embed complete finite C.expectation ‹Nonempty I›
  have live : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr positive.ne'
  have code : Q = B*Bᴴ := by
    rw [C.codeAtomProbeChart_projection vacuum]
    exact C.split.commutantChannel_eq_of_choiProjection C.transpose C.member.2.1 Q herm projection _ live read
  have saturated : adjacentChoiOperator (C.expectation * C.expectation) = (c : ℂ) • Q := by
    rw [C.member.2.2.eq]
    exact read
  have e (x y) := (congrArg embed (edge x y)).trans (compatible (P.block x y))
  have l (m x) := (congrArg embed (left m x)).trans (compatible (P.leftFields.get m x))
  have r (m x) := (congrArg embed (right m x)).trans (compatible (P.rightFields.get m x))
  obtain ⟨Z,hasFinite,U,mass,positiveMass,source,absorb,span⟩ :=
    C.exists_nativePhysicalSaturationSpan complete ‹Nonempty I› finite native mate Q projection _ live saturated
      mirror conj compatible e l r
  let _ : Fintype Z := hasFinite
  have chart (v : (I×I) → ℂ) : v ∈ krausColumnSpan U ↔ ∃ u : Atom → ℂ, B *ᵥ u = v := by
    rw [← span,code]
    constructor
    · intro h
      exact ⟨Bᴴ *ᵥ v,(Matrix.mulVec_mulVec v B Bᴴ).trans h⟩
    · rintro ⟨u,rfl⟩
      rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,bIso,Matrix.mul_one]
  obtain ⟨L,lRead⟩ := V.exists_nativeMatrixProbe complete wire t identity
  have lLive := V.matrixPlacementScale_ne_zero tLive
  have image := V.matrixProbe_image_saturated C complete finite U positiveMass source absorb L _ lLive lRead
    mirror conj compatible edge left right
  obtain ⟨G,s,sLive,readG⟩ := C.exists_nativeCodeAtomProbeIdentity complete vacuum
  exact ⟨_,V.restricted_matrix_probe (krausColumnSpan U) B bIso chart image L G _ s lLive sLive lRead readG⟩

end SymPlGH.TwoSorted.NativeUniformCodeModel
