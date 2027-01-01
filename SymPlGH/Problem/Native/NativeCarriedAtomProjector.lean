module

public import SymPlGH.Problem.Native.NativeSaturatedHalfBraid
public import SymPlGH.Problem.Native.NativePhysicalHostChart

/-!
# The native projector of the two-sided reader's chart

The physical Kraus span fixes the projection uniquely. Rotating
the coefficient conjugate of the native current gives its placed
projector, with a multiplier in the original exact field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "K" => physicalPinChart pins

/-- Retain the literal physical inclusion of the same carried
atoms used in the right and left reader. -/
def physicalCarriedAtomChart (W : Matrix I I ℂ) (vacuum : Atom) :
    Matrix (Fin 2 → Fin l ⊕ Fin r) Atom ℂ :=
  K * C.carriedAtomProbeChart W vacuum

/-- The chart from the same physical Kraus span has its literal
support projector on the original ordered host cut. -/
theorem exists_nativeCarriedAtomProjector
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (inhabited : Nonempty I)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (U : Matrix (I×I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (source : NativeAnchoredChannel R host pins embed (normalizedGramChannel U mass))
    (W : Matrix I I ℂ) (iso : Wᴴ*W=1) (coiso : W*Wᴴ=1)
    (vacuum : Atom)
    (span : ∀ X : Matrix I I ℂ, entries X ∈ krausColumnSpan U ↔
      ∃ c : Atom → ℂ, X = ∑ a, c a • (W*C.split.codeAtom a))
    (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m y, embed (P.rightFields.get (mirror.rightLabel m) y) = star (embed (P.rightFields.get m y))) :
    ∃ G : MarkedRectangularOperator R host host 0 0, ∃ s : P.field.K, s ≠ 0 ∧
      G.table.map embed = embed s • (C.physicalCarriedAtomChart W vacuum * (C.physicalCarriedAtomChart W vacuum)ᴴ) := by
  let V := U.map (starRingEnd ℂ)
  have bar := source.conjugate_coefficients mirror conj compatible edge left right
  rw [normalizedGramChannel_mapStar] at bar
  obtain ⟨mu,muPos,Q,herm,projector,_,choi,⟨G,s,sLive,read⟩⟩ :=
    bar.exists_nativeChoiProjection colour embed complete finite (normalizedGramChannel V mass) inhabited
  let J := C.carriedAtomProbeChart W vacuum
  have ji : Jᴴ*J=1 := C.carriedAtomProbeChart_isometry W iso coiso vacuum
  have double : V.map (starRingEnd ℂ) = U := by
    ext i z
    exact star_star (U i z)
  have qFix (v : I×I → ℂ) : Q *ᵥ v = v ↔ v ∈ krausColumnSpan U := by
    rw [← double]
    exact fixed_iff_mem_conjugatedKrausSpan V positive Q projector _
      (Complex.ofReal_ne_zero.mpr muPos.ne') choi v
  have jFix (v : I×I → ℂ) : (J*Jᴴ) *ᵥ v = v ↔ ∃ w : Atom → ℂ, J *ᵥ w = v := by
    constructor
    · intro h
      exact ⟨Jᴴ *ᵥ v,by rwa [Matrix.mulVec_mulVec]⟩
    · rintro ⟨w,rfl⟩
      rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,ji,Matrix.mul_one]
  have jHerm : (J*Jᴴ).IsHermitian := by
    change (J*Jᴴ)ᴴ = J*Jᴴ
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have jProj : IsIdempotentElem (J*Jᴴ) := by
    change (J*Jᴴ)*(J*Jᴴ)=J*Jᴴ
    rw [Matrix.mul_assoc J,← Matrix.mul_assoc Jᴴ,ji,Matrix.one_mul]
  have same : Q = J*Jᴴ :=
    eq_of_hermitianProjection_same_fixed Q (J*Jᴴ) herm jHerm projector jProj
      (fun v => (qFix v).trans ((C.carriedAtomProbeChart_range W vacuum _ span v).trans (jFix v).symm))
  refine ⟨G,s,sLive,?_⟩
  rw [nativeChannelTable_support colour embed complete G Q s read,same]
  unfold physicalCarriedAtomChart
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,J]

end SymPlGH.TwoSorted.NativeUniformCodeModel
