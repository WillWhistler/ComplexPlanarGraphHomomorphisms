module

public import SymPlGH.Problem.Native.NativeOwnerBankChart
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardReturnSquare

/-!
# A unitary representative determines its saturated bank range

The carried atom spaces have equal finite dimension. Containing
the chosen unitary of another carried space already gives the
inclusion, because multiplication by every common atom stays
inside the receiving space.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBasedCurrentPlacement

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} {root : Fin C.split.blockCount} {classes : Setoid I}

local notation "Atom" => Fin C.split.blockCount
local notation "A" => C.split.codeAtom

/-- Membership is the literal common-atom expansion on the
original two ordered colour rails. -/
theorem mem_occupiedRange_iff (M : NativeBasedCurrentPlacement C root classes) (X : Matrix I I ℂ) :
    entries X ∈ M.occupiedRange ↔ ∃ c : Atom → ℂ, X = ∑ g, c g • (M.representative * A g) := by
  let W := M.representative
  let F := leftKrausFactor W (C.codeAtomMatrix.submatrix Prod.swap id)
  change (∃ v, C.carriedAtomProbeChart W root *ᵥ v = entries X) ↔ _
  exact (C.carriedAtomProbeChart_range W root (krausColumnSpan F)
    (C.mem_carriedAtomKrausSpan W) (entries X)).symm.trans (C.mem_carriedAtomKrausSpan W X)

/-- In the original chart the orthogonal projector of a bank
range is the normalized product of its chosen chart and adjoint. -/
def occupiedProjector (M : NativeBasedCurrentPlacement C root classes) : Matrix (I × I) (I × I) ℂ :=
  let J := C.carriedAtomProbeChart M.representative root
  J * Jᴴ

/-- A vector is fixed by the occupied projector exactly when it lies in the occupied range. -/
theorem occupiedProjector_mulVec_eq_iff (M : NativeBasedCurrentPlacement C root classes) (v : I × I → ℂ) :
    M.occupiedProjector *ᵥ v = v ↔ v ∈ M.occupiedRange := by
  let J := C.carriedAtomProbeChart M.representative root
  have iso : Jᴴ * J = 1 := C.carriedAtomProbeChart_isometry M.representative M.iso M.coiso root
  change (J * Jᴴ) *ᵥ v = v ↔ ∃ a, J *ᵥ a = v
  constructor
  · intro fixed
    exact ⟨Jᴴ *ᵥ v, by rw [Matrix.mulVec_mulVec,fixed]⟩
  · rintro ⟨a,rfl⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, iso, Matrix.mul_one]

private theorem occupiedRange_finrank (M : NativeBasedCurrentPlacement C root classes) :
    Module.finrank ℂ M.occupiedRange = C.split.blockCount := by
  let J := C.carriedAtomProbeChart M.representative root
  have iso : Jᴴ * J = 1 := C.carriedAtomProbeChart_isometry M.representative M.iso M.coiso root
  have injective : Function.Injective J.mulVecLin := by
    intro a b same
    change J *ᵥ a = J *ᵥ b at same
    have cancel := congrArg (fun v => Jᴴ *ᵥ v) same
    simpa only [Matrix.mulVec_mulVec,iso,Matrix.one_mulVec] using cancel
  change Module.finrank ℂ (LinearMap.range J.mulVecLin) = _
  rw [← (LinearEquiv.ofInjective J.mulVecLin injective).finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

/-- A candidate containing the original representative contains
its whole saturation and has equal dimension. This identifies
the original bank label. -/
theorem occupiedRange_eq_of_mem_representative (U V : NativeBasedCurrentPlacement C root classes)
    (contains : entries U.representative ∈ V.occupiedRange) : U.occupiedRange = V.occupiedRange := by
  obtain ⟨a,read⟩ := (V.mem_occupiedRange_iff U.representative).mp contains
  have coeff (g : Atom) : U.representative * A g = a g • (V.representative * A g) := by
    calc
      _ = (∑ t, a t • (V.representative * A t)) * A g := congrArg (· * A g) read
      _ = _ := by
        rw [Matrix.sum_mul]
        simp only [Matrix.smul_mul,Matrix.mul_assoc V.representative,C.split.codeAtom_mul]
        rw [Finset.sum_eq_single g]
        · rw [ite_eq_left rfl]
        · intro x _ different
          rw [ite_eq_right different,Matrix.mul_zero,smul_zero]
        · intro missing
          exact (missing (Finset.mem_univ _)).elim
  apply Submodule.eq_of_le_of_finrank_le
  · intro v inside
    let X : Matrix I I ℂ := Matrix.of fun i j => v (i,j)
    change entries X ∈ V.occupiedRange
    change entries X ∈ U.occupiedRange at inside
    obtain ⟨b,form⟩ := (U.mem_occupiedRange_iff X).mp inside
    exact (V.mem_occupiedRange_iff X).mpr ⟨fun g => b g * a g,by simpa only [coeff,smul_smul] using form⟩
  · rw [occupiedRange_finrank,occupiedRange_finrank]

end SymPlGH.TwoSorted.NativeBasedCurrentPlacement
