module

public import SymPlGH.Problem.Marked.MarkedSupportedProjection
public import SymPlGH.Core.CommonAnchoredProjection
public import SymPlGH.Core.Finite.FiniteAnchoredChannelReturns
public import SymPlGH.Core.KrausChannelComposition

/-!
# The common expectation on an occupied marked channel chart

All members use the same included two-leg carrier. The finite-ray
argument applies to their actual serial sandwiches on that cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix ComplexOrder Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {word : Fin n → Bool}
  {current : Fin n → R.PortCurrent}

local notation "Colour" => (Fin l ⊕ Fin r)
local notation "embed" => P.field.complexEmbedding
local notation "Pair" => (I × I)

/-- An expectation on an occupied chart fixes the two real
anchors and retains an actual normalized Kraus form. -/
structure SupportedAnchoredExpectation (R : ResiduePalette P) (word : Fin n → Bool)
    (current : Fin n → R.PortCurrent) (J : Matrix (Fin n → Colour) Pair ℂ)
    (A : Matrix Pair Pair ℂ) : Prop where
  placed : A ∈ R.currentCodeMapBank word word current current J J
  hermitian : A.IsHermitian
  idempotent : IsIdempotentElem A
  kraus : ∃ (Z : Type) (_ : Fintype Z) (U : Matrix Pair Z ℂ) (mass : ℕ),
    0 < mass ∧ A = normalizedGramChannel U mass
  identity : A *ᵥ entries (1 : Matrix I I ℂ) = entries 1
  uniform : A *ᵥ (fun _ => 1) = (fun _ => 1)

namespace SupportedAnchoredExpectation

variable {J : Matrix (Fin n → Fin l ⊕ Fin r) (I × I) ℂ}

/-- The serial product is again the native projection, on the
original occupied chart. -/
theorem product {A B : Matrix (I × I) (I × I) ℂ} (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    (a : SupportedAnchoredExpectation (I := I) R word current J A)
    (b : SupportedAnchoredExpectation (I := I) R word current J B) :
    SupportedAnchoredExpectation (I := I) R word current J (A * B) := by
  have ab : A * B ∈ R.currentCodeMapBank word word current current J J :=
    R.currentCodeMapBank_series (B := J) (by convert iso) b.placed a.placed
  have sandwich : B * (A * B) ∈ R.currentCodeMapBank word word current current J J :=
    R.currentCodeMapBank_series (B := J) (by convert iso) ab b.placed
  obtain ⟨G,s,live,read⟩ := sandwich
  let u : Pair → ℂ := fun _ => 1
  have uLive : u ≠ 0 := by
    obtain ⟨i⟩ := inhabited
    intro zero
    exact one_ne_zero (congrFun zero (i,i))
  have fixed : (B * (A * B)) *ᵥ u = u := by
    change (B * (A * B)) *ᵥ (fun _ => 1) = fun _ => 1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, b.uniform, a.uniform, b.uniform]
  have positive : (B * (A * B)).PosSemidef := by
    have eq : B * (A * B) = (A * B)ᴴ * (A * B) := by
      rw [Matrix.conjTranspose_mul, show Aᴴ = A from a.hermitian, show Bᴴ = B from b.hermitian,
        Matrix.mul_assoc B A, ← Matrix.mul_assoc A A, a.idempotent.eq]
    rw [eq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have powers := G.finite_serialPowerRays_of_supportedRead embed J iso (B * (A * B)) (embed s)
    ((map_ne_zero embed).mpr live) read finite
  have idem := psd_idempotent_of_finite_fixed_powerRays _ positive u uLive fixed powers
  have comm : Commute A B := commute_of_idempotentSandwich A B a.hermitian b.hermitian
    a.idempotent b.idempotent (by simpa only [Matrix.mul_assoc] using idem)
  refine ⟨ab,?_,?_,?_,?_,?_⟩
  · change (A * B)ᴴ = A * B
    rw [Matrix.conjTranspose_mul, show Aᴴ = A from a.hermitian, show Bᴴ = B from b.hermitian, comm.eq]
  · change (A * B) * (A * B) = A * B
    rw [← sq,comm.mul_pow,pow_two A,pow_two B,a.idempotent.eq,b.idempotent.eq]
  · obtain ⟨ZA,_,U,m,mp,aRead⟩ := a.kraus
    obtain ⟨ZB,_,V,k,kp,bRead⟩ := b.kraus
    exact ⟨ZA × ZB,inferInstance,composeKrausFactors U V,k*m,Nat.mul_pos kp mp,
      by rw [aRead,bRead,normalizedGramChannel_compose]⟩
  · rw [← Matrix.mulVec_mulVec,b.identity,a.identity]
  · rw [← Matrix.mulVec_mulVec,b.uniform,a.uniform]

/-- Select the common fixed algebra using one bank member. -/
theorem exists_common (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    (seed : ∃ A, SupportedAnchoredExpectation (I := I) R word current J A) :
    ∃ E : Matrix Pair Pair ℂ, SupportedAnchoredExpectation (I := I) R word current J E ∧
      ∀ A : Matrix Pair Pair ℂ, SupportedAnchoredExpectation (I := I) R word current J A → E * A = E ∧ A * E = E := by
  let carrier : Set (Matrix Pair Pair ℂ) := {A | SupportedAnchoredExpectation (I := I) R word current J A}
  have chosen := exists_commonProjection_of_productClosed carrier seed
    (fun _ h => ⟨h.hermitian,h.idempotent⟩)
    (fun _ h _ k => h.product iso inhabited finite k)
  exact chosen

end SupportedAnchoredExpectation

end SymPlGH.TwoSorted
