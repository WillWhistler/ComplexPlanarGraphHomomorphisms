module

public import SymPlGH.Problem.SupportedAnchoredProjection
public import SymPlGH.Problem.Marked.MarkedSupportedChoi
public import SymPlGH.Problem.Ordinary.OrdinaryAnchoredUnitary

/-!
# Close a paid unitary on a real occupied chart

Three marked turns put the host coefficients on one output
pair and both ancillary labels on the input pair. The Gram
and the final turn give the native normalized host channel.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool}
  (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

local notation "word" => neutralChannelWord side
local notation "pair" => orderedProductChart J J
local notation "emb" => P.field.complexEmbedding
local notation "bank" => R.currentCodeMapBank word word 0 0 pair pair

/-- The two closed ancillary coordinates contribute the size
of the original occupied host, in the coefficient field. -/
theorem ResiduePalette.currentCodeMapBank_unitaryHostChannel
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (iso : Jᴴ * J = 1) (real : ∀ x i, star (J x i) = J x i)
    {T : Matrix (I × I) (I × I) ℂ} (actual : T ∈ bank) :
    unitaryHostChannel T ∈ bank := by
  have shift {X : Matrix (I × I) (I × I) ℂ} (placed : X ∈ bank) :
      adjacentChoiOperator X ∈ bank := R.currentCodeMapBank_adjacentChoi J real placed
  have thrice := shift (shift (shift actual))
  let B := adjacentChoiOperator (adjacentChoiOperator (adjacentChoiOperator T))
  let U := unitaryHostKraus T
  let swap := Equiv.prodComm I I
  have rows : B = U.submatrix (Equiv.refl _) swap := by
    ext p q
    rfl
  have gram : B * Bᴴ = U * Uᴴ := by
    rw [rows,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    rfl
  have occupied := orderedProductChart_isometry J J iso iso
  have raw := shift (R.currentCodeMapBank_series (B := pair) (by convert occupied)
    (R.currentCodeMapBank_adjoint M edge left right conj keep thrice) thrice)
  change adjacentChoiOperator (B * Bᴴ) ∈ bank at raw
  rw [gram] at raw
  let width : ℕ := Fintype.card I
  have widthLive : (width : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have value : adjacentChoiOperator (U * Uᴴ) = (width : ℂ) • unitaryHostChannel T := by
    change _ = (width : ℂ) • ((width : ℂ)⁻¹ • adjacentChoiOperator (U * Uᴴ))
    rw [smul_smul,mul_inv_cancel₀ widthLive,one_smul]
  rw [value] at raw
  obtain ⟨G,s,live,read⟩ := raw
  let _ : CharZero P.field.K := P.field.charZero
  refine ⟨G,s * (width : P.field.K),
    mul_ne_zero live (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),?_⟩
  rw [read,map_mul,map_natCast,Matrix.mul_smul,Matrix.smul_mul,smul_smul]

/-- A paid host channel of an anchored unitary is an expectation
on the same occupied pair. The ancillary word is arbitrary. -/
theorem SupportedAnchoredExpectation.of_placedUnitaryHostChannel
    {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (iso : Jᴴ * J = 1)
    {T : Matrix (I × Z) (I × Z) ℂ} (front : unitaryHostChannel T ∈ bank)
    (source : Tᴴ * T = 1) (target : T * Tᴴ = 1)
    (uniform : ∀ w : Z → ℂ, T *ᵥ (fun p => w p.2) = fun p => w p.2)
    (xi : Z → ℂ) (live : xi ≠ 0)
    (ancilla : ∀ v : I → ℂ, T *ᵥ (fun p => v p.1 * xi p.2) = fun p => v p.1 * xi p.2)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    SupportedAnchoredExpectation (I := I) R word 0 pair (unitaryHostChannel T) := by
  let A := unitaryHostChannel T
  have back := R.currentCodeMapBank_adjoint M edge left right conj keep front
  have occupied := orderedProductChart_isometry J J iso iso
  have both := R.currentCodeMapBank_series (B := pair) (by convert occupied) front back
  obtain ⟨G,s,sLive,read⟩ := both
  have powers := G.finite_serialPowerRays_of_supportedRead emb pair occupied (Aᴴ * A)
    (emb s) ((map_ne_zero emb).mpr sLive) read finite
  have unit := unitaryHostChannel_identities T source target
  have anchor := unitaryHostChannel_uniform T uniform
  have adjUniform (w : Z → ℂ) : Tᴴ *ᵥ (fun p => w p.2) = fun p => w p.2 := by
    have fixed := uniform w
    calc
      _ = Tᴴ *ᵥ (T *ᵥ (fun p => w p.2)) := by rw [fixed]
      _ = _ := by first | rw [Matrix.mulVec_mulVec,source,Matrix.one_mulVec] | (rw [Matrix.mulVec_mulVec, source]; dsimp only; rw [Matrix.one_mulVec])
  have adjAnchor : Aᴴ *ᵥ (1 : I × I → ℂ) = 1 :=
    (unitaryHostChannel_adjoint T).symm ▸ unitaryHostChannel_uniform Tᴴ adjUniform
  have nonzero : (1 : I × I → ℂ) ≠ 0 := by
    intro zero
    obtain ⟨a⟩ := (inferInstance : Nonempty I)
    exact one_ne_zero (congrFun zero (a,a))
  have idem := (channel_returns_of_finite_fixed_powerRays A _ _ nonzero anchor adjAnchor powers).1
  have identity := unitaryHostChannel_identity_mem_krausSpan T xi live ancilla
  have same : A = Aᴴ * A :=
    normalizedGramChannel_eq_return_of_identity_in_krausSpan (unitaryHostKraus T)
      Fintype.card_pos unit.1 unit.2 idem identity
  have herm := Matrix.isHermitian_conjTranspose_mul_self A
  rw [← same] at herm idem
  exact ⟨front,herm,idem,⟨Z × Z,inferInstance,unitaryHostKraus T,Fintype.card Z,Fintype.card_pos,rfl⟩,
    unit.1,anchor⟩

/-- Close a single ancillary site, then use finiteness on the
original occupied host to obtain its expectation. -/
theorem SupportedAnchoredExpectation.of_paidUnitary
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (iso : Jᴴ * J = 1) (real : ∀ x i, star (J x i) = J x i)
    {T : Matrix (I × I) (I × I) ℂ} (actual : T ∈ bank)
    (source : Tᴴ * T = 1) (target : T * Tᴴ = 1)
    (uniform : ∀ w : I → ℂ, T *ᵥ (fun p => w p.2) = fun p => w p.2)
    (xi : I → ℂ) (live : xi ≠ 0)
    (ancilla : ∀ v : I → ℂ, T *ᵥ (fun p => v p.1 * xi p.2) = fun p => v p.1 * xi p.2)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    SupportedAnchoredExpectation (I := I) R word 0 pair (unitaryHostChannel T) :=
  SupportedAnchoredExpectation.of_placedUnitaryHostChannel J M conj keep edge left right iso
    (ResiduePalette.currentCodeMapBank_unitaryHostChannel (side := side)
      J M conj keep edge left right iso real actual) source target uniform xi live ancilla finite

end SymPlGH.TwoSorted
