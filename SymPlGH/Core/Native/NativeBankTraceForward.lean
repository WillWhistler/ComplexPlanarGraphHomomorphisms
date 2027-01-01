module

public import SymPlGH.Core.Native.NativeOccupiedEvaluationMate
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality
public import SymPlGH.Core.SuccessiveCarrierPassage
public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Core.OrderedCablePassageUnitarity

/-!
# Forward passage and transparency through the selected trace pair
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open SymPlGH.NativeOwner OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

local notation "Id" => (1 : Matrix I I ℂ)

/-- Cancel the inverses on both sides of the reverse naturality equation. -/
theorem MatrixPassNatural.to_forwardCarrier
    (Q : Matrix (X × I) (I × X) ℂ) (P : Matrix (Y × I) (I × Y) ℂ)
    (M : Matrix Y X ℂ) (q : Qᴴ * Q = 1) (p : P * Pᴴ = 1)
    (move : MatrixPassNatural Qᴴ Pᴴ M) : P * (Id ⊗ₖ M) = (M ⊗ₖ Id) * Q := by
  change Pᴴ * (M ⊗ₖ Id) = (Id ⊗ₖ M) * Qᴴ at move
  calc
    _ = P * (((Id ⊗ₖ M) * Qᴴ) * Q) := by rw [Matrix.mul_assoc (Id ⊗ₖ M),q,Matrix.mul_one]
    _ = P * ((Pᴴ * (M ⊗ₖ Id)) * Q) := by rw [move]
    _ = _ := by rw [← Matrix.mul_assoc P,← Matrix.mul_assoc P,p,Matrix.one_mul]

omit [DecidableEq X] [DecidableEq Y] in
/-- Transport a transparent state by an intertwiner of every carrier block. -/
theorem transparent_mulVec_of_carrier_natural
    (Q : Matrix (X × I) (I × X) ℂ) (P : Matrix (Y × I) (I × Y) ℂ)
    (M : Matrix Y X ℂ) (v : X → ℂ) (natural : P * (Id ⊗ₖ M) = (M ⊗ₖ Id) * Q)
    (state : ∀ a b, passageBlock Q a b *ᵥ v = if a = b then v else 0) :
    ∀ a b, passageBlock P a b *ᵥ (M *ᵥ v) = if a = b then M *ᵥ v else 0 := by
  intro a b
  rw [Matrix.mulVec_mulVec, (matrixCarrierNaturality_iff_block Q P M).mp natural a b,
    ← Matrix.mulVec_mulVec, state]
  by_cases same : a = b <;> simp [same]

omit [Fintype I] in
private theorem traceUnit_read :
    (ofEquiv (Equiv.prodComm Unit I) : Matrix (I × Unit) (Unit × I) ℂ) = unitCarrierPassage := by
  ext ⟨i,⟨⟩⟩ ⟨⟨⟩,j⟩
  simp [ofEquiv_apply, unitCarrierPassage, Matrix.one_apply]

variable (S : Matrix X Y ℂ) (P : Matrix (Y × I) (I × Y) ℂ) (Q : Matrix (X × I) (I × X) ℂ)
  (p : Pᴴ * P = 1 ∧ P * Pᴴ = 1) (q : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1)
  (mate : ∀ x y, (∑ a : X, S a y • passageBlock Qᴴ a x) = ∑ b : Y, S x b • returningBlock P b y)

include p q mate in
/-- The original ordered pair has the forward cap law on the same trace. -/
theorem traceCap_forward :
    (unitCarrierPassage (H := I))ᴴ * (Id ⊗ₖ pairingRow S) =
      (pairingRow S ⊗ₖ Id) * successiveCarrierPassage Q P := by
  have natural := pairingRow_natural_of_mates S Pᴴ P Qᴴ p.2 mate
  rw [traceUnit_read, ← successiveCarrierPassage_adjoint,
    ← Matrix.conjTranspose_conjTranspose (unitCarrierPassage (H := I))] at natural
  have both := successiveCarrierPassage_unitary Q P q.1 q.2 p.1 p.2
  have unit := unitCarrierPassage_unitary (X := I)
  apply MatrixPassNatural.to_forwardCarrier _ _ _ both.1 ?_ natural
  rw [Matrix.conjTranspose_conjTranspose]
  exact unit.1

include p q mate in
/-- Taking the literal adjoint gives a transparent filled cup on
those same two occupied carriers. -/
theorem traceCup_transparent :
    ∀ y x, passageBlock (successiveCarrierPassage Q P) y x *ᵥ ((pairingRow S)ᴴ).col () =
      if y = x then ((pairingRow S)ᴴ).col () else 0 := by
  let U := (unitCarrierPassage (H := I))ᴴ
  let W := successiveCarrierPassage Q P
  let E := pairingRow S
  have natural := pairingRow_natural_of_mates S Pᴴ P Qᴴ p.2 mate
  rw [traceUnit_read, ← successiveCarrierPassage_adjoint] at natural
  have u := unitCarrierPassage_unitary (X := I)
  have w := successiveCarrierPassage_unitary Q P q.1 q.2 p.1 p.2
  have turn := natural.adjoint (by simpa only [Matrix.conjTranspose_conjTranspose] using w.1) u.1
  have named : MatrixPassNatural Uᴴ Wᴴ Eᴴ := by
    simpa only [U, W, E, Matrix.conjTranspose_conjTranspose] using turn
  have ui : Uᴴ * U = 1 := by
    change (unitCarrierPassage (H := I))ᴴᴴ * (unitCarrierPassage (H := I))ᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact u.2
  have forward := MatrixPassNatural.to_forwardCarrier U W Eᴴ ui w.2 named
  have transparent : ∀ y x, passageBlock U y x *ᵥ (1 : Unit → ℂ) = if y = x then 1 else 0 := by
    intro y x
    funext z
    cases z
    by_cases same : y = x
    · subst x
      simp [U, passageBlock, unitCarrierPassage, Matrix.mulVec_apply, dotProduct]
    · simp [U, passageBlock, unitCarrierPassage, Matrix.mulVec_apply, dotProduct, same]
  have cap := transparent_mulVec_of_carrier_natural U W Eᴴ (1 : Unit → ℂ) forward transparent
  have col : Eᴴ *ᵥ (1 : Unit → ℂ) = (Eᴴ).col () := by
    funext z
    simp [Matrix.mulVec_apply, dotProduct, Matrix.col_apply]
  rw [col] at cap
  exact cap

end SymPlGH.CopyPartition
