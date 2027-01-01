module

public import SymPlGH.Evaluation.Odd.Fine.FineLetter
public import SymPlGH.Evaluation.Odd.Fine.PhysicalInputs
public import SymPlGH.Evaluation.Odd.Fine.Reader
public import SymPlGH.Even.Record.ActionReaderRight
public import SymPlGH.Evaluation.Odd.Structure.OpenedOneLeg

/-!
# The opened readers of a fine strand and the exposed identity (Section 15)

Lemma 15.16 (the opened readers `Π_k` are orthogonal projections on
`F(D)` with sum `I`, and `F(μ)(Π_a ⊗ Π_b)F(μ)^* = Π_(a+b) / s`; the exposed identity is its
case `Π_b ↦ I`).

* Generic: the opened product is `F(μ) p_K` with the balance `p_K`
  (`openedMul_eq_balance`); a matrix commuting with the right action through the passage
  (`rightActThrough`) passes the balance on the first factor (`openedBalance_mul_kron`), and since the
  balance is a coisometry, `N (Θ ⊗ 1) N^* = (I ⊗ μ)(Θ ⊗ 1)(I ⊗ μ)^*`; for the reader of an action
  `Θ = ∑ₓ R(h_x) ⊗ ρ_x` this is `∑ₓ R(h_x) ⊗ μ (ρ_x ⊗ 1) μ^*` (`openedMul_reader_sandwich`).
* Slot readers: for any code family, carrier and reader, the opened reader at a slot
  `Θ_i = ∑ₓ R(h_(i,x)) ⊗ ρ_x` (`carrierSlotReader`) is self-adjoint, orthogonal and sums to `I` at
  full width (`carrierSlotReader_herm`, `carrierSlotReader_mul`, `carrierSlotReader_sum`), and the
  exposed row of the reader gives `N (Θ_i ⊗ 1) N^* = I / s` (`carrierSlotReader_exposed`).
* Fine strands, as instances: the opened readers `Θ_i = ∑ₓ R(h_(i,x)) ⊗ P_x` of the atoms at the slots `i` of the
  strand (`FineCodeData.openedReader`) are self-adjoint, pass the right action through the passage
  (`FineCodeData.openedReader_right`, from the right law of the reader), and, at a slot sort with as many
  slots as points, are orthogonal with sum `I`; since `Δ^* (P_x ⊗ 1) Δ = I / s` and the coordinate
  idempotents of a slot sum to the unit (`FineCodeData.sum_points_slotIdem`),
  `N (Θ_i ⊗ 1) N^* = I / s` (`FineCodeData.openedReader_exposed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open scoped Kronecker

section Generic

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- **A map commuting with the right action passes the balance.** -/
theorem openedBalance_mul_kron (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (Θ : Matrix (G × Y) (G × Y) ℂ)
    (hR : Θ * rightActThrough m c' = rightActThrough m c' * (Θ ⊗ₖ (1 : Matrix G G ℂ))) :
    openedBalance m c' * (Θ ⊗ₖ (1 : Matrix (G × Y) (G × Y) ℂ)) =
      (Θ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedBalance m c' := by
  ext ⟨⟨i, y'⟩, y₁⟩ ⟨⟨a, y⟩, ⟨b, y₁'⟩⟩
  have e := congrFun (congrFun hR (i, y')) ((a, y), b)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    rightActThrough, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    openedBalance, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : y₁ = y₁'
  · subst h
    simp only [ite_true]
    convert e.symm using 1
  · simp [h]

/-- The letter product `I ⊗ μ` of the opening, through the associativity of the coordinates. -/
theorem openedLetterProduct_eq (μ : Matrix Y (Y × Y) ℂ) :
    openedLetterProduct (G := G) μ =
      ((1 : Matrix G G ℂ) ⊗ₖ μ) * ofEquiv (Equiv.prodAssoc G Y Y) := by
  rw [mul_ofEquiv]
  ext ⟨i, y''⟩ ⟨⟨a, y⟩, y₁⟩
  simp [openedLetterProduct, kroneckerMap_apply, Matrix.one_apply]

/-- Conjugating `(A ⊗ₖ B) ⊗ₖ C` by the reassociation is `A ⊗ₖ (B ⊗ₖ C)`. -/
theorem perm_conj_kron {X₁ X₂ X₃ : Type} [Fintype X₁] [Fintype X₂] [Fintype X₃] [DecidableEq X₁]
    [DecidableEq X₂] [DecidableEq X₃] (A : Matrix X₁ X₁ ℂ) (B : Matrix X₂ X₂ ℂ) (C : Matrix X₃ X₃ ℂ) :
    ofEquiv (Equiv.prodAssoc X₁ X₂ X₃) * ((A ⊗ₖ B) ⊗ₖ C) * (ofEquiv (Equiv.prodAssoc X₁ X₂ X₃))ᴴ =
      A ⊗ₖ (B ⊗ₖ C) := by
  rw [ofEquiv_adj, mul_ofEquiv, ofEquiv_mul]
  ext ⟨x₁, x₂, x₃⟩ ⟨z₁, z₂, z₃⟩
  simp [kroneckerMap_apply, mul_assoc]

/-- The Kronecker product with the identity distributes over finite sums. -/
theorem sum_kron_one {ι A B C : Type} [Fintype ι] [Fintype C] [DecidableEq C] (f : ι → Matrix A B ℂ) :
    (∑ i, f i) ⊗ₖ (1 : Matrix C C ℂ) = ∑ i, f i ⊗ₖ (1 : Matrix C C ℂ) := by
  ext ⟨p, q⟩ ⟨p', q'⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- Matrix regrouping `P S M (Sᴴ Q) = P (S M Sᴴ) Q`. -/
theorem mul_conj_assoc {A B C D : Type} [Fintype B] [Fintype C] (P : Matrix A B ℂ)
    (S : Matrix B C ℂ) (M : Matrix C C ℂ) (Q : Matrix B D ℂ) :
    P * S * M * (Sᴴ * Q) = P * (S * M * Sᴴ) * Q := by simp only [Matrix.mul_assoc]

/-- A coisometry cancels against its adjoint in the middle of a product. -/
theorem mul_coiso_assoc {A B C D : Type} [Fintype B] [Fintype C] [DecidableEq B] (P : Matrix A B ℂ)
    (M : Matrix B B ℂ) (Bm : Matrix B C ℂ) (Q : Matrix B D ℂ) (h : Bm * Bmᴴ = 1) :
    P * (M * Bm) * (Bmᴴ * Q) = P * M * Q := by
  rw [show P * (M * Bm) * (Bmᴴ * Q) = P * M * (Bm * Bmᴴ) * Q by simp only [Matrix.mul_assoc], h,
    Matrix.mul_one]

variable {X : Type} [Fintype X]

/-- **The sandwich of the letter product with a reader of an action on the first factor.** -/
theorem openedLetterProduct_reader (μ : Matrix Y (Y × Y) ℂ) (m : Matrix G (G × G) ℂ)
    (h : X → G → ℂ) (ρ : X → Matrix Y Y ℂ) :
    openedLetterProduct (G := G) μ * (actionReader m h ρ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (openedLetterProduct (G := G) μ)ᴴ =
      ∑ x, rightMulM m (h x) ⊗ₖ (μ * (ρ x ⊗ₖ (1 : Matrix Y Y ℂ)) * μᴴ) := by
  rw [openedLetterProduct_eq, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    actionReader, sum_kron_one, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_conj_assoc, perm_conj_kron, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- **The sandwich of the opened product with a reader of an action on the first factor**: the
reader passes the balance by its right law, and the balance is a coisometry. -/
theorem openedMul_reader_sandwich (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (μ : Matrix Y (Y × Y) ℂ) (special : m * mᴴ = 1) (unitary : c' * c'ᴴ = 1)
    (h : X → G → ℂ) (ρ : X → Matrix Y Y ℂ)
    (hR : actionReader m h ρ * rightActThrough m c' =
      rightActThrough m c' * (actionReader m h ρ ⊗ₖ (1 : Matrix G G ℂ))) :
    openedMul m c' μ * (actionReader m h ρ ⊗ₖ (1 : Matrix (G × Y) (G × Y) ℂ)) *
        (openedMul m c' μ)ᴴ =
      ∑ x, rightMulM m (h x) ⊗ₖ (μ * (ρ x ⊗ₖ (1 : Matrix Y Y ℂ)) * μᴴ) := by
  rw [openedMul_eq_balance, conjTranspose_mul, Matrix.mul_assoc (openedLetterProduct μ),
    openedBalance_mul_kron m c' _ hR, mul_coiso_assoc _ _ _ _
      (openedBalance_coisometry m c' special unitary), openedLetterProduct_reader μ m h ρ]

end Generic

section Slot

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

variable {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) {s₀ : σ} (ρ : F.Reader P s₀)

/-- **The opened reader of a reader at a slot** (Lemma 15.16). -/
abbrev carrierSlotReader (i : Fin (F.slotCount sort s₀)) : Matrix (Fin k × Y) (Fin k × Y) ℂ :=
  actionReader (F.compMulOf sort R.ι) (slotIdem R s₀ i) ρ.proj

/-- The slot readers of a carrier are Hermitian. -/
theorem carrierSlotReader_herm (i : Fin (F.slotCount sort s₀)) :
    (carrierSlotReader R P ρ i)ᴴ = carrierSlotReader R P ρ i :=
  actionReader_herm _ _ _ (fun x => slotIdem_herm R s₀ i x) (fun x => ρ.herm x)

/-- With all slots present, the slot readers of a carrier are orthogonal idempotents. -/
theorem carrierSlotReader_mul (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (i j : Fin (F.slotCount sort s₀)) :
    carrierSlotReader R P ρ i * carrierSlotReader R P ρ j = if i = j then carrierSlotReader R P ρ i else 0 :=
  actionReader_mul _ (slotIdem R s₀) _ (fun i j x => slotIdem_mul R full s₀ i j x)
    (fun x x' => ρ.orth x x') i j

/-- With all slots present, the slot readers of a carrier sum to one. -/
theorem carrierSlotReader_sum (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    ∑ i, carrierSlotReader R P ρ i = 1 :=
  actionReader_sum _ (slotIdem R s₀) _ (fun x => sum_slotIdem R full s₀ x) ρ.sum

/-- **The coordinate idempotents of a slot sum to the unit** over the points of its code. -/
theorem sum_points_slotIdem' (i : Fin (F.slotCount sort s₀)) :
    ∑ x, rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ i x) = 1 := by
  rw [← rightMulM_sum]
  apply rightMulM_unit
  have hu : (∑ x ∈ Finset.univ, slotIdem R s₀ i x) = (R.ιᴴ *ᵥ F.frameUnit sort) := by
    funext t
    have h := congrFun (congrFun (R.sum_compSlotImage_sort (CodeFamily.sort_slotAt (sort := sort) s₀ i)) t) ()
    simp only [Matrix.sum_apply, of_apply] at h
    rw [← h, Finset.sum_apply]
    rfl
  rw [hu]
  intro i' a
  rw [← R.compMulOf_mul_unit i' a]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Lemma 15.16, the exposed identity of the opened strand** from the exposed row of the reader. -/
theorem carrierSlotReader_exposed {s : ℕ}
    (ex : ∀ x, (copyMatrix Y)ᴴ * (ρ.proj x ⊗ₖ (1 : Matrix Y Y ℂ)) * copyMatrix Y = ((s : ℂ))⁻¹ • 1)
    (i : Fin (F.slotCount sort s₀)) :
    Structure.openedMul (F.compMulOf sort R.ι) (F.compPass P sort R.ι)ᴴ (coordinateCopy (C := Y))ᴴ *
      (carrierSlotReader R P ρ i ⊗ₖ (1 : Matrix (Fin k × Y) (Fin k × Y) ℂ)) *
      (Structure.openedMul (F.compMulOf sort R.ι) (F.compPass P sort R.ι)ᴴ
        (coordinateCopy (C := Y))ᴴ)ᴴ = ((s : ℂ))⁻¹ • 1 := by
  have u := (R.compPass_unitary' P).1
  rw [openedMul_reader_sandwich _ _ _ R.specialDaggerFrobenius.special
    (by rw [conjTranspose_conjTranspose]; exact u) _ _ (openedActionReader_right R ρ i)]
  have e : ∀ x, (coordinateCopy (C := Y))ᴴ * (ρ.proj x ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (coordinateCopy (C := Y))ᴴᴴ = ((s : ℂ))⁻¹ • 1 := by
    intro x
    rw [conjTranspose_conjTranspose, coordinateCopy_eq_copyMatrix]
    exact ex x
  simp only [e, kronecker_smul]
  rw [← Finset.smul_sum, ← sum_kron_one, sum_points_slotIdem' (s₀ := s₀) R i, one_kronecker_one]

end Slot

open SymPlGH.TwoSorted MarkedRectangularOperator

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k)

/-- **The opened reader of the atoms of a fine strand at a slot** (Lemma 15.16). -/
abbrev openedReader (p : Bool) (i : Fin (d.codeFamily.slotCount sort p)) :
    Matrix (Fin k × FineProbeLabel S T p) (Fin k × FineProbeLabel S T p) ℂ :=
  carrierSlotReader R (d.strandCarrier p) (d.strandReader p) i

/-- The opened readers of a fine strand are Hermitian. -/
theorem openedReader_herm (p : Bool) (i : Fin (d.codeFamily.slotCount sort p)) :
    (d.openedReader R p i)ᴴ = d.openedReader R p i :=
  carrierSlotReader_herm R _ _ i

/-- With all slots present, the opened readers are orthogonal idempotents. -/
theorem openedReader_mul (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (p : Bool) (i j : Fin (d.codeFamily.slotCount sort p)) :
    d.openedReader R p i * d.openedReader R p j =
      if i = j then d.openedReader R p i else 0 :=
  carrierSlotReader_mul R _ _ full i j

/-- The opened reader passes the right action through the passage (the right law of the reader). -/
theorem openedReader_right (p : Bool) (i : Fin (d.codeFamily.slotCount sort p)) :
    d.openedReader R p i * rightActThrough (d.codeFamily.compMulOf sort R.ι)
        (d.codeFamily.compPass (d.strandCarrier p) sort R.ι)ᴴ =
      rightActThrough (d.codeFamily.compMulOf sort R.ι)
        (d.codeFamily.compPass (d.strandCarrier p) sort R.ι)ᴴ *
        (d.openedReader R p i ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) :=
  openedActionReader_right R (d.strandReader p) i

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
