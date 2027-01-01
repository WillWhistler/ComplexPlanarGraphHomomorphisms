module

public import SymPlGH.Evaluation.Frames.WordIntertwine
public import SymPlGH.Core.Physical.PhysicalRegularOpeningUnit
public import SymPlGH.Core.Physical.PhysicalRegularOpeningCopy
public import SymPlGH.Core.Physical.PhysicalRegularOpeningExchange
public import SymPlGH.Core.OrderedCodePassageSquares

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opening intertwines the generators of a code

See Lemma 13.19: the literal unit (the sum of all points), the
literal COPY product and the literal flip are intertwined by the opening of words with the unit,
the product and the self-passage of the code in copy coordinates, with the regular summand as
multiplicity.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces
open scoped Matrix Kronecker
open OrderedCoordinateMatrix

namespace WordOpening

variable {n : ℕ} (R : Matrix (Fin 2 → Fin (n + 2)) (Fin 2 → Fin (n + 2)) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)

/-- Dropping the extra wire recovers the wire tuple. -/
theorem init_extraWire (y : Fin (n + 2) → Fin (n + 2)) (c : Fin (n + 2)) :
    Fin.init (extraWire (n := n) (y, c)) = y := by
  funext i
  exact Fin.append_left y _ i

/-- The constant vector on the points of the code. -/
def unitVector : Matrix (Fin (n + 2)) Unit ℂ := Matrix.of fun _ _ => 1

/-- **The unit is intertwined**: the literal unit and the unit of the code in copy coordinates (both
the sum of all points). -/
theorem intertwines_unit (b : Bool) :
    Intertwines R square braid self fix natural O (X := .empty) (Y := .letter b)
      (unitVector (n := n)) (unitVector (n := n)) := by
  have idemO : O * O = O := congrArg Subtype.val
    (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  have read (i : Fin (n + 2)) (x y : Fin (n + 2) → Fin (n + 2)) :
      ∑ c, oneWire R square braid self fix natural (i, x) (y, c) = O x y := by
    have h := physicalRegularOpeningMatrix_unit_read R square braid self fix natural i x y
    rw [Matrix.mul_apply] at h
    rw [← h, ← Fintype.sum_equiv (extraWire (n := n)) (fun p => oneWire R square braid self fix natural
      (i, x) p * appendCopyUnitMatrix (C := Fin (n + 2)) (n := n + 1) (extraWire (n := n) p) y) _
      (fun _ => rfl), Fintype.sum_prod_type]
    simp only [appendCopyUnitMatrix, init_extraWire, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
    simp
  unfold Intertwines
  ext ⟨i, x⟩ ⟨y, u⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, unitVector,
    Matrix.of_apply, one_mul, wordOpen]
  simp only [Fintype.univ_unit, Finset.sum_singleton, mul_one]
  rw [← Matrix.mul_apply, idemO]
  simp_rw [← Finset.sum_mul, read]
  rw [← Matrix.mul_apply, idemO]

/-- Adding an extra wire is appending it at the end. -/
theorem extraWire_eq_snoc (y : Fin (n + 2) → Fin (n + 2)) (c : Fin (n + 2)) :
    extraWire (n := n) (y, c) = Fin.snoc y c := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    have e0 : Fin.natAdd (n + 2) (0 : Fin 1) = Fin.last (n + 2) := by ext; simp
    change Fin.append y (uniqueElim c : Fin 1 → Fin (n + 2)) (Fin.last (n + 2)) = c
    rw [← e0, Fin.append_right]
    rfl
  | cast i =>
    rw [Fin.snoc_castSucc]
    exact Fin.append_left y _ i

/-- The entries of the one-wire opening. -/
theorem oneWire_apply (i : Fin (n + 2)) (x y : Fin (n + 2) → Fin (n + 2)) (c : Fin (n + 2)) :
    oneWire R square braid self fix natural (i, x) (y, c) =
      star (physicalRegularSlotCopy (n := n) R square braid self fix natural i (Fin.snoc y c) x) := by
  rw [← extraWire_eq_snoc]
  rfl

/-- Opening two wires at the same slot: the COPY of the opened wire. -/
theorem oneWire_pair_same (i : Fin (n + 2)) (x' y : Fin (n + 2) → Fin (n + 2)) (c₁ c₂ : Fin (n + 2)) :
    ∑ x, oneWire R square braid self fix natural (i, x) (y, c₁) *
        oneWire R square braid self fix natural (i, x') (x, c₂) =
      if c₁ = c₂ then oneWire R square braid self fix natural (i, x') (y, c₁) else 0 := by
  have same := physicalRegularTwoSlotCopy_same R square braid self fix natural i
  have e := congrFun (congrFun same (Fin.snoc (Fin.snoc y c₁) c₂)) x'
  rw [copyLastWireMatrix_mul] at e
  simp only [physicalRegularTwoSlotCopy, Matrix.mul_apply, appendWireMatrix_apply] at e
  simp only [Fin.snoc_last, Fin.init_snoc, Fin.snoc_castSucc] at e
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => Fin (n + 2)))] at e
  have sn (c : Fin (n + 2)) (x₀ : Fin (n + 2) → Fin (n + 2)) :
      (Fin.snocEquiv fun _ => Fin (n + 2)) (c, x₀) = Fin.snoc x₀ c := rfl
  simp only [sn, Fintype.sum_prod_type, Fin.snoc_last, Fin.init_snoc, ite_mul, zero_mul] at e
  rw [Finset.sum_eq_single c₂ (fun b _ hb => by simp [Ne.symm hb]) (by simp)] at e
  simp only [ite_true] at e
  simp only [oneWire_apply, ← star_mul, ← star_sum]
  simp_rw [mul_comm (physicalRegularSlotCopy (n := n) R square braid self fix natural i (Fin.snoc _ c₂) x')]
  rw [e]
  by_cases h : c₁ = c₂
  · subst h; simp
  · simp [h, Ne.symm h]

open scoped ComplexOrder in
/-- A matrix whose Gram matrix is a self-adjoint projection is fixed by that projection. -/
theorem mul_gram_projection {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (W : Matrix A B ℂ) (P : Matrix B B ℂ) (gram : Wᴴ * W = P) (idem : P * P = P) (adj : Pᴴ = P) :
    W * P = W := by
  have g2 (X : Matrix B B ℂ) : Wᴴ * (W * X) = P * X := by rw [← Matrix.mul_assoc, gram]
  have zero : (W - W * P)ᴴ * (W - W * P) = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, adj, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub]
    simp only [Matrix.mul_assoc, g2, gram, idem, sub_self]
  exact (sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp zero)).symm

/-- The opening of a word absorbs its domain projection. -/
theorem wordOpen_mul_domain (w : Word Bool) :
    wordOpen R square braid self fix natural w *
        (O ⊗ₖ (1 : Matrix (Word.Index (fun _ : Bool => n + 2) w) _ ℂ)) =
      wordOpen R square braid self fix natural w := by
  have idemO : O * O = O := congrArg Subtype.val
    (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  have adjO := physicalDistinctTupleProjection_adjoint (n := n) R square braid self fix natural
  refine mul_gram_projection _ _ (wordOpen_projections R square braid self fix natural w).1 ?_ ?_
  · rw [← Matrix.mul_kronecker_mul, idemO, Matrix.one_mul]
  · rw [Matrix.conjTranspose_kronecker, adjO, Matrix.conjTranspose_one]

/-- The range projection is absorbed on the left of the opening. -/
theorem wordOpen_range_mul (w : Word Bool) :
    ((1 : Matrix (Word.Index (fun _ : Bool => n + 2) w) _ ℂ) ⊗ₖ O) *
        wordOpen R square braid self fix natural w =
      wordOpen R square braid self fix natural w := by
  calc ((1 : Matrix (Word.Index (fun _ : Bool => n + 2) w) _ ℂ) ⊗ₖ O) *
        wordOpen R square braid self fix natural w
      = wordOpen R square braid self fix natural w *
          ((wordOpen R square braid self fix natural w)ᴴ * wordOpen R square braid self fix natural w) := by
        rw [← (wordOpen_projections R square braid self fix natural w).2]
        exact Matrix.mul_assoc _ _ _
    _ = _ := by rw [(wordOpen_projections R square braid self fix natural w).1, wordOpen_mul_domain]

/-- The entries of the opening of a two-letter word. -/
theorem wordOpen_pair_apply (a b : Bool) (j l : Fin (n + 2)) (x' y : Fin (n + 2) → Fin (n + 2))
    (c₁ c₂ : Fin (n + 2)) :
    wordOpen R square braid self fix natural (.tensor (.letter a) (.letter b)) ((j, l), x') (y, (c₁, c₂)) =
      ∑ x, oneWire R square braid self fix natural (j, x) (y, c₁) *
        oneWire R square braid self fix natural (l, x') (x, c₂) := by
  simp only [wordOpen, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single c₂ (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true, one_mul, mul_one]
  ring

/-- The opening of two wires, as a matrix on plain index types. -/
def pairOpen : Matrix ((Fin (n + 2) × Fin (n + 2)) × (Fin (n + 2) → Fin (n + 2)))
    ((Fin (n + 2) → Fin (n + 2)) × (Fin (n + 2) × Fin (n + 2))) ℂ :=
  Matrix.of fun p q => ∑ x, oneWire R square braid self fix natural (p.1.1, x) (q.1, q.2.1) *
    oneWire R square braid self fix natural (p.1.2, p.2) (x, q.2.2)

/-- The opening of a two-letter word is the two-wire opening. -/
theorem wordOpen_pair_eq (a b : Bool) :
    (wordOpen R square braid self fix natural (.tensor (.letter a) (.letter b)) :
      Matrix ((Fin (n + 2) × Fin (n + 2)) × (Fin (n + 2) → Fin (n + 2)))
        ((Fin (n + 2) → Fin (n + 2)) × (Fin (n + 2) × Fin (n + 2))) ℂ) =
      pairOpen R square braid self fix natural := by
  ext ⟨⟨j, l⟩, x'⟩ ⟨y, c₁, c₂⟩
  exact wordOpen_pair_apply R square braid self fix natural a b j l x' y c₁ c₂

/-- The literal COPY product of the points. -/
def litMul : Matrix (Fin (n + 2)) (Fin (n + 2) × Fin (n + 2)) ℂ :=
  Matrix.of fun i p => if p.1 = i ∧ p.2 = i then 1 else 0

/-- **The product is intertwined**: the literal COPY product and the product of the code in copy
coordinates (both the coordinate product). -/
theorem intertwines_mul (a b c : Bool) :
    Intertwines R square braid self fix natural O (X := .tensor (.letter a) (.letter b))
      (Y := .letter c) (litMul (n := n)) (litMul (n := n)) := by
  have range : ((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) ⊗ₖ O) *
      oneWire R square braid self fix natural = oneWire R square braid self fix natural :=
    wordOpen_range_mul R square braid self fix natural (.letter c)
  have domain : oneWire R square braid self fix natural *
      (O ⊗ₖ (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) = oneWire R square braid self fix natural :=
    wordOpen_mul_domain R square braid self fix natural (.letter c)
  unfold Intertwines
  change (litMul (n := n) ⊗ₖ O) * (wordOpen R square braid self fix natural
      (.tensor (.letter a) (.letter b)) : Matrix ((Fin (n + 2) × Fin (n + 2)) ×
        (Fin (n + 2) → Fin (n + 2))) ((Fin (n + 2) → Fin (n + 2)) × (Fin (n + 2) × Fin (n + 2))) ℂ) =
    oneWire R square braid self fix natural * (O ⊗ₖ litMul (n := n))
  rw [wordOpen_pair_eq]
  ext ⟨i, x'⟩ ⟨y, c₁, c₂⟩
  have rangeE (x₁ y₁ : Fin (n + 2) → Fin (n + 2)) (e : Fin (n + 2)) :
      ∑ x₂, O x₁ x₂ * oneWire R square braid self fix natural (i, x₂) (y₁, e) =
        oneWire R square braid self fix natural (i, x₁) (y₁, e) := by
    have h := congrFun (congrFun range (i, x₁)) (y₁, e)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul] at h
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)] at h
    simpa using h
  have domainE (y₁ : Fin (n + 2) → Fin (n + 2)) (e : Fin (n + 2)) :
      ∑ x, oneWire R square braid self fix natural (i, x') (x, e) * O x y₁ =
        oneWire R square braid self fix natural (i, x') (y₁, e) := by
    have h := congrFun (congrFun domain (i, x')) (y₁, e)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single e (fun b _ hb => by simp [hb]) (by simp)]
    simp
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, litMul,
    Matrix.of_apply]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp only [and_self, ite_true, one_mul]
  simp only [pairOpen, Matrix.of_apply, oneWire_pair_same, mul_ite, mul_zero]
  by_cases h : c₁ = c₂
  · subst h
    simp only [ite_true, and_self, mul_one]
    rw [rangeE, ← domainE y c₁]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single c₁ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · simp only [h, ite_false, Finset.sum_const_zero]
    refine (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun e _ => ?_).symm
    split_ifs with h'
    · exact absurd (h'.1.trans h'.2.symm) h
    · rfl

/-- Two extra wires after the slots of a regular tuple. -/
def twoWires : (Fin (n + 2) → Fin (n + 2)) × (Fin (n + 2) × Fin (n + 2)) ≃
    (Fin (n + 4) → Fin (n + 2)) where
  toFun p := Fin.snoc (Fin.snoc p.1 p.2.1) p.2.2
  invFun w := (Fin.init (Fin.init w), (Fin.init w (Fin.last _), w (Fin.last _)))
  left_inv p := by simp
  right_inv w := by simp

/-- The pair opening is the physical regular two-wire opening. -/
theorem pairOpen_eq : pairOpen R square braid self fix natural =
    (physicalRegularTwoWireOpening (n := n) R square braid self fix natural).submatrix id
      (twoWires (n := n)) := by
  ext ⟨⟨i, j⟩, x'⟩ ⟨y, c₁, c₂⟩
  simp only [pairOpen, Matrix.of_apply, Matrix.submatrix_apply, id, oneWire_apply, ← star_mul,
    ← star_sum, physicalRegularTwoWireOpening, regularSlotOpeningMatrix, physicalRegularTwoSlotCopy,
    Matrix.mul_apply, appendWireMatrix_apply, twoWires, Equiv.coe_fn_mk, Fin.snoc_last, Fin.init_snoc]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => Fin (n + 2)))]
  have sn (c : Fin (n + 2)) (x₀ : Fin (n + 2) → Fin (n + 2)) :
      (Fin.snocEquiv fun _ => Fin (n + 2)) (c, x₀) = Fin.snoc x₀ c := rfl
  simp only [sn, Fintype.sum_prod_type, Fin.snoc_last, Fin.init_snoc, ite_mul, zero_mul]
  rw [Finset.sum_eq_single c₂ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Reading two wires after the port map. -/
theorem twoWires_comp_ports (p : (Fin (n + 2) → Fin (n + 2)) × (Fin (n + 2) × Fin (n + 2))) :
    twoWires (n := n) p ∘ adjacentWirePorts (Fin.last (n + 2)) = ![p.2.1, p.2.2] := by
  funext k
  fin_cases k
  · have e : adjacentWirePorts (Fin.last (n + 2)) 0 = Fin.castSucc (Fin.last (n + 2)) := by
      ext; simp [adjacentWirePorts]
    simp [twoWires, e]
  · have e : adjacentWirePorts (Fin.last (n + 2)) 1 = Fin.last (n + 3) := by
      ext; simp [adjacentWirePorts]
    simp [twoWires, e]

/-- Agreement off the two adjacent ports of the two-wire map. -/
theorem twoWires_offPorts (p q : (Fin (n + 2) → Fin (n + 2)) × (Fin (n + 2) × Fin (n + 2))) :
    EqualOffPorts (adjacentWirePorts (Fin.last (n + 2))) (twoWires (n := n) p) (twoWires q) ↔
      p.1 = q.1 := by
  constructor
  · intro h
    funext i
    have := h (Fin.castSucc (Fin.castSucc i)) (by
      rintro ⟨k, hk⟩
      have hv := congrArg Fin.val hk
      fin_cases k <;> simp [adjacentWirePorts] at hv <;> omega)
    simpa [twoWires] using this
  · intro h j hj
    induction j using Fin.lastCases with
    | last => exact absurd ⟨1, by ext; simp [adjacentWirePorts]⟩ hj
    | cast j =>
      induction j using Fin.lastCases with
      | last => exact absurd ⟨0, by ext; simp [adjacentWirePorts]⟩ hj
      | cast i => simp [twoWires, h]

/-- The placed exchange at the last two wires, reindexed by the two-wire map. -/
theorem twoWires_exchange :
    (placedExchange R (Fin.last (n + 2))).submatrix (twoWires (n := n)) (twoWires (n := n)) =
      (1 : Matrix (Fin (n + 2) → Fin (n + 2)) (Fin (n + 2) → Fin (n + 2)) ℂ) ⊗ₖ
        R.submatrix (twoCodeIndex (Fin (n + 2))).symm (twoCodeIndex (Fin (n + 2))).symm := by
  ext p q
  rw [Matrix.submatrix_apply, placedExchange, localizeMatrix_apply, twoWires_offPorts,
    twoWires_comp_ports, twoWires_comp_ports]
  obtain ⟨y, c₁, c₂⟩ := p
  obtain ⟨y', d₁, d₂⟩ := q
  simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.submatrix_apply]
  split_ifs <;> simp [twoCodeIndex]

/-- The appended base projection reindexed by the two-wire map. -/
theorem twoWires_base :
    (appendWireMatrix (regularExtendedBaseProjection (n := n) R square braid self fix natural)).submatrix
      (twoWires (n := n)) (twoWires (n := n)) =
      O ⊗ₖ (1 : Matrix (Fin (n + 2) × Fin (n + 2)) (Fin (n + 2) × Fin (n + 2)) ℂ) := by
  ext ⟨y, c₁, c₂⟩ ⟨y', d₁, d₂⟩
  rw [regularExtendedBaseProjection, ← appendWireMatrix_eq_localize]
  simp only [Matrix.submatrix_apply, twoWires, Equiv.coe_fn_mk, appendWireMatrix_apply,
    Fin.snoc_last, Fin.init_snoc, Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- **The flip is intertwined**: the literal flip of two letters and the self-passage of the code in
copy coordinates. -/
theorem intertwines_flip (a b : Bool) :
    Intertwines R square braid self fix natural O (X := .tensor (.letter a) (.letter b))
      (Y := .tensor (.letter b) (.letter a)) (ofEquiv (Equiv.prodComm (Fin (n + 2)) (Fin (n + 2))))
      (R.submatrix (twoCodeIndex (Fin (n + 2))).symm (twoCodeIndex (Fin (n + 2))).symm) := by
  unfold Intertwines
  change (ofEquiv (Equiv.prodComm (Fin (n + 2)) (Fin (n + 2))) ⊗ₖ O) *
      (wordOpen R square braid self fix natural (.tensor (.letter a) (.letter b)) :
        Matrix ((Fin (n + 2) × Fin (n + 2)) × (Fin (n + 2) → Fin (n + 2)))
          ((Fin (n + 2) → Fin (n + 2)) × (Fin (n + 2) × Fin (n + 2))) ℂ) =
    (wordOpen R square braid self fix natural (.tensor (.letter b) (.letter a)) :
        Matrix ((Fin (n + 2) × Fin (n + 2)) × (Fin (n + 2) → Fin (n + 2)))
          ((Fin (n + 2) → Fin (n + 2)) × (Fin (n + 2) × Fin (n + 2))) ℂ) *
      (O ⊗ₖ R.submatrix (twoCodeIndex (Fin (n + 2))).symm (twoCodeIndex (Fin (n + 2))).symm)
  rw [wordOpen_pair_eq, wordOpen_pair_eq, pairOpen_eq]
  set B := physicalRegularTwoWireOpening (n := n) R square braid self fix natural
  set T := placedExchange R (Fin.last (n + 2))
  set A := appendWireMatrix (regularExtendedBaseProjection (n := n) R square braid self fix natural)
  have exch := physicalRegularOpening_exchange_matrix (n := n) R square braid self fix natural (by simp)
  have proj := (physicalRegularTwoWireOpening_projections (n := n) R square braid self fix natural (by simp)).1
  have swapO : (ofEquiv (Equiv.prodComm (Fin (n + 2)) (Fin (n + 2))) ⊗ₖ O) = B * T * Bᴴ := by
    rw [exch]
    ext ⟨⟨i, j⟩, x⟩ ⟨⟨k, l⟩, y⟩
    simp only [Matrix.kronecker_apply, ofEquiv_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Prod.mk.injEq]
    split_ifs <;> simp_all
  have target : O ⊗ₖ R.submatrix (twoCodeIndex (Fin (n + 2))).symm (twoCodeIndex (Fin (n + 2))).symm =
      (T * A).submatrix (twoWires (n := n)) (twoWires (n := n)) := by
    rw [← Matrix.submatrix_mul_equiv T A (twoWires (n := n)) (twoWires (n := n)) (twoWires (n := n)),
      twoWires_exchange, twoWires_base, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [swapO, target]
  change ((B * T * Bᴴ) * B).submatrix id (twoWires (n := n)) = _
  rw [Matrix.mul_assoc, proj, ← Matrix.submatrix_mul_equiv (e₂ := twoWires (n := n)),
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.mul_assoc]

/-- The opening of a word applied to its domain, entrywise. -/
theorem wordOpen_domain_apply (X : Word Bool) (i : Word.Index (fun _ : Bool => n + 2) X)
    (x y : Fin (n + 2) → Fin (n + 2)) (a : Word.Index (fun _ : Bool => n + 2) X) :
    ∑ x₁, wordOpen R square braid self fix natural X (i, x) (x₁, a) * O x₁ y =
      wordOpen R square braid self fix natural X (i, x) (y, a) := by
  have h := congrFun (congrFun (wordOpen_mul_domain R square braid self fix natural X) (i, x)) (y, a)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- Entrywise formula for left multiplication by `1 ⊗ₖ M`. -/
theorem one_kronecker_mul_apply {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (M : Matrix B B ℂ) (W : Matrix (A × B) C ℂ) (i : A) (x : B) (c : C) :
    (((1 : Matrix A A ℂ) ⊗ₖ M) * W) (i, x) c = ∑ x₁, M x x₁ * W (i, x₁) c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single i (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb])
      (by simp)]
  simp

/-- The opening of a word applied in its range, entrywise. -/
theorem wordOpen_range_apply (X : Word Bool) (i : Word.Index (fun _ : Bool => n + 2) X)
    (x y : Fin (n + 2) → Fin (n + 2)) (a : Word.Index (fun _ : Bool => n + 2) X) :
    ∑ x₁, O x x₁ * wordOpen R square braid self fix natural X (i, x₁) (y, a) =
      wordOpen R square braid self fix natural X (i, x) (y, a) := by
  have h := congrFun (congrFun (wordOpen_range_mul R square braid self fix natural X) (i, x)) (y, a)
  exact (one_kronecker_mul_apply (A := Word.Index (fun _ : Bool => n + 2) X) O
    (wordOpen R square braid self fix natural X) i x (y, a)).symm.trans h

/-- The opening intertwines the left unitor of every word. -/
theorem intertwines_unitL {Q : Matrix (Fin (n + 2) → Fin (n + 2)) (Fin (n + 2) → Fin (n + 2)) ℂ}
    (hQ : QComm R square braid self fix natural Q) (X : Word Bool) :
    Intertwines R square braid self fix natural Q (X := .tensor .empty X) (Y := X)
      (ofEquiv (Equiv.uniqueProd (Word.Index (fun _ : Bool => n + 2) X) Unit))
      (ofEquiv (Equiv.uniqueProd (Word.Index (fun _ : Bool => n + 2) X) Unit)) := by
  refine intertwines_of_pure hQ _ ?_
  rw [ofEquiv_kronecker_one, one_kronecker_ofEquiv, ofEquiv_mul, mul_ofEquiv]
  ext ⟨i, x⟩ ⟨y, ⟨⟩, a⟩
  simp only [Matrix.submatrix_apply, id, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
    Equiv.uniqueProd_symm_apply, Equiv.refl_symm, Equiv.coe_refl, Equiv.uniqueProd_apply]
  rw [wordOpen_tensor_apply]
  rw [← wordOpen_domain_apply R square braid self fix natural X i x y a]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [mul_comm]
  rfl

/-- The opening intertwines the right unitor of every word. -/
theorem intertwines_unitR {Q : Matrix (Fin (n + 2) → Fin (n + 2)) (Fin (n + 2) → Fin (n + 2)) ℂ}
    (hQ : QComm R square braid self fix natural Q) (X : Word Bool) :
    Intertwines R square braid self fix natural Q (X := .tensor X .empty) (Y := X)
      (ofEquiv (Equiv.prodUnique (Word.Index (fun _ : Bool => n + 2) X) Unit))
      (ofEquiv (Equiv.prodUnique (Word.Index (fun _ : Bool => n + 2) X) Unit)) := by
  refine intertwines_of_pure hQ _ ?_
  rw [ofEquiv_kronecker_one, one_kronecker_ofEquiv, ofEquiv_mul, mul_ofEquiv]
  ext ⟨i, x⟩ ⟨y, a, ⟨⟩⟩
  simp only [Matrix.submatrix_apply, id, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
    Equiv.prodUnique_symm_apply, Equiv.refl_symm, Equiv.coe_refl, Equiv.prodUnique_apply]
  rw [wordOpen_tensor_apply]
  rw [← wordOpen_range_apply R square braid self fix natural X i x y a]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [mul_comm]
  rfl

end WordOpening

end SymPlGH.Evaluation.Frames
