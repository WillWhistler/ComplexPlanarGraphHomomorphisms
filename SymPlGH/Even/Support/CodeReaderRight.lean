module

public import SymPlGH.Even.Support.CodeOpening
public import SymPlGH.Evaluation.Frames.FrameCarrier
public import SymPlGH.Core.Physical.PhysicalRegularSlotPassage
public import SymPlGH.Core.RegularProductBraidedCommutativity
public import SymPlGH.Core.OrderedBlockExchange

/-!
# The slot images move across the frame, and the readers pass it

Section 13 (braided commutativity and naturality at `o` give `m(o ⊗ I) = m(I ⊗ o)`), Lemma 13.19
(moving `γ_i(d)` from the left to the right of `Y` by `c_Y` equals passing `d` through `Y` and merging it into
that same slot there; a reader which is a natural dagger action of a code splits a strand into orthogonal bimodule
projections `Θ_i`).

For a placed code, the passage of one code wire through `k` slots of the frame (`PlacedCode.wirePass`) is a magic
array satisfying the half-braid of the code with itself, so the slot maps of the regular frame are natural for it
(`PlacedCode.slotMap_wireNatural`). The regular product absorbs the exchange of its two factors
(`PlacedCode.prod_blockExchange`), whence the left multiplication by the image of a point at a slot is the sum of the
right multiplications by the images of the points at that slot against the passage of the frame through the code line
(`PlacedCode.leftPt_eq_sum`, `L(h_(i,x)) = ∑_(x') R(h_(i,x')) S_(x x')ᴴ`). For a reader of a letter natural for the
passage, the cable of the frame through the letter passes the reader (`CodeLetters.cable_readerNatural`), and the
opened reader `∑ₓ R(h_(i,x)) ⊗ λₓ` followed by the inverse passage is `∑ₓ (L(h_(i,x)) ⊗ 1) c* (λₓ ⊗ 1)`
(`CodeLetters.opened_inverse`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.Evaluation.Frames Matrix NativeObject
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- **The unit of a code passes a letter with a magic passage** (the row sums of the magic array). -/
theorem unitSquare_of_blocks {Y C : Type} [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]
    (p : Matrix (Y × C) (C × Y) ℂ) (h : CheckerboardBlockProjections p) :
    MatrixPassNatural (orderedCablePassage p 0) (orderedCablePassage p 1) (cableUnitMatrix (C := C) 1) := by
  unfold MatrixPassNatural
  rw [orderedCablePassage_one]
  ext ⟨y', a'⟩ ⟨e, y⟩
  have row := congrFun (congrFun (h.rowSum (a' 0)) y') y
  simp only [Matrix.sum_apply, Matrix.one_apply] at row
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, cableUnitMatrix,
    Matrix.of_apply, Matrix.one_apply, one_mul, mul_one, reindexMatrixPassage, Matrix.submatrix_apply]
  have rhs : (∑ x, ∑ x_1, (if y' = x then (1 : ℂ) else 0) *
      orderedCablePassage p 0 (x, x_1) (e, y)) = if y' = y then 1 else 0 := by
    simp [orderedCablePassage, Matrix.one_apply]
  rw [rhs, ← row]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Fintype.sum_equiv (oneCodeIndex C) _ _ (fun x => rfl)

namespace PlacedCode

variable (Q : PlacedCode R)

/-- **The passage of one code wire through `k` slots of the frame**, the inverse of the cable of `k` code wires
through one wire. -/
def wirePass (k : ℕ) : Matrix ((Fin k → Q.C) × Q.C) (Q.C × (Fin k → Q.C)) ℂ :=
  (orderedCablePassage Q.S.exchangePassage k)ᴴ

/-- The exchange passage is hermitian. -/
theorem exchangePassage_adjoint : (Q.S.exchangePassage)ᴴ = Q.S.exchangePassage := by
  simp only [CodeDiagramSeed.exchangePassage, Matrix.conjTranspose_submatrix, Q.self]

/-- The exchange passage on two codes is the exchange. -/
theorem exchangePassage_two :
    Q.S.exchangePassage.submatrix (twoCodeIndex Q.C) (twoCodeIndex Q.C) = Q.S.exchange := by
  have e : ∀ x : Fin 2 → Q.C, Fin.append (fun _ : Fin 1 => x 0) (fun _ : Fin 1 => x 1) = x := fun x => by
    funext j
    fin_cases j <;> rfl
  ext x y
  change Q.S.exchange (Fin.append (fun _ : Fin 1 => x 0) (fun _ : Fin 1 => x 1))
    (Fin.append (fun _ : Fin 1 => y 0) (fun _ : Fin 1 => y 1)) = Q.S.exchange x y
  rw [e x, e y]

/-- The wire pass of a successor is the successive passage of the wire passes. -/
theorem wirePass_succ (k : ℕ) : Q.wirePass (k + 1) = reindexCarrierPassage (Fin.appendEquiv k 1).symm
    (successiveCarrierPassage (Q.wirePass k) (Q.wirePass 1)) := by
  rw [wirePass, orderedCablePassage_append, reindexMatrixPassage_conjTranspose]
  congr 1
  simp only [successiveCarrierPassage, wirePass, Matrix.conjTranspose_conjTranspose]

/-- The wire pass of one wire is the reindexed exchange passage. -/
theorem wirePass_one : Q.wirePass 1 = reindexCarrierPassage (oneCodeIndex Q.C) Q.S.exchangePassage := by
  rw [wirePass, orderedCablePassage_one, reindexMatrixPassage_conjTranspose, Q.exchangePassage_adjoint]

/-- The wire passes have checkerboard block projections. -/
theorem wirePass_magic (k : ℕ) : CheckerboardBlockProjections (Q.wirePass (k + 1)) := by
  induction k with
  | zero => rw [wirePass_one]; exact checkerboard_reindexCarrier _ Q.passMagic
  | succ k ih =>
    rw [wirePass_succ]
    refine checkerboard_reindexCarrier _ (ih.successiveCarrier ?_)
    rw [wirePass_one]; exact checkerboard_reindexCarrier _ Q.passMagic

/-- The exchange passage half braids the wire passes. -/
theorem wirePass_braid (k : ℕ) :
    ProbeHalfBraid Q.S.exchangePassage (Q.wirePass (k + 1)) (Q.wirePass (k + 1)) := by
  have one : ProbeHalfBraid Q.S.exchangePassage (Q.wirePass 1) (Q.wirePass 1) := by
    rw [wirePass_one]; exact probeHalfBraid_reindexCarrier _ Q.passBraid
  induction k with
  | zero => exact one
  | succ k ih =>
    rw [wirePass_succ]
    exact probeHalfBraid_reindexCarrier _ (ih.successiveCarrier one)

/-- The slot map of the regular frame at the slot `i`. -/
abbrev slotMap (i : Fin (Q.slots + 2)) : Matrix Q.Tup (CodeWordIndex Q.C 1) ℂ :=
  physicalRegularSlotMap (n := Q.slots) Q.S.exchange Q.square Q.braid Q.self Q.fix Q.natural i

/-- **The slot maps are natural for the passage of a code wire through the frame** (Lemma 13.19). -/
theorem slotMap_wireNatural (i : Fin (Q.slots + 2)) :
    MatrixPassNatural (orderedCablePassage (Q.wirePass (Q.slots + 2)) 1)
      (orderedCablePassage (Q.wirePass (Q.slots + 2)) (Q.slots + 2)) (Q.slotMap i) := by
  have magic := Q.wirePass_magic (Q.slots + 1)
  have braid := Q.wirePass_braid (Q.slots + 1)
  have ex2 : MatrixPassNatural (orderedCablePassage (Q.wirePass (Q.slots + 2)) 2)
      (orderedCablePassage (Q.wirePass (Q.slots + 2)) 2) Q.S.exchange := by
    have h := braid.ordered_exchange_square
    rwa [Q.exchangePassage_two] at h
  have u := magic.unitary
  have copy := magic.ordered_copy_squares.1
  have support := physicalDistinctTupleProjection_generatorPassNatural (n := Q.slots) Q.S.exchange Q.square Q.braid
    Q.self Q.fix Q.natural (Q.wirePass (Q.slots + 2)) copy
    (copy.adjoint (orderedCablePassage_unitary _ u.1 u.2 1).2 (orderedCablePassage_unitary _ u.1 u.2 2).1) ex2
  exact physicalRegularSlotMap_orderedPassNatural Q.S.exchange Q.square Q.braid Q.self Q.fix Q.natural
    (Q.wirePass (Q.slots + 2)) (unitSquare_of_blocks _ magic)
    (fun j => ex2.localize_adjacent_wire_ports (Q.wirePass (Q.slots + 2)) Q.S.exchange j) support i

/-- **The regular product absorbs the exchange of its two factors** (Section 13, braided commutativity). -/
theorem prod_blockExchange :
    Q.prod * physicalCableBlockExchange (n := Q.slots) Q.S.exchange Q.square Q.braid = Q.prod := by
  have fixCopy := physicalCableBlockExchange_copy (n := Q.slots) Q.S.exchange Q.square Q.braid Q.fix
  have fixProduct : (physicalCableCopy (n := Q.slots) Q.S.exchange Q.square Q.braid)ᴴ *
      physicalCableBlockExchange (n := Q.slots) Q.S.exchange Q.square Q.braid =
      (physicalCableCopy (n := Q.slots) Q.S.exchange Q.square Q.braid)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, physicalCableBlockExchange_adjoint Q.S.exchange Q.square Q.braid Q.self]
      using congrArg Matrix.conjTranspose fixCopy
  change (Q.proj * (physicalCableCopy (n := Q.slots) Q.S.exchange Q.square Q.braid)ᴴ) * _ = _
  rw [Matrix.mul_assoc, fixProduct]
  rfl

/-- **A slot image moves across the other factor of the product**: `m (γ_i ⊗ 1) = m (1 ⊗ γ_i) W`, `W` the passage of
a code wire through the frame. -/
theorem prod_slotMap (i : Fin (Q.slots + 2)) :
    Q.prod * (Q.slotMap i ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)) =
      Q.prod * ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ Q.slotMap i) * orderedCablePassage (Q.wirePass (Q.slots + 2)) 1 := by
  have hT : physicalCableBlockExchange (n := Q.slots) Q.S.exchange Q.square Q.braid =
      orderedCablePassage (Q.wirePass (Q.slots + 2)) (Q.slots + 2) := by
    rw [← wordCrossing_eq_physicalCableBlockExchange Q.S Q.square Q.braid Q.self Q.slots]
    rfl
  have nat := Q.slotMap_wireNatural i
  unfold MatrixPassNatural at nat
  conv_lhs => rw [← Q.prod_blockExchange, hT, Matrix.mul_assoc, nat, ← Matrix.mul_assoc]

/-- The passage of the frame through one code wire. -/
abbrev lineCable : Matrix (Q.C × Q.Tup) (Q.Tup × Q.C) ℂ := orderedCablePassage Q.S.exchangePassage (Q.slots + 2)

/-- **The left multiplication by a slot image** (Lemma 13.19): `L(h_(i,x)) = ∑_(x') R(h_(i,x')) S_(x x')ᴴ`, with
`S_(x x')` the slice of the passage of the frame through the code line. -/
theorem leftPt_eq_sum (x : Q.C) (i : Fin (Q.slots + 2)) :
    Q.leftPt x i = ∑ x', Q.rightPt x' i * (lineSlice Q.lineCable x x')ᴴ := by
  ext a w
  have hL : ∀ (u : Q.Tup) (y' : CodeWordIndex Q.C 1),
      (Q.prod * ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ Q.slotMap i)) a (u, y') = ∑ t, Q.prod a (u, t) * Q.slotMap i t y' := by
    intro u y'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u (fun s _ hs => Finset.sum_eq_zero fun t _ => by
      simp [Matrix.kroneckerMap_apply, hs]) (by simp)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Matrix.kroneckerMap_apply]
  have hW : ∀ (u : Q.Tup) (y' : CodeWordIndex Q.C 1),
      orderedCablePassage (Q.wirePass (Q.slots + 2)) 1 (u, y') ((fun _ => x), w) =
        star (Q.lineCable (x, w) (u, y' 0)) := by
    intro u y'
    rw [orderedCablePassage_one]
    rfl
  have hR : ∀ (x' : Q.C) (u : Q.Tup), Q.rightPt x' i a u = ∑ t, Q.prod a (u, t) * Q.slotMap i t (fun _ => x') := by
    intro x' u
    show (Q.prod * insertRightUnit (Q.slotPt x' i)) a u = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u (fun s _ hs => Finset.sum_eq_zero fun t _ => by
      simp [insertRightUnit, Matrix.kroneckerMap_apply, hs]) (by simp)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [insertRightUnit, Matrix.kroneckerMap_apply, slotPt, physicalRegularSlotPoint, Matrix.mul_apply,
      oneWireBasisPoint]
  have hl : Q.leftPt x i a w = (Q.prod * (Q.slotMap i ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ))) a ((fun _ => x), w) := by
    show (Q.prod * insertLeftUnit (Q.slotPt x i)) a w = _
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun st _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    simp [insertLeftUnit, Matrix.kroneckerMap_apply, slotPt, physicalRegularSlotPoint, Matrix.mul_apply,
      oneWireBasisPoint, Matrix.one_apply]
  have hy : ∀ y' : CodeWordIndex Q.C 1, (fun _ : Fin 1 => y' 0) = y' := fun y' => by
    funext j; fin_cases j; rfl
  calc Q.leftPt x i a w
      = ∑ u, ∑ y' : CodeWordIndex Q.C 1, (∑ t, Q.prod a (u, t) * Q.slotMap i t y') *
          star (Q.lineCable (x, w) (u, y' 0)) := by
        rw [hl, Q.prod_slotMap i, Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y' _ => ?_
        rw [hL, hW]
    _ = ∑ u, ∑ x' : Q.C, (∑ t, Q.prod a (u, t) * Q.slotMap i t (fun _ => x')) *
          star (Q.lineCable (x, w) (u, x')) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        refine Fintype.sum_equiv (oneCodeIndex Q.C) _ _ (fun y' => ?_)
        change _ = (∑ t, Q.prod a (u, t) * Q.slotMap i t (fun _ => y' 0)) * star (Q.lineCable (x, w) (u, y' 0))
        rw [hy y']
    _ = ∑ x' : Q.C, ∑ u, Q.rightPt x' i a u * (lineSlice Q.lineCable x x')ᴴ u w := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun u _ => ?_
        rw [hR]
        rfl
    _ = _ := by
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Matrix.mul_apply]

end PlacedCode

namespace CodeLetters

variable {Q : PlacedCode R} {β : Type} {M : β → NativeObject R} (L : CodeLetters Q M)

/-- **The cable of the frame through a letter passes the reader** (`cablePass_readerNatural`). -/
theorem cable_readerNatural (b : β) : PassReaderNatural (L.cable b) Q.lineCable (L.reader b) :=
  cablePass_readerNatural (L.reader b) (fun _ : Fin (Q.slots + 2) => L.pass b) (fun _ => Q.S.exchangePassage)
    (fun _ => L.reader_natural b)

/-- The inverse passage carries the reader at `x` to the readers at the points `x'` through the slices of the
passage of the frame through the code line. -/
theorem reader_inverse (b : β) (x : Q.C) :
    ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ L.reader b x) * (L.cable b)ᴴ =
      ∑ x', ((lineSlice Q.lineCable x' x)ᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (L.cable b)ᴴ *
        (L.reader b x' ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)) := by
  have h := ((passReaderNatural_iff (L.cable b) Q.lineCable (L.reader b)).mp (L.cable_readerNatural b)) x
  have h' := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    L.reader_herm, Matrix.conjTranspose_sum] at h'
  rw [h']
  refine Finset.sum_congr rfl fun x' _ => ?_
  simp only [Matrix.mul_assoc]

/-- **The opened reader followed by the inverse passage** (Lemma 13.23):
`(∑ₓ R(h_(i,x)) ⊗ λₓ) c* = ∑ₓ (L(h_(i,x)) ⊗ 1) c* (λₓ ⊗ 1)`. -/
theorem opened_inverse (b : β) (i : Fin (Q.slots + 2)) :
    (∑ x, Q.rightPt x i ⊗ₖ L.reader b x) * (L.cable b)ᴴ =
      ∑ x, (Q.leftPt x i ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (L.cable b)ᴴ *
        (L.reader b x ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)) := by
  have split : ∀ x, Q.rightPt x i ⊗ₖ L.reader b x =
      (Q.rightPt x i ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ L.reader b x) := by
    intro x
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  calc (∑ x, Q.rightPt x i ⊗ₖ L.reader b x) * (L.cable b)ᴴ
      = ∑ x, (Q.rightPt x i ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
          (((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ L.reader b x) * (L.cable b)ᴴ) := by
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [split x, Matrix.mul_assoc]
    _ = ∑ x, ∑ x', ((Q.rightPt x i * (lineSlice Q.lineCable x' x)ᴴ) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
          (L.cable b)ᴴ * (L.reader b x' ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [L.reader_inverse b x, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = ∑ x', ((∑ x, Q.rightPt x i * (lineSlice Q.lineCable x' x)ᴴ) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
          (L.cable b)ᴴ * (L.reader b x' ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [← sum_kronecker_one, Matrix.sum_mul, Matrix.sum_mul]
    _ = _ := by
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [← Q.leftPt_eq_sum x' i]

end CodeLetters

end SymPlGH.Even.Support
