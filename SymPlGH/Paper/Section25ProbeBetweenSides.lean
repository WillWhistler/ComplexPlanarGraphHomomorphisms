module

public import SymPlGH.Structure.Sheet.CrossCone
public import SymPlGH.Structure.Sheet.Presentation

/-!
# Section 25: a positive binary with `b_* = 0` need not lie between the sides

For a nonbipartite block the positive Ising product of Lemma 25.3 with `b_* = 0` is a limit of
binary gadget values of the symmetric matrix. It need not be a limit of binary gadget values
between the two sides. The matrix `W(2) ⊗ W(1/2)` on four colours, with the bit vectors
`(x mod 2, ⌊x/2⌋ mod 2)`, has a factorisation with the sign law for a nonbipartite block, with
trivial Hadamard factor, unit phases and couplings `2`, `1/2`. Swapping the two bits on the left
and swapping and flipping them on the right is a symmetry of the matrix between the sides.
So every limit `f` of binary gadget values between the sides takes one value at the colour
pairs `(0, 0)` and `(0, 3)`, whose bit vectors are equal and different respectively. Hence no
matrix that is `1` exactly at the pairs with equal bit vectors is such a limit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ProbeBetweenSides

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH
open SymPlGH.TwoSorted.TwinPhaseCompletionData SymPlGH.Structure
open PlanarHom PlanarHom.TypedGadgetAppend PlanarHom.PrescribedDomains
open scoped Classical BigOperators

/-! ### A symmetry of the colours preserves every binary gadget value -/

section Symmetry

variable {C K : Type} [Fintype C] [Field K] {p e bt dt : ℕ}

theorem extend_perm (π : C ≃ C) (a b : C) (η : Fin p → C) (v : Bool ⊕ Fin p) :
    TwoTerminal.extend (π a) (π b) (fun j => π (η j)) v = π (TwoTerminal.extend a b η v) := by
  rcases v with c | j
  · cases c <;> rfl
  · rfl

/-- A permutation of the colours that preserves the matrices and the domains preserves every
binary gadget value. -/
theorem coloredDomainInteraction_perm (G : TwoTerminal (Fin p) (Fin e))
    (label : Fin e → Fin bt) (privateTag : Fin p → Fin dt)
    (M : Fin bt → Matrix C C K) (D : Fin dt → Set C) (π : C ≃ C)
    (hM : ∀ k a b, M k (π a) (π b) = M k a b) (hD : ∀ k c, π c ∈ D k ↔ c ∈ D k) (a b : C) :
    coloredDomainInteraction G label privateTag M D (π a) (π b) =
      coloredDomainInteraction G label privateTag M D a b := by
  unfold coloredDomainInteraction
  refine (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin p)) π) _ _ fun η => ?_).symm
  change _ = (∏ j, indicator (R := K) (D (privateTag j)) (π (η j))) *
    ∏ i, M (label i) (TwoTerminal.extend (π a) (π b) (fun j => π (η j)) (G.src i))
      (TwoTerminal.extend (π a) (π b) (fun j => π (η j)) (G.dst i))
  simp only [extend_perm, hM, indicator, hD]

end Symmetry

/-! ### The colours of the two sides -/

variable {l r : ℕ}

/-- The permutation of `Fin (l + r)` that acts by `σL` on the left and by `σR` on the right. -/
def sidePerm (σL : Equiv.Perm (Fin l)) (σR : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (l + r)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σL σR).trans finSumFinEquiv)

theorem sidePerm_castAdd (σL : Equiv.Perm (Fin l)) (σR : Equiv.Perm (Fin r)) (i : Fin l) :
    sidePerm σL σR (Fin.castAdd r i) = Fin.castAdd r (σL i) := by
  simp [sidePerm]

theorem sidePerm_natAdd (σL : Equiv.Perm (Fin l)) (σR : Equiv.Perm (Fin r)) (j : Fin r) :
    sidePerm σL σR (Fin.natAdd l j) = Fin.natAdd l (σR j) := by
  simp [sidePerm]

theorem symm_sidePerm (σL : Equiv.Perm (Fin l)) (σR : Equiv.Perm (Fin r)) (i : Fin (l + r)) :
    finSumFinEquiv.symm (sidePerm σL σR i) = Sum.map σL σR (finSumFinEquiv.symm i) := by
  simp [sidePerm, Equiv.sumCongr_apply]

theorem colourSide_sidePerm (σL : Equiv.Perm (Fin l)) (σR : Equiv.Perm (Fin r))
    (i : Fin (l + r)) : colourSide (sidePerm σL σR i) = colourSide i := by
  unfold colourSide
  rw [symm_sidePerm]
  generalize finSumFinEquiv.symm i = u
  cases u <;> rfl

theorem symmetricBlock_sidePerm {K : Type} [Zero K] (B : Fin l → Fin r → K)
    (σL : Equiv.Perm (Fin l)) (σR : Equiv.Perm (Fin r)) (hB : ∀ x y, B (σL x) (σR y) = B x y)
    (i j : Fin (l + r)) :
    symmetricBlock B (sidePerm σL σR i) (sidePerm σL σR j) = symmetricBlock B i j := by
  unfold symmetricBlock
  rw [symm_sidePerm, symm_sidePerm]
  generalize finSumFinEquiv.symm i = u
  generalize finSumFinEquiv.symm j = w
  cases u <;> cases w <;> simp [hB]

/-- A symmetry of a block between the sides preserves every binary gadget value between the
sides of its bipartite problem. -/
theorem actualBinaryValue_sidePerm (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (σL : Equiv.Perm (Fin l)) (σR : Equiv.Perm (Fin r)) (hB : ∀ x y, B (σL x) (σR y) = B x y)
    {s t : Fin 2} (A : ActualBipartiteBinary s t) (i j : Fin (l + r)) :
    (trivialTwinData F B).actualBinaryValue A (sidePerm σL σR i) (sidePerm σL σR j) =
      (trivialTwinData F B).actualBinaryValue A i j := by
  unfold actualBinaryValue nativeBinaryValue
  apply coloredDomainInteraction_perm
  · intro k a b
    change symmetricBlock (trivialTwinData F B).originalPresentation.block _ _ =
      symmetricBlock (trivialTwinData F B).originalPresentation.block _ _
    rw [trivialTwinData_block]
    exact symmetricBlock_sidePerm B σL σR hB a b
  · intro k c
    change colourSide (sidePerm σL σR c) = _ ↔ colourSide c = _
    rw [colourSide_sidePerm]

/-- If a symmetry of the block between the sides maps the pair `(x, y)` to `(x, y')`, every
limit of binary gadget values between the sides takes one value at the two pairs. -/
theorem closure_eq_of_sidePerm (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (σL : Equiv.Perm (Fin l)) (σR : Equiv.Perm (Fin r)) (hB : ∀ x y, B (σL x) (σR y) = B x y)
    (x : crossDomains l r 0) (y y' : crossDomains l r 1)
    (hx : sidePerm σL σR x.val = x.val) (hy : sidePerm σL σR y.val = y'.val)
    (f : crossDomains l r 0 × crossDomains l r 1 → Qbar)
    (member : f ∈ polynomialClosure ((trivialTwinData F B).actualBinaryCone 0 1)) :
    f (x, y) = f (x, y') := by
  let p : MvPolynomial (crossDomains l r 0 × crossDomains l r 1) Qbar :=
    MvPolynomial.X (x, y) - MvPolynomial.X (x, y')
  have vanish := (mem_polynomialClosure_iff _ f).mp member p (by
    rintro g ⟨⟨c, A⟩, rfl⟩
    have same := actualBinaryValue_sidePerm F B σL σR hB A x.val y.val
    rw [hx, hy] at same
    simp only [p, map_sub, MvPolynomial.eval_X]
    rw [same, sub_self])
  simpa [p, sub_eq_zero] using vanish

/-! ### The matrix `W(2) ⊗ W(1/2)` -/

/-- The bit vector `(x mod 2, ⌊x/2⌋ mod 2)` of a colour of `Fin 4`. -/
def tensorBits (x : Fin 4) : Fin 2 → Bool :=
  fun k => if k = 0 then decide (x.val % 2 = 1) else decide (x.val / 2 = 1)

theorem tensorBits_onto (s : Fin 2 → Bool) : ∃ x, tensorBits x = s := by
  revert s; decide

theorem card_tensorBits (s : Fin 2 → Bool) : (Finset.univ.filter fun x => tensorBits x = s).card = 1 := by
  revert s; decide

/-- The couplings `2` and `1/2`. -/
def couplings : Fin 2 → ℚ := ![2, 1 / 2]

/-- The matrix `W(2) ⊗ W(1/2)`: the product over the bits of `1` at equal bits and of the
coupling at different bits. -/
def tensorTable (x y : Fin 4) : ℚ :=
  ∏ k, if tensorBits x k = tensorBits y k then 1 else couplings k

/-- Swap the two bits. -/
def swapBits : Equiv.Perm (Fin 4) := Equiv.swap 1 2

/-- Swap the two bits and flip both. -/
def swapFlipBits : Equiv.Perm (Fin 4) := Equiv.swap 0 3

theorem tensorTable_symm' (x y : Fin 4) :
    tensorTable (swapBits x) (swapFlipBits y) = tensorTable x y := by
  fin_cases x <;> fin_cases y <;>
    simp [tensorTable, tensorBits, couplings, swapBits, swapFlipBits, Fin.prod_univ_two,
      Equiv.swap_apply_def]

theorem tensorTable_symm (x y : Fin 4) : tensorTable x y = tensorTable y x := by
  fin_cases x <;> fin_cases y <;> simp [tensorTable, tensorBits, Fin.prod_univ_two]

theorem labelMoment_tensorBits {d : ℕ} (s : Fin 2 → Bool) :
    labelMoment (fun _ : Fin 4 => ()) tensorBits (fun _ => (1 : ℂ)) () s d =
      labelMoment (fun _ : Fin 4 => ()) tensorBits (fun _ => (1 : ℂ)) () (fun _ => false) d *
        wordSign (fun _ => false) s := by
  have one (u : Fin 2 → Bool) :
      labelMoment (fun _ : Fin 4 => ()) tensorBits (fun _ => (1 : ℂ)) () u d = 1 := by
    unfold labelMoment
    simp only [true_and, one_pow]
    rw [Finset.sum_boole, card_tensorBits]
    simp
  rw [one, one]
  simp [wordSign]

/-- The complex matrix `W(2) ⊗ W(1/2)`. -/
def complexTable (x y : Fin 4) : ℂ := (tensorTable x y : ℂ)

/-- **A factorisation with the sign law for a nonbipartite block**, in which no coupling is
`±i`: one twin class per colour, one Hadamard index, unit phases and scalar, the couplings `2`
and `1/2`, and the sign vectors `0`. -/
def gridPresentation : GridPresentation complexTable where
  Core := Unit
  Axis := Fin 2
  leftCore := fun _ => ()
  leftWord := tensorBits
  rightCore := fun _ => ()
  rightWord := tensorBits
  left_onto := fun _ s => (tensorBits_onto s).imp fun _ h => ⟨rfl, h⟩
  right_onto := fun _ s => (tensorBits_onto s).imp fun _ h => ⟨rfl, h⟩
  scale := 1
  scale_ne_zero := one_ne_zero
  leftPhase := fun _ => 1
  rightPhase := fun _ => 1
  leftPhase_torsion := fun _ => isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, by simp⟩
  rightPhase_torsion := fun _ => isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, by simp⟩
  core := 1
  core_torsion := fun _ _ => isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, by simp⟩
  hadamard := by ext a b; simp
  axis := fun k => (couplings k : ℂ)
  axis_ne_zero := fun k => by fin_cases k <;> norm_num [couplings]
  axis_ne_one := fun k => by fin_cases k <;> norm_num [couplings]
  axis_ne_neg_one := fun k => by fin_cases k <;> norm_num [couplings]
  entry := fun x y => by
    simp only [complexTable, tensorTable, wordFactor, one_mul, Matrix.one_apply_eq, mul_one]
    push_cast
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp
  leftMoment := fun _ => ⟨fun _ => false, fun _ s => labelMoment_tensorBits s⟩
  rightMoment := fun _ => ⟨fun _ => false, fun _ s => labelMoment_tensorBits s⟩

theorem gridPresentation_isOrdinary : gridPresentation.IsOrdinary :=
  ⟨rfl, rfl, rfl, by ext a b; cases a; cases b; rfl⟩

/-- No coupling of the factorisation is `±i`. -/
theorem gridPresentation_reduced : gridPresentation.Reduced := by
  intro k
  constructor <;> intro h <;>
    have h' := congrArg Complex.im h <;> fin_cases k <;> simp [gridPresentation, couplings] at h'

/-- The matrix `W(2) ⊗ W(1/2)` over an exact field. -/
def tensorBlock (F : ExactFieldPresentation) (x y : Fin 4) : F.K := (tensorTable x y : F.K)

theorem complexTable_eq (F : ExactFieldPresentation) (x y : Fin 4) :
    complexTable x y = F.complexEmbedding (tensorBlock F x y) := by
  simp [complexTable, tensorBlock, map_ratCast]

theorem tensorBlock_symm (F : ExactFieldPresentation) (x y : Fin 4) : tensorBlock F x y = tensorBlock F y x := by
  simp [tensorBlock, tensorTable_symm x y]

/-- **The positive binary with `b_* = 0` is not a limit between the sides.** For the matrix
`W(2) ⊗ W(1/2)`, which has a factorisation with the sign law for a nonbipartite block in which
no coupling is `±i` (`gridPresentation`, ordinary and reduced), no matrix `Y` that is `1`
exactly at the pairs of colours with equal bit vectors is a limit of binary gadget values
between the two sides of the bipartite problem. -/
theorem not_mem_closure_of_equalBits (F : ExactFieldPresentation)
    (Y : crossDomains 4 4 0 × crossDomains 4 4 1 → Qbar)
    (hY : ∀ x y, Y (leftDomainEquiv 4 4 x, rightDomainEquiv 4 4 y) = 1 ↔ tensorBits x = tensorBits y) :
    Y ∉ polynomialClosure ((trivialTwinData F (tensorBlock F)).actualBinaryCone 0 1) := by
  intro member
  have hB (x y : Fin 4) : tensorBlock F (swapBits x) (swapFlipBits y) = tensorBlock F x y := by
    simp [tensorBlock, tensorTable_symm']
  have left (i : Fin 4) : (leftDomainEquiv 4 4 i).val = Fin.castAdd 4 i := by
    exact finSumFinEquiv_apply_left i
  have right (j : Fin 4) : (rightDomainEquiv 4 4 j).val = Fin.natAdd 4 j := by
    exact finSumFinEquiv_apply_right j
  have equal := closure_eq_of_sidePerm F (tensorBlock F) swapBits swapFlipBits hB
    (leftDomainEquiv 4 4 0) (rightDomainEquiv 4 4 0) (rightDomainEquiv 4 4 3)
    (by rw [left, sidePerm_castAdd]; rfl) (by rw [right, right, sidePerm_natAdd]; rfl) Y member
  have one : Y (leftDomainEquiv 4 4 0, rightDomainEquiv 4 4 0) = 1 := (hY 0 0).mpr rfl
  have notOne : Y (leftDomainEquiv 4 4 0, rightDomainEquiv 4 4 3) ≠ 1 := fun h =>
    absurd ((hY 0 3).mp h) (by decide)
  exact notOne (equal ▸ one)

end SymPlGH.Paper.ProbeBetweenSides
