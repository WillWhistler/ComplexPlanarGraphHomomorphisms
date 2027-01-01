module

public import SymPlGH.Evaluation.Odd.Record.LineBends
public import SymPlGH.Evaluation.Odd.Fine.CornerSlotUnit
public import SymPlGH.Evaluation.Odd.Fine.CornerCompress
public import SymPlGH.Decision.Spaces.Pair.SlotLeaves

@[expose] public section

attribute [local simp] Function.swap

/-!
# The slot leaves in the coordinates of the record (Section 44)

Section 43 (at a leaf `U_g = σ̂ π_g^*` is used for every slot permutation, where `σ̂ : K ⊗ K → F(T)` is
the completion of Lemma 13.25 and `π_g = m(1 ⊗ α_g)`; the expressions are native up to scale), Lemmas 13.27 and 13.25.

* `BimCat.mat_mul_slotPart`: a map of bimodules intertwines the slot parts; `OpenedCarrierData.openedRightAct`,
  `OpenedCarrierData.openedSlotPart`: the right action and the slot parts on an opened carrier, in the coordinates of
  the opening;
* `kron_one_mulVec_at`, `mulVec_mul_mul`, `mulVec_mulVec_comm`, `frobeniusLeftAction_basisCol_apply`: entries and
  regroupings of matrices on vectors;
* `rightMulPass`, `leftMulMat`, `twoSidedMat`: **the two-sided action `K ⊗ F(T) ⊗ K → F(T)`** of a regular algebra on
  the coordinates of a passage (`x ⊗ v ⊗ y ↦ x v y`); `twoSidedMat_mul_insert`: its value on a vector
  inserted between the legs of a state of `K ⊗ K`; `realized_twoSidedMat`: it is realized by the multiplication maps
  of the record when the passage is;
* `stateMem_refUnit`, `stateMem_slotState`: **the unit of the reference and the states `π_g^* η` of `K ⊗ K` are
  realized states** (the frame unit and `realized_pi`);
* `W_mul_right_cornerPoint`, `openedSlotPart_cornerTensor`, `W_slotPart_cornerTensor`: the right action of a point of
  the corner and the slot part of `∑ C_ab e_a ⊗ e_b` on an opened word, in the coordinates `W`;
* `recPass_reindex_cinv`, `passRightAct_reindex_mulVec`: the passage of an opened record word is unitary, and its
  right action read on the coordinates of the record;
* `openedChainVec`, `recVec`, `recV_leaf`, `recVec_slotPart`: the vectors of the words of the chain in the coordinates
  of the opening and of the record, the value at the unit of a leaf, and the slot part of `∑ C_ab e_a ⊗ e_b` in these
  coordinates;
* `stateMem_recVec_slotPart`, `stateMem_recV_slotLeaves`, `realized_recM_slotLeaves`: **the values at the unit of the
  slot leaves are realized states, and their record matrices are realized**, when the corner tensors of the leaves and
  the columns of the rows are realized states (the two-sided action on the column inserted between the legs of the
  corner tensor, `stateMem_insert`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix MulOpposite
open scoped TensorProduct

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A map of bimodules intertwines the slot parts.** -/
theorem mat_mul_slotPart {M N : BimCat F} (f : M ⟶ N) (e : K ⊗[ℂ] K) :
    mat f * slotPart M e = slotPart N e * mat f := by
  induction e using TensorProduct.inductionOn with
  | tmul x y =>
    rw [slotPart_tmul, slotPart_tmul, ← Matrix.mul_assoc, f.left_comm, Matrix.mul_assoc, f.right_comm,
      ← Matrix.mul_assoc]
  | add e e' he he' => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, he, he']

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Fine.OpenedCarrierData

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped TensorProduct

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

/-- The right action of the corner on an opened carrier, in the coordinates of the opening. -/
abbrev openedRightAct (D : OpenedCarrierData laws std hV hp) (x : cornerAlg hV) :
    Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ :=
  D.letter.bim.right (MulOpposite.op x)

/-- The slot part of an element of `K ⊗ K` on an opened carrier, in the coordinates of the opening. -/
abbrev openedSlotPart (D : OpenedCarrierData laws std hV hp) (e : cornerAlg hV ⊗[ℂ] cornerAlg hV) :
    Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ :=
  BimCat.slotPart D.letter e

end SymPlGH.Evaluation.Odd.Fine.OpenedCarrierData

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker TensorProduct

section Entries

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

/-- A Kronecker product with an identity on a vector, entrywise. -/
theorem kron_one_mulVec_at (A : Matrix α α ℂ) (Y : α × β → ℂ) (i : α) (y : β) :
    ((A ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ Y) (i, y) = ∑ x, A i x * Y (x, y) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [Fintype α] [DecidableEq β] in
/-- Three matrices on a vector, regrouped. -/
theorem mulVec_mul_mul {γ δ : Type} [Fintype γ] [Fintype δ] (A : Matrix α β ℂ) (B : Matrix β γ ℂ)
    (C : Matrix γ δ ℂ) (u : δ → ℂ) : (A * (B * C)) *ᵥ u = (A * B) *ᵥ (C *ᵥ u) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [DecidableEq β] in
/-- A matrix intertwining two matrices moves across them on a vector. -/
theorem mulVec_mulVec_comm {A : Matrix α β ℂ} {S₁ : Matrix β β ℂ} {S₂ : Matrix α α ℂ} (h : A * S₁ = S₂ * A)
    (v : β → ℂ) : A *ᵥ (S₁ *ᵥ v) = S₂ *ᵥ (A *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec]

/-- The left action of a basis column, entrywise: `L_a(i, x) = m(i, (a, x))`. -/
theorem frobeniusLeftAction_basisCol_apply [DecidableEq α] (m : Matrix α (α × α) ℂ) (a i x : α) :
    frobeniusLeftAction m (basisCol a) i x = m i (a, x) := by
  simp only [frobeniusLeftAction, insertLeftUnit, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    id, Matrix.kroneckerMap_apply, basisCol, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Entries

section TwoSidedMat

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {Z : Type} [Fintype Z] [DecidableEq Z]
  (A : RegAlgebra Λ ℂ) (Pu : RefPassage Λ Z ℂ)

/-- **The right multiplication of a regular algebra on the coordinates of a passage** (`v ⊗ y ↦ v · y`): the passage,
the product on the right, and the inverse passage. -/
def rightMulPass : Matrix (Λ × Z) ((Λ × Z) × Λ) ℂ :=
  Pu.cinv * ((1 : Matrix Z Z ℂ) ⊗ₖ A.mul) *
    ((1 : Matrix ((Z × Λ) × Λ) ((Z × Λ) × Λ) ℂ).submatrix (Equiv.prodAssoc _ _ _).symm id *
      (Pu.c ⊗ₖ (1 : Matrix Λ Λ ℂ)))

/-- **The left multiplication of a regular algebra on the coordinates of a passage** (`x ⊗ v ↦ x · v`). -/
def leftMulMat : Matrix (Λ × Z) (Λ × (Λ × Z)) ℂ :=
  (A.mul ⊗ₖ (1 : Matrix Z Z ℂ)) * (1 : Matrix (Λ × (Λ × Z)) (Λ × (Λ × Z)) ℂ).submatrix (Equiv.prodAssoc _ _ _) id

/-- **The two-sided action of `K ⊗ K` on the coordinates of a passage** (`σ̂(x ⊗ y) = x σ y`): the right
multiplication by the last leg, then the left multiplication by the first leg. -/
def twoSidedMat : Matrix (Λ × Z) (Λ × ((Λ × Z) × Λ)) ℂ :=
  leftMulMat A * ((1 : Matrix Λ Λ ℂ) ⊗ₖ rightMulPass A Pu)

/-- **The right multiplication on `v ⊗ z` is the transported right action of `z` on `v`.** -/
theorem rightMulPass_mulVec (v : Λ × Z → ℂ) (z : Λ → ℂ) :
    rightMulPass A Pu *ᵥ (fun q => v q.1 * z q.2) = passRightAct A Pu z *ᵥ v := by
  have h1 : (Pu.c ⊗ₖ (1 : Matrix Λ Λ ℂ)) *ᵥ (fun q => v q.1 * z q.2) = fun s => (Pu.c *ᵥ v) s.1 * z s.2 := by
    rw [BimCat.kronecker_mulVec_prod, Matrix.one_mulVec]
  have h2 : (1 : Matrix ((Z × Λ) × Λ) ((Z × Λ) × Λ) ℂ).submatrix (Equiv.prodAssoc _ _ _).symm id *ᵥ
      (fun s => (Pu.c *ᵥ v) s.1 * z s.2) = fun t => (Pu.c *ᵥ v) (t.1, t.2.1) * z t.2.2 := by
    funext ⟨y, x, b⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Equiv.prodAssoc_symm_apply]
  have h3 : ∀ w : Z × Λ → ℂ, ((1 : Matrix Z Z ℂ) ⊗ₖ A.mul) *ᵥ (fun t => w (t.1, t.2.1) * z t.2.2) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulR A z) *ᵥ w := by
    intro w
    funext ⟨y, x⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, rightMulR, Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [rightMulPass, passRightAct, ← Matrix.mulVec_mulVec]
  rw [h1, h2, h3]

/-- The left multiplication on a vector, entrywise. -/
theorem leftMulMat_mulVec_apply (w : Λ × (Λ × Z) → ℂ) (p : Λ × Z) :
    (leftMulMat A *ᵥ w) p = ∑ a, ∑ x, A.mul p.1 (a, x) * w (a, (x, p.2)) := by
  simp only [leftMulMat, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    id, Matrix.one_apply, Equiv.prodAssoc_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The two-sided action on a vector inserted between the legs of a state of `K ⊗ K`**: for every first leg `a`,
the left multiplication by `a` after the transported right action of the row of the state. -/
theorem twoSidedMat_mul_insert (G : Matrix (Λ × Λ) Unit ℂ) (v : Matrix (Λ × Z) Unit ℂ) :
    twoSidedMat A Pu * (Matrix.of fun q c' => G (q.1, q.2.2) c' * v q.2.1 c') =
      Matrix.of fun p c' => ∑ a, ∑ x, A.mul p.1 (a, x) *
        (passRightAct A Pu (fun b => G (a, b) c') *ᵥ fun q => v q c') (x, p.2) := by
  ext p c'
  have e : twoSidedMat A Pu *ᵥ (fun q => G (q.1, q.2.2) c' * v q.2.1 c') =
      leftMulMat A *ᵥ (((1 : Matrix Λ Λ ℂ) ⊗ₖ rightMulPass A Pu) *ᵥ fun q => G (q.1, q.2.2) c' * v q.2.1 c') :=
    (Matrix.mulVec_mulVec _ _ _).symm
  change (twoSidedMat A Pu *ᵥ fun q => G (q.1, q.2.2) c' * v q.2.1 c') p = _
  rw [e, leftMulMat_mulVec_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  rw [← rightMulPass_mulVec]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end TwoSidedMat

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  {sort : Fin (n + 2) → D.sorts} {R : F.SlotResolution sort D.rdim} {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} {S : SlotPlacementData D F (Rp := Rp)}

section Realized

variable (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
    (S.codeChart s))
  (adj : Rp.AdjointClosed)
  {u : List (Fin D.letters)} (A : RegAlgebra D.Reg ℂ) (hA : A.mul = F.compMul sort R.ι)
  (Pu : RefPassage D.Reg (WordIdx D.letterDim u) ℂ)

include mul cross adj hA in
/-- **The right multiplication of the reference on an opened record word is realized** when its passage is, with
inverse the adjoint: the passage, the product of the reference (`realized_mul`) and the adjoint of the passage. -/
theorem realized_rightMulPass (hc : S.Realized sort R (.prod .ref (.word u)) (.prod (.word u) .ref) Pu.c)
    (hcinv : Pu.cinv = Pu.cᴴ) :
    S.Realized sort R (.prod (.prod .ref (.word u)) .ref) (.prod .ref (.word u)) (rightMulPass A Pu) := by
  refine ((((hc.kron sort S R (SlotPlacementData.Realized.one sort S R .ref)).comp
    sort S R (SlotPlacementData.realized_assoc sort S R (.word u) .ref .ref)).comp sort S R
      ((SlotPlacementData.Realized.one sort S R (.word u)).kron sort S R
        (SlotPlacementData.realized_mul sort S R mul cross))).comp sort S R (hc.adjoint sort S R adj)).congr sort S R ?_
  rw [rightMulPass, hcinv, hA]
  simp only [Matrix.mul_assoc]

include mul cross hA in
/-- **The left multiplication of the reference on an opened record word is realized** (`realized_mul`). -/
theorem realized_leftMulMat :
    S.Realized sort R (.prod .ref (.prod .ref (.word u))) (.prod .ref (.word u)) (leftMulMat A) := by
  refine ((SlotPlacementData.realized_assoc_symm sort S R .ref .ref (.word u)).comp sort S R
    ((SlotPlacementData.realized_mul sort S R mul cross).kron sort S R
      (SlotPlacementData.Realized.one sort S R (.word u)))).congr sort S R ?_
  rw [leftMulMat, hA]

include mul cross adj hA in
/-- **The two-sided action of `K ⊗ K` on an opened record word is realized** when its passage is. -/
theorem realized_twoSidedMat (hc : S.Realized sort R (.prod .ref (.word u)) (.prod (.word u) .ref) Pu.c)
    (hcinv : Pu.cinv = Pu.cᴴ) :
    S.Realized sort R (.prod .ref (.prod (.prod .ref (.word u)) .ref)) (.prod .ref (.word u)) (twoSidedMat A Pu) :=
  ((SlotPlacementData.Realized.one sort S R .ref).kron sort S R
    (realized_rightMulPass mul cross adj A hA Pu hc hcinv)).comp sort S R (realized_leftMulMat mul cross A hA)

include unitC in
/-- **The unit of the reference is a realized state**: the opening of the frame unit. -/
theorem stateMem_refUnit :
    S.StateMem sort R .ref (Matrix.of fun i (_ : WordIdx D.letterDim []) => R.unitCol i ()) := by
  refine ⟨Matrix.of fun t _ => F.frameUnit sort t, Or.inr (ResiduePalette.scaledMem_of_mem
    (palette_frameUnit (fun i => S.codeWord (sort i)) (fun i => S.codeChart (sort i)) (fun i => unitC (sort i)))), ?_⟩
  ext i ⟨⟩
  change (R.ιᴴ * Matrix.of fun t (_ : Unit) => F.frameUnit sort t) i () = (R.ιᴴ *ᵥ F.frameUnit sort) i
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct]

include mul cross unitC adj in
/-- **The state `π_g^* η` of `K ⊗ K` is a realized state** (Section 43): the adjoint of `π_g` (`realized_pi`) on the
unit of the reference. -/
theorem stateMem_slotState (g : SlotPerm (F.slotCount sort)) :
    S.StateMem sort R (.prod .ref .ref) (Matrix.of fun p (_ : WordIdx D.letterDim []) => R.slotCoeff g p.1 p.2) :=
  (SlotPlacementData.StateMem.of_realized
    ((SlotPlacementData.realized_pi sort S R mul cross g).adjoint sort S R adj) (stateMem_refUnit unitC)).congr (by
      ext p ⟨⟩
      simp only [Matrix.mul_apply, Matrix.of_apply, CodeFamily.SlotResolution.slotCoeff, Matrix.mulVec, dotProduct,
        CodeFamily.compUnit, CodeFamily.SlotResolution.unitCol, Prod.mk.eta])

end Realized

variable {r : ℕ} {V : Matrix (Fin D.rdim) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg} {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word Lt, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}

section Opened

/-- **The right action of a point of the corner on an opened carrier**, in the coordinates `W`: the right
multiplication of the record by the column, transported through the passage of the opening. -/
theorem W_mul_right_cornerPoint (x : Word Lt) (z : Matrix (Fin D.rdim) Unit ℂ) :
    (Fine.wordData R hV hp P pass x).W *
        Fine.OpenedCarrierData.openedRightAct (Fine.wordData R hV hp P pass x) (Fine.cornerPoint R hV z) =
      passRightAct (Fine.refRegAlgebra R.specialDaggerFrobenius) (Fine.wordData R hV hp P pass x).recPass
        (fun g => z g ()) * (Fine.wordData R hV hp P pass x).W := by
  have hT := frobeniusLeftAction_intertwines (F.compMulOf sort R.ι) z R.specialDaggerFrobenius.assoc
  have hu : frobeniusLeftAction (F.compMulOf sort R.ι) z * R.unitCol = z := by
    rw [frobeniusLeftAction_at_unit _ _ _ _ R.specialDaggerFrobenius.rightUnit, Matrix.one_mul]
  have hpre : Vᴴ * ((Supported.pre (Fine.cornerPoint R hV z) : R.refAlg) :
      Matrix (Fin D.rdim) (Fin D.rdim) ℂ) * V = Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) z * V := by
    rw [← Fine.cornerHom_apply hV, Supported.pre_spec]
    rfl
  rw [Fine.OpenedCarrierData.openedRightAct, Fine.OpenedCarrierData.letter_right, MulOpposite.unop_op,
    (Fine.wordData R hV hp P pass x).rightW_congr (Supported.pre _ : R.refAlg).2 hT hpre,
    Fine.OpenedCarrierData.W_right]
  change passRightAct (Fine.refRegAlgebra R.specialDaggerFrobenius) (Fine.wordData R hV hp P pass x).recPass
      (fun g => (frobeniusLeftAction (F.compMulOf sort R.ι) z * R.unitCol) g ()) *
        (Fine.wordData R hV hp P pass x).W = _
  rw [hu]

/-- **The slot part of `∑ C_ab e_a ⊗ e_b` on an opened carrier** is `∑_a l(e_a) r(∑_b C_ab e_b)`. -/
theorem openedSlotPart_cornerTensor (x : Word Lt) (C : Matrix (Fin D.rdim) (Fin D.rdim) ℂ) :
    Fine.OpenedCarrierData.openedSlotPart (Fine.wordData R hV hp P pass x) (Fine.cornerTensor R hV C) =
      ∑ a, Fine.OpenedCarrierData.openedLeftAct (Fine.wordData R hV hp P pass x)
          (Fine.cornerPoint R hV (basisCol a)) *
        Fine.OpenedCarrierData.openedRightAct (Fine.wordData R hV hp P pass x)
          (Fine.cornerPoint R hV (Matrix.of fun b (_ : Unit) => C a b)) := by
  change BimCat.slotPart (Fine.wordData R hV hp P pass x).letter (Fine.cornerTensor R hV C) =
    ∑ a, (Fine.wordData R hV hp P pass x).letter.bim.left (Fine.cornerPoint R hV (basisCol a)) *
      (Fine.wordData R hV hp P pass x).letter.bim.right
        (MulOpposite.op (Fine.cornerPoint R hV (Matrix.of fun b (_ : Unit) => C a b)))
  rw [Fine.cornerTensor_rows, map_sum]
  rfl

/-- **The slot part of `∑ C_ab e_a ⊗ e_b` on an opened carrier**, in the coordinates `W`: for every `a`, the left
multiplication of the record by the basis column after the transported right multiplication by the row of `C`. -/
theorem W_slotPart_cornerTensor (x : Word Lt) (C : Matrix (Fin D.rdim) (Fin D.rdim) ℂ) :
    (Fine.wordData R hV hp P pass x).W *
        Fine.OpenedCarrierData.openedSlotPart (Fine.wordData R hV hp P pass x) (Fine.cornerTensor R hV C) =
      ∑ a, (frobeniusLeftAction (F.compMulOf sort R.ι) (basisCol a) ⊗ₖ
        (1 : Matrix (Fine.wordData R hV hp P pass x).Y (Fine.wordData R hV hp P pass x).Y ℂ)) *
          passRightAct (Fine.refRegAlgebra R.specialDaggerFrobenius) (Fine.wordData R hV hp P pass x).recPass
            (fun b => C a b) * (Fine.wordData R hV hp P pass x).W := by
  rw [openedSlotPart_cornerTensor, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.mul_assoc, W_mul_left_cornerPoint (pass := pass) x a, Matrix.mul_assoc, W_mul_right_cornerPoint,
    ← Matrix.mul_assoc]
  rfl

end Opened

variable {B : Fine.FrameBank (sort := sort) (Y := Y) P} (m : PlacementMatch S B)

/-- **The inverse passage of an opened record word is the adjoint of the passage.** -/
theorem recPass_reindex_cinv (u : List (Fin D.letters)) :
    ((Fine.wordData R hV hp P pass (m.word u)).recPass.reindex (lettersEquiv m.letter m.coord u)).cinv =
      ((Fine.wordData R hV hp P pass (m.word u)).recPass.reindex (lettersEquiv m.letter m.coord u)).cᴴ := by
  change ((Fine.wordData R hV hp P pass (m.word u)).recPass.cinv).submatrix _ _ =
    (((Fine.wordData R hV hp P pass (m.word u)).recPass.c).submatrix _ _)ᴴ
  rw [Matrix.conjTranspose_submatrix]
  rfl

/-- The transported right action of an opened record word read on the coordinates of the record. -/
theorem passRightAct_reindex_mulVec (u : List (Fin D.letters)) (z : D.Reg → ℂ)
    (X : Fin D.rdim × (Fine.wordData R hV hp P pass (m.word u)).Y → ℂ) (x : D.Reg) (y : WordIdx D.letterDim u) :
    (passRightAct (Fine.refRegAlgebra R.specialDaggerFrobenius)
        ((Fine.wordData R hV hp P pass (m.word u)).recPass.reindex (lettersEquiv m.letter m.coord u)) z *ᵥ
        fun q' => X (q'.1, lettersEquiv m.letter m.coord u q'.2)) (x, y) =
      (passRightAct (Fine.refRegAlgebra R.specialDaggerFrobenius) (Fine.wordData R hV hp P pass (m.word u)).recPass z *ᵥ
        X) (x, lettersEquiv m.letter m.coord u y) := by
  have hX : (fun q' : Fin D.rdim × WordIdx D.letterDim u => X (q'.1, lettersEquiv m.letter m.coord u q'.2)) ∘
      ⇑((Equiv.refl (Fin D.rdim)).prodCongr (lettersEquiv m.letter m.coord u)).symm = X := by
    funext t
    simp
    rfl
  rw [passRightAct_reindex (Fine.refRegAlgebra R.specialDaggerFrobenius)
    (Fine.wordData R hV hp P pass (m.word u)).recPass
    ((Fine.wordData R hV hp P pass (m.word u)).recPass.reindex (lettersEquiv m.letter m.coord u))
    (lettersEquiv m.letter m.coord u) rfl rfl, Matrix.submatrix_mulVec_equiv]
  exact congrFun (congrArg (fun g => passRightAct (Fine.refRegAlgebra R.specialDaggerFrobenius)
    (Fine.wordData R hV hp P pass (m.word u)).recPass z *ᵥ g) hX) _

section Chain

variable {σ : Type} {act'' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))}
  {Sh : ReadWords.Shores act'' σ}
  {rl : ∀ a, ReadWords.RangeLetterData (Fine.frameAct R hV hp P pass B) (Sh.read a)}
  {h₀ : ActualFiniteRays (Fine.frameAct R hV hp P pass B)}
  {Dc : ChainData (ReadWords.dagger Sh.read BimCat.bimMonoidalDagger)
    (Sh.rangeAct (Fine.frameAct R hV hp P pass B) rl)}
  (Tl : Pair.TwistLines (Dc.ext rl h₀) (ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)))
  (recLetter : Bool → Fin D.letters)
  (hletter : ∀ b, ReadWords.baseWord (fun a => (rl a).base) (Dc.letter b) = .letter (m.letter (recLetter b)))
  {mm : ℕ} {ll : Fin mm → Tl.Gl} {lw : Fin mm → List Bool}
  {lst : ∀ i, BimCat.lineObj (Fine.cornerRefFrobenius hV) (Tl.aut (ll i)) ⟶
    (ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)).obj
      ((Dc.ext rl h₀).wordObj (lw i))}

/-- **A vector of a word of the chain read on the opening of its record word** (`Qw`, `wordIso`), in the coordinates
of the opening. -/
abbrev openedChainVec (w : List Bool)
    (v : ((ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)).obj
      ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ) :
    Fin r × (Fine.wordData R hV hp P pass (m.word (recWord recLetter w))).Y → ℂ :=
  BimCat.mat (Qw m recLetter hletter (h₀ := h₀) w ≫
    (Fine.wordIso R hV hp P pass (m.word (recWord recLetter w))).hom) *ᵥ v

/-- **A vector of a word of the chain in the coordinates of the record**: read on the opening of the word of letters
of its record word, in the coordinates `W`, at the coordinates of the record. -/
def recVec (w : List Bool)
    (v : ((ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)).obj
      ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ) :
    Matrix (D.Reg × WordIdx D.letterDim (recWord recLetter w)) (WordIdx D.letterDim []) ℂ :=
  Matrix.of fun p _ => ((Fine.wordData R hV hp P pass (m.word (recWord recLetter w))).W *ᵥ
    openedChainVec m recLetter hletter w v) (p.1, lettersEquiv m.letter m.coord (recWord recLetter w) p.2)

/-- **The value at the unit of a leaf in the coordinates of the record** is the vector of its value at the unit. -/
theorem recV_leaf (i : Fin mm) :
    recV m Tl recLetter hletter (Pair.LineExpr.leaf (T := Tl.lineData mm ll lw lst) i) =
      recVec m recLetter hletter (lw i) (BimCat.mat (lst i) *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV)) := by
  ext p c
  exact congrArg (fun t => ((Fine.wordData R hV hp P pass (m.word (recWord recLetter (lw i)))).W *ᵥ t)
    (p.1, lettersEquiv m.letter m.coord (recWord recLetter (lw i)) p.2))
    (mulVec_mul_mul (BimCat.mat (Fine.wordIso R hV hp P pass (m.word (recWord recLetter (lw i)))).hom)
      (BimCat.mat (Qw m recLetter hletter (h₀ := h₀) (lw i))) (BimCat.mat (lst i))
      (BimCat.unitVec (Fine.cornerRefFrobenius hV)))

/-- **The slot part of `∑ C_ab e_a ⊗ e_b` in the coordinates of the record**: for every `a`, the left multiplication
of the reference by the basis column after the transported right action of the row of `C`. -/
theorem recVec_slotPart (w : List Bool) (C : Matrix (Fin D.rdim) (Fin D.rdim) ℂ)
    (v : ((ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)).obj
      ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ) :
    recVec m recLetter hletter w (BimCat.slotPart _ (Fine.cornerTensor R hV C) *ᵥ v) =
      Matrix.of fun p _ => ∑ a, ∑ x, F.compMulOf sort R.ι p.1 (a, x) *
        (passRightAct (Fine.refRegAlgebra R.specialDaggerFrobenius)
          ((Fine.wordData R hV hp P pass (m.word (recWord recLetter w))).recPass.reindex
            (lettersEquiv m.letter m.coord (recWord recLetter w)))
          (fun b => C a b) *ᵥ fun q => recVec m recLetter hletter w v q ()) (x, p.2) := by
  ext p c
  have h1 : openedChainVec m recLetter hletter w (BimCat.slotPart _ (Fine.cornerTensor R hV C) *ᵥ v) =
      Fine.OpenedCarrierData.openedSlotPart (Fine.wordData R hV hp P pass (m.word (recWord recLetter w)))
        (Fine.cornerTensor R hV C) *ᵥ openedChainVec m recLetter hletter w v := by
    change BimCat.mat (Qw m recLetter hletter (h₀ := h₀) w ≫
        (Fine.wordIso R hV hp P pass (m.word (recWord recLetter w))).hom) *ᵥ
          (BimCat.slotPart _ (Fine.cornerTensor R hV C) *ᵥ v) =
      BimCat.slotPart (Fine.wordOpen R hV hp P pass (m.word (recWord recLetter w))) (Fine.cornerTensor R hV C) *ᵥ
        (BimCat.mat (Qw m recLetter hletter (h₀ := h₀) w ≫
          (Fine.wordIso R hV hp P pass (m.word (recWord recLetter w))).hom) *ᵥ v)
    exact mulVec_mulVec_comm (BimCat.mat_mul_slotPart _ _) _
  change ((Fine.wordData R hV hp P pass (m.word (recWord recLetter w))).W *ᵥ
    openedChainVec m recLetter hletter w (BimCat.slotPart _ (Fine.cornerTensor R hV C) *ᵥ v))
      (p.1, lettersEquiv m.letter m.coord (recWord recLetter w) p.2) = _
  rw [h1, Matrix.mulVec_mulVec, W_slotPart_cornerTensor, Matrix.sum_mulVec, Finset.sum_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine (kron_one_mulVec_at _ _ _ _).trans (Finset.sum_congr rfl fun x _ => ?_)
  exact congrArg₂ (· * ·) (frobeniusLeftAction_basisCol_apply _ _ _ _)
    (passRightAct_reindex_mulVec m (recWord recLetter w) _ _ x p.2).symm

variable (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (passMem : ∀ u : List (Fin D.letters), S.ShapeMem sort (.prod .ref (.word u)) (.prod (.word u) .ref)
    ((F.framePassage (Fine.wordCar P (m.word u)) sort).submatrix (Prod.map (lettersEquiv m.letter m.coord u) id)
      (Prod.map id (lettersEquiv m.letter m.coord u))))
  (adj : Rp.AdjointClosed)

include mul cross passMem adj in
/-- **The slot part of a realized state of `K ⊗ K` on a realized column is a realized state** in the coordinates of
the record (Section 43): the two-sided action (`realized_twoSidedMat`) on the column inserted between the legs of the
state (`stateMem_insert`). -/
theorem stateMem_recVec_slotPart (w : List Bool) (C : Matrix (Fin D.rdim) (Fin D.rdim) ℂ)
    (v : ((ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)).obj
      ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ)
    (hC : S.StateMem sort R (.prod .ref .ref) (Matrix.of fun p (_ : WordIdx D.letterDim []) => C p.1 p.2))
    (hv : S.StateMem sort R (.prod .ref (.word (recWord recLetter w))) (recVec m recLetter hletter w v)) :
    S.StateMem sort R (.prod .ref (.word (recWord recLetter w)))
      (recVec m recLetter hletter w (BimCat.slotPart _ (Fine.cornerTensor R hV C) *ᵥ v)) :=
  (SlotPlacementData.StateMem.of_realized
    (realized_twoSidedMat mul cross adj (Fine.refRegAlgebra R.specialDaggerFrobenius)
      (F.compMul_eq_compMulOf sort R.ι).symm _ (realized_wordPass m passMem _)
      (recPass_reindex_cinv m _)) (stateMem_insert hC hv)).congr
    ((twoSidedMat_mul_insert _ _ _ _).trans (recVec_slotPart m recLetter hletter w C v).symm)

include mul cross passMem adj in
/-- **The values at the unit of the slot leaves are realized states** (Section 43, the expressions being native up to
scale): at the line of every `g` and the row of every `ρ`, the slot part of `e g = ∑ (C_g)_ab e_a ⊗ e_b` on the
column of `ρ`, when the corner tensors and the columns are realized states. -/
theorem stateMem_recV_slotLeaves [Fintype Tl.Gl] (e : Tl.Gl → Fine.cornerAlg hV ⊗[ℂ] Fine.cornerAlg hV)
    (he : ∀ g k, TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ k) (e g) =
      TensorProduct.map (LinearMap.mulLeft ℂ (Tl.aut g k)) LinearMap.id (e g))
    (ι : Type) [Fintype ι] [DecidableEq ι] (wd : ι → List Bool)
    (vc : ∀ ρ, ((ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)).obj
      ((Dc.ext rl h₀).wordObj (wd ρ))).bim.ι → ℂ)
    (Cg : Tl.Gl → Matrix (Fin D.rdim) (Fin D.rdim) ℂ) (hCe : ∀ g, e g = Fine.cornerTensor R hV (Cg g))
    (hC : ∀ g, S.StateMem sort R (.prod .ref .ref) (Matrix.of fun p (_ : WordIdx D.letterDim []) => Cg g p.1 p.2))
    (hcol : ∀ ρ, S.StateMem sort R (.prod .ref (.word (recWord recLetter (wd ρ))))
      (recVec m recLetter hletter (wd ρ) (vc ρ)))
    (i : Fin (Fintype.card (ι × Tl.Gl))) :
    S.StateMem sort R (.prod .ref (.word (recWord recLetter (wd (Pair.TwistLines.slotLeafRow Tl ι i)))))
      (recV m Tl recLetter hletter (Pair.LineExpr.leaf (T := Tl.lineData _ (Pair.TwistLines.slotLeafLine Tl ι)
        (fun i => wd (Pair.TwistLines.slotLeafRow Tl ι i)) (Pair.TwistLines.slotLeaves Tl e he ι wd vc)) i)) := by
  first | rw [recV_leaf, Pair.TwistLines.slotLeaves, Pair.TwistLines.slotLeaf, BimCat.lineMap_unit, hCe] | (rw [recV_leaf, Pair.TwistLines.slotLeaves]; dsimp only; rw [Pair.TwistLines.slotLeaf, BimCat.lineMap_unit, hCe])
  exact stateMem_recVec_slotPart m recLetter hletter mul cross passMem adj _ _ _ (hC _) (hcol _)

include mul cross passMem adj in
/-- **The record matrices of the slot leaves are realized** (the hypothesis `hleaf` of `realProj_of_leaves`). -/
theorem realized_recM_slotLeaves [Fintype Tl.Gl] (e : Tl.Gl → Fine.cornerAlg hV ⊗[ℂ] Fine.cornerAlg hV)
    (he : ∀ g k, TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ k) (e g) =
      TensorProduct.map (LinearMap.mulLeft ℂ (Tl.aut g k)) LinearMap.id (e g))
    (ι : Type) [Fintype ι] [DecidableEq ι] (wd : ι → List Bool)
    (vc : ∀ ρ, ((ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)).obj
      ((Dc.ext rl h₀).wordObj (wd ρ))).bim.ι → ℂ)
    (Cg : Tl.Gl → Matrix (Fin D.rdim) (Fin D.rdim) ℂ) (hCe : ∀ g, e g = Fine.cornerTensor R hV (Cg g))
    (hC : ∀ g, S.StateMem sort R (.prod .ref .ref) (Matrix.of fun p (_ : WordIdx D.letterDim []) => Cg g p.1 p.2))
    (hcol : ∀ ρ, S.StateMem sort R (.prod .ref (.word (recWord recLetter (wd ρ))))
      (recVec m recLetter hletter (wd ρ) (vc ρ)))
    (i : Fin (Fintype.card (ι × Tl.Gl))) :
    S.Realized sort R (.prod .ref (.word []))
      (.prod .ref (.word (recWord recLetter (wd (Pair.TwistLines.slotLeafRow Tl ι i)))))
      (recM m Tl recLetter hletter (Pair.LineExpr.leaf (T := Tl.lineData _ (Pair.TwistLines.slotLeafLine Tl ι)
        (fun i => wd (Pair.TwistLines.slotLeafRow Tl ι i)) (Pair.TwistLines.slotLeaves Tl e he ι wd vc)) i)) :=
  realized_recM_of_stateMem m Tl recLetter hletter mul cross
    (Pair.LineExpr.leaf (T := Tl.lineData _ (Pair.TwistLines.slotLeafLine Tl ι)
      (fun i => wd (Pair.TwistLines.slotLeafRow Tl ι i)) (Pair.TwistLines.slotLeaves Tl e he ι wd vc)) i)
    (stateMem_recV_slotLeaves m Tl recLetter hletter mul cross passMem adj e he ι wd vc Cg hCe hC hcol i)

end Chain

end SymPlGH.Evaluation.Odd.Record
