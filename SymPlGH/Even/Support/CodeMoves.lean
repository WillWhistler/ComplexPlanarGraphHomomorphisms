module

public import SymPlGH.Even.Support.CodeLetterOpening
public import SymPlGH.Even.Support.OpeningShorten
public import SymPlGH.Evaluation.Frames.CarrierCable
public import SymPlGH.Core.OrderedCarrierMerge

/-!
# Transports and products of letters read by a code

Theorem 42.2 (the two identities `X_i ⊗_K M_i ≃ (X·M)_i` and
`X_i ⊗_K F(M) ≃ F(Y) ⊗_K X_i` if `β_{X,M} : XM → YX`), Lemma 13.19 (through any other
carrier the passage of the copy `i` is the unit identification).

For letters read by a code (`CodeLetters`), a slot image passes a letter by the blocks of the passage of the code
(`CodeLetters.slot_blocks`), so the right multiplication by a slot image, carried through the passage, is the sum of
the right multiplications by the slot images tensored with the blocks (`CodeLetters.cable_rightPt`,
`CodeLetters.passK_rightK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record Matrix NativeObject
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

section Kron

variable {ι A B C D : Type}

/-- A sum of Kronecker products with a fixed right factor. -/
theorem sum_kron_distrib (s : Finset ι) (f : ι → Matrix A B ℂ) (g : Matrix C D ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ g = ∑ i ∈ s, f i ⊗ₖ g := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

/-- A sum of Kronecker products with a fixed left factor. -/
theorem kron_sum_distrib (s : Finset ι) (g : Matrix C D ℂ) (f : ι → Matrix A B ℂ) :
    g ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, g ⊗ₖ f i := by
  ext ⟨c, a⟩ ⟨d, b⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

/-- The tensor of a conditional with zero is the conditional tensor. -/
theorem ite_kron_zero {p : Prop} [Decidable p] (f : Matrix A B ℂ) (g : Matrix C D ℂ) :
    (if p then f else 0) ⊗ₖ g = if p then f ⊗ₖ g else 0 := by
  split_ifs <;> simp

end Kron

namespace PlacedCode

variable (Q : PlacedCode R)

/-- **In one slot, the right multiplications by the images of different points annihilate each other**. -/
theorem rightPt_mul_points (i : Fin (Q.slots + 2)) (y x : Q.C) :
    Q.rightPt y i * Q.rightPt x i = if y = x then Q.rightPt y i else 0 := by
  have h := physicalRegularSlotPoint_basisReads_product Q.S.exchange Q.square Q.braid Q.self Q.fix Q.natural Q.flip
    i (fun _ => y) (fun _ => x)
  have e : ((fun _ : Fin 1 => y) = fun _ => x) ↔ y = x := by
    constructor
    · intro hyx; exact congrFun hyx 0
    · rintro rfl; rfl
  simp only [e] at h
  exact h

/-- The right point maps at distinct points are orthogonal. -/
theorem rightK_mul_points (i : Fin (Q.slots + 2)) (y x : Q.C) :
    Q.rightK y i * Q.rightK x i = if y = x then Q.rightK y i else 0 := by
  unfold rightK
  have e : (Q.frameIncl)ᴴ * Q.rightPt y i * Q.frameIncl * ((Q.frameIncl)ᴴ * Q.rightPt x i * Q.frameIncl) =
      (Q.frameIncl)ᴴ * (Q.rightPt y i * Q.rightPt x i) * Q.frameIncl := by
    calc _ = (Q.frameIncl)ᴴ * Q.rightPt y i * (Q.frameIncl * (Q.frameIncl)ᴴ) * Q.rightPt x i * Q.frameIncl := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [Q.frameIncl_range, Matrix.mul_assoc _ Q.proj, Q.proj_rightPt]; simp only [Matrix.mul_assoc]
  rw [e, Q.rightPt_mul_points i y x]
  split_ifs
  · rfl
  · rw [Matrix.mul_zero, Matrix.zero_mul]

end PlacedCode

namespace CodeLetters

variable {Q : PlacedCode R} {β : Type} {M : β → NativeObject R} (L : CodeLetters Q M)

/-- **The slot maps are natural for the passage of the code through a letter** (Lemma 13.19). -/
theorem slotMap_natural (b : β) (i : Fin (Q.slots + 2)) :
    MatrixPassNatural (orderedCablePassage (L.pass b) 1) (L.cable b) (Q.slotMap i) :=
  physicalRegularSlotMap_orderedPassNatural Q.S.exchange Q.square Q.braid Q.self Q.fix Q.natural (L.pass b)
    (unitSquare_of_blocks _ (L.blocks b))
    (fun j => (L.exchange b).localize_adjacent_wire_ports (L.pass b) Q.S.exchange j) (L.cable_support b) i

/-- **A slot image passes a letter by the blocks of the passage of the code**:
`∑_(s') h_x(s') B(s, s') = ∑_a h_a(s) h_(a x)`. -/
theorem slot_blocks (b : β) (i : Fin (Q.slots + 2)) (x : Q.C) (s : Q.Tup) :
    ∑ s', Q.slotPt x i s' () • passageBlock (L.cable b) s s' =
      ∑ a, Q.slotPt a i s () • passageBlock (L.pass b) a x := by
  have h := L.slotMap_natural b i
  unfold MatrixPassNatural at h
  ext y y'
  have e := congrFun (congrFun h (y, s)) ((fun _ => x), y')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock]
  have hs : ∀ (z : Q.C) (t : Q.Tup), Q.slotPt z i t () = Q.slotMap i t (fun _ => z) := by
    intro z t
    simp [PlacedCode.slotPt, physicalRegularSlotPoint, Matrix.mul_apply, oneWireBasisPoint]
  simp only [hs]
  rw [orderedCablePassage_one] at e
  calc ∑ s', Q.slotMap i s' (fun _ => x) * L.cable b (y, s) (s', y')
      = ∑ s', L.cable b (y, s) (s', y') * Q.slotMap i s' (fun _ => x) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ w : CodeWordIndex Q.C 1, Q.slotMap i s w * reindexMatrixPassage (oneCodeIndex Q.C) (L.pass b) (y, w)
          ((fun _ => x), y') := e
    _ = _ := by
        refine Fintype.sum_equiv (oneCodeIndex Q.C) _ _ (fun w => ?_)
        have hw : (fun _ : Fin 1 => (oneCodeIndex Q.C) w) = w := by funext j; fin_cases j; rfl
        change _ = Q.slotMap i s (fun _ => (oneCodeIndex Q.C) w) *
          L.pass b (y, (oneCodeIndex Q.C) w) (x, y')
        rw [hw]
        rfl

/-- **A slot image inserted on the right passes the letter after the frame factor** (Lemma 13.19). -/
theorem succ_insertRightUnit (b : β) (i : Fin (Q.slots + 2)) (x : Q.C) :
    successiveCablePassage (L.cable b) (L.cable b) *
        (insertRightUnit (Q.slotPt x i) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) =
      ∑ a, ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ insertRightUnit (Q.slotPt a i)) * L.cable b *
        ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ passageBlock (L.pass b) a x) := by
  ext ⟨y, u, s⟩ ⟨k, y'⟩
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, successiveCablePassage, insertRightUnit,
    Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply]
  simp only [id, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have key : (passageBlock (L.cable b) u k * ∑ s', Q.slotPt x i s' () • passageBlock (L.cable b) s s') y y' =
      (passageBlock (L.cable b) u k * ∑ a, Q.slotPt a i s () • passageBlock (L.pass b) a x) y y' := by
    rw [L.slot_blocks b i x s]
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum] at key
  calc _ = ∑ x_1, ∑ i_1, passageBlock (L.cable b) u k y x_1 *
          (Q.slotPt x i i_1 () * passageBlock (L.cable b) s i_1 x_1 y') := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
        ring
    _ = _ := key
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x2 _ => ?_
        simp only [passageBlock]
        ring

/-- **The passage of a right multiplication by a slot image** (Lemma 13.19):
`c (R(h_(i,x)) ⊗ 1) = ∑_a (1 ⊗ R(h_(i,a))) c (1 ⊗ h_(a x))`. -/
theorem cable_rightPt (b : β) (i : Fin (Q.slots + 2)) (x : Q.C) :
    L.cable b * (Q.rightPt x i ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) =
      ∑ a, ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.rightPt a i) * L.cable b *
        ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ passageBlock (L.pass b) a x) := by
  have e : Q.rightPt x i ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ) = (Q.prod ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
      (insertRightUnit (Q.slotPt x i) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) := by
    rw [kronecker_one_mul_kronecker_one]
  rw [e, ← Matrix.mul_assoc, L.cable_prod b, Matrix.mul_assoc, L.succ_insertRightUnit b i x, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, one_kronecker_mul_one_kronecker]

/-- **The right multiplication by a slot image after the passage** (Lemma 13.19):
`c* (1 ⊗ R(h_(i,g))) c = ∑_x R(h_(i,x)) ⊗ h_(g x)`. -/
theorem cable_rightPt_conj (b : β) (i : Fin (Q.slots + 2)) (g : Q.C) :
    (L.cable b)ᴴ * ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.rightPt g i) * L.cable b =
      ∑ x, Q.rightPt x i ⊗ₖ passageBlock (L.pass b) g x := by
  have u := L.cable_unitary b
  have hc : L.cable b * (∑ x, Q.rightPt x i ⊗ₖ passageBlock (L.pass b) g x) =
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.rightPt g i) * L.cable b := by
    have split : ∀ x, Q.rightPt x i ⊗ₖ passageBlock (L.pass b) g x =
        (Q.rightPt x i ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
          ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ passageBlock (L.pass b) g x) := by
      intro x
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    calc L.cable b * (∑ x, Q.rightPt x i ⊗ₖ passageBlock (L.pass b) g x)
        = ∑ x, ∑ a, ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.rightPt a i) * L.cable b *
            ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ (passageBlock (L.pass b) a x * passageBlock (L.pass b) g x)) := by
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [split x, ← Matrix.mul_assoc, L.cable_rightPt b i x, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_assoc, one_kronecker_mul_one_kronecker]
      _ = ∑ x, ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.rightPt g i) * L.cable b *
            ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ passageBlock (L.pass b) g x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [(L.blocks b).columnProduct x]
          rw [Finset.sum_eq_single g]
          · simp
          · intro a _ ha
            simp [ha]
          · simp
      _ = _ := by
          rw [← Matrix.mul_sum, one_kronecker_sum, (L.blocks b).rowSum g, Matrix.one_kronecker_one,
            Matrix.mul_one]
  calc (L.cable b)ᴴ * ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.rightPt g i) * L.cable b
      = (L.cable b)ᴴ * (L.cable b * (∑ x, Q.rightPt x i ⊗ₖ passageBlock (L.pass b) g x)) := by
        rw [hc, Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc, u.1, Matrix.one_mul]

/-- **The right multiplication by a slot image after the passage**, in the chart of the regular range. -/
theorem passK_rightK (b : β) (i : Fin (Q.slots + 2)) (g : Q.C) :
    (L.passK b)ᴴ * ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.rightK g i) * L.passK b =
      ∑ x, Q.rightK x i ⊗ₖ passageBlock (L.pass b) g x := by
  have hin : ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.frameIncl) *
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.rightK g i) * ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) =
      (1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.rightPt g i := by
    rw [one_kronecker_mul_one_kronecker, one_kronecker_mul_one_kronecker]
    congr 1
    unfold PlacedCode.rightK
    calc Q.frameIncl * ((Q.frameIncl)ᴴ * Q.rightPt g i * Q.frameIncl) * (Q.frameIncl)ᴴ
        = (Q.frameIncl * (Q.frameIncl)ᴴ) * Q.rightPt g i * (Q.frameIncl * (Q.frameIncl)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Q.frameIncl_range, Q.proj_rightPt, Q.rightPt_proj]
  unfold passK
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose]
  calc (Q.frameInclᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * ((L.cable b)ᴴ *
        ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.frameIncl)) * ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.rightK g i) *
        (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) * L.cable b * (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)))
      = (Q.frameInclᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * ((L.cable b)ᴴ *
          (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.frameIncl) * ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.rightK g i) *
            ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) * L.cable b) *
          (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) := by simp only [Matrix.mul_assoc]
    _ = (Q.frameInclᴴ ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) * (∑ x, Q.rightPt x i ⊗ₖ passageBlock (L.pass b) g x) *
          (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) := by
        rw [hin, ← L.cable_rightPt_conj b i g]
    _ = _ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        rfl

end CodeLetters

/-- **The transports and products of the letters, at the code** (Theorem 42.2): transports
`β_(b,c) : M_b M_c → M_(tr b c) M_b`, native unitaries natural for the passage of the code through the two-letter
words (i) and for the reader of the first letter (ii); products `R_(b,c) : M_b M_c → M_(prod b c)`, native maps
isometric on the matched readers (iii). -/
structure CodeMoves {Q : PlacedCode R} {β : Type} {M : β → NativeObject R} (L : CodeLetters Q M) where
  tr : β → β → β
  beta : ∀ b c, Matrix ((M (tr b c)).X × (M b).X) ((M b).X × (M c).X) ℂ
  beta_mem : ∀ b c, beta b c ∈ ((M b).tensor (M c)).Hom ((M (tr b c)).tensor (M b))
  beta_iso : ∀ b c, (beta b c)ᴴ * beta b c = 1
  beta_coiso : ∀ b c, beta b c * (beta b c)ᴴ = 1
  /-- (i) The transport is natural for the passage of the code through the two-letter words. -/
  beta_code : ∀ b c, successiveCarrierPassage (L.pass (tr b c)) (L.pass b) *
      ((1 : Matrix Q.C Q.C ℂ) ⊗ₖ beta b c) =
    (beta b c ⊗ₖ (1 : Matrix Q.C Q.C ℂ)) * successiveCarrierPassage (L.pass b) (L.pass c)
  /-- (ii) The transport is natural for the reader of the first letter. -/
  beta_reader : ∀ b c x, beta b c * (L.reader b x ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) =
    (∑ g, passageBlock (L.pass (tr b c)) g x ⊗ₖ L.reader b g) * beta b c
  prod : β → β → β
  Rp : ∀ b c, Matrix (M (prod b c)).X ((M b).X × (M c).X) ℂ
  Rp_mem : ∀ b c, Rp b c ∈ ((M b).tensor (M c)).Hom (M (prod b c))
  /-- (iii) The product is isometric on the matched readers. -/
  Rp_match : ∀ b c y, (Rp b c)ᴴ * Rp b c *
      (∑ z, (L.reader b y * passageBlock (L.pass b) z y) ⊗ₖ L.reader c z) =
    ∑ z, (L.reader b y * passageBlock (L.pass b) z y) ⊗ₖ L.reader c z

namespace CodeLetters

variable {Q : PlacedCode R} {β : Type} {M : β → NativeObject R} (L : CodeLetters Q M) (Mi : MirrorData R)

/-- **The copy of the second factor of a two-letter word** (Lemma 13.19):
`Θ2_i = ∑_g (∑_x R(h_(i,x)) ⊗ h_(g x)) ⊗ λ_g`. -/
theorem theta2_eq (b c : β) (i : Fin (Q.slots + 2)) :
    (L.letterOpening Mi).theta2 b c i =
      ∑ g, (∑ x, Q.rightK x i ⊗ₖ passageBlock (L.pass b) g x) ⊗ₖ L.reader c g := by
  change ((assocMat (M b) Q.regularFrame (M c)) * (L.passK b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)))ᴴ *
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ L.thetaK c i) *
      ((assocMat (M b) Q.regularFrame (M c)) * (L.passK b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) = _
  unfold thetaK
  rw [kron_sum_distrib, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.conjTranspose_mul]
  have e : (assocMat (M b) Q.regularFrame (M c))ᴴ *
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.rightK g i ⊗ₖ L.reader c g)) *
      assocMat (M b) Q.regularFrame (M c) =
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ Q.rightK g i) ⊗ₖ L.reader c g :=
    assocMat_conj' _ _ _
  calc (L.passK b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))ᴴ * (assocMat (M b) Q.regularFrame (M c))ᴴ *
        ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.rightK g i ⊗ₖ L.reader c g)) *
        (assocMat (M b) Q.regularFrame (M c) * (L.passK b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)))
      = (L.passK b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))ᴴ *
        ((assocMat (M b) Q.regularFrame (M c))ᴴ *
          ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.rightK g i ⊗ₖ L.reader c g)) *
          assocMat (M b) Q.regularFrame (M c)) * (L.passK b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [e, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, L.passK_rightK b i g]

/-- The matched copies of a two-letter word, opened: `(Θ_i ⊗ 1) Θ2_i = ∑ₓ ∑_g (R(h_(i,x)) ⊗ λₓ h_(g x)) ⊗ λ_g`. -/
theorem theta_theta2 (b c : β) (i : Fin (Q.slots + 2)) :
    ((L.letterOpening Mi).theta b i ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) * (L.letterOpening Mi).theta2 b c i =
      ∑ x, ∑ g, (Q.rightK x i ⊗ₖ (L.reader b x * passageBlock (L.pass b) g x)) ⊗ₖ L.reader c g := by
  rw [L.theta2_eq Mi b c i]
  show (L.thetaK b i ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) *
      (∑ g, (∑ x, Q.rightK x i ⊗ₖ passageBlock (L.pass b) g x) ⊗ₖ L.reader c g) = _
  unfold thetaK
  simp only [sum_kron_distrib, Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul, Q.rightK_mul_points,
    Matrix.one_mul, ite_kron_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]

end CodeLetters

namespace CodeMoves

variable {Q : PlacedCode R} {β : Type} {M : β → NativeObject R} {L : CodeLetters Q M} (V : CodeMoves L)
  (Mi : MirrorData R)

/-- **The identity (4b)**: the transport carries the copy of the first factor to the copy of the second. -/
theorem beta_theta (b c : β) (i : Fin (Q.slots + 2)) :
    (L.letterOpening Mi).liftPair (V.beta b c) *
        ((L.letterOpening Mi).theta b i ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) =
      (L.letterOpening Mi).theta2 (V.tr b c) b i * (L.letterOpening Mi).liftPair (V.beta b c) := by
  have hL : (L.letterOpening Mi).liftPair (V.beta b c) *
      ((L.letterOpening Mi).theta b i ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) =
      (assocMat Q.regularFrame (M (V.tr b c)) (M b))ᴴ *
        (∑ x, Q.rightK x i ⊗ₖ (V.beta b c * (L.reader b x ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)))) *
        assocMat Q.regularFrame (M b) (M c) := by
    show (assocMat Q.regularFrame (M (V.tr b c)) (M b))ᴴ *
        ((1 : Matrix Q.regularFrame.X Q.regularFrame.X ℂ) ⊗ₖ V.beta b c) * assocMat Q.regularFrame (M b) (M c) *
        (L.thetaK b i ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) = _
    unfold CodeLetters.thetaK
    rw [sum_kron_distrib, Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_assoc, assocMat_natural, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (Q.rightK x i ⊗ₖ _),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hR : (L.letterOpening Mi).theta2 (V.tr b c) b i * (L.letterOpening Mi).liftPair (V.beta b c) =
      (assocMat Q.regularFrame (M (V.tr b c)) (M b))ᴴ *
        (∑ x, Q.rightK x i ⊗ₖ ((∑ g, passageBlock (L.pass (V.tr b c)) g x ⊗ₖ L.reader b g) * V.beta b c)) *
        assocMat Q.regularFrame (M b) (M c) := by
    rw [L.theta2_eq Mi (V.tr b c) b i]
    show (∑ g, (∑ x, Q.rightK x i ⊗ₖ passageBlock (L.pass (V.tr b c)) g x) ⊗ₖ L.reader b g) *
        ((assocMat Q.regularFrame (M (V.tr b c)) (M b))ᴴ *
          ((1 : Matrix Q.regularFrame.X Q.regularFrame.X ℂ) ⊗ₖ V.beta b c) * assocMat Q.regularFrame (M b) (M c)) = _
    have hcomm : ∀ (r : Matrix Q.regularFrame.X Q.regularFrame.X ℂ)
        (h : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) (lam : Matrix (M b).X (M b).X ℂ),
        ((r ⊗ₖ h) ⊗ₖ lam) * (assocMat Q.regularFrame (M (V.tr b c)) (M b))ᴴ =
          (assocMat Q.regularFrame (M (V.tr b c)) (M b))ᴴ * (r ⊗ₖ (h ⊗ₖ lam)) := by
      intro r h lam
      have e := assocMat_natural (A := Q.regularFrame) (B := M (V.tr b c)) (C := M b) r h lam
      calc ((r ⊗ₖ h) ⊗ₖ lam) * (assocMat Q.regularFrame (M (V.tr b c)) (M b))ᴴ
          = (assocMat Q.regularFrame (M (V.tr b c)) (M b))ᴴ * (assocMat Q.regularFrame (M (V.tr b c)) (M b) *
              ((r ⊗ₖ h) ⊗ₖ lam)) * (assocMat Q.regularFrame (M (V.tr b c)) (M b))ᴴ := by
            rw [← Matrix.mul_assoc, assocMat_iso, Matrix.one_mul]
        _ = _ := by
            rw [e, Matrix.mul_assoc, Matrix.mul_assoc, assocMat_coiso, Matrix.mul_one]
    simp only [sum_kron_distrib, Matrix.sum_mul]
    rw [Finset.sum_comm, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [kron_sum_distrib, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc _ (Q.rightK x i ⊗ₖ _),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hL, hR]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [V.beta_reader b c x]

/-- **The identity (4a)**: the product is isometric on the matching copies of the two factors. -/
theorem rp_match_frame (b c : β) (i : Fin (Q.slots + 2)) :
    ((L.letterOpening Mi).liftOne (V.Rp b c))ᴴ * (L.letterOpening Mi).liftOne (V.Rp b c) *
        (((L.letterOpening Mi).theta b i ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) * (L.letterOpening Mi).theta2 b c i) =
      ((L.letterOpening Mi).theta b i ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) * (L.letterOpening Mi).theta2 b c i := by
  have hx : ∀ x, ∑ g, (Q.rightK x i ⊗ₖ (L.reader b x * passageBlock (L.pass b) g x)) ⊗ₖ L.reader c g =
      (assocMat Q.regularFrame (M b) (M c))ᴴ *
        (Q.rightK x i ⊗ₖ (∑ g, (L.reader b x * passageBlock (L.pass b) g x) ⊗ₖ L.reader c g)) *
        assocMat Q.regularFrame (M b) (M c) := by
    intro x
    rw [kron_sum_distrib, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun g _ => (assocMat_conj' _ _ _).symm
  have key : (assocMat Q.regularFrame (M b) (M c))ᴴ *
      ((1 : Matrix Q.regularFrame.X Q.regularFrame.X ℂ) ⊗ₖ ((V.Rp b c)ᴴ * V.Rp b c)) *
      assocMat Q.regularFrame (M b) (M c) *
      (∑ x, ∑ g, (Q.rightK x i ⊗ₖ (L.reader b x * passageBlock (L.pass b) g x)) ⊗ₖ L.reader c g) =
      ∑ x, ∑ g, (Q.rightK x i ⊗ₖ (L.reader b x * passageBlock (L.pass b) g x)) ⊗ₖ L.reader c g := by
    simp only [hx]
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc (assocMat Q.regularFrame (M b) (M c))ᴴ *
          ((1 : Matrix Q.regularFrame.X Q.regularFrame.X ℂ) ⊗ₖ ((V.Rp b c)ᴴ * V.Rp b c)) *
          assocMat Q.regularFrame (M b) (M c) *
          ((assocMat Q.regularFrame (M b) (M c))ᴴ *
            (Q.rightK x i ⊗ₖ (∑ g, (L.reader b x * passageBlock (L.pass b) g x) ⊗ₖ L.reader c g)) *
            assocMat Q.regularFrame (M b) (M c))
        = (assocMat Q.regularFrame (M b) (M c))ᴴ *
          (((1 : Matrix Q.regularFrame.X Q.regularFrame.X ℂ) ⊗ₖ ((V.Rp b c)ᴴ * V.Rp b c)) *
            (Q.rightK x i ⊗ₖ (∑ g, (L.reader b x * passageBlock (L.pass b) g x) ⊗ₖ L.reader c g))) *
          assocMat Q.regularFrame (M b) (M c) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (assocMat Q.regularFrame (M b) (M c)), assocMat_coiso, Matrix.one_mul]
      _ = _ := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, V.Rp_match b c x]
  have hL : ((L.letterOpening Mi).liftOne (V.Rp b c))ᴴ * (L.letterOpening Mi).liftOne (V.Rp b c) =
      (assocMat Q.regularFrame (M b) (M c))ᴴ *
        ((1 : Matrix Q.regularFrame.X Q.regularFrame.X ℂ) ⊗ₖ ((V.Rp b c)ᴴ * V.Rp b c)) *
        assocMat Q.regularFrame (M b) (M c) := by
    show (((1 : Matrix Q.regularFrame.X Q.regularFrame.X ℂ) ⊗ₖ V.Rp b c) * assocMat Q.regularFrame (M b) (M c))ᴴ *
        (((1 : Matrix Q.regularFrame.X Q.regularFrame.X ℂ) ⊗ₖ V.Rp b c) * assocMat Q.regularFrame (M b) (M c)) = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((1 : Matrix Q.regularFrame.X Q.regularFrame.X ℂ) ⊗ₖ (V.Rp b c)ᴴ),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [L.theta_theta2 Mi b c i, hL]
  exact key

/-- The associator of the carriers of the frames, read in the native objects. -/
theorem carrierAssoc_eq (A B C : NativeObject R) :
    SymPlGH.Evaluation.Frames.CodeFamily.Carrier.assocMat A.X B.X C.X = (assocMat A B C)ᴴ := by
  ext ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩
  simp only [SymPlGH.Evaluation.Frames.CodeFamily.Carrier.assocMat, assocMat, Matrix.of_apply,
    Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply, id]
  by_cases h : a = a' ∧ b = b' ∧ c = c'
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  · simp [h]
    intro e1 e2 e3
    exact h ⟨e1.symm, e2.symm, e3.symm⟩

/-- **The successive passage through two letters** is the pair passage with the associators. -/
theorem pair_eq_succ (b c : β) :
    ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ L.cable c) * assocMat (M b) (Q.codeObj (Q.slots + 2)) (M c) *
        (L.cable b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) =
      assocMat (M b) (M c) (Q.codeObj (Q.slots + 2)) * successiveCarrierPassage (L.cable b) (L.cable c) *
        assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c) := by
  have e := SymPlGH.Evaluation.Frames.CodeFamily.Carrier.successiveCarrierPassage_eq_assocMat (L.cable b) (L.cable c)
  rw [carrierAssoc_eq (M b) (M c) (Q.codeObj (Q.slots + 2)), carrierAssoc_eq (M b) (Q.codeObj (Q.slots + 2)) (M c),
    carrierAssoc_eq (Q.codeObj (Q.slots + 2)) (M b) (M c), Matrix.conjTranspose_conjTranspose] at e
  rw [e]
  simp only [← Matrix.mul_assoc]
  rw [assocMat_coiso, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [assocMat_iso, Matrix.mul_one]

/-- **(i) cabled**: the transport is natural for the passage of the frame through the two-letter words. -/
theorem succ_beta (b c : β) :
    successiveCarrierPassage (L.cable (V.tr b c)) (L.cable b) * ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c) =
      (V.beta b c ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)) * successiveCarrierPassage (L.cable b) (L.cable c) := by
  have h := orderedCablePassage_carrierNaturality (successiveCarrierPassage (L.pass b) (L.pass c))
    (successiveCarrierPassage (L.pass (V.tr b c)) (L.pass b)) (V.beta b c) (V.beta_code b c) (Q.slots + 2)
  simp only [orderedCablePassage_successiveCarrierPassage] at h
  exact h

/-- **(i) on the pair passages** in the tuple coordinates. -/
theorem pairU_beta (b c : β) :
    ((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ L.cable b) *
        assocMat (M (V.tr b c)) (Q.codeObj (Q.slots + 2)) (M b) * (L.cable (V.tr b c) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
        ((assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b))ᴴ *
          ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c) * assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c)) =
      assocMat (M (V.tr b c)) (M b) (Q.codeObj (Q.slots + 2)) * (V.beta b c ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)) *
        (assocMat (M b) (M c) (Q.codeObj (Q.slots + 2)))ᴴ *
        (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ L.cable c) * assocMat (M b) (Q.codeObj (Q.slots + 2)) (M c) *
          (L.cable b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) := by
  rw [pair_eq_succ (L := L) (V.tr b c) b, pair_eq_succ (L := L) b c]
  have e := V.succ_beta b c
  calc assocMat (M (V.tr b c)) (M b) (Q.codeObj (Q.slots + 2)) *
        successiveCarrierPassage (L.cable (V.tr b c)) (L.cable b) *
        assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b) *
        ((assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b))ᴴ *
          ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c) * assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c))
      = assocMat (M (V.tr b c)) (M b) (Q.codeObj (Q.slots + 2)) *
        (successiveCarrierPassage (L.cable (V.tr b c)) (L.cable b) * ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c)) *
        assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b)), assocMat_coiso,
          Matrix.one_mul]
    _ = assocMat (M (V.tr b c)) (M b) (Q.codeObj (Q.slots + 2)) *
        ((V.beta b c ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)) * successiveCarrierPassage (L.cable b) (L.cable c)) *
        assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c) := by rw [e]
    _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (assocMat (M b) (M c) (Q.codeObj (Q.slots + 2)))ᴴ, assocMat_iso, Matrix.one_mul]

/-- The passage of the frame through a two-letter word in the chart of the regular range, read in the tuple
coordinates. -/
theorem passPair_eq (b c : β) :
    (L.letterOpening Mi).passPair b c =
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) *
        (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ L.cable c) * assocMat (M b) (Q.codeObj (Q.slots + 2)) (M c) *
          (L.cable b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) *
        ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) := by
  show ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ L.passK c) * assocMat (M b) Q.regularFrame (M c) *
      (L.passK b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) = _
  unfold CodeLetters.passK
  have h1 : (1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) * L.cable c *
      (Q.frameIncl ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) =
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) *
        ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ L.cable c) *
        ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) := by
    rw [one_kronecker_mul_one_kronecker, one_kronecker_mul_one_kronecker]
  have h2 : (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) * L.cable b *
      (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ) =
      (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) *
        (L.cable b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) *
        ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) := by
    rw [kronecker_one_mul_kronecker_one, kronecker_one_mul_kronecker_one]
  have h3 : assocMat (M b) Q.regularFrame (M c) *
      (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) =
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) *
        assocMat (M b) (Q.codeObj (Q.slots + 2)) (M c) :=
    assocMat_natural (A := M b) (B := Q.codeObj (Q.slots + 2)) (C := M c) _ _ _
  have h4 : ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) *
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) =
      (1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.proj ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) := by
    rw [one_kronecker_mul_one_kronecker, kronecker_one_mul_kronecker_one, Q.frameIncl_range]
  have h5 : ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ L.cable c) *
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.proj ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) =
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ Q.proj)) *
        ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ L.cable c) := by
    rw [one_kronecker_mul_one_kronecker, one_kronecker_mul_one_kronecker]
    congr 1
    exact L.cable_support c
  have h6 : ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) *
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ Q.proj)) =
      (1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) := by
    rw [one_kronecker_mul_one_kronecker, one_kronecker_mul_one_kronecker, Q.frameInclAdj_proj]
  rw [h1, h2]
  calc _ = ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) *
        ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ L.cable c) *
        ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) *
        (assocMat (M b) Q.regularFrame (M c) *
          (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) *
        (L.cable b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) *
        ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) *
        (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ L.cable c) *
          (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) *
            ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))))) *
        assocMat (M b) (Q.codeObj (Q.slots + 2)) (M c) *
        (L.cable b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) *
        ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) := by
        rw [h3]; simp only [Matrix.mul_assoc]
    _ = (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) *
          ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ Q.proj))) *
        ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ L.cable c) *
        assocMat (M b) (Q.codeObj (Q.slots + 2)) (M c) *
        (L.cable b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) *
        ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) := by
        rw [h4, h5]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h6]; simp only [Matrix.mul_assoc]

/-- A map of two-letter words extended by the frame, read in the tuple coordinates. -/
theorem liftPair_eq {b c b' c' : β} (X : Matrix ((M b').X × (M c').X) ((M b).X × (M c).X) ℂ) :
    (L.letterOpening Mi).liftPair X =
      (((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M b').X (M b').X ℂ)) ⊗ₖ (1 : Matrix (M c').X (M c').X ℂ)) *
        ((assocMat (Q.codeObj (Q.slots + 2)) (M b') (M c'))ᴴ * ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ X) *
          assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c)) *
        ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) := by
  show (assocMat Q.regularFrame (M b') (M c'))ᴴ * ((1 : Matrix Q.regularFrame.X Q.regularFrame.X ℂ) ⊗ₖ X) *
      assocMat Q.regularFrame (M b) (M c) = _
  have hn : assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c) *
      ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) =
      (Q.frameIncl ⊗ₖ ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) *
        assocMat Q.regularFrame (M b) (M c) :=
    assocMat_natural (A := Q.regularFrame) (B := M b) (C := M c) _ _ _
  have hn' : (((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M b').X (M b').X ℂ)) ⊗ₖ (1 : Matrix (M c').X (M c').X ℂ)) *
      (assocMat (Q.codeObj (Q.slots + 2)) (M b') (M c'))ᴴ =
      (assocMat Q.regularFrame (M b') (M c'))ᴴ *
        ((Q.frameIncl)ᴴ ⊗ₖ ((1 : Matrix (M b').X (M b').X ℂ) ⊗ₖ (1 : Matrix (M c').X (M c').X ℂ))) := by
    have e := assocMat_natural (A := Q.regularFrame) (B := M b') (C := M c') (A' := Q.codeObj (Q.slots + 2))
      (B' := M b') (C' := M c') Q.frameIncl 1 1
    have e' := congrArg Matrix.conjTranspose e
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at e'
    exact e'
  calc (assocMat Q.regularFrame (M b') (M c'))ᴴ * ((1 : Matrix Q.regularFrame.X Q.regularFrame.X ℂ) ⊗ₖ X) *
        assocMat Q.regularFrame (M b) (M c)
      = (assocMat Q.regularFrame (M b') (M c'))ᴴ *
        ((Q.frameIncl)ᴴ ⊗ₖ ((1 : Matrix (M b').X (M b').X ℂ) ⊗ₖ (1 : Matrix (M c').X (M c').X ℂ))) *
        ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ X) *
        ((Q.frameIncl ⊗ₖ ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) *
          assocMat Q.regularFrame (M b) (M c)) := by
        rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ X), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.mul_one, ← Matrix.mul_assoc ((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix ((M b').X × (M c').X) ((M b').X × (M c').X) ℂ)),
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Q.frameIncl_iso]
    _ = _ := by rw [← hn', ← hn]; simp only [Matrix.mul_assoc]

/-- The frame passage law in the tuple coordinates. -/
theorem beta_pass_aux (b c : β) :
    ((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) *
        (((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ L.cable b) *
          assocMat (M (V.tr b c)) (Q.codeObj (Q.slots + 2)) (M b) *
          (L.cable (V.tr b c) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))) *
        ((Q.frameIncl ⊗ₖ (1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ)) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
        ((((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ)) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
          ((assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b))ᴴ *
            ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c) * assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c)) *
          ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) =
      assocMat (M (V.tr b c)) (M b) Q.regularFrame *
        (V.beta b c ⊗ₖ (1 : Matrix Q.regularFrame.X Q.regularFrame.X ℂ)) *
        (assocMat (M b) (M c) Q.regularFrame)ᴴ *
        (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) *
          (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ L.cable c) * assocMat (M b) (Q.codeObj (Q.slots + 2)) (M c) *
            (L.cable b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) *
          ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) := by
  have hPL : (((Q.frameIncl ⊗ₖ (1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ)) ⊗ₖ
      (1 : Matrix (M b).X (M b).X ℂ)) *
      (((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ)) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))) *
      ((assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b))ᴴ *
        ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c) * assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c)) *
      ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) =
      ((assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b))ᴴ *
        ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c) * assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c)) *
      ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) := by
    rw [kronecker_one_mul_kronecker_one, kronecker_one_mul_kronecker_one, Q.frameIncl_range]
    have hs : ((Q.proj ⊗ₖ (1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ)) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
        (assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b))ᴴ =
        (assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b))ᴴ *
          (Q.proj ⊗ₖ ((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))) := by
      have e := assocMat_natural (A := Q.codeObj (Q.slots + 2)) (B := M (V.tr b c)) (C := M b)
        (A' := Q.codeObj (Q.slots + 2)) (B' := M (V.tr b c)) (C' := M b) Q.proj 1 1
      have e' := congrArg Matrix.conjTranspose e
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Q.proj_herm] at e'
      exact e'
    have hs2 : (Q.proj ⊗ₖ ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) *
        assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c) =
        assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c) *
          ((Q.proj ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) :=
      (assocMat_natural (A := Q.codeObj (Q.slots + 2)) (B := M b) (C := M c) (A' := Q.codeObj (Q.slots + 2))
        (B' := M b) (C' := M c) Q.proj 1 1).symm
    have hmid : (Q.proj ⊗ₖ ((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))) *
        ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c) =
        ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c) *
          (Q.proj ⊗ₖ ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
    have hcomm : ((Q.proj ⊗ₖ (1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ)) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
        ((assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b))ᴴ *
          ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c) * assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c)) =
        ((assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b))ᴴ *
          ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c) * assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c)) *
        ((Q.proj ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) := by
      calc ((Q.proj ⊗ₖ (1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ)) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
            ((assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b))ᴴ *
              ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c) * assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c))
          = (((Q.proj ⊗ₖ (1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ)) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
              (assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b))ᴴ) *
            ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c) * assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c) := by
            simp only [Matrix.mul_assoc]
        _ = (assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b))ᴴ *
            ((Q.proj ⊗ₖ ((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))) *
              ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c)) * assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c) := by
            rw [hs]; simp only [Matrix.mul_assoc]
        _ = (assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b))ᴴ * ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c) *
            ((Q.proj ⊗ₖ ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) *
              assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c)) := by
            rw [hmid]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hs2]; simp only [Matrix.mul_assoc]
    have hE : ((Q.proj ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) *
        ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) =
        (Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ) := by
      rw [kronecker_one_mul_kronecker_one, kronecker_one_mul_kronecker_one, Q.proj_frameIncl]
    rw [hcomm, Matrix.mul_assoc, hE]
  have hR : assocMat (M (V.tr b c)) (M b) Q.regularFrame *
      (V.beta b c ⊗ₖ (1 : Matrix Q.regularFrame.X Q.regularFrame.X ℂ)) *
      (assocMat (M b) (M c) Q.regularFrame)ᴴ *
      ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) =
      ((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) *
        (assocMat (M (V.tr b c)) (M b) (Q.codeObj (Q.slots + 2)) * (V.beta b c ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)) *
          (assocMat (M b) (M c) (Q.codeObj (Q.slots + 2)))ᴴ) := by
    have n1 : (assocMat (M b) (M c) Q.regularFrame)ᴴ *
        ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) =
        (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) ⊗ₖ (Q.frameIncl)ᴴ) *
          (assocMat (M b) (M c) (Q.codeObj (Q.slots + 2)))ᴴ := by
      have e := assocMat_natural (A := M b) (B := M c) (C := Q.codeObj (Q.slots + 2))
        (A' := M b) (B' := M c) (C' := Q.regularFrame) 1 1 (Q.frameIncl)ᴴ
      calc (assocMat (M b) (M c) Q.regularFrame)ᴴ *
            ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ))
          = (assocMat (M b) (M c) Q.regularFrame)ᴴ *
            (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) *
              assocMat (M b) (M c) (Q.codeObj (Q.slots + 2))) *
            (assocMat (M b) (M c) (Q.codeObj (Q.slots + 2)))ᴴ := by
            rw [Matrix.mul_assoc (assocMat (M b) (M c) Q.regularFrame)ᴴ, Matrix.mul_assoc
              ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ ((1 : Matrix (M c).X (M c).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)),
              assocMat_coiso, Matrix.mul_one]
        _ = _ := by
            rw [← e, ← Matrix.mul_assoc, assocMat_iso, Matrix.one_mul]
    have n2 : (V.beta b c ⊗ₖ (1 : Matrix Q.regularFrame.X Q.regularFrame.X ℂ)) *
        (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) ⊗ₖ (Q.frameIncl)ᴴ) =
        (((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (Q.frameIncl)ᴴ) *
          (V.beta b c ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_kronecker_one,
        Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    have n3 : assocMat (M (V.tr b c)) (M b) Q.regularFrame *
        (((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (Q.frameIncl)ᴴ) =
        ((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) *
          assocMat (M (V.tr b c)) (M b) (Q.codeObj (Q.slots + 2)) :=
      assocMat_natural (A := M (V.tr b c)) (B := M b) (C := Q.codeObj (Q.slots + 2)) _ _ _
    rw [Matrix.mul_assoc, n1, ← Matrix.mul_assoc, Matrix.mul_assoc _ (V.beta b c ⊗ₖ _), n2, ← Matrix.mul_assoc,
      n3]
    simp only [Matrix.mul_assoc]
  calc ((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) *
        (((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ L.cable b) *
          assocMat (M (V.tr b c)) (Q.codeObj (Q.slots + 2)) (M b) *
          (L.cable (V.tr b c) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))) *
        ((Q.frameIncl ⊗ₖ (1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ)) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
        ((((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ)) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
          ((assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b))ᴴ *
            ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c) * assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c)) *
          ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)))
      = ((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) *
        (((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ L.cable b) *
          assocMat (M (V.tr b c)) (Q.codeObj (Q.slots + 2)) (M b) *
          (L.cable (V.tr b c) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))) *
        (((Q.frameIncl ⊗ₖ (1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ)) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
          (((Q.frameIncl)ᴴ ⊗ₖ (1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ)) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) *
          ((assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b))ᴴ *
            ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c) * assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c)) *
          ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))) := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) *
        ((((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ L.cable b) *
          assocMat (M (V.tr b c)) (Q.codeObj (Q.slots + 2)) (M b) *
          (L.cable (V.tr b c) ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ))) *
          ((assocMat (Q.codeObj (Q.slots + 2)) (M (V.tr b c)) (M b))ᴴ *
            ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ V.beta b c) * assocMat (Q.codeObj (Q.slots + 2)) (M b) (M c))) *
        ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) := by
        rw [hPL]; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (M (V.tr b c)).X (M (V.tr b c)).X ℂ) ⊗ₖ ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ (Q.frameIncl)ᴴ)) *
        (assocMat (M (V.tr b c)) (M b) (Q.codeObj (Q.slots + 2)) * (V.beta b c ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)) *
          (assocMat (M b) (M c) (Q.codeObj (Q.slots + 2)))ᴴ *
          (((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ L.cable c) * assocMat (M b) (Q.codeObj (Q.slots + 2)) (M c) *
            (L.cable b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)))) *
        ((Q.frameIncl ⊗ₖ (1 : Matrix (M b).X (M b).X ℂ)) ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) := by
        rw [V.pairU_beta b c]
    _ = _ := by
        simp only [← Matrix.mul_assoc]
        rw [hR]
        simp only [← Matrix.mul_assoc]

/-- **The transport is natural for the passage of the frame** (from (i) by cabling). -/
theorem beta_pass (b c : β) :
    (L.letterOpening Mi).passPair (V.tr b c) b * (L.letterOpening Mi).liftPair (V.beta b c) =
      assocMat (M (V.tr b c)) (M b) (L.letterOpening Mi).K *
        (V.beta b c ⊗ₖ (1 : Matrix (L.letterOpening Mi).K.X (L.letterOpening Mi).K.X ℂ)) *
        (assocMat (M b) (M c) (L.letterOpening Mi).K)ᴴ * (L.letterOpening Mi).passPair b c := by
  rw [passPair_eq (L := L) Mi (V.tr b c) b, liftPair_eq (L := L) Mi (V.beta b c), passPair_eq (L := L) Mi b c]
  exact V.beta_pass_aux b c

/-- **The moves of the opened letters** (Theorem 42.2). -/
def toOpeningMoves : OpeningMoves (L.letterOpening Mi) where
  tr := V.tr
  beta := V.beta
  beta_mem := V.beta_mem
  beta_iso := V.beta_iso
  beta_coiso := V.beta_coiso
  beta_pass := V.beta_pass Mi
  beta_theta := V.beta_theta Mi
  prod := V.prod
  Rp := V.Rp
  Rp_mem := V.Rp_mem
  Rp_match := V.rp_match_frame Mi

include V Mi in
/-- **Every word of the letters is dominated by the opened words of length at most the number of slots**
(Theorem 42.2): `w ⪯ ⊕_(|v| ≤ r) K v`. -/
theorem dominated (w : List β) :
    Dominated (wordObj M w)
      (fun v : {v : List β // v.length ≤ Q.slots + 2} => Q.regularFrame.tensor (wordObj M v.1)) :=
  (V.toOpeningMoves Mi).dominated w

end CodeMoves

end SymPlGH.Even.Support
