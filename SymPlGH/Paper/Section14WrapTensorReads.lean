module

public import SymPlGH.Paper.Section14WrapCrossPinv

/-!
# Layers beside identities carrying readers (Lemma 14.51, the layers of a gate)

A layer `f ⊗ I_w` or `I_w ⊗ g` of a gate whose readers read the identity part as well passes the property of seeing
only the readers of its input and factoring or being killed (`LayerOK`) from `f` or `g`: the readers of the identity
part, transported through the passage of the word before it, commute with the value of the layer, since the value of
a node is right linear (`term_rightLin`) and, at the top label `1`, left linear (`term_twistedLeft`).

* `eq_rightMul_of_leftLinearR`, `passOnR_apply`: a map commuting with the left multiplications is a matrix of right
  multiplications, and its passed operator a matrix of transported right actions;
* `firstOnR_passOn_comm`, `firstOn_passOnR_comm`: right-linear maps on the first letters commute with passed readers,
  and right-linear readers with passed left-linear maps;
* `dich_tensor_id_right_reads`, `layerOK_tensor_id_right_reads`, `dich_tensor_id_left_reads`,
  `layerOK_tensor_id_left_reads`: the layers beside identities carrying readers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A map commuting with the left multiplications is a matrix of right multiplications** (the form between two
words). -/
theorem eq_rightMul_of_leftLinearR {laws : R.Laws} {B C : Type} [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] {S : Matrix (R.Reg × B) (R.Reg × C) L.K}
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix B B L.K)) * S =
      S * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix C C L.K))) (i : R.Reg) (w' : B) (b : R.Reg) (w : C) :
    S (i, w') (b, w) =
      rightMulR (R.regAlgebra laws) (fun t => ∑ u, R.unit u * S (t, w') (u, w)) i b := by
  have h : ∀ u, R.unit u * ((leftMulR (R.regAlgebra laws) (Pi.single b 1) ⊗ₖ (1 : Matrix B B L.K)) * S)
      (i, w') (u, w) = R.unit u * (S * (leftMulR (R.regAlgebra laws) (Pi.single b 1) ⊗ₖ
        (1 : Matrix C C L.K))) (i, w') (u, w) := by
    intro u; rw [hS]
  have hsum := Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) => h u
  simp only [kron_one_mul_apply'', mul_kron_one_apply', leftMulR_single, regAlgebra] at hsum
  have lhs : ∑ u, R.unit u * ∑ q, S (i, w') (q, w) * R.mul q (b, u) = S (i, w') (b, w) := by
    rw [sum_mul_sum_swap']
    calc ∑ q, ∑ u, R.unit u * (S (i, w') (q, w) * R.mul q (b, u))
          = ∑ q, S (i, w') (q, w) * ∑ u, R.unit u * R.mul q (b, u) := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = S (i, w') (b, w) := by
            simp only [laws.mul_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ite_true]
  rw [← lhs, ← hsum]
  simp only [rightMulR, regAlgebra, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **A passed map between two words is a matrix of transported right actions on the first letters.** -/
theorem passOnR_apply {laws : R.Laws} {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K)
    {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] {S : Matrix (R.Reg × B) (R.Reg × C) L.K}
    (i : R.Reg) (y : Y) (w' : B) (b : R.Reg) (z : Y) (w : C)
    (σ : R.Reg → L.K) (hσ : ∀ s t, S (s, w') (t, w) = rightMulR (R.regAlgebra laws) σ s t) :
    passOnR P S (i, (y, w')) (b, (z, w)) = passRightAct (R.regAlgebra laws) P σ (i, y) (b, z) := by
  rw [rightAct_apply]
  simp only [passOnR, passFirstInv, onSecond, passFirst, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hσ,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_comm]

/-- **A right-linear map between two words on the first letters commutes with passed readers.** -/
theorem firstOnR_passOn_comm {laws : R.Laws} {Y V W : Type} [Fintype Y] [DecidableEq Y] [Fintype V]
    [DecidableEq V] [Fintype W] [DecidableEq W] (PY : RefPassage R.Reg Y L.K) (PV : RefPassage R.Reg V L.K)
    {T : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hT : RightLin (R.regAlgebra laws) PY PV T)
    {S : Matrix (R.Reg × W) (R.Reg × W) L.K}
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)) * S =
      S * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K))) :
    firstOnR T W * passOn PY S = passOn PV S * firstOnR T W := by
  ext ⟨i, y, w'⟩ ⟨b, z, w⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : R.Reg → L.K, ∀ s t, S (s, w') (t, w) = rightMulR (R.regAlgebra laws) σ s t :=
    ⟨_, fun s t => R.eq_rightMul_of_leftLinear hS s w' t w⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, firstOnR, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [R.passOn_apply PY _ _ _ _ _ _ σ hσ, R.passOn_apply PV _ _ _ _ _ _ σ hσ]
  have h := congrFun (congrFun (hT σ) (i, y)) (b, z)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type] at h
  exact h

/-- **Right-linear readers on the first letters commute with a passed left-linear map between two words.** -/
theorem firstOn_passOnR_comm {laws : R.Laws} {Y B C : Type} [Fintype Y] [DecidableEq Y] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] (P : RefPassage R.Reg Y L.K)
    {T : Matrix (R.Reg × Y) (R.Reg × Y) L.K} (hT : RightLin (R.regAlgebra laws) P P T)
    {S : Matrix (R.Reg × B) (R.Reg × C) L.K}
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix B B L.K)) * S =
      S * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix C C L.K))) :
    firstOn T B * passOnR P S = passOnR P S * firstOn T C := by
  ext ⟨i, y, w'⟩ ⟨b, z, w⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : R.Reg → L.K, ∀ s t, S (s, w') (t, w) = rightMulR (R.regAlgebra laws) σ s t :=
    ⟨_, fun s t => R.eq_rightMul_of_leftLinearR hS s w' t w⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, firstOn, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [R.passOnR_apply P _ _ _ _ _ _ σ hσ]
  have h := congrFun (congrFun (hT σ) (i, y)) (b, z)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type] at h
  exact h

/-- The readings of a concatenation at appended optional positions, in the coordinates of the pairs. -/
theorem selAtO_append_cat (laws : R.Laws) (u u' : List (Fin R.letters)) (p p' : ℕ → Option ℕ) :
    R.selAtO laws (u ++ u') (R.appendPosO u p p') =
      (firstOn (R.selAtO laws u p) (WordIdx R.letterDim u') *
        passOn (wordPassage (R.refPassage laws) u) (R.selAtO laws u' p')).submatrix (catEquiv u u') (catEquiv u u') :=
  R.selAtO_append laws u u' p p'

/-- A reading is idempotent. -/
theorem selAtO_idem (laws : R.Laws) (u : List (Fin R.letters)) (p : ℕ → Option ℕ) :
    R.selAtO laws u p * R.selAtO laws u p = R.selAtO laws u p :=
  R.selAtO_absorb laws u p p (fun _ _ => Or.inr rfl)

/-- The passed zero is zero. -/
theorem passOnR_zero {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K) {B C : Type} [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] :
    passOnR P (0 : Matrix (R.Reg × B) (R.Reg × C) L.K) = 0 := by
  have h2 : onSecond Y (0 : Matrix (R.Reg × B) (R.Reg × C) L.K) = 0 := by
    ext ⟨y, p⟩ ⟨y', q⟩
    simp [onSecond]
  unfold passOnR
  rw [h2, Matrix.mul_zero, Matrix.zero_mul]

/-- The first-factor extension of zero is zero. -/
theorem firstOnR_zero {Y Y' W : Type} [DecidableEq W] :
    firstOnR (0 : Matrix (R.Reg × Y) (R.Reg × Y') L.K) W = 0 := by
  ext p q
  simp [firstOnR]

/-- **The dichotomy passes a tensor product with an identity second map whose identity carries readers.** -/
theorem dich_tensor_id_right_reads (laws : R.Laws) {u v : List (Fin R.letters)} (f : Expr R.signature u v)
    (w : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f (Expr.id w)))
    (hc : R.ConsistentNode laws (Expr.tensor f (Expr.id w)) ℓ) (q r : ℕ → Option ℕ)
    (h : Dich (R.selAtO laws v q) (R.unitOf laws f ℓ.2.1)) :
    Dich (R.selAtO laws (v ++ w) (R.appendPosO v q r)) (R.unitOf laws (Expr.tensor f (Expr.id w)) ℓ) := by
  rw [R.selAtO_append_cat laws, R.unitOf_tensor_id_right laws f w ℓ hc]
  set F := firstOn (R.selAtO laws v q) (WordIdx R.letterDim w) with hF
  set Pv := passOn (wordPassage (R.refPassage laws) v) (R.selAtO laws w r) with hPv
  have hcomm : F * Pv = Pv * F :=
    R.firstOn_passOn_comm (wordPassage (R.refPassage laws) v) (R.selAtO_rightLin laws v q)
      (fun x => R.selAtO_leftLinear laws w r x)
  rcases h with ⟨Z, hZ⟩ | hk
  · refine Or.inl ⟨(firstOnR Z (WordIdx R.letterDim w)).submatrix (catEquiv u w) (catEquiv v w), ?_⟩
    rw [Matrix.submatrix_mul_equiv (firstOnR _ _) (firstOnR Z _), Matrix.submatrix_mul_equiv]
    congr 1
    rw [firstOnR_mul, hcomm, Matrix.mul_assoc, hF, ← firstOnR_eq_firstOn, firstOnR_mul, hZ]
  · refine Or.inr ?_
    rw [Matrix.submatrix_mul_equiv, hcomm, Matrix.mul_assoc, hF, ← firstOnR_eq_firstOn, firstOnR_mul, hk,
      firstOnR_zero, Matrix.mul_zero]
    simp

/-- **A layer seeing only the readers of its input passes a tensor product with an identity second map whose
identity carries readers.** -/
theorem layerOK_tensor_id_right_reads (laws : R.Laws) {u v : List (Fin R.letters)} (f : Expr R.signature u v)
    (w : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f (Expr.id w)))
    (hc : R.ConsistentNode laws (Expr.tensor f (Expr.id w)) ℓ) (p q r : ℕ → Option ℕ)
    (h : LayerOK (R.selAtO laws v q) (R.unitOf laws f ℓ.2.1) (R.selAtO laws u p)) :
    LayerOK (R.selAtO laws (v ++ w) (R.appendPosO v q r))
      (R.unitOf laws (Expr.tensor f (Expr.id w)) ℓ) (R.selAtO laws (u ++ w) (R.appendPosO u p r)) := by
  refine ⟨?_, dich_tensor_id_right_reads laws f w ℓ hc q r h.2⟩
  rw [R.selAtO_append_cat laws, R.selAtO_append_cat laws, R.unitOf_tensor_id_right laws f w ℓ hc,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  set Fq := firstOn (R.selAtO laws v q) (WordIdx R.letterDim w) with hFq
  set Fp := firstOn (R.selAtO laws u p) (WordIdx R.letterDim w) with hFp
  set Pv := passOn (wordPassage (R.refPassage laws) v) (R.selAtO laws w r) with hPv
  set Pu := passOn (wordPassage (R.refPassage laws) u) (R.selAtO laws w r) with hPu
  set Uf := firstOnR (R.unitOf laws f ℓ.2.1) (WordIdx R.letterDim w) with hUf
  have c1 : Uf * Pu = Pv * Uf :=
    R.firstOnR_passOn_comm (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v)
      (R.term_rightLin laws f ℓ.2.1) (fun x => R.selAtO_leftLinear laws w r x)
  have c2 : Fp * Pu = Pu * Fp :=
    R.firstOn_passOn_comm (wordPassage (R.refPassage laws) u) (R.selAtO_rightLin laws u p)
      (fun x => R.selAtO_leftLinear laws w r x)
  have c3 : Pu * Pu = Pu := by rw [hPu, passOn_mul, selAtO_idem laws]
  have c4 : Fq * Uf * Fp = Fq * Uf := by
    rw [hFq, hFp, hUf, ← firstOnR_eq_firstOn, ← firstOnR_eq_firstOn, firstOnR_mul, firstOnR_mul, h.1]
  calc Fq * Pv * Uf * (Fp * Pu) = Fq * (Pv * Uf) * Fp * Pu := by simp only [Matrix.mul_assoc]
    _ = Fq * Uf * (Pu * Fp) * Pu := by rw [← c1]; simp only [Matrix.mul_assoc]
    _ = Fq * Uf * Fp * (Pu * Pu) := by rw [← c2]; simp only [Matrix.mul_assoc]
    _ = Fq * (Uf * Pu) := by rw [c3, c4, Matrix.mul_assoc]
    _ = Fq * Pv * Uf := by rw [c1]; simp only [Matrix.mul_assoc]

/-- **The dichotomy passes a passed map beside readers of the word before it.** -/
theorem dich_passOnR_reads (laws : R.Laws) (w : List (Fin R.letters)) {u' v' : List (Fin R.letters)}
    (r q : ℕ → Option ℕ) (Ug : Matrix (R.Reg × WordIdx R.letterDim v') (R.Reg × WordIdx R.letterDim u') L.K)
    (h : Dich (R.selAtO laws v' q) Ug) :
    Dich (R.selAtO laws (w ++ v') (R.appendPosO w r q))
      ((passOnR (wordPassage (R.refPassage laws) w) Ug).submatrix (catEquiv w v') (catEquiv w u')) := by
  rw [R.selAtO_append_cat laws]
  rcases h with ⟨Z, hZ⟩ | hk
  · refine Or.inl ⟨(passOnR (wordPassage (R.refPassage laws) w) Z).submatrix (catEquiv w u') (catEquiv w v'), ?_⟩
    rw [Matrix.submatrix_mul_equiv (passOnR _ _) (passOnR _ Z), Matrix.submatrix_mul_equiv]
    congr 1
    rw [passOnR_mul, Matrix.mul_assoc, ← passOnR_eq_passOn, passOnR_mul, hZ]
  · refine Or.inr ?_
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_assoc, ← passOnR_eq_passOn, passOnR_mul, hk, passOnR_zero,
      Matrix.mul_zero]
    simp

/-- **The dichotomy passes a tensor product with an identity first map whose identity carries readers.** -/
theorem dich_tensor_id_left_reads (laws : R.Laws) (w : List (Fin R.letters)) {u' v' : List (Fin R.letters)}
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id w) g))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id w) g) ℓ) (r q : ℕ → Option ℕ)
    (h : Dich (R.selAtO laws v' q) (R.unitOf laws g ℓ.2.2)) :
    Dich (R.selAtO laws (w ++ v') (R.appendPosO w r q)) (R.unitOf laws (Expr.tensor (Expr.id w) g) ℓ) := by
  rw [R.unitOf_tensor_id_left laws w g ℓ hc]
  exact dich_passOnR_reads laws w r q _ h

/-- **A layer seeing only the readers of its input passes a tensor product with an identity first map whose
identity carries readers**, the second map having the top label `1`. -/
theorem layerOK_tensor_id_left_reads (laws : R.Laws) (w : List (Fin R.letters)) {u' v' : List (Fin R.letters)}
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id w) g))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id w) g) ℓ) (htop : R.topLabel g ℓ.2.2 = 1)
    (r p q : ℕ → Option ℕ)
    (h : LayerOK (R.selAtO laws v' q) (R.unitOf laws g ℓ.2.2) (R.selAtO laws u' p)) :
    LayerOK (R.selAtO laws (w ++ v') (R.appendPosO w r q))
      (R.unitOf laws (Expr.tensor (Expr.id w) g) ℓ) (R.selAtO laws (w ++ u') (R.appendPosO w r p)) := by
  refine ⟨?_, dich_tensor_id_left_reads laws w g ℓ hc r q h.2⟩
  rw [R.selAtO_append_cat laws, R.selAtO_append_cat laws, R.unitOf_tensor_id_left laws w g ℓ hc,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  have hlin : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim v')
      L.K)) * R.unitOf laws g ℓ.2.2 = R.unitOf laws g ℓ.2.2 *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u') (WordIdx R.letterDim u') L.K)) := by
    intro x
    have ht := R.term_twistedLeft laws g ℓ.2.2 x
    rw [htop, laws.slotAction_one, Matrix.one_mulVec] at ht
    exact ht.symm
  set Fv := firstOn (R.selAtO laws w r) (WordIdx R.letterDim v') with hFv
  set Fu := firstOn (R.selAtO laws w r) (WordIdx R.letterDim u') with hFu
  set Pq := passOn (wordPassage (R.refPassage laws) w) (R.selAtO laws v' q) with hPq
  set Pp := passOn (wordPassage (R.refPassage laws) w) (R.selAtO laws u' p) with hPp
  set Ug := passOnR (wordPassage (R.refPassage laws) w) (R.unitOf laws g ℓ.2.2) with hUg
  have c1 : Fv * Ug = Ug * Fu :=
    R.firstOn_passOnR_comm (wordPassage (R.refPassage laws) w) (R.selAtO_rightLin laws w r) hlin
  have c2 : Fv * Pq = Pq * Fv :=
    R.firstOn_passOn_comm (wordPassage (R.refPassage laws) w) (R.selAtO_rightLin laws w r)
      (fun x => R.selAtO_leftLinear laws v' q x)
  have c3 : Fv * Fv = Fv := by rw [hFv, firstOn_mul, selAtO_idem laws]
  have c4 : Pq * Ug * Pp = Pq * Ug := by
    rw [hPq, hPp, hUg, ← passOnR_eq_passOn, ← passOnR_eq_passOn, passOnR_mul, passOnR_mul, h.1]
  calc Fv * Pq * Ug * (Fu * Pp) = Fv * Pq * (Ug * Fu) * Pp := by simp only [Matrix.mul_assoc]
    _ = Fv * (Pq * Fv) * Ug * Pp := by rw [← c1]; simp only [Matrix.mul_assoc]
    _ = (Fv * Fv) * (Pq * Ug * Pp) := by rw [← c2]; simp only [Matrix.mul_assoc]
    _ = Fv * Pq * Ug := by rw [c3, c4]; simp only [Matrix.mul_assoc]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
