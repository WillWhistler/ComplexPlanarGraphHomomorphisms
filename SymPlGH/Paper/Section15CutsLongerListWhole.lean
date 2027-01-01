module

public import SymPlGH.Paper.Section15CutsLongerList
public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete

/-!
# Lemma 15.72(iii): the passage through the whole further list, and the two actions of a central element

Let `B` be the realised whole further list over the list algebra `𝒩`, with product `m : B ⊗ B → B` and unit `e`,
`V` the lift of an object of grade zero, and `β : V ⊗_𝒩 B → B ⊗_𝒩 V` the passage of the lift through `B`, with
`P = β^* β` and `Q = β β^*` the projections onto the two balanced products. For an element `z` of `B`, with left and
right multiplications `L_z = m (|z⟩ ⊗ 1)` and `R_z = m (1 ⊗ |z⟩)`:

* `insR_kron_assoc`, `kron_assoc_insR`, `mulAssoc_one_kron`, `mulAssoc_insL`: the four steps of the computation,
  with the associators;
* `agree_of_insert_core`, `insert_of_agree_core`, `agree_iff_insert_core`: the same for any projection `Q` that the
  product passes and that commutes with `R_z ⊗ 1`, `L_z ⊗ 1` (`Q = 1` for the bundles);
* `agree_of_insert`, `insert_of_agree`, `agree_iff_insert`: **under the unit law `β (1 ⊗ |e⟩) = Q (|e⟩ ⊗ 1)` and the
  product law `β (1 ⊗ m) = (m ⊗ 1)(1 ⊗ β)(β ⊗ 1)`, for central `z` the two actions agree,
  `(L_z ⊗ 1) β = β (1 ⊗ R_z)`, exactly when `β (1 ⊗ |z⟩) = Q (|z⟩ ⊗ 1)`**; no decomposition of `z` into simple
  tensors enters;
* `Corner.whole_unit_law`: **the unit law** for the passage `c_{X,Y}` of a lift through a realised lift, at the lifted
  unit `e = u 𝟙` of the second;
* `actionIdentity_iff_agree`: the agreement is the action identity `β^* (L_z ⊗ 1) β = P (1 ⊗ R_z) P`;

Paper: Lemma 15.67 (the lift `X^♮_c ⊗ ℛ` over the lists of the family); Lemma 15.72(iii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Whole

variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

/-- `(β ⊗ 1)(1 ⊗ 1 ⊗ |z⟩) = (1 ⊗ |z⟩) β`. -/
theorem insR_kron_assoc (β : Matrix (B × V) (V × B) ℂ) (z : B → ℂ) :
    (β ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc V B B).symm *
        ((1 : Matrix V V ℂ) ⊗ₖ insR (V := B) z) = insR (V := B × V) z * β := by
  ext ⟨⟨b', v'⟩, c'⟩ ⟨v, b⟩
  simp [insR, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  ring

/-- `(1 ⊗ β)(1 ⊗ |z⟩ on B V) = 1 ⊗ β (1 ⊗ |z⟩)`. -/
theorem kron_assoc_insR (β : Matrix (B × V) (V × B) ℂ) (z : B → ℂ) :
    ((1 : Matrix B B ℂ) ⊗ₖ β).submatrix id (Equiv.prodAssoc B V B) * insR (V := B × V) z =
      (1 : Matrix B B ℂ) ⊗ₖ (β * insR (V := V) z) := by
  ext ⟨b₁, b₂, v₂⟩ ⟨b, v⟩
  simp [insR, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- **The product passes a projection on the second factor**: if `m (1 ⊗ X) = X' m`, then
`(m ⊗ 1)(1 ⊗ X ⊗ Y) = (X' ⊗ Y)(m ⊗ 1)`. -/
theorem mulAssoc_one_kron (m : Matrix B (B × B) ℂ) (X X' : Matrix B B ℂ) (Y : Matrix V V ℂ)
    (h : m * ((1 : Matrix B B ℂ) ⊗ₖ X) = X' * m) :
    (m ⊗ₖ (1 : Matrix V V ℂ)).submatrix id (Equiv.prodAssoc B B V).symm * ((1 : Matrix B B ℂ) ⊗ₖ (X ⊗ₖ Y)) =
      (X' ⊗ₖ Y) * (m ⊗ₖ (1 : Matrix V V ℂ)).submatrix id (Equiv.prodAssoc B B V).symm := by
  ext ⟨b', v'⟩ ⟨b₁, b₂, v₂⟩
  have e := congrFun (congrFun h b') (b₁, b₂)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at e ⊢
  calc ∑ x, m b' (b₁, x) * (X x b₂ * Y v' v₂) = (∑ x, m b' (b₁, x) * X x b₂) * Y v' v₂ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ x, X' b' x * m x (b₁, b₂)) * Y v' v₂ := by rw [e]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- `(m ⊗ 1)(1 ⊗ |z⟩ ⊗ 1) = R_z ⊗ 1`, `R_z = m (1 ⊗ |z⟩)`. -/
theorem mulAssoc_insL (m : Matrix B (B × B) ℂ) (z : B → ℂ) :
    (m ⊗ₖ (1 : Matrix V V ℂ)).submatrix id (Equiv.prodAssoc B B V).symm *
        ((1 : Matrix B B ℂ) ⊗ₖ insL (V := V) z) = (m * insR (V := B) z) ⊗ₖ (1 : Matrix V V ℂ) := by
  ext ⟨b', v'⟩ ⟨b, v⟩
  simp [insL, insR, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}

theorem one_kron_finsum_longer {X X' ι : Type} [Fintype ι] (f : ι → Matrix X X' ℂ) :
    (1 : Matrix B B ℂ) ⊗ₖ (∑ i, f i) = ∑ i, (1 : Matrix B B ℂ) ⊗ₖ f i := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

theorem mulAssoc_balanceWith_comm (m : Matrix B (B × B) ℂ) (rB : (F.Tup sort → ℂ) → Matrix B B ℂ)
    (lV : (F.Tup sort → ℂ) → Matrix V V ℂ) (hm : ∀ η, m * ((1 : Matrix B B ℂ) ⊗ₖ rB η) = rB η * m) :
    (m ⊗ₖ (1 : Matrix V V ℂ)).submatrix id (Equiv.prodAssoc B B V).symm *
        ((1 : Matrix B B ℂ) ⊗ₖ balanceWith sort rB lV) =
      balanceWith sort rB lV * (m ⊗ₖ (1 : Matrix V V ℂ)).submatrix id (Equiv.prodAssoc B B V).symm := by
  simp only [balanceWith, one_kron_finsum_longer, Matrix.kronecker_smul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mulAssoc_one_kron m _ _ _ (hm _)]

/-- **From the insertion of `z` to the agreement, any projection `Q`**: under the product law of the
passage `β` through the whole list, with `(m ⊗ 1)(1 ⊗ Q) = Q (m ⊗ 1)`, `Q β = β`, `Q` commuting with `R_z ⊗ 1`, and
`β (1 ⊗ |z⟩) = Q (|z⟩ ⊗ 1)`: `β (1 ⊗ R_z) = (R_z ⊗ 1) β`. -/
theorem agree_of_insert_core (β : Matrix (B × V) (V × B) ℂ) (m : Matrix B (B × B) ℂ) (z : B → ℂ)
    (Rz : Matrix B B ℂ) (Qm : Matrix (B × V) (B × V) ℂ) (hRz : m * insR (V := B) z = Rz)
    (hmQ : (m ⊗ₖ (1 : Matrix V V ℂ)).submatrix id (Equiv.prodAssoc B B V).symm * ((1 : Matrix B B ℂ) ⊗ₖ Qm) =
      Qm * (m ⊗ₖ (1 : Matrix V V ℂ)).submatrix id (Equiv.prodAssoc B B V).symm)
    (hprod : β * ((1 : Matrix V V ℂ) ⊗ₖ m) =
      (m ⊗ₖ (1 : Matrix V V ℂ)).submatrix id (Equiv.prodAssoc B B V).symm *
        ((1 : Matrix B B ℂ) ⊗ₖ β).submatrix id (Equiv.prodAssoc B V B) *
        (β ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc V B B).symm)
    (hQβ : Qm * β = β) (hQRz : Qm * (Rz ⊗ₖ (1 : Matrix V V ℂ)) = (Rz ⊗ₖ (1 : Matrix V V ℂ)) * Qm)
    (hz : β * insR (V := V) z = Qm * insL (V := V) z) :
    β * ((1 : Matrix V V ℂ) ⊗ₖ Rz) = (Rz ⊗ₖ (1 : Matrix V V ℂ)) * β := by
  calc β * ((1 : Matrix V V ℂ) ⊗ₖ Rz)
      = β * ((1 : Matrix V V ℂ) ⊗ₖ m) * ((1 : Matrix V V ℂ) ⊗ₖ insR (V := B) z) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hRz]
    _ = (m ⊗ₖ (1 : Matrix V V ℂ)).submatrix id (Equiv.prodAssoc B B V).symm *
          (((1 : Matrix B B ℂ) ⊗ₖ β).submatrix id (Equiv.prodAssoc B V B) * insR (V := B × V) z) * β := by
        rw [hprod, Matrix.mul_assoc _ ((β ⊗ₖ (1 : Matrix B B ℂ)).submatrix _ _), insR_kron_assoc]
        simp only [Matrix.mul_assoc]
    _ = (m ⊗ₖ (1 : Matrix V V ℂ)).submatrix id (Equiv.prodAssoc B B V).symm *
          ((1 : Matrix B B ℂ) ⊗ₖ Qm) * ((1 : Matrix B B ℂ) ⊗ₖ insL (V := V) z) * β := by
        rw [kron_assoc_insR, hz, ← Matrix.one_mul (1 : Matrix B B ℂ), Matrix.mul_kronecker_mul, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = Qm * (Rz ⊗ₖ (1 : Matrix V V ℂ)) * β := by
        rw [hmQ, Matrix.mul_assoc _ _ ((1 : Matrix B B ℂ) ⊗ₖ insL (V := V) z), mulAssoc_insL, hRz]
    _ = (Rz ⊗ₖ (1 : Matrix V V ℂ)) * β := by
        rw [hQRz, Matrix.mul_assoc, hQβ]

/-- **From the agreement to the insertion of `z`, any projection `Q`**: under the unit law
`β (1 ⊗ |e⟩) = Q (|e⟩ ⊗ 1)`, `R_z e = z = L_z e` and `Q` commuting with `L_z ⊗ 1`. -/
theorem insert_of_agree_core (β : Matrix (B × V) (V × B) ℂ) (Qm : Matrix (B × V) (B × V) ℂ) (e z : B → ℂ)
    (Lz Rz : Matrix B B ℂ) (hRe : Rz *ᵥ e = z) (hLe : Lz *ᵥ e = z)
    (hunit : β * insR (V := V) e = Qm * insL (V := V) e)
    (hQLz : Qm * (Lz ⊗ₖ (1 : Matrix V V ℂ)) = (Lz ⊗ₖ (1 : Matrix V V ℂ)) * Qm)
    (hagree : (Lz ⊗ₖ (1 : Matrix V V ℂ)) * β = β * ((1 : Matrix V V ℂ) ⊗ₖ Rz)) :
    β * insR (V := V) z = Qm * insL (V := V) z := by
  rw [← hRe, ← one_kron_mul_insR_mulVec, ← Matrix.mul_assoc, ← hagree, Matrix.mul_assoc, hunit,
    ← Matrix.mul_assoc, ← hQLz, Matrix.mul_assoc, kron_one_mul_insL_mulVec, hLe, hRe]

/-- **The two actions of a central element agree exactly when the passage carries its insertion across, any
projection `Q`**. -/
theorem agree_iff_insert_core (β : Matrix (B × V) (V × B) ℂ) (m : Matrix B (B × B) ℂ) (e z : B → ℂ)
    (Lz Rz : Matrix B B ℂ) (Qm : Matrix (B × V) (B × V) ℂ) (hRz : m * insR (V := B) z = Rz) (hcent : Lz = Rz)
    (hRe : Rz *ᵥ e = z) (hLe : Lz *ᵥ e = z)
    (hmQ : (m ⊗ₖ (1 : Matrix V V ℂ)).submatrix id (Equiv.prodAssoc B B V).symm * ((1 : Matrix B B ℂ) ⊗ₖ Qm) =
      Qm * (m ⊗ₖ (1 : Matrix V V ℂ)).submatrix id (Equiv.prodAssoc B B V).symm)
    (hunit : β * insR (V := V) e = Qm * insL (V := V) e)
    (hprod : β * ((1 : Matrix V V ℂ) ⊗ₖ m) =
      (m ⊗ₖ (1 : Matrix V V ℂ)).submatrix id (Equiv.prodAssoc B B V).symm *
        ((1 : Matrix B B ℂ) ⊗ₖ β).submatrix id (Equiv.prodAssoc B V B) *
        (β ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc V B B).symm)
    (hQβ : Qm * β = β) (hQRz : Qm * (Rz ⊗ₖ (1 : Matrix V V ℂ)) = (Rz ⊗ₖ (1 : Matrix V V ℂ)) * Qm) :
    (Lz ⊗ₖ (1 : Matrix V V ℂ)) * β = β * ((1 : Matrix V V ℂ) ⊗ₖ Rz) ↔
      β * insR (V := V) z = Qm * insL (V := V) z := by
  constructor
  · exact insert_of_agree_core β Qm e z Lz Rz hRe hLe hunit (hcent ▸ hQRz)
  · intro h
    rw [hcent]
    exact (agree_of_insert_core β m z Rz Qm hRz hmQ hprod hQβ hQRz h).symm

theorem balanceWith_kron_one_comm_of {rB : (F.Tup sort → ℂ) → Matrix B B ℂ} {lV : (F.Tup sort → ℂ) → Matrix V V ℂ}
    {Rz : Matrix B B ℂ} (hQR : ∀ η, Rz * rB η = rB η * Rz) :
    balanceWith sort rB lV * (Rz ⊗ₖ (1 : Matrix V V ℂ)) = (Rz ⊗ₖ (1 : Matrix V V ℂ)) * balanceWith sort rB lV := by
  simp only [balanceWith, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hQR]

/-- **From the insertion of `z` to the agreement of the two actions**, `Q` the balance of `B ⊗_𝒩 V`. -/
theorem agree_of_insert (rB : (F.Tup sort → ℂ) → Matrix B B ℂ) (lV : (F.Tup sort → ℂ) → Matrix V V ℂ)
    (β : Matrix (B × V) (V × B) ℂ) (m : Matrix B (B × B) ℂ) (z : B → ℂ) (Rz : Matrix B B ℂ)
    (hRz : m * insR (V := B) z = Rz)
    (hm : ∀ η, m * ((1 : Matrix B B ℂ) ⊗ₖ rB η) = rB η * m)
    (hprod : β * ((1 : Matrix V V ℂ) ⊗ₖ m) =
      (m ⊗ₖ (1 : Matrix V V ℂ)).submatrix id (Equiv.prodAssoc B B V).symm *
        ((1 : Matrix B B ℂ) ⊗ₖ β).submatrix id (Equiv.prodAssoc B V B) *
        (β ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc V B B).symm)
    (hQβ : balanceWith sort rB lV * β = β) (hQR : ∀ η, Rz * rB η = rB η * Rz)
    (hz : β * insR (V := V) z = balanceWith sort rB lV * insL (V := V) z) :
    β * ((1 : Matrix V V ℂ) ⊗ₖ Rz) = (Rz ⊗ₖ (1 : Matrix V V ℂ)) * β :=
  agree_of_insert_core β m z Rz _ hRz (mulAssoc_balanceWith_comm m rB lV hm) hprod hQβ
    (balanceWith_kron_one_comm_of hQR) hz

/-- **From the agreement of the two actions to the insertion of `z`**, `Q` the balance of `B ⊗_𝒩 V`. -/
theorem insert_of_agree (rB : (F.Tup sort → ℂ) → Matrix B B ℂ) (lV : (F.Tup sort → ℂ) → Matrix V V ℂ)
    (β : Matrix (B × V) (V × B) ℂ) (e z : B → ℂ) (Lz Rz : Matrix B B ℂ) (hRe : Rz *ᵥ e = z) (hLe : Lz *ᵥ e = z)
    (hunit : β * insR (V := V) e = balanceWith sort rB lV * insL (V := V) e)
    (hQL : ∀ η, Lz * rB η = rB η * Lz)
    (hagree : (Lz ⊗ₖ (1 : Matrix V V ℂ)) * β = β * ((1 : Matrix V V ℂ) ⊗ₖ Rz)) :
    β * insR (V := V) z = balanceWith sort rB lV * insL (V := V) z :=
  insert_of_agree_core β _ e z Lz Rz hRe hLe hunit (balanceWith_kron_one_comm_of hQL) hagree

/-- **The two actions of a central element agree exactly when the passage carries its insertion across**:
for `z` central (`L_z = R_z`), under the unit and product laws of the passage through the whole list,
`(L_z ⊗ 1) β = β (1 ⊗ R_z)` if and only if `β (1 ⊗ |z⟩) = Q (|z⟩ ⊗ 1)`, `Q` the balance of `B ⊗_𝒩 V`. -/
theorem agree_iff_insert (rB : (F.Tup sort → ℂ) → Matrix B B ℂ) (lV : (F.Tup sort → ℂ) → Matrix V V ℂ)
    (β : Matrix (B × V) (V × B) ℂ) (m : Matrix B (B × B) ℂ) (e z : B → ℂ) (Lz Rz : Matrix B B ℂ)
    (hRz : m * insR (V := B) z = Rz) (hcent : Lz = Rz)
    (hRe : Rz *ᵥ e = z) (hLe : Lz *ᵥ e = z)
    (hm : ∀ η, m * ((1 : Matrix B B ℂ) ⊗ₖ rB η) = rB η * m)
    (hunit : β * insR (V := V) e = balanceWith sort rB lV * insL (V := V) e)
    (hprod : β * ((1 : Matrix V V ℂ) ⊗ₖ m) =
      (m ⊗ₖ (1 : Matrix V V ℂ)).submatrix id (Equiv.prodAssoc B B V).symm *
        ((1 : Matrix B B ℂ) ⊗ₖ β).submatrix id (Equiv.prodAssoc B V B) *
        (β ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc V B B).symm)
    (hQβ : balanceWith sort rB lV * β = β) (hQR : ∀ η, Rz * rB η = rB η * Rz) :
    (Lz ⊗ₖ (1 : Matrix V V ℂ)) * β = β * ((1 : Matrix V V ℂ) ⊗ₖ Rz) ↔
      β * insR (V := V) z = balanceWith sort rB lV * insL (V := V) z :=
  agree_iff_insert_core β m e z Lz Rz _ hRz hcent hRe hLe (mulAssoc_balanceWith_comm m rB lV hm) hunit hprod hQβ
    (balanceWith_kron_one_comm_of hQR)

/-- **The agreement is the action identity** `β^* (L_z ⊗ 1) β = P (1 ⊗ R_z) P`, for a partial isometry `β`
with `β^* β = P`, `β β^* = Q`, `R_z` commuting with `P` and `L_z` with `Q`. -/
theorem actionIdentity_iff_agree (β : Matrix (B × V) (V × B) ℂ) (Pm : Matrix (V × B) (V × B) ℂ)
    (Qm : Matrix (B × V) (B × V) ℂ) (Lz Rz : Matrix B B ℂ) (hP : βᴴ * β = Pm) (hQ : β * βᴴ = Qm)
    (hβP : β * Pm = β) (hQβ : Qm * β = β) (hPP : Pm * Pm = Pm)
    (hPR : Pm * ((1 : Matrix V V ℂ) ⊗ₖ Rz) = ((1 : Matrix V V ℂ) ⊗ₖ Rz) * Pm)
    (hQL : Qm * (Lz ⊗ₖ (1 : Matrix V V ℂ)) = (Lz ⊗ₖ (1 : Matrix V V ℂ)) * Qm) :
    βᴴ * (Lz ⊗ₖ (1 : Matrix V V ℂ)) * β = Pm * ((1 : Matrix V V ℂ) ⊗ₖ Rz) * Pm ↔
      (Lz ⊗ₖ (1 : Matrix V V ℂ)) * β = β * ((1 : Matrix V V ℂ) ⊗ₖ Rz) := by
  constructor
  · intro h
    calc (Lz ⊗ₖ (1 : Matrix V V ℂ)) * β = Qm * ((Lz ⊗ₖ (1 : Matrix V V ℂ)) * β) := by
          rw [← Matrix.mul_assoc, hQL, Matrix.mul_assoc, hQβ]
      _ = β * (βᴴ * (Lz ⊗ₖ (1 : Matrix V V ℂ)) * β) := by rw [← hQ]; simp only [Matrix.mul_assoc]
      _ = β * Pm * ((1 : Matrix V V ℂ) ⊗ₖ Rz) * Pm := by rw [h]; simp only [Matrix.mul_assoc]
      _ = β * ((1 : Matrix V V ℂ) ⊗ₖ Rz) := by
          rw [hβP, Matrix.mul_assoc, ← hPR, ← Matrix.mul_assoc, hβP]
  · intro h
    calc βᴴ * (Lz ⊗ₖ (1 : Matrix V V ℂ)) * β = βᴴ * β * ((1 : Matrix V V ℂ) ⊗ₖ Rz) := by
          rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc]
      _ = Pm * Pm * ((1 : Matrix V V ℂ) ⊗ₖ Rz) := by rw [hP, hPP]
      _ = Pm * ((1 : Matrix V V ℂ) ⊗ₖ Rz) * Pm := by
          rw [hPP, hPR, Matrix.mul_assoc ((1 : Matrix V V ℂ) ⊗ₖ Rz) Pm Pm, hPP]

end Whole

/-! ### The unit law at the shores -/

section Unit

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

/-- **The unit law of the passage through a realised lift**: for the lift `Y₁` of an object of grade zero
at a place `pc`, the lift `Y₂` of an object of grade zero at a place `pc'` with its realisation read out of its
string, and a lifted unit `u` of `Y₂` (the lift of `ι^* 𝟙`), the passage `β = c_{X,Y}` satisfies
`β (1 ⊗ |e⟩) = Q (|e⟩ ⊗ 1)` at `e = u 𝟙`, `Q` the projection onto `Y₂^♮ ⊗_𝒩 Y₁^♮`. -/
theorem whole_unit_law (lxfer : LocalToFine D period M.X hl hr) {N : ℕ} {sort : Fin (N + 1) → Bool}
    {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y₁ : Lifted X) (Y₂ : Lifted X') (u : Matrix Y₂.Λ.L ((shoreFamily M).Tup sort) ℂ)
    (hu : IsLiftedVector Y₂ (X'.inclᴴ *ᵥ fun _ => 1) u) :
    let β := liftCross Y₁ Y₂ (wordLen X'.word)
      (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
      (placeScale pair X'.word)
    β * insR (V := Y₁.Λ.L) (u *ᵥ fun _ => 1) =
      balanceWith sort Y₂.Λ.bim.r Y₁.Λ.bim.l * insL (V := Y₁.Λ.L) (u *ᵥ fun _ => 1) := by
  intro β
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  obtain ⟨hU, hst'⟩ := bothSides_liftCross M lxfer xfer roots conj keep positive d hpc hpc' Y₁ Y₂
  have hst := hst' hU
  obtain ⟨u₁, hu₁⟩ := bothSides_liftedObject_unit M xfer roots conj keep positive d hpc hR hC Y₁
  have hc : β * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ u) * insR (V := Y₁.Λ.L) (fun _ => (1 : ℂ)) =
      (u ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) Y₁.Λ.bim.l *
        insL (V := Y₁.Λ.L) (fun _ => (1 : ℂ)) :=
    (hst.2.2.2.2 u₁ u hu₁ hu).1
  calc β * insR (V := Y₁.Λ.L) (u *ᵥ fun _ => 1)
      = β * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ u) * insR (V := Y₁.Λ.L) (fun _ => (1 : ℂ)) := by
        rw [Matrix.mul_assoc, one_kron_mul_insR_mulVec]
    _ = balanceWith sort Y₂.Λ.bim.r Y₁.Λ.bim.l * (u ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) *
          insL (V := Y₁.Λ.L) (fun _ => (1 : ℂ)) := by
        rw [hc, balanceWith_intertwine_left (listRight (shoreFamily M) sort) Y₂.Λ.bim.r Y₁.Λ.bim.l u
          (fun g => (hu.1 _).2)]
    _ = _ := by rw [Matrix.mul_assoc, kron_one_mul_insL_mulVec]

end Corner

end Unit

end SymPlGH.Paper.Section15Steps
