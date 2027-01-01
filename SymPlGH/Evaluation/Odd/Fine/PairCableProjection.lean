module

public import SymPlGH.Evaluation.Odd.Fine.SHostPairCable
public import SymPlGH.Evaluation.Odd.Fine.SHostLaws
public import SymPlGH.Evaluation.Odd.Fine.LiftCodeCable

/-!
# Section 13 for the cable of a placed exchange over a pair (the construction of the lift in Lemma 15.16)

Lemma 15.16, the construction of the lift (`P_B` passes the S-host and the seed cables: it
fixes the tensor of the units, which the host and the old passages pass literally, and Section 13 applies).

* `pairCableMat_eq`: the matrix cable of a passage over a pair is the successive cable passage;
* `exchange_hostFlip`, `exchange_probeFlip`, `adj_block_one`, `adj_block_rowSum`: the unit flips of a placed
  exchange `E` and the unit laws of the blocks of `Eᴴ`;
* `adjCable_hostFlip`, `adjCable_probeFlip`: the cable of `Eᴴ` over the pair passes the tensor of the units of
  the pair and every vector of the pair;
* `pairCableMat_comm_of_projection`: **an actual orthogonal projection `Q` of the pair fixing the tensor of the
  units commutes with the cable of `E` over the pair**, `cable (Q ⊗ 1) = (1 ⊗ Q) cable` (Lemma 13.3 at the palette,
  `ResiduePalette.commutes_projection_of_placedAnchoredRange`, for the passage of the host strand of `E` back
  through the pair).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
  MarkedRectangularOperator
open scoped Kronecker

/-- **The matrix cable over a pair is the successive cable passage** of the library. -/
theorem pairCableMat_eq {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (g : Matrix (Y × X) (X × Y) ℂ) : pairCableMat g = successiveCablePassage g g := by
  ext ⟨y, u, s⟩ ⟨⟨u', s'⟩, y'⟩
  unfold pairCableMat
  rw [mulAssocAdj_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  simp only [CodeFamily.Carrier.mul_assocMat_apply, assocAdjMul_apply, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply]
  rw [Finset.sum_eq_single u' (fun b _ hb => by simp [hb]) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single s (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

section ExchangeCable

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {A B : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] {u : Fin a → Bool} {v : Fin b → Bool} {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ}
  {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ} (E : NativeProbeExchange R P.field.complexEmbedding u v J K)

/-- The passed unit of an exchange: `E (x ⊗ 1) = 1 ⊗ x`. -/
theorem exchange_hostFlip (x : A → ℂ) :
    E.exchange *ᵥ (fun p => x p.1 * (fun _ => (1 : ℂ)) p.2) = fun p => (fun _ => (1 : ℂ)) p.1 * x p.2 := by
  funext ⟨w, z⟩
  have h := E.units.second
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_one, one_mul, ← Finset.sum_mul, h w z]
  simp

/-- The passing unit of an exchange: `E (1 ⊗ y) = y ⊗ 1`. -/
theorem exchange_probeFlip (y : B → ℂ) :
    E.exchange *ᵥ (fun p => (fun _ => (1 : ℂ)) p.1 * y p.2) = fun p => y p.1 * (fun _ => (1 : ℂ)) p.2 := by
  funext ⟨w, z⟩
  have h := E.units.first
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_one, one_mul]
  calc ∑ x, ∑ x_1, E.exchange (w, z) (x, x_1) * y x_1 = ∑ x_1, (∑ x, E.exchange (w, z) (x, x_1)) * y x_1 := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ = ∑ x_1, (if w = x_1 then 1 else 0) * y x_1 := Finset.sum_congr rfl fun x_1 _ => by rw [h w z x_1]
    _ = y w := by simp

/-- The blocks of the reversed exchange fix the unit: `Eᴴ_(j,i) 1 = [j = i] 1`. -/
theorem adj_block_one (j i : B) :
    passageBlock E.exchangeᴴ j i *ᵥ (fun _ => (1 : ℂ)) = (if j = i then (fun _ => (1 : ℂ)) else 0 : A → ℂ) := by
  have h : E.exchangeᴴ *ᵥ (fun p => (fun c => if c = i then (1 : ℂ) else 0) p.1 * (fun _ => (1 : ℂ)) p.2) =
      fun p => (fun _ => (1 : ℂ)) p.1 * (fun c => if c = i then (1 : ℂ) else 0) p.2 := by
    rw [← exchange_probeFlip E (fun c => if c = i then 1 else 0), Matrix.mulVec_mulVec, E.iso,
      Matrix.one_mulVec]
  funext a'
  have e := congrFun h (a', j)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_one, mul_ite, mul_zero] at e
  rw [Finset.sum_eq_single i (fun c _ hc => by simp [hc]) (by simp)] at e
  simp only [↓reduceIte] at e
  simp only [passageBlock, Matrix.mulVec, dotProduct, mul_one]
  rw [e]
  split_ifs <;> simp_all

/-- The blocks of the reversed exchange sum to the identity: `∑_i Eᴴ_(j,i) = 1`. -/
theorem adj_block_rowSum (j : B) : ∑ i, passageBlock E.exchangeᴴ j i = 1 := by
  have h : ∀ x : A → ℂ, E.exchangeᴴ *ᵥ (fun p => (fun _ => (1 : ℂ)) p.1 * x p.2) =
      fun p => x p.1 * (fun _ => (1 : ℂ)) p.2 := fun x => by
    rw [← exchange_hostFlip E x, Matrix.mulVec_mulVec, E.iso, Matrix.one_mulVec]
  ext c c'
  have e := congrFun (h (fun d => if d = c' then 1 else 0)) (c, j)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e
  simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply]
  rw [e]

/-- The cable of the reversed exchange over the pair passes the tensor of the units of the pair. -/
theorem adjCable_hostFlip (x : B → ℂ) :
    successiveCarrierPassage E.exchangeᴴ E.exchangeᴴ *ᵥ (fun p => x p.1 * (fun _ => (1 : ℂ)) p.2) =
      fun p => (fun _ => (1 : ℂ)) p.1 * x p.2 := by
  refine probePassage_flip_point _ (fun _ => (1 : ℂ)) (fun j i => ?_) x
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_mulVec]
  simp only [FineCodeData.kronecker_mulVec_one, adj_block_one]
  funext c
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · by_cases h : j = i <;> simp [h]
  · intro e _ he
    simp [he]
  · simp

/-- The cable of the reversed exchange over the pair passes every vector of the pair, fixing the
unit of the passing strand. -/
theorem adjCable_probeFlip (y : A × A → ℂ) :
    successiveCarrierPassage E.exchangeᴴ E.exchangeᴴ *ᵥ (fun p => (fun _ => (1 : ℂ)) p.1 * y p.2) =
      fun p => y p.1 * (fun _ => (1 : ℂ)) p.2 := by
  have rowE : ∀ (h : B) (c c' : A), ∑ i, passageBlock E.exchangeᴴ h i c c' = (1 : Matrix A A ℂ) c c' :=
    fun h c c' => by
      have e := congrFun₂ (adj_block_rowSum E h) c c'
      rwa [Matrix.sum_apply] at e
  have rowT : ∀ j, ∑ i, passageBlock (successiveCarrierPassage E.exchangeᴴ E.exchangeᴴ) j i = 1 := by
    intro j
    ext ⟨c₁, c₂⟩ ⟨c₁', c₂'⟩
    simp only [Matrix.sum_apply, passageBlock_successiveCarrierPassage, kroneckerMap_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, rowE, ← Finset.mul_sum]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have := probePassage_flip_uniformUnit _ rowT y
  simpa only [one_mul, mul_one] using this

variable [Nonempty A] [Nonempty B]

/-- **Lemma 13.3 for the cable of an exchange over a pair**: an actual orthogonal projection of the pair
fixing the tensor of the units commutes with the cable of a placed exchange whose passing strand is the
pair: `cable (Q ⊗ 1) = (1 ⊗ Q) cable`. -/
theorem pairCableMat_comm_of_projection (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (wireA : (1 : Matrix A A ℂ) ∈ R.currentCodeMapBank u u 0 0 J J)
    (wireB : (1 : Matrix B B ℂ) ∈ R.currentCodeMapBank v v 0 0 K K)
    (Q : Matrix (A × A) (A × A) ℂ) (herm : Q.IsHermitian) (idem : IsIdempotentElem Q)
    (fix : Q *ᵥ (fun _ => 1) = fun _ => 1)
    (actual : Q ∈ R.currentCodeMapBank (Fin.append u u) (Fin.append u u) 0 0 (orderedProductChart J J)
      (orderedProductChart J J))
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (edge : ∀ x y, P.field.complexEmbedding (P.block x y ^ (M.period - 1)) =
      star (P.field.complexEmbedding (P.block x y)))
    (left : ∀ m x, P.field.complexEmbedding (P.leftFields.get (M.leftLabel m) x) =
      star (P.field.complexEmbedding (P.leftFields.get m x)))
    (right : ∀ m x, P.field.complexEmbedding (P.rightFields.get (M.rightLabel m) x) =
      star (P.field.complexEmbedding (P.rightFields.get m x)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append u u) (Fin.append u u))).Finite) :
    pairCableMat E.exchange * (Q ⊗ₖ (1 : Matrix B B ℂ)) = ((1 : Matrix B B ℂ) ⊗ₖ Q) * pairCableMat E.exchange := by
  rw [pairCableMat_eq]
  have un := successiveCablePassage_unitary E.exchange E.exchange E.iso E.coiso E.iso E.coiso
  simp only at un
  have hT : successiveCarrierPassage E.exchangeᴴ E.exchangeᴴ =
      (successiveCablePassage E.exchange E.exchange)ᴴ := by
    simp only [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose]
  have Eact : E.exchange ∈ R.currentCodeMapBank (Fin.append u v) (Fin.append v u) 0 0
      (orderedProductChart J K) (orderedProductChart K J) := ⟨E.placement, E.scale, E.scaleLive, E.read⟩
  have Eadj := R.currentCodeMapBank_adjoint M edge left right conj keep Eact
  have Tact := R.currentCodeMapBank_successiveCarrierPassage kIso jIso jIso (bank_appendZero Eadj)
    (bank_appendZero Eadj) wireA wireA
  rw [zeroAppend_currents a a, zeroAppend_currents b (a + a), zeroAppend_currents (a + a) b] at Tact
  have ηne : (fun _ => (1 : ℂ) : A × A → ℂ) ≠ 0 := fun h =>
    one_ne_zero (congrFun h (Classical.arbitrary _, Classical.arbitrary _))
  have εne : (fun _ => (1 : ℂ) : B → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary _))
  have h := R.commutes_projection_of_placedAnchoredRange (orderedProductChart J J) K
    (orderedProductChart_isometry J J jIso jIso) kIso Q herm idem
    (successiveCarrierPassage E.exchangeᴴ E.exchangeᴴ) (by rw [hT, Matrix.conjTranspose_conjTranspose]; exact un.2)
    (fun _ => 1) (fun _ => 1) ηne εne fix (adjCable_hostFlip E) (adjCable_probeFlip E) actual wireB Tact
    M conj keep edge left right finite
  rw [hT] at h
  have h' := FineCodeData.adjoint_comm_of_comm _ _ _ (by rw [Matrix.conjTranspose_conjTranspose]; exact un.2)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact un.1) h
  rwa [Matrix.conjTranspose_conjTranspose] at h'

end ExchangeCable

end SymPlGH.Evaluation.Odd.Fine
