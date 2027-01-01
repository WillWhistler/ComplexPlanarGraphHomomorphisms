module

public import SymPlGH.Evaluation.Frames.FusedResolution
public import SymPlGH.Core.Physical.PhysicalRegularPairStep

/-!
# The physical slot copies of the fused code carry the sorts of the copied slots (Lemma 13.19)

See Lemma 13.19 (the frame on `sort` is the sector of the fused frame, and the merges
copy a slot of the regular frame into the new wire).

In the fused code, write `Λ_w` for the projection onto the cables whose points have the sorts `w`
(`CodeFamily.sortProjection`). The physical copies move the sector of `w` into the sector where the new wires
carry the sorts of the copied slots:

* `fQ_eq_physical`: the regular projection of the fused code is the physical distinct-tuple projection;
* `sum_sortProjection`, `sortProjection_mul_sortProjection`: the sort projections are orthogonal and sum to the
  identity;
* `copyLastWireMatrix_sortProjection`: the COPY of the last wire, `D Λ_w = Λ_{w ++ [w last]} D`;
* `slotCopy_sortProjection`: the copy of the slot `i`, `U_i Λ_w = Λ_{w ++ [w i]} U_i`;
* `appendWireMatrix_sortProjection`: an identity wire appended to an intertwiner of sorts;
* `twoSlotCopy_sortProjection`: the copy of the slots `a`, `b`, `V_{ab} Λ_w = Λ_{w ++ [w a, w b]} V_{ab}`;
* `sortProjection_splitCable`: a sort projection is the product of the sort projections of the first wires and of
  the last wires;
* `pairStep_sortProjection`: the copy of `a`, `b` beside spectator wires, the spectators keeping their sorts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition Equiv
open scoped Matrix Kronecker

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- The regular projection of the fused code is the physical distinct-tuple projection of its self-passage. -/
theorem fQ_eq_physical (m : ℕ) :
    F.fQ m = Subtype.val (physicalDistinctTupleProjection (n := m) F.fR F.fR_square F.fR_braid F.fR_adjoint
      F.fR_fix F.fR_natural) := rfl

/-- **The sort projections of a cable sum to the identity.** -/
theorem sum_sortProjection {L : ℕ} : ∑ w : Fin L → σ, F.sortProjection w = 1 := by
  ext y y'
  simp only [sortProjection, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases e : y = y'
  · subst e
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (fun i => (y i).1)]
    · simp
    · intro w _ hw
      have : ¬ ∀ i, (y i).1 = w i := fun h => hw (funext fun i => (h i).symm)
      simp [this]
    · simp
  · simp [e]

/-- **Sort projections of different sorts are orthogonal.** -/
theorem sortProjection_mul_sortProjection {L : ℕ} (w w' : Fin L → σ) :
    F.sortProjection w * F.sortProjection w' = if w = w' then F.sortProjection w else 0 := by
  by_cases e : w = w'
  · subst e
    rw [ite_eq_left rfl, F.sortProjection_idem]
  · rw [ite_eq_right e]
    ext y y'
    simp only [sortProjection, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases h : ∀ i, (y i).1 = w i
    · have h' : ¬ ∀ i, w i = w' i := fun h' => e (funext h')
      simp [h, h']
    · simp [h]

/-- **The COPY of the last wire carries its sort to the new wire.** -/
theorem copyLastWireMatrix_sortProjection {m : ℕ} (w : Fin (m + 1) → σ) :
    copyLastWireMatrix (C := F.Pt) (K := ℂ) (n := m) * F.sortProjection w =
      F.sortProjection (Fin.snoc w (w (Fin.last m)) : Fin (m + 2) → σ) *
        copyLastWireMatrix (C := F.Pt) (K := ℂ) (n := m) := by
  ext y x
  simp only [sortProjection, Matrix.mul_diagonal, Matrix.diagonal_mul, copyLastWireMatrix]
  by_cases h : appendLastCopy x = y
  · subst h
    have e : (∀ i, (appendLastCopy x i).1 = (Fin.snoc w (w (Fin.last m)) : Fin (m + 2) → σ) i) ↔
        ∀ i, (x i).1 = w i := by
      constructor
      · intro hx i
        simpa [appendLastCopy] using hx (Fin.castSucc i)
      · intro hx i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [appendLastCopy, hx]
        · simp [appendLastCopy, hx]
    simp only [e, ↓reduceIte, one_mul, mul_one]
  · simp [h]

/-- **The copy of a slot carries its sort to the new wire**: `U_i Λ_w = Λ_{w ++ [w i]} U_i`. -/
theorem slotCopy_sortProjection {n : ℕ} (i : Fin (n + 2)) (w : Fin (n + 2) → σ) :
    physicalRegularSlotCopy (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural i *
        F.sortProjection w =
      F.sortProjection (Fin.snoc w (w i) : Fin (n + 3) → σ) *
        physicalRegularSlotCopy (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural i := by
  change F.fρ (n + 1) (Perm.viaEmbeddingHom Fin.castSuccEmb (Equiv.swap (Fin.last (n + 1)) i)) *
      (copyLastWireMatrix * F.fQ n) * (F.fρ n (Equiv.swap (Fin.last (n + 1)) i))ᴴ * F.sortProjection w =
    F.sortProjection (Fin.snoc w (w i) : Fin (n + 3) → σ) *
      (F.fρ (n + 1) (Perm.viaEmbeddingHom Fin.castSuccEmb (Equiv.swap (Fin.last (n + 1)) i)) *
        (copyLastWireMatrix * F.fQ n) * (F.fρ n (Equiv.swap (Fin.last (n + 1)) i))ᴴ)
  have hi : Equiv.swap (Fin.last (n + 1)) i (Fin.last (n + 1)) = i := Equiv.swap_apply_left _ _
  generalize Equiv.swap (Fin.last (n + 1)) i = s at hi ⊢
  have e₀ := F.fusedExchange_sortProjection n s⁻¹ w
  have eQ := F.fusedRegular_sortProjection n (fun k => w (s⁻¹⁻¹ k))
  have eD := F.copyLastWireMatrix_sortProjection (m := n + 1) (fun k => w (s⁻¹⁻¹ k))
  have e₁ := F.fusedExchange_sortProjection (n + 1) (Perm.viaEmbeddingHom Fin.castSuccEmb s)
    (Fin.snoc (fun k => w (s⁻¹⁻¹ k)) (w (s⁻¹⁻¹ (Fin.last (n + 1)))) : Fin (n + 3) → σ)
  have sorts : (fun k => (Fin.snoc (fun k => w (s⁻¹⁻¹ k)) (w (s⁻¹⁻¹ (Fin.last (n + 1)))) :
      Fin (n + 3) → σ) ((Perm.viaEmbeddingHom Fin.castSuccEmb s)⁻¹ k)) = (Fin.snoc w (w i) : Fin (n + 3) → σ) := by
    funext k
    rw [← map_inv]
    refine Fin.lastCases ?_ (fun j => ?_) k
    · have fixed : Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3)) s⁻¹ (Fin.last (n + 2)) =
          Fin.last (n + 2) := by
        apply Perm.viaEmbedding_apply_of_notMem
        rintro ⟨j, hj⟩
        exact Fin.castSucc_ne_last j hj
      rw [fixed, Fin.snoc_last, Fin.snoc_last, inv_inv, hi]
    · have moved : Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3)) s⁻¹ (Fin.castSucc j) =
          Fin.castSucc (s⁻¹ j) :=
        Perm.viaEmbedding_apply _ _ j
      rw [moved, Fin.snoc_castSucc, Fin.snoc_castSucc, inv_inv]
      simp
  rw [F.fusedExchange_adjoint n s]
  simp only [Matrix.mul_assoc]
  rw [e₀, ← Matrix.mul_assoc (F.fQ n), eQ, Matrix.mul_assoc, ← Matrix.mul_assoc copyLastWireMatrix, eD,
    Matrix.mul_assoc, ← Matrix.mul_assoc (F.fρ (n + 1) (Perm.viaEmbeddingHom Fin.castSuccEmb s)), e₁,
    Matrix.mul_assoc, sorts]

/-- **An identity wire appended to an intertwiner of sorts** intertwines the sorts with the last wire's sort. -/
theorem appendWireMatrix_sortProjection {a b : ℕ} (M : Matrix (Fin a → F.Pt) (Fin b → F.Pt) ℂ) (v : Fin b → σ)
    (v' : Fin a → σ) (t : σ) (h : M * F.sortProjection v = F.sortProjection v' * M) :
    appendWireMatrix M * F.sortProjection (Fin.snoc v t : Fin (b + 1) → σ) =
      F.sortProjection (Fin.snoc v' t : Fin (a + 1) → σ) * appendWireMatrix M := by
  ext y x
  have hM := congrFun (congrFun h (Fin.init y)) (Fin.init x)
  simp only [sortProjection, Matrix.mul_diagonal, Matrix.diagonal_mul] at hM ⊢
  rw [appendWireMatrix_apply]
  have split {c : ℕ} (u : Fin c → σ) (z : Fin (c + 1) → F.Pt) :
      (∀ k, (z k).1 = (Fin.snoc u t : Fin (c + 1) → σ) k) ↔ (∀ j, (Fin.init z j).1 = u j) ∧ (z (Fin.last c)).1 = t := by
    constructor
    · intro hz
      exact ⟨fun j => by simpa [Fin.init] using hz (Fin.castSucc j), by simpa using hz (Fin.last c)⟩
    · rintro ⟨h1, h2⟩ k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simpa using h2
      · simpa [Fin.init] using h1 j
  simp only [split]
  by_cases hl : y (Fin.last a) = x (Fin.last b)
  · simp only [hl, ↓reduceIte]
    by_cases ht : (x (Fin.last b)).1 = t
    · simpa [ht] using hM
    · simp [ht]
  · simp [hl]

/-- **The copy of two slots carries their sorts to the two new wires**: `V_{ab} Λ_w = Λ_{w ++ [w a, w b]} V_{ab}`. -/
theorem twoSlotCopy_sortProjection {n : ℕ} (a b : Fin (n + 2)) (w : Fin (n + 2) → σ) :
    physicalRegularTwoSlotCopy (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural a b *
        F.sortProjection w =
      F.sortProjection (Fin.snoc (Fin.snoc w (w a)) (w b) : Fin (n + 4) → σ) *
        physicalRegularTwoSlotCopy (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural a b := by
  unfold physicalRegularTwoSlotCopy
  rw [Matrix.mul_assoc, F.slotCopy_sortProjection b w, ← Matrix.mul_assoc,
    F.appendWireMatrix_sortProjection _ w _ (w b) (F.slotCopy_sortProjection a w), Matrix.mul_assoc]

/-- **A sort projection is the product of the sort projections of the first wires and of the last wires.** -/
theorem sortProjection_splitCable (a w N : ℕ) (h : a + w = N) (v : Fin N → σ) :
    F.sortProjection v =
      (F.sortProjection (splitCable a w N h v).1 ⊗ₖ F.sortProjection (splitCable a w N h v).2).submatrix
        (splitCable a w N h) (splitCable a w N h) := by
  ext y y'
  simp only [sortProjection, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
  have sorts : (∀ i, (y i).1 = v i) ↔
      (∀ i, ((splitCable a w N h y).1 i).1 = (splitCable a w N h v).1 i) ∧
        ∀ j, ((splitCable a w N h y).2 j).1 = (splitCable a w N h v).2 j := by
    constructor
    · intro hy
      exact ⟨fun i => hy _, fun j => hy _⟩
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k.val < a
      · exact h1 ⟨k, hk⟩
      · have hj : k = ⟨a + (k.val - a), by omega⟩ := Fin.ext (by simp only; omega)
        rw [hj]
        exact h2 ⟨k.val - a, by omega⟩
  by_cases e : y = y'
  · subst e
    by_cases hy : ∀ i, (y i).1 = v i
    · have := sorts.mp hy
      simp [hy, this.1, this.2]
    · have hn : ¬ ((∀ i, ((splitCable a w N h y).1 i).1 = (splitCable a w N h v).1 i) ∧
          ∀ j, ((splitCable a w N h y).2 j).1 = (splitCable a w N h v).2 j) := fun hc => hy (sorts.mpr hc)
      rw [not_and_or] at hn
      rcases hn with h1 | h1 <;> simp [hy, h1]
  · have e' : ¬ ((splitCable a w N h y).1 = (splitCable a w N h y').1 ∧
        (splitCable a w N h y).2 = (splitCable a w N h y').2) :=
      fun hc => e ((splitCable a w N h).injective (Prod.ext hc.1 hc.2))
    rw [not_and_or] at e'
    rcases e' with e1 | e1 <;> simp [e, e1]

/-- **The copy of the slots `a`, `b` beside spectator wires carries the sorts**: the old wires and the spectators
keep their sorts, and the two new wires carry the sorts of `a` and `b`. -/
theorem pairStep_sortProjection {n : ℕ} (w : ℕ) (a b : Fin (n + 2)) (v : Fin (n + w + 2) → σ) :
    pairStep (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural w a b * F.sortProjection v =
      F.sortProjection ((splitCable (n + 4) w (n + w + 4) (by omega)).symm
          (Fin.snoc (Fin.snoc (splitCable (n + 2) w (n + w + 2) (by omega) v).1
              ((splitCable (n + 2) w (n + w + 2) (by omega) v).1 a))
            ((splitCable (n + 2) w (n + w + 2) (by omega) v).1 b),
          (splitCable (n + 2) w (n + w + 2) (by omega) v).2)) *
        pairStep (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural w a b := by
  rw [F.sortProjection_splitCable (n + 2) w (n + w + 2) (by omega) v,
    F.sortProjection_splitCable (n + 4) w (n + w + 4) (by omega), Equiv.apply_symm_apply]
  unfold pairStep withSpectators
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, F.twoSlotCopy_sortProjection a b, Matrix.mul_one, Matrix.one_mul]

end CodeFamily

end SymPlGH.Evaluation.Frames
