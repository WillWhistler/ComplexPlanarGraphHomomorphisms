module

public import SymPlGH.Evaluation.Odd.Codes.FrobSlotAction

/-!
# The resolution of the doubled frame by the slot permutations

Lemma 13.27 (`π_g = m(I ⊗ α_g)` resolves `E = K ⊗ K`: `π_g π_h^* = [g = h] I`, `∑_g π_g^* π_g = I`).

The regular points of the frame word are the bijections of its places with the points that keep the sorts; the slot
permutations act on them freely and transitively. The product of the regular frame reads the two inputs at one regular
point. So the product of the frame with a copy of the frame exchanged by a slot permutation vanishes off the identity
(`Coords.slotOrth`); the frame and its copy exchanged by every slot permutation are complete in the doubled frame
(`Coords.slotComplete`). On the frame code these are `Coords.m_mul_kronecker_exchMat_mul` and
`Coords.sum_kronecker_exchMat_complete`; in the coordinates of a resolution they are the laws of `π_g`
(`FrameResolution.pi_mul_conjTranspose_pi`, `FrameResolution.sum_conjTranspose_pi_mul_pi`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.Record.Direct (copyProduct unitColumn)
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open scoped Matrix Kronecker

/-- COPY followed by the adjoint of COPY reads a map of pairs at the doubled points. -/
theorem mul_conjTranspose_copyProduct {Y Z : Type} [Fintype Y] [DecidableEq Y] (M : Matrix Z (Y × Y) ℂ) :
    M * (copyProduct Y)ᴴ = Matrix.of fun z y => M z (y, y) := by
  ext z y
  rw [Matrix.mul_apply, Finset.sum_eq_single (y, y)]
  · simp [copyProduct]
  · rintro ⟨a, b⟩ _ hab
    have : ¬(a = y ∧ b = y) := fun h => hab (by rw [h.1, h.2])
    simp [copyProduct, this]
  · simp

/-- **COPY, two maps of the inputs and the adjoint of COPY**: the product of the two maps entry by entry. -/
theorem copyProduct_mul_kronecker_mul_conjTranspose {Y : Type} [Fintype Y] [DecidableEq Y] (A B : Matrix Y Y ℂ) :
    copyProduct Y * (A ⊗ₖ B) * (copyProduct Y)ᴴ = Matrix.of fun y y' => A y y' * B y y' := by
  rw [copyProduct_mul_kronecker, mul_conjTranspose_copyProduct]
  rfl

section WordPairs

variable {σ : Type} {X : σ → Type} [∀ s, Fintype (X s)] {w : List σ}

/-- The product of two pair multiplication forms with an adjoint is `a bᴴ`. -/
theorem wordPairMul_mul_conjTranspose_wordPairMul (a b : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ) :
    wordPairMul a * (wordPairMul b)ᴴ = a * bᴴ := by
  rw [wordPairMul, wordPairMul, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]

/-- A product on the pairs of points between two maps of the pairs, read on the appended word. -/
theorem kronecker_conjTranspose_mul_wordPairMul [∀ s, DecidableEq (X s)] (A B : Matrix (wordOf X w) (wordOf X w) ℂ)
    (hA : Aᴴ = A) (m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ) :
    (A ⊗ₖ B)ᴴ * (wordPairMul m)ᴴ * wordPairMul m * (A ⊗ₖ B) =
      (wordKron A Bᴴ * mᴴ * m * wordKron A B).submatrix (wordAppend X w w).symm (wordAppend X w w).symm := by
  rw [Matrix.conjTranspose_kronecker, hA, kronecker_eq_wordKron A Bᴴ, kronecker_eq_wordKron A B,
    Matrix.mul_assoc _ (wordPairMul m)ᴴ, conjTranspose_wordPairMul_mul, submatrix_mul_equiv, submatrix_mul_equiv,
    ← Matrix.mul_assoc (wordKron A Bᴴ) mᴴ m]

end WordPairs

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)

namespace Coords

/-- **The product of the regular frame with a copy moved by a permutation of the points**, back to the frame, reads as
the indicator of the regular points the permutation fixes. -/
theorem read_orth {w : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w⟩) (e : wordOf C.X w ≃ wordOf C.X w)
    (hf : C.read w w f = ofEquiv e) :
    C.read w w ((Diag.monoidalDagger F).adjoint (F.wordMul w ≫ F.injProj w) ≫
      (F.injProj w ⊗ₘ (f ≫ F.injProj w)) ≫ F.wordMul w ≫ F.injProj w) =
      dInd fun y => Regular C.X w y ∧ e y = y := by
  rw [C.read_comp, C.read_comp]
  show C.read (w ++ w) w (F.wordMul w ≫ F.injProj w) *
      C.read (w ++ w) (w ++ w) (F.injProj w ⊗ₘ (f ≫ F.injProj w)) *
      C.read w (w ++ w) ((Diag.monoidalDagger F).adjoint (F.wordMul w ≫ F.injProj w)) = _
  rw [C.read_kron, C.read_adjoint, read_regMul, C.read_comp, hf, read_injProj, submatrix_mul_equiv,
    conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id, Matrix.conjTranspose_mul, dInd_conjTranspose]
  have had := copyProduct_mul_kronecker_mul_conjTranspose (dInd (Regular C.X w)) (dInd (Regular C.X w) * ofEquiv e)
  calc dInd (Regular C.X w) * copyProduct (wordOf C.X w) *
        (dInd (Regular C.X w) ⊗ₖ (dInd (Regular C.X w) * ofEquiv e)) *
        ((copyProduct (wordOf C.X w))ᴴ * dInd (Regular C.X w))
      = dInd (Regular C.X w) * (copyProduct (wordOf C.X w) *
        (dInd (Regular C.X w) ⊗ₖ (dInd (Regular C.X w) * ofEquiv e)) * (copyProduct (wordOf C.X w))ᴴ) *
        dInd (Regular C.X w) := by simp only [Matrix.mul_assoc]
    _ = dInd fun y => Regular C.X w y ∧ e y = y := by
      have hH : (of fun y y' => dInd (Regular C.X w) y y' * (dInd (Regular C.X w) * ofEquiv e) y y') =
          dInd fun y => Regular C.X w y ∧ e y = y := by
        ext y y'
        rw [of_apply, diagonal_mul, ofEquiv_apply]
        by_cases hy : y = y'
        · subst hy
          by_cases hr : Regular C.X w y
          · by_cases he : e y = y
            · simp [hr, he]
            · have he' : ¬y = e y := fun h => he h.symm
              simp [hr, he, he']
          · simp [hr]
        · simp [hy]
      rw [had, hH, dInd_mul_dInd, dInd_mul_dInd]
      exact dInd_congr fun y => ⟨fun h => h.1.2, fun h => ⟨⟨h.1, h⟩, h.1⟩⟩

/-- **The product of the frame with a copy exchanged by a slot permutation** vanishes off the identity, and is the
regular projection at the identity Lemma 13.27. -/
theorem slotOrth (c : C.SlotPerm) :
    (Diag.monoidalDagger F).adjoint (F.wordMul C.frameWord ≫ F.injProj C.frameWord) ≫
      (F.injProj C.frameWord ⊗ₘ (slotExch C c ≫ F.injProj C.frameWord)) ≫ F.wordMul C.frameWord ≫
        F.injProj C.frameWord = if c = 1 then F.injProj C.frameWord else 0 :=
  C.read_injective _ _ ((C.read_orth _ _ (C.read_slotExch c)).trans (by
    by_cases hc : c = 1
    · subst hc
      simp only [↓reduceIte]
      rw [read_injProj, slotEquiv_one]
      exact dInd_congr fun y => ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
    · simp only [hc, ↓reduceIte]
      rw [map_zero, ← dInd_false]
      exact dInd_congr fun y => ⟨fun h => hc (C.eq_one_of_slotEquiv_eq h.1 h.2), fun h => h.elim⟩))

/-- **The product of the frame with a copy exchanged by a slot permutation**, on the frame code: zero off the identity,
the projection of the frame at the identity. -/
theorem m_mul_kronecker_exchMat_mul (c : C.SlotPerm) :
    C.frameCode.m * (C.frameCode.P ⊗ₖ (C.frameCode.P * C.exchMat c)) * C.frameCode.mᴴ =
      if c = 1 then C.frameCode.P else 0 := by
  have e := congrArg mat (C.slotOrth c)
  rw [apply_ite mat] at e
  show wordPairMul (mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord)) *
      (mat (F.injProj C.frameWord) ⊗ₖ (mat (F.injProj C.frameWord) * mat (slotExch C c))) *
      (wordPairMul (mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord)))ᴴ =
    if c = 1 then mat (F.injProj C.frameWord) else 0
  rw [wordPairMul_mul_kronecker, wordPairMul_mul_conjTranspose_wordPairMul]
  exact e

/-- **A doubled point is counted once by the slot permutations**: for a regular first point, the slot permutations
carrying the second point to it are one if the second point is regular, none otherwise. -/
theorem sum_slotEquiv_eq {a : wordOf C.X C.frameWord} (ha : Regular C.X C.frameWord a) (b : wordOf C.X C.frameWord) :
    (∑ c : C.SlotPerm, if C.slotEquiv c b = a then (1 : ℂ) else 0) = if Regular C.X C.frameWord b then 1 else 0 := by
  by_cases hb : Regular C.X C.frameWord b
  · obtain ⟨c₀, hc₀⟩ := C.exists_slotEquiv_eq hb ha
    rw [Finset.sum_eq_single c₀]
    · simp [hc₀, hb]
    · intro c _ hc
      have hne : C.slotEquiv c b ≠ a := fun h => hc (by
        have h1 : C.slotEquiv (c₀⁻¹ * c) b = b := by
          rw [slotEquiv_mul, Equiv.trans_apply, h, ← hc₀, ← Equiv.trans_apply, ← slotEquiv_mul, inv_mul_cancel,
            slotEquiv_one, Equiv.refl_apply]
        have := C.eq_one_of_slotEquiv_eq hb h1
        rw [inv_mul_eq_one] at this
        exact this.symm)
      simp [hne]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hb]
    · intro c _
      have hne : C.slotEquiv c b ≠ a := fun h => hb ((regular_permEquiv C.X _ _ _ _ b).mp (h ▸ ha))
      simp [hne]

/-- COPY with its second input exchanged by a slot permutation, then the regular projection. -/
theorem dInd_copy_exch (c : C.SlotPerm) :
    dInd (Regular C.X C.frameWord) * copyProduct (wordOf C.X C.frameWord) *
        ((1 : Matrix (wordOf C.X C.frameWord) (wordOf C.X C.frameWord) ℂ) ⊗ₖ ofEquiv (C.slotEquiv c)) =
      Matrix.of fun z ab => if Regular C.X C.frameWord z ∧ ab.1 = z ∧ z = C.slotEquiv c ab.2 then 1 else 0 := by
  rw [Matrix.mul_assoc, copyProduct_mul_kronecker]
  ext z ⟨u, v⟩
  simp only [diagonal_mul, of_apply, Matrix.one_apply, ofEquiv_apply]
  by_cases h2 : z = u
  · subst h2
    by_cases h1 : Regular C.X C.frameWord z <;> by_cases h3 : z = C.slotEquiv c v <;> simp [h1, h3]
  · have h2' : ¬u = z := fun h => h2 h.symm
    simp [h2, h2']

/-- **The literal completeness of the exchanged copies**: summed over the slot permutations, COPY with its second input
exchanged, the regular projection, and back, is the regular projection of both inputs. -/
theorem sum_exch_copy :
    ∑ c : C.SlotPerm, (dInd (Regular C.X C.frameWord) * copyProduct (wordOf C.X C.frameWord) *
        ((1 : Matrix (wordOf C.X C.frameWord) (wordOf C.X C.frameWord) ℂ) ⊗ₖ ofEquiv (C.slotEquiv c)))ᴴ *
      (dInd (Regular C.X C.frameWord) * copyProduct (wordOf C.X C.frameWord) *
        ((1 : Matrix (wordOf C.X C.frameWord) (wordOf C.X C.frameWord) ℂ) ⊗ₖ ofEquiv (C.slotEquiv c))) =
      dInd (Regular C.X C.frameWord) ⊗ₖ dInd (Regular C.X C.frameWord) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [dInd_copy_exch, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply]
  have hz : ∀ c : C.SlotPerm, (∑ z : wordOf C.X C.frameWord,
      star (if Regular C.X C.frameWord z ∧ a = z ∧ z = C.slotEquiv c b then (1 : ℂ) else 0) *
        (if Regular C.X C.frameWord z ∧ a' = z ∧ z = C.slotEquiv c b' then 1 else 0)) =
      if Regular C.X C.frameWord a ∧ a' = a ∧ b' = b ∧ C.slotEquiv c b = a then 1 else 0 := by
    intro c
    rw [Finset.sum_eq_single a]
    · rw [apply_ite star, star_one, star_zero, ite_zero_mul_ite_zero, mul_one]
      split_ifs with h h' h' <;> try rfl
      · exact absurd ⟨h.1.1, h.2.2.1, (C.slotEquiv c).injective (h.2.2.2.symm.trans h.1.2.2), h.1.2.2.symm⟩ h'
      · obtain ⟨h1, h2, h3, h4⟩ := h'
        subst h2 h3
        exact absurd ⟨⟨h1, rfl, h4.symm⟩, h1, rfl, h4.symm⟩ h
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  simp only [hz]
  by_cases ha : Regular C.X C.frameWord a
  · by_cases haa : a' = a
    · by_cases hbb : b' = b
      · have hs := C.sum_slotEquiv_eq ha b
        rw [haa, hbb]
        simp only [ha, true_and] at hs ⊢
        rw [hs, kronecker_apply]
        simp [dInd, ha]
      · simp [hbb, dInd, diagonal_apply, Ne.symm hbb]
    · simp [haa, dInd, diagonal_apply, Ne.symm haa]
  · simp [ha, dInd, diagonal_apply]

/-- **The frame and a copy moved by a permutation of the points, into the frame and back**, read as COPY with the
second input moved, the regular projection, and back. -/
theorem read_complete_term {w : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w⟩) (e : wordOf C.X w ≃ wordOf C.X w)
    (hf : C.read w w f = ofEquiv e) :
    C.read (w ++ w) (w ++ w) ((F.injProj w ⊗ₘ f) ≫ (F.wordMul w ≫ F.injProj w) ≫
        (Diag.monoidalDagger F).adjoint (F.wordMul w ≫ F.injProj w) ≫
          (F.injProj w ⊗ₘ (Diag.monoidalDagger F).adjoint f)) =
      ((dInd (Regular C.X w) * copyProduct (wordOf C.X w) *
          ((1 : Matrix (wordOf C.X w) (wordOf C.X w) ℂ) ⊗ₖ ofEquiv e))ᴴ *
        (dInd (Regular C.X w) * copyProduct (wordOf C.X w) *
          ((1 : Matrix (wordOf C.X w) (wordOf C.X w) ℂ) ⊗ₖ ofEquiv e))).submatrix
        (wordAppend C.X w w) (wordAppend C.X w w) := by
  rw [C.read_comp, C.read_comp, C.read_comp]
  show C.read (w ++ w) (w ++ w) (F.injProj w ⊗ₘ (Diag.monoidalDagger F).adjoint f) *
      C.read w (w ++ w) ((Diag.monoidalDagger F).adjoint (F.wordMul w ≫ F.injProj w)) *
      C.read (w ++ w) w (F.wordMul w ≫ F.injProj w) * C.read (w ++ w) (w ++ w) (F.injProj w ⊗ₘ f) = _
  rw [C.read_kron, C.read_kron, C.read_adjoint, C.read_adjoint, read_regMul, hf, read_injProj,
    Matrix.mul_assoc _ _ ((dInd (Regular C.X w) * copyProduct (wordOf C.X w)).submatrix id (wordAppend C.X w w)),
    submatrix_conjTranspose_mul, submatrix_mul_equiv, submatrix_mul_equiv]
  have hG : dInd (Regular C.X w) * copyProduct (wordOf C.X w) * (dInd (Regular C.X w) ⊗ₖ ofEquiv e) =
      dInd (Regular C.X w) * copyProduct (wordOf C.X w) *
        ((1 : Matrix (wordOf C.X w) (wordOf C.X w) ℂ) ⊗ₖ ofEquiv e) := by
    rw [show dInd (Regular C.X w) ⊗ₖ ofEquiv e =
        (dInd (Regular C.X w) ⊗ₖ (1 : Matrix (wordOf C.X w) (wordOf C.X w) ℂ)) *
          ((1 : Matrix (wordOf C.X w) (wordOf C.X w) ℂ) ⊗ₖ ofEquiv e) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      ← Matrix.mul_assoc, Matrix.mul_assoc (dInd (Regular C.X w)), copyProduct_mul_dInd_kronecker_one,
      ← Matrix.mul_assoc, dInd_idem]
  congr 1
  rw [← hG]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, dInd_conjTranspose, Matrix.mul_assoc]

/-- The regular projection of both inputs reads as the indicator of the pairs of regular points. -/
theorem read_injProj_kron (w : List σ) :
    C.read (w ++ w) (w ++ w) (F.injProj w ⊗ₘ F.injProj w) =
      (dInd (Regular C.X w) ⊗ₖ dInd (Regular C.X w)).submatrix (wordAppend C.X w w) (wordAppend C.X w w) := by
  rw [C.read_kron, read_injProj]

/-- **The frame and its copies exchanged by all the slot permutations are complete in the doubled frame**
(Lemma 13.27). -/
theorem slotComplete :
    ∑ c : C.SlotPerm, (F.injProj C.frameWord ⊗ₘ slotExch C c) ≫ (F.wordMul C.frameWord ≫ F.injProj C.frameWord) ≫
      (Diag.monoidalDagger F).adjoint (F.wordMul C.frameWord ≫ F.injProj C.frameWord) ≫
        (F.injProj C.frameWord ⊗ₘ (Diag.monoidalDagger F).adjoint (slotExch C c)) =
      F.injProj C.frameWord ⊗ₘ F.injProj C.frameWord :=
  C.read_injective _ _ (by
    rw [map_sum]
    refine (Finset.sum_congr rfl fun c _ => C.read_complete_term _ _ (C.read_slotExch c)).trans ?_
    rw [sum_submatrix, C.sum_exch_copy]
    exact (C.read_injProj_kron C.frameWord).symm)

/-- **The frame and its copies exchanged by all the slot permutations are complete in the doubled frame**, on the
frame code. -/
theorem sum_kronecker_exchMat_complete :
    ∑ c : C.SlotPerm, (C.frameCode.P ⊗ₖ C.exchMat c)ᴴ * C.frameCode.mᴴ * C.frameCode.m *
      (C.frameCode.P ⊗ₖ C.exchMat c) = C.frameCode.P ⊗ₖ C.frameCode.P := by
  have e : ∑ c : C.SlotPerm, wordKron (mat (F.injProj C.frameWord)) ((mat (slotExch C c))ᴴ) *
      (mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord))ᴴ * mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord) *
        wordKron (mat (F.injProj C.frameWord)) (mat (slotExch C c)) =
      wordKron (mat (F.injProj C.frameWord)) (mat (F.injProj C.frameWord)) := by
    have e0 := congrArg mat C.slotComplete
    rw [mat_sum] at e0
    exact e0
  have hP : (mat (F.injProj C.frameWord))ᴴ = mat (F.injProj C.frameWord) := C.frameCode.adj
  show ∑ c : C.SlotPerm, (mat (F.injProj C.frameWord) ⊗ₖ mat (slotExch C c))ᴴ *
      (wordPairMul (mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord)))ᴴ *
        wordPairMul (mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord)) *
          (mat (F.injProj C.frameWord) ⊗ₖ mat (slotExch C c)) =
    mat (F.injProj C.frameWord) ⊗ₖ mat (F.injProj C.frameWord)
  rw [Finset.sum_congr rfl fun c _ => kronecker_conjTranspose_mul_wordPairMul _ (mat (slotExch C c)) hP
    (mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord)), sum_submatrix, e, ← kronecker_eq_wordKron]

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
