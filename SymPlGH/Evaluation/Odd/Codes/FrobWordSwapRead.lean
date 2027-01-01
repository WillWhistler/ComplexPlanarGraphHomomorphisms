module

public import SymPlGH.Evaluation.Odd.Codes.FrobWordSwap
public import SymPlGH.Evaluation.Odd.Structure.RightMulCompress

/-!
# The crossing of two words in coordinates (Section 13)

Section 13.

In coordinates the crossing of two words is the exchange of the two parts of a point (`read_wordSwap`,
`wordSwapRead_apply`). A diagram reading as a bijection of the points is multiplicative for the slotwise products
(`wordMul_of_read`, the products reading as COPY); a multiplicative diagram carries the right multiplications
(`rightMulM_of_mul`) and the right actions through the cables of a carrier (`cable_rightMulM_of_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_trans)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)

/-- The reading of the crossing of two words: the composite of the moves of its letters. -/
def wordSwapRead (w : List σ) : ∀ v : List σ, wordOf C.X (w ++ v) ≃ wordOf C.X (v ++ w)
  | [] => Equiv.cast (congrArg (wordOf C.X) (List.append_nil w))
  | c :: v => (Equiv.cast (congrArg (wordOf C.X) (List.append_assoc w [c] v).symm)).trans
      (((wordAppend C.X (w ++ [c]) v).trans (((moveBackEnd C.X c w).prodCongr (Equiv.refl _)).trans
        (wordAppend C.X (c :: w) v).symm)).trans
      ((wordAppend C.X [c] (w ++ v)).trans (((Equiv.refl _).prodCongr (wordSwapRead w v)).trans
        (wordAppend C.X [c] (v ++ w)).symm)))

/-- **The crossing of two words reads as the composite of the moves of its letters.** -/
theorem read_wordSwap (w : List σ) : ∀ v : List σ,
    C.read (w ++ v) (v ++ w) (F.wordSwap w v) = ofEquiv (wordSwapRead C w v)
  | [] => by
    show C.read (w ++ []) w (eqToHom (congrArg Diag.mk (List.append_nil w))) = _
    rw [C.read_eqToHom (List.append_nil w)]
    rfl
  | c :: v => by
    show C.read (w ++ c :: v) (c :: (v ++ w)) (eqToHom (congrArg Diag.mk (List.append_assoc w [c] v).symm) ≫
      ((F.crossBackEnd c w ⊗ₘ 𝟙 (⟨v⟩ : F.Diag)) ≫ F.onRest c (F.wordSwap w v))) = _
    rw [C.read_comp, C.read_comp]
    show C.read (c :: (w ++ v)) (c :: (v ++ w)) (F.onRest c (F.wordSwap w v)) *
        C.read ((w ++ [c]) ++ v) (c :: (w ++ v)) (F.crossBackEnd c w ⊗ₘ 𝟙 (⟨v⟩ : F.Diag)) *
        C.read (w ++ c :: v) ((w ++ [c]) ++ v) (eqToHom (congrArg Diag.mk (List.append_assoc w [c] v).symm)) = _
    rw [C.read_onRest, read_wordSwap w v, wordKron_one_ofEquiv,
      C.read_eqToHom (u := w ++ c :: v) (u' := w ++ [c] ++ v) (List.append_assoc w [c] v).symm]
    rw [show C.read ((w ++ [c]) ++ v) (c :: (w ++ v)) (F.crossBackEnd c w ⊗ₘ 𝟙 (⟨v⟩ : F.Diag)) =
      wordKron (C.read (w ++ [c]) (c :: w) (F.crossBackEnd c w)) (C.read v v (𝟙 _)) from
        C.read_kron (v := w ++ [c]) (w := c :: w) (v' := v) (w' := v) (F.crossBackEnd c w) (𝟙 _),
      C.read_id, C.read_crossBackEnd, wordKron_ofEquiv_one, ofEquiv_trans, ofEquiv_trans]
    rfl

/-- **In coordinates the crossing of two words exchanges the two parts of a point.** -/
theorem wordSwapRead_apply (w : List σ) : ∀ (v : List σ) (x : wordOf C.X w) (y : wordOf C.X v),
    wordSwapRead C w v ((wordAppend C.X w v).symm (x, y)) = (wordAppend C.X v w).symm (y, x)
  | [], x, y => by
    show Equiv.cast _ _ = _
    rw [equivCast_nil, ← wordAppend_nil, Equiv.apply_symm_apply]
    rfl
  | c :: v, x, ⟨yc, yv⟩ => by
    have h2 : wordAppend C.X (w ++ [c]) v ((wordAssoc C.X w [c] v).symm
        ((wordAppend C.X w (c :: v)).symm (x, (yc, yv)))) = ((wordAppend C.X w [c]).symm (x, (yc, ())), yv) := by
      set Q' := (wordAssoc C.X w [c] v).symm ((wordAppend C.X w (c :: v)).symm (x, (yc, yv)))
      obtain ⟨h1a, h1b, h1c⟩ := wordAppend_assoc C.X w [c] v Q'
      have hA : wordAppend C.X w ([c] ++ v) (wordAssoc C.X w [c] v Q') = (x, (yc, yv)) := by
        simp only [Q', Equiv.apply_symm_apply]
        exact Equiv.apply_symm_apply (wordAppend C.X w (c :: v)) (x, (yc, yv))
      rw [hA] at h1a h1b h1c
      refine Prod.ext ?_ h1c
      apply (wordAppend C.X w [c]).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext h1a h1b
    simp only [wordSwapRead, Equiv.trans_apply]
    rw [equivCast_assoc_symm, h2]
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl, id]
    rw [moveBackEnd_apply, Equiv.apply_symm_apply]
    show (wordAppend C.X [c] (v ++ w)).symm ((wordOne C.X c (yc, ()), ()), wordSwapRead C w v
      ((wordAppend C.X w v).symm (x, yv))) = _
    rw [wordSwapRead_apply w v x yv]
    rfl


/-! ### Multiplicative diagrams -/

section Mul

variable {u v : List σ}

/-- **A diagram reading in coordinates as a bijection of the points is multiplicative for the slotwise products.** -/
theorem wordMul_of_read (C : F.Coords) (D : (⟨u⟩ : F.Diag) ⟶ ⟨v⟩) (e : wordOf C.X u ≃ wordOf C.X v)
    (hD : C.read u v D = ofEquiv e) : (D ⊗ₘ D) ≫ F.wordMul v = F.wordMul u ≫ D := by
  apply C.read_injective
  rw [C.read_comp, C.read_comp]
  show C.read (v ++ v) v (F.wordMul v) * C.read (u ++ u) (v ++ v) (D ⊗ₘ D) =
    C.read u v D * C.read (u ++ u) u (F.wordMul u)
  rw [C.read_kron, Coords.read_wordMul, Coords.read_wordMul, hD]
  ext y xx
  rw [Matrix.mul_apply, Matrix.mul_apply, ← (wordAppend C.X v v).symm.sum_comp, Fintype.sum_prod_type]
  simp only [submatrix_apply, Equiv.apply_symm_apply, id, kroneckerMap_apply,
    SymPlGH.OrderedCoordinateMatrix.ofEquiv_apply, copyProduct]
  rw [Finset.sum_eq_single y, Finset.sum_eq_single y,
    Finset.sum_eq_single (e.symm y)]
  · simp only [Equiv.apply_symm_apply, and_self, ↓reduceIte, one_mul]
    by_cases h1 : y = e (wordAppend C.X u u xx).1 <;>
      by_cases h2 : y = e (wordAppend C.X u u xx).2 <;>
      simp [h1, h2, Equiv.symm_apply_eq, eq_comm]
  · intro z _ hz
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun e => hz (by rw [e, Equiv.symm_apply_apply])), zero_mul]
  · intro hh
    exact absurd (Finset.mem_univ _) hh
  · intro z _ hz
    simp [hz]
  · intro hh
    exact absurd (Finset.mem_univ _) hh
  · intro z _ hz
    simp only [mul_ite, mul_one, mul_zero]
    simp
    intro _ h'
    exact absurd h' hz
  · intro hh
    exact absurd (Finset.mem_univ _) hh


variable (D : (⟨u⟩ : F.Diag) ⟶ ⟨v⟩) (hm : (D ⊗ₘ D) ≫ F.wordMul v = F.wordMul u ≫ D)
include hm

/-- **A multiplicative diagram**, on the pairs of points. -/
theorem wordPairMul_mul_of_mul :
    wordPairMul (mat (F.wordMul v)) * (mat (D) ⊗ₖ mat (D)) =
      mat (D) * wordPairMul (mat (F.wordMul u)) := by
  have e := congrArg mat (hm)
  rw [mat_comp, mat_comp] at e
  ext z ⟨x, y⟩
  have ez := congrFun (congrFun e z) ((wordAppend (fun s => (F.code s).H) u u).symm (x, y))
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, wordPairMul, submatrix_apply, id] at ez ⊢
  refine Eq.trans ?_ ez
  refine Fintype.sum_equiv (wordAppend (fun s => (F.code s).H) v v).symm _ _ fun pq => ?_
  show _ = mat (F.wordMul v) z ((wordAppend (fun s => (F.code s).H) v v).symm pq) *
    wordKron (mat (D)) (mat (D))
      ((wordAppend (fun s => (F.code s).H) v v).symm pq) ((wordAppend (fun s => (F.code s).H) u u).symm (x, y))
  unfold wordKron
  rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply]

/-- **A multiplicative diagram carries the right multiplications**: `R_(D x) D = D R_x`. -/
theorem rightMulM_of_mul (x : F.word u → ℂ) :
    rightMulM (wordPairMul (mat (F.wordMul v))) (mat (D) *ᵥ x) * mat (D) =
      mat (D) * rightMulM (wordPairMul (mat (F.wordMul u))) x := by
  rw [rightMulM_eq_mul, rightMulM_eq_mul, Matrix.mul_assoc, insertRight_mul, ← kronecker_mul_insertRight,
    ← Matrix.mul_assoc, wordPairMul_mul_of_mul D hm, Matrix.mul_assoc]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The right action through the cable of a word, at the image of a multiplicative diagram**: the right action of
`D x` through the cable of `v`, after `D`, is `D` after the right action of `x` through the cable of `u`. -/
theorem cable_rightMulM_of_mul (W : F.Carrier Y) (x : F.word u → ℂ) :
    (W.cable v)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (wordPairMul (mat (F.wordMul v)))
        (mat (D) *ᵥ x)) * W.cable v * (mat (D) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (mat (D) ⊗ₖ (1 : Matrix Y Y ℂ)) * ((W.cable u)ᴴ *
        ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (wordPairMul (mat (F.wordMul u))) x) * W.cable u) := by
  set P := mat (D)
  have hn : W.cable v * (P ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ P) * W.cable u :=
    W.cable_natural (mat_isDiagram (D))
  have hb : (W.cable v)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ P) = (P ⊗ₖ (1 : Matrix Y Y ℂ)) * (W.cable u)ᴴ := by
    calc (W.cable v)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ P)
        = (W.cable v)ᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ P) * W.cable u) * (W.cable u)ᴴ := by
          simp only [Matrix.mul_assoc, (W.cable_unitary u).2, Matrix.mul_one]
      _ = (P ⊗ₖ (1 : Matrix Y Y ℂ)) * (W.cable u)ᴴ := by
          rw [← hn, ← Matrix.mul_assoc, (W.cable_unitary v).1, Matrix.one_mul]
  have hr := rightMulM_of_mul D hm x
  have k : ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (wordPairMul (mat (F.wordMul v))) (P *ᵥ x)) *
      ((1 : Matrix Y Y ℂ) ⊗ₖ P) = ((1 : Matrix Y Y ℂ) ⊗ₖ P) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (wordPairMul (mat (F.wordMul u))) x) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, hr]
  rw [Matrix.mul_assoc _ (W.cable v), hn, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ ((1 : Matrix Y Y ℂ) ⊗ₖ P), k,
    ← Matrix.mul_assoc, hb]
  simp only [Matrix.mul_assoc]


end Mul

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
