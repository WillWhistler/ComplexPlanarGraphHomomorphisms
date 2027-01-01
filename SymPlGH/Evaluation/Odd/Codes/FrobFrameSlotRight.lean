module

public import SymPlGH.Evaluation.Odd.Codes.FrobRightAt
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMergeRight
public import SymPlGH.Core.SuccessivePassageMatrixPlacement

/-!
# The right action of the regular frame through the passage of a carrier, slot by slot (Theorem 13.16 and Lemma 13.19)

Section 13 (the factors are multiplied slotwise, interleaved by the symmetries), Lemma 13.19 (the right
action of the reference on the opening `K ⊗ Y` is `cᴴ (1 ⊗ R) c` through the passage `c`; the passage of the frame
through a carrier is the cable of the carrier over the frame word), Section 15 (the passages through `W` and
`Wᵛ`).

For a family of codes `F`, a carrier `W` of `F` on a finite set `Y`, and the right multiplications `R_x` of the word
algebras (the slotwise products):

* `FrameResolution.openedRight_carrierPass`: the right action of the regular frame on the opening of `W`, in the
  coordinates of a resolution, is the compression of the full right action `(cable)ᴴ (1 ⊗ R_(ι x)) cable` of the
  frame word through the cable of `W` (with `rightMulM_compMul`: `R^c_x = ιᴴ R_(ι x) ι`);
* `cable_rightMulM_permDiag`: a permutation diagram `Π` of the places carries the full right action of `x` through
  the cable of one word to that of `Π x` through the cable of the other (`permDiag_wordMul`: `Π` is multiplicative);
* `cable_rightMulM_append_unitLeft`: on an appended word `u ++ w`, the full right action of a vector carrying the unit
  on the first part and `x` on the second is the right multiplication by the unit on `u` (a code diagram,
  `wordUnitRight`) beside the right action of `x` through the cable of `w` (`wordMul_append_unitLeft`: the unit on the
  first part passes the letters of the second part, so the product is not interleaved there;
  `successiveCablePassage_conj_kronecker`: the right action through a successive passage);
* `FrameChain.cable_rightMulM_oldWord`: on the old word of an outer opening, the right action through the cable of a
  carrier of the extended family extending `V` is the right action of the frame of the opening through the passage
  of the frame through `V`, on the tuples.
* `rightMulM_wordMul`: the right multiplication by a product is the product of the right multiplications in the
  reverse order (`wordMul_assoc`: the slotwise product is associative); `rightMulM_append_parts`: on an appended word,
  the right multiplication by a vector of both parts is that by the vector of the second part beside the unit of the
  first, after that by the vector of the first part beside the unit of the second (`wordMul_append_units`,
  `wordMul_append_unitVecs`: the units on complementary parts multiply to the identity of the word;
  `rightMulM_wordProj_mulVec`: the right multiplication absorbs the identity of the word).

The slotwise product interleaves the letters through the crossings of the codes, so the right multiplication by a
vector of both parts is not the Kronecker product of those of the parts; each factor of `rightMulM_append_parts`
carries the unit on one part, and a permutation diagram (`cable_rightMulM_permDiag`) brings its other part to the
end of the word, where `cable_rightMulM_append_unitLeft` applies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

/-! ### The right action in the coordinates of a resolution -/

namespace FrobCodeFamily.Coords.FrameResolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **Right multiplication in the coordinates of a resolution is the compression of the full right
multiplication**: `R^c_x = ιᴴ R_(ι x) ι`. -/
theorem rightMulM_compMul (x : Fin k → ℂ) :
    rightMulM (C.compMul R.ι) x = R.ιᴴ * rightMulM C.fullMul (R.ι *ᵥ x) * R.ι := by
  rw [compress_rightMulM C.fullMul R.ι R.iso (R.fullMul_mul_one_kronecker_range) (R.ι *ᵥ x),
    Matrix.mulVec_mulVec, R.iso, Matrix.one_mulVec, compMul_eq_fullMul]

/-- **The right action of the regular frame on the opening of a carrier, in the coordinates of a resolution, is the
compression of the full right action through the passage of the frame.** -/
theorem openedRight_carrierPass (W : F.Carrier Y) (T : Matrix (Fin k) (Fin k) ℂ) :
    Fine.openedRight (C.compMul R.ι) (C.compUnit R.ι) (R.carrierPass W) T =
      (R.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((C.framePass W)ᴴ *
        ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM C.fullMul (R.ι *ᵥ fun i => (T * C.compUnit R.ι) i ())) *
          C.framePass W) * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  unfold Fine.openedRight carrierPass
  rw [show Fine.frobRight (C.compMul R.ι) (T * C.compUnit R.ι) =
    rightMulM (C.compMul R.ι) (fun i => (T * C.compUnit R.ι) i ()) from rfl, rightMulM_compMul]
  exact compress_passRight R.ι R.iso (C.framePass W) (R.framePass_range W) _

end FrobCodeFamily.Coords.FrameResolution

/-! ### A successive passage -/

section Successive

variable {Y U V : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

omit [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
/-- The Kronecker product is associative, on the reassociated coordinates. -/
theorem kronecker_assoc_submatrix {A A' B B' C C' : Type} (P : Matrix A A' ℂ) (Q : Matrix B B' ℂ)
    (R : Matrix C C' ℂ) :
    (P ⊗ₖ Q) ⊗ₖ R = (P ⊗ₖ (Q ⊗ₖ R)).submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A' B' C') := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp only [kroneckerMap_apply, submatrix_apply, Equiv.prodAssoc_apply, mul_assoc]

/-- **The right action through a successive passage, at a map of the first part passed by the first passage and a
map of the second part**: the first map beside the right action through the second passage. -/
theorem successiveCablePassage_conj_kronecker (L : Matrix (Y × U) (U × Y) ℂ) (Rt : Matrix (Y × V) (V × Y) ℂ)
    (D : Matrix U U ℂ) (R : Matrix V V ℂ) (hD : Lᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ D) * L = D ⊗ₖ (1 : Matrix Y Y ℂ)) :
    (successiveCablePassage L Rt)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (D ⊗ₖ R)) * successiveCablePassage L Rt =
      (D ⊗ₖ (Rtᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ R) * Rt)).submatrix (Equiv.prodAssoc U V Y)
        (Equiv.prodAssoc U V Y) := by
  rw [successiveCablePassage_adjoint_eq_placements, successiveCablePassage_eq_placements]
  have hM : (1 : Matrix Y Y ℂ) ⊗ₖ (D ⊗ₖ R) =
      (((1 : Matrix Y Y ℂ) ⊗ₖ D) ⊗ₖ R).submatrix (Equiv.prodAssoc Y U V).symm (Equiv.prodAssoc Y U V).symm := by
    rw [kronecker_assoc_submatrix, submatrix_submatrix]
    simp
  have hmid : (Lᴴ ⊗ₖ (1 : Matrix V V ℂ)) * (((1 : Matrix Y Y ℂ) ⊗ₖ D) ⊗ₖ R) * (L ⊗ₖ (1 : Matrix V V ℂ)) =
      (D ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ R := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hD, Matrix.one_mul, Matrix.mul_one]
  have hX : ((D ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ R).submatrix (Equiv.prodAssoc U Y V).symm (Equiv.prodAssoc U Y V).symm =
      D ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ R) := by
    rw [kronecker_assoc_submatrix, submatrix_submatrix]
    simp
  have hend : ((1 : Matrix U U ℂ) ⊗ₖ Rtᴴ) * (D ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ R)) * ((1 : Matrix U U ℂ) ⊗ₖ Rt) =
      D ⊗ₖ (Rtᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ R) * Rt) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hM]
  calc _ = (((1 : Matrix U U ℂ) ⊗ₖ Rtᴴ).submatrix (Equiv.prodAssoc U V Y) id) *
        (((Lᴴ ⊗ₖ (1 : Matrix V V ℂ)) * (((1 : Matrix Y Y ℂ) ⊗ₖ D) ⊗ₖ R) *
          (L ⊗ₖ (1 : Matrix V V ℂ))).submatrix (Equiv.prodAssoc U Y V).symm (Equiv.prodAssoc U Y V).symm) *
        (((1 : Matrix U U ℂ) ⊗ₖ Rt).submatrix id (Equiv.prodAssoc U V Y)) := by
        rw [← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc Y U V).symm, ← submatrix_mul_equiv _ _ _
          (Equiv.prodAssoc Y U V).symm]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hmid, hX, ← hend, ← submatrix_mul_equiv _ _ _ (Equiv.refl _) _,
          ← submatrix_mul_equiv _ _ _ (Equiv.refl _) _]
        simp only [Equiv.coe_refl, submatrix_id_id]

end Successive

/-! ### Permutations of the places -/

namespace FrobCodeFamily

section Perm

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
  (v u : List σ) (π : Fin v.length ≃ Fin u.length) (h : ∀ i, u.get (π i) = v.get i)

/-- **A permutation diagram is multiplicative for the slotwise products.** -/
theorem permDiag_wordMul :
    (F.permDiag v u π h ⊗ₘ F.permDiag v u π h) ≫ F.wordMul v = F.wordMul u ≫ F.permDiag v u π h := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  rw [C.read_comp, C.read_comp]
  show C.read (v ++ v) v (F.wordMul v) * C.read (u ++ u) (v ++ v) (F.permDiag v u π h ⊗ₘ F.permDiag v u π h) =
    C.read u v (F.permDiag v u π h) * C.read (u ++ u) u (F.wordMul u)
  rw [C.read_kron, Coords.read_wordMul, Coords.read_wordMul, Coords.read_permDiag]
  ext y xx
  rw [Matrix.mul_apply, Matrix.mul_apply, ← (wordAppend C.X v v).symm.sum_comp, Fintype.sum_prod_type]
  simp only [submatrix_apply, Equiv.apply_symm_apply, id, kroneckerMap_apply,
    SymPlGH.OrderedCoordinateMatrix.ofEquiv_apply, copyProduct]
  rw [Finset.sum_eq_single y, Finset.sum_eq_single y,
    Finset.sum_eq_single ((permEquiv C.X u v π h).symm y)]
  · simp only [Equiv.apply_symm_apply, and_self, ↓reduceIte, one_mul]
    by_cases h1 : y = permEquiv C.X u v π h (wordAppend C.X u u xx).1 <;>
      by_cases h2 : y = permEquiv C.X u v π h (wordAppend C.X u u xx).2 <;>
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

/-- **A permutation diagram is multiplicative**, on the pairs of points. -/
theorem wordPairMul_mul_permDiag :
    wordPairMul (mat (F.wordMul v)) * (mat (F.permDiag v u π h) ⊗ₖ mat (F.permDiag v u π h)) =
      mat (F.permDiag v u π h) * wordPairMul (mat (F.wordMul u)) := by
  have e := congrArg mat (permDiag_wordMul (F := F) v u π h)
  rw [mat_comp, mat_comp] at e
  ext z ⟨x, y⟩
  have ez := congrFun (congrFun e z) ((wordAppend (fun s => (F.code s).H) u u).symm (x, y))
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, wordPairMul, submatrix_apply, id] at ez ⊢
  refine Eq.trans ?_ ez
  refine Fintype.sum_equiv (wordAppend (fun s => (F.code s).H) v v).symm _ _ fun pq => ?_
  show _ = mat (F.wordMul v) z ((wordAppend (fun s => (F.code s).H) v v).symm pq) *
    wordKron (mat (F.permDiag v u π h)) (mat (F.permDiag v u π h))
      ((wordAppend (fun s => (F.code s).H) v v).symm pq) ((wordAppend (fun s => (F.code s).H) u u).symm (x, y))
  unfold wordKron
  rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply]

/-- **A permutation diagram carries the right multiplications**: `R_(Π x) Π = Π R_x`. -/
theorem rightMulM_permDiag (x : F.word u → ℂ) :
    rightMulM (wordPairMul (mat (F.wordMul v))) (mat (F.permDiag v u π h) *ᵥ x) * mat (F.permDiag v u π h) =
      mat (F.permDiag v u π h) * rightMulM (wordPairMul (mat (F.wordMul u))) x := by
  rw [rightMulM_eq_mul, rightMulM_eq_mul, Matrix.mul_assoc, insertRight_mul, ← kronecker_mul_insertRight,
    ← Matrix.mul_assoc, wordPairMul_mul_permDiag (F := F) v u π h, Matrix.mul_assoc]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The right action through the cable of a word, at the image of a permutation diagram**: the right action of
`Π x` through the cable of `v`, after `Π`, is `Π` after the right action of `x` through the cable of `u`. -/
theorem cable_rightMulM_permDiag (W : F.Carrier Y) (x : F.word u → ℂ) :
    (W.cable v)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (wordPairMul (mat (F.wordMul v)))
        (mat (F.permDiag v u π h) *ᵥ x)) * W.cable v * (mat (F.permDiag v u π h) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (mat (F.permDiag v u π h) ⊗ₖ (1 : Matrix Y Y ℂ)) * ((W.cable u)ᴴ *
        ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (wordPairMul (mat (F.wordMul u))) x) * W.cable u) := by
  set P := mat (F.permDiag v u π h)
  have hn : W.cable v * (P ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ P) * W.cable u :=
    W.cable_natural (mat_isDiagram (F.permDiag v u π h))
  have hb : (W.cable v)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ P) = (P ⊗ₖ (1 : Matrix Y Y ℂ)) * (W.cable u)ᴴ := by
    calc (W.cable v)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ P)
        = (W.cable v)ᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ P) * W.cable u) * (W.cable u)ᴴ := by
          simp only [Matrix.mul_assoc, (W.cable_unitary u).2, Matrix.mul_one]
      _ = (P ⊗ₖ (1 : Matrix Y Y ℂ)) * (W.cable u)ᴴ := by
          rw [← hn, ← Matrix.mul_assoc, (W.cable_unitary v).1, Matrix.one_mul]
  have hr := rightMulM_permDiag (F := F) v u π h x
  have k : ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (wordPairMul (mat (F.wordMul v))) (P *ᵥ x)) *
      ((1 : Matrix Y Y ℂ) ⊗ₖ P) = ((1 : Matrix Y Y ℂ) ⊗ₖ P) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (wordPairMul (mat (F.wordMul u))) x) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, hr]
  rw [Matrix.mul_assoc _ (W.cable v), hn, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ ((1 : Matrix Y Y ℂ) ⊗ₖ P), k,
    ← Matrix.mul_assoc, hb]
  simp only [Matrix.mul_assoc]

end Perm

/-! ### Appended words -/

section Append

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

omit [Fintype σ] [DecidableEq σ] in
/-- The reassociation of the coordinates of a word appended to an appended word, on the parts. -/
theorem wordAssoc_symm_parts {X : σ → Type} (u v w : List σ) (p : wordOf X u) (q : wordOf X v) (r : wordOf X w) :
    wordAssoc X u v w ((wordAppend X (u ++ v) w).symm ((wordAppend X u v).symm (p, q), r)) =
      (wordAppend X u (v ++ w)).symm (p, (wordAppend X v w).symm (q, r)) := by
  obtain ⟨h1, h2, h3⟩ := wordAppend_assoc X u v w ((wordAppend X (u ++ v) w).symm ((wordAppend X u v).symm (p, q), r))
  simp only [Equiv.apply_symm_apply] at h1 h2 h3
  apply (wordAppend X u (v ++ w)).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext h1.symm ?_
  apply (wordAppend X v w).injective
  rw [Equiv.apply_symm_apply]
  exact Prod.ext h2.symm h3.symm

/-- The right multiplication of a word by its unit, as a code diagram. -/
abbrev wordUnitRight (u : List σ) : (⟨u⟩ : F.Diag) ⟶ ⟨u⟩ := F.nilInv u ≫ F.idLeft u (F.wordUnit u) ≫ F.wordMul u

/-- **The slotwise product of an appended word with a second factor carrying the unit on the first part** is the
right multiplication by the unit on the first part beside the slotwise product of the second part. -/
theorem wordMul_append_unitLeft (u w : List σ) :
    F.idLeft (u ++ w) (F.idRight (F.wordUnit u) w) ≫ F.wordMul (u ++ w) =
      F.assocHom u w w ≫ (F.wordUnitRight u ⊗ₘ F.wordMul w) := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  have hU : ∀ a b, C.read [] u (F.wordUnit u) a b = 1 := by
    intro a b; rw [Coords.read_wordUnit]; rfl
  rw [C.read_comp, C.read_comp, C.read_idLeft, C.read_idRight, Coords.read_wordMul]
  erw [Coords.read_assocHom]
  rw [C.read_kron, C.read_comp, C.read_comp, C.read_idLeft, Coords.read_wordMul, Coords.read_nilInv]
  ext z xx
  obtain ⟨⟨z1, z2⟩, rfl⟩ := (wordAppend C.X u w).symm.surjective z
  obtain ⟨⟨y, r⟩, rfl⟩ := (wordAppend C.X (u ++ w) w).symm.surjective xx
  obtain ⟨⟨p, q⟩, rfl⟩ := (wordAppend C.X u w).symm.surjective y
  rw [Coords.read_wordMul, Matrix.mul_apply, Matrix.mul_apply, ← (wordAppend C.X (u ++ w) (u ++ w)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [submatrix_apply, id, Equiv.apply_symm_apply, copyProduct]
  rw [Finset.sum_eq_single ((wordAppend C.X u w).symm (z1, z2)) (fun b _ hb => Finset.sum_eq_zero fun b' _ => by
      simp [hb]) (by simp),
    Finset.sum_eq_single ((wordAppend C.X u w).symm (z1, z2)) (fun b _ hb => by simp [hb]) (by simp)]
  have hA : wordAssoc C.X u w w ((wordAppend C.X (u ++ w) w).symm ((wordAppend C.X u w).symm (p, q), r)) =
      (wordAppend C.X u (w ++ w)).symm (p, (wordAppend C.X w w).symm (q, r)) := by
    obtain ⟨h1, h2, h3⟩ := wordAppend_assoc C.X u w w
      ((wordAppend C.X (u ++ w) w).symm ((wordAppend C.X u w).symm (p, q), r))
    simp only [Equiv.apply_symm_apply] at h1 h2 h3
    apply (wordAppend C.X u (w ++ w)).injective
    rw [Equiv.apply_symm_apply]
    refine Prod.ext h1.symm ?_
    apply (wordAppend C.X w w).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext h2.symm h3.symm
  rw [Finset.sum_eq_single ((wordAppend C.X u (w ++ w)).symm (p, (wordAppend C.X w w).symm (q, r)))]
  · have hR : ∀ a b : wordOf C.X u, (((copyProduct (wordOf C.X u)).submatrix id ⇑(wordAppend C.X u u) :
        Matrix (wordOf C.X u) (wordOf C.X (u ++ u)) ℂ) *
        (wordKron (1 : Matrix (wordOf C.X u) (wordOf C.X u) ℂ) ((C.read [] u) (F.wordUnit u)) :
          Matrix (wordOf C.X (u ++ u)) (wordOf C.X (u ++ [])) ℂ) *
        OrderedCoordinateMatrix.ofEquiv (wordNil C.X u).symm) a b =
          if a = b then 1 else 0 := by
      intro a b
      rw [Matrix.mul_apply, Finset.sum_eq_single ((wordNil C.X u).symm b) (fun t _ ht => by
        rw [OrderedCoordinateMatrix.ofEquiv_apply, ite_eq_right ht, mul_zero]) (by simp),
        OrderedCoordinateMatrix.ofEquiv_apply, ite_eq_left rfl, mul_one, Matrix.mul_apply,
        ← (wordAppend C.X u u).symm.sum_comp, Fintype.sum_prod_type]
      simp only [submatrix_apply, id, Equiv.apply_symm_apply, copyProduct]
      rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun b' _ => by simp [hb]) (by simp),
        Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp), ite_eq_left ⟨rfl, rfl⟩, one_mul]
      simp only [wordKron, submatrix_apply, kroneckerMap_apply, Equiv.apply_symm_apply, hU, mul_one]
      rw [wordAppend_nil, Equiv.apply_symm_apply, Matrix.one_apply]
    rw [ite_eq_left ⟨rfl, rfl⟩, one_mul, Equiv.apply_symm_apply, kroneckerMap_apply, hR]
    erw [OrderedCoordinateMatrix.ofEquiv_apply, hA]
    rw [ite_eq_left rfl, mul_one]
    simp only [wordKron, submatrix_apply, kroneckerMap_apply, Equiv.apply_symm_apply, hU, copyProduct,
      Matrix.one_apply]
    have e0 : ∀ t : wordOf C.X w, (wordAppend C.X [] w t).2 = t := fun _ => rfl
    erw [Equiv.apply_symm_apply]
    simp only [e0, id, one_mul, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases h1 : z1 = p <;> by_cases h2 : z2 = q <;> by_cases h3 : z2 = r <;> simp [h1, h2, h3, eq_comm]
  · intro t _ ht
    rw [OrderedCoordinateMatrix.ofEquiv_apply]
    erw [hA]
    rw [ite_eq_right ht, mul_zero]
  · intro hh
    exact absurd (Finset.mem_univ _) hh


/-- The points of a word read through its parts: the units of the first part beside a vector of the second. -/
theorem rightMulM_append_unitLeft (u w : List σ) (x : F.word w → ℂ) :
    rightMulM (wordPairMul (mat (F.wordMul (u ++ w))))
        (fun p => mat (F.wordUnit u) (wordAppend _ u w p).1 () * x (wordAppend _ u w p).2) =
      (mat (F.wordUnitRight u) ⊗ₖ rightMulM (wordPairMul (mat (F.wordMul w))) x).submatrix
        (wordAppend _ u w) (wordAppend _ u w) := by
  have EP : ∀ z y b, ∑ y', ∑ b', mat (F.wordMul (u ++ w)) z
      ((wordAppend (fun s => (F.code s).H) (u ++ w) (u ++ w)).symm (y', b')) *
        (F.wordProj (u ++ w) y' y * F.wordProj (u ++ w) b' b) =
      mat (F.wordMul (u ++ w)) z ((wordAppend (fun s => (F.code s).H) (u ++ w) (u ++ w)).symm (y, b)) := by
    intro z y b
    have h := congrFun (congrFun (F.mul_wordProj (mat_isDiagram (F.wordMul (u ++ w)))) z)
      ((wordAppend (fun s => (F.code s).H) (u ++ w) (u ++ w)).symm (y, b))
    rw [F.wordProj_append, Matrix.mul_apply, sum_word_append] at h
    simpa only [wordKron, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply] using h
  have EU : ∀ a1', ∑ a1, F.wordProj u a1' a1 * mat (F.wordUnit u) a1 () = mat (F.wordUnit u) a1' () := by
    intro a1'
    have h := congrFun (congrFun (F.wordProj_mul (mat_isDiagram (F.wordUnit u))) a1') ()
    rw [← h]
    rfl
  have PW : ∀ a1' a2' a1 a2, F.wordProj (u ++ w) ((wordAppend (fun s => (F.code s).H) u w).symm (a1', a2'))
      ((wordAppend (fun s => (F.code s).H) u w).symm (a1, a2)) = F.wordProj u a1' a1 * F.wordProj w a2' a2 := by
    intro a1' a2' a1 a2
    rw [F.wordProj_append]
    simp only [wordKron, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply]
  have EK : ∀ z y a2, ∑ y', ∑ a1, ∑ a2', mat (F.wordMul (u ++ w)) z
      ((wordAppend (fun s => (F.code s).H) (u ++ w) (u ++ w)).symm
        (y', (wordAppend (fun s => (F.code s).H) u w).symm (a1, a2'))) *
        (F.wordProj (u ++ w) y' y * (mat (F.wordUnit u) a1 () * F.wordProj w a2' a2)) =
      mat (F.wordUnitRight u) (wordAppend _ u w z).1 (wordAppend _ u w y).1 *
        mat (F.wordMul w) (wordAppend _ u w z).2
          ((wordAppend (fun s => (F.code s).H) w w).symm ((wordAppend _ u w y).2, a2)) := by
    intro z y a2
    have h := congrFun (congrFun (congrArg mat (F.wordMul_append_unitLeft u w)) z)
      ((wordAppend (fun s => (F.code s).H) (u ++ w) w).symm (y, a2))
    obtain ⟨⟨y1, y2⟩, rfl⟩ := (wordAppend (fun s => (F.code s).H) u w).symm.surjective y
    rw [mat_comp, mat_assocHom_comp, Matrix.mul_apply, sum_word_append] at h
    simp only [submatrix_apply, id] at h
    rw [wordAssoc_symm_parts] at h
    refine Eq.trans ?_ (h.trans ?_)
    · refine Finset.sum_congr rfl fun y' _ => ?_
      rw [sum_word_append]
      refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2' _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      show _ = (F.wordProj (u ++ w) ⊗ₖ mat (F.idRight (F.wordUnit u) w))
        (wordAppend _ (u ++ w) (u ++ w) ((wordAppend _ (u ++ w) (u ++ w)).symm
          (y', (wordAppend _ u w).symm (a1, a2'))))
        (wordAppend _ (u ++ w) w ((wordAppend _ (u ++ w) w).symm ((wordAppend _ u w).symm (y1, y2), a2)))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, kroneckerMap_apply]
      congr 1
      show _ = (mat (F.wordUnit u) ⊗ₖ F.wordProj w) (wordAppend _ u w ((wordAppend _ u w).symm (a1, a2'))) ((), a2)
      rw [Equiv.apply_symm_apply, kroneckerMap_apply]
    · show (mat (F.wordUnitRight u) ⊗ₖ mat (F.wordMul w)) (wordAppend _ u w z)
        (wordAppend _ u (w ++ w) ((wordAppend _ u (w ++ w)).symm (y1, (wordAppend _ w w).symm (y2, a2)))) = _
      rw [Equiv.apply_symm_apply, kroneckerMap_apply, Equiv.apply_symm_apply]
  ext z y
  obtain ⟨⟨z1, z2⟩, rfl⟩ := (wordAppend (fun s => (F.code s).H) u w).symm.surjective z
  obtain ⟨⟨y1, y2⟩, rfl⟩ := (wordAppend (fun s => (F.code s).H) u w).symm.surjective y
  have EK' := fun a => EK ((wordAppend (fun s => (F.code s).H) u w).symm (z1, z2))
    ((wordAppend (fun s => (F.code s).H) u w).symm (y1, y2)) a
  simp only [Equiv.apply_symm_apply] at EK'
  simp only [rightMulM, Matrix.of_apply, wordPairMul, submatrix_apply, id, kroneckerMap_apply,
    Equiv.apply_symm_apply]
  rw [Finset.mul_sum]
  conv_rhs => arg 2; ext a; rw [← mul_assoc, ← EK' a]
  rw [sum_word_append]
  conv_lhs => arg 2; ext a1; arg 2; ext a2; rw [← EP]
  conv_lhs => arg 2; ext a1; arg 2; ext a2; arg 1; arg 2; ext y'; rw [sum_word_append]
  simp only [PW]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a1' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a2' _ => ?_
  rw [← EU a1']
  simp only [Equiv.apply_symm_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  ring


/-- **The slotwise product is associative.** -/
theorem wordMul_assoc (w : List σ) :
    F.idRight (F.wordMul w) w ≫ F.wordMul w = F.assocHom w w w ≫ F.idLeft w (F.wordMul w) ≫ F.wordMul w := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  rw [C.read_comp, C.read_comp, C.read_comp, C.read_idRight, C.read_idLeft, Coords.read_wordMul,
    Coords.read_assocHom, OrderedCoordinateMatrix.mul_ofEquiv]
  ext z xx
  obtain ⟨⟨y, c⟩, rfl⟩ := (wordAppend C.X (w ++ w) w).symm.surjective xx
  obtain ⟨⟨a, b⟩, rfl⟩ := (wordAppend C.X w w).symm.surjective y
  rw [submatrix_apply, wordAssoc_symm_parts, Matrix.mul_apply, Matrix.mul_apply,
    ← (wordAppend C.X w w).symm.sum_comp, Fintype.sum_prod_type]
  conv_rhs => rw [← (wordAppend C.X w w).symm.sum_comp, Fintype.sum_prod_type]
  simp only [submatrix_apply, id, Equiv.apply_symm_apply, copyProduct, wordKron, kroneckerMap_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single z (fun t _ ht => Finset.sum_eq_zero fun t' _ => by simp [ht]) (by simp),
    Finset.sum_eq_single z (fun t _ ht => by simp [ht]) (by simp),
    Finset.sum_eq_single z (fun t _ ht => Finset.sum_eq_zero fun t' _ => by simp [ht]) (by simp),
    Finset.sum_eq_single z (fun t _ ht => by simp [ht]) (by simp)]
  by_cases h1 : a = z <;> by_cases h2 : b = z <;> by_cases h3 : c = z <;> simp [h1, h2, h3] <;>
    exact fun h => by simp_all


/-- The associativity of the slotwise product, on the points. -/
theorem wordMul_assoc_apply (w : List σ) (k' k a b : F.word w) :
    ∑ s, mat (F.wordMul w) k' ((wordAppend _ w w).symm (k, s)) * mat (F.wordMul w) s ((wordAppend _ w w).symm (a, b)) =
      ∑ j, mat (F.wordMul w) k' ((wordAppend _ w w).symm (j, b)) *
        mat (F.wordMul w) j ((wordAppend _ w w).symm (k, a)) := by
  have EP : ∀ y c, ∑ y', ∑ c', mat (F.wordMul w) k' ((wordAppend (fun s => (F.code s).H) w w).symm (y', c')) *
      (F.wordProj w y' y * F.wordProj w c' c) =
      mat (F.wordMul w) k' ((wordAppend (fun s => (F.code s).H) w w).symm (y, c)) := by
    intro y c
    have h := congrFun (congrFun (F.mul_wordProj (mat_isDiagram (F.wordMul w))) k')
      ((wordAppend (fun s => (F.code s).H) w w).symm (y, c))
    rw [F.wordProj_append, Matrix.mul_apply, sum_word_append] at h
    simpa only [wordKron, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply] using h
  have PM : ∀ s' (q : F.word (w ++ w)), ∑ s, F.wordProj w s' s * mat (F.wordMul w) s q = mat (F.wordMul w) s' q := by
    intro s' q
    have h := congrFun (congrFun (F.wordProj_mul (mat_isDiagram (F.wordMul w))) s') q
    rw [Matrix.mul_apply] at h
    exact h
  have E := congrFun (congrFun (congrArg mat (F.wordMul_assoc w)) k')
    ((wordAppend (fun s => (F.code s).H) (w ++ w) w).symm ((wordAppend (fun s => (F.code s).H) w w).symm (k, a), b))
  rw [mat_assocHom_comp, mat_comp, mat_comp, Matrix.mul_apply, sum_word_append] at E
  simp only [submatrix_apply, wordAssoc_symm_parts] at E
  rw [Matrix.mul_apply, sum_word_append] at E
  simp only [mat_idLeft_apply] at E
  have hR : ∀ j b', mat (F.idRight (F.wordMul w) w) ((wordAppend (fun s => (F.code s).H) w w).symm (j, b'))
      ((wordAppend (fun s => (F.code s).H) (w ++ w) w).symm ((wordAppend (fun s => (F.code s).H) w w).symm (k, a),
        b)) = mat (F.wordMul w) j ((wordAppend (fun s => (F.code s).H) w w).symm (k, a)) * F.wordProj w b' b := by
    intro j b'
    show (mat (F.wordMul w) ⊗ₖ F.wordProj w) (wordAppend _ w w ((wordAppend _ w w).symm (j, b')))
      (wordAppend _ (w ++ w) w ((wordAppend _ (w ++ w) w).symm ((wordAppend _ w w).symm (k, a), b))) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, kroneckerMap_apply]
  simp only [hR] at E
  calc _ = ∑ s, (∑ k'', ∑ s'', mat (F.wordMul w) k' ((wordAppend _ w w).symm (k'', s'')) *
          (F.wordProj w k'' k * F.wordProj w s'' s)) * mat (F.wordMul w) s ((wordAppend _ w w).symm (a, b)) := by
        simp only [EP]
    _ = ∑ k'', ∑ s'', mat (F.wordMul w) k' ((wordAppend _ w w).symm (k'', s'')) *
          (F.wordProj w k'' k * mat (F.wordMul w) s'' ((wordAppend _ w w).symm (a, b))) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k'' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s'' _ => ?_
        rw [← PM s'', Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
    _ = ∑ j, ∑ b', mat (F.wordMul w) k' ((wordAppend _ w w).symm (j, b')) *
          (mat (F.wordMul w) j ((wordAppend _ w w).symm (k, a)) * F.wordProj w b' b) := E.symm
    _ = _ := by
        conv_rhs => arg 2; ext j; rw [← EP j b, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        simp only [Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [← PM y', Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

/-- **The right multiplication by a product is the product of the right multiplications**, in the reverse order:
`R_(z z') = R_z' R_z` for the slotwise product. -/
theorem rightMulM_wordMul (w : List σ) (z z' : F.word w → ℂ) :
    rightMulM (wordPairMul (mat (F.wordMul w)))
        (fun i => ∑ a, ∑ b, mat (F.wordMul w) i ((wordAppend _ w w).symm (a, b)) * (z a * z' b)) =
      rightMulM (wordPairMul (mat (F.wordMul w))) z' * rightMulM (wordPairMul (mat (F.wordMul w))) z := by
  ext k' k
  simp only [rightMulM, Matrix.of_apply, wordPairMul, submatrix_apply, id, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := F.wordMul_assoc_apply w k' k a b
  calc _ = (∑ s, mat (F.wordMul w) k' ((wordAppend _ w w).symm (k, s)) *
        mat (F.wordMul w) s ((wordAppend _ w w).symm (a, b))) * (z a * z' b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
    _ = _ := by
        rw [h, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

/-- **The product of the units placed on complementary parts of an appended word** is the identity of the word. -/
theorem wordMul_append_units (u w : List σ) :
    (F.idLeft u (F.wordUnit w) ⊗ₘ F.idRight (F.wordUnit u) w) ≫ F.wordMul (u ++ w) =
      F.idRight (eqToHom (congrArg Diag.mk (List.append_nil u))) w := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  rw [C.read_comp]
  show C.read ((u ++ w) ++ (u ++ w)) (u ++ w) (F.wordMul (u ++ w)) *
      C.read ((u ++ []) ++ ([] ++ w)) ((u ++ w) ++ (u ++ w)) (F.idLeft u (F.wordUnit w) ⊗ₘ F.idRight (F.wordUnit u) w) =
    C.read ((u ++ []) ++ w) (u ++ w) (F.idRight (eqToHom (congrArg Diag.mk (List.append_nil u))) w)
  rw [C.read_kron, C.read_idLeft, C.read_idRight, C.read_idRight, Coords.read_eqToHom C (List.append_nil u),
    equivCast_nil, Coords.read_wordMul]
  have hU : ∀ (v : List σ) a b, C.read [] v (F.wordUnit v) a b = 1 := by
    intro v a b; rw [Coords.read_wordUnit]; rfl
  ext z xx
  obtain ⟨⟨z1, z2⟩, rfl⟩ := (wordAppend C.X u w).symm.surjective z
  obtain ⟨⟨p', q⟩, rfl⟩ := (wordAppend C.X (u ++ []) w).symm.surjective xx
  rw [Matrix.mul_apply, ← (wordAppend C.X (u ++ w) (u ++ w)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [submatrix_apply, id, Equiv.apply_symm_apply, copyProduct]
  rw [Finset.sum_eq_single ((wordAppend C.X u w).symm (z1, z2)) (fun b _ hb => Finset.sum_eq_zero fun b' _ => by
      simp [hb]) (by simp),
    Finset.sum_eq_single ((wordAppend C.X u w).symm (z1, z2)) (fun b _ hb => by simp [hb]) (by simp)]
  have e0 : ∀ t : wordOf C.X w, (wordAppend C.X [] w t).2 = t := fun _ => rfl
  rw [ite_eq_left ⟨rfl, rfl⟩, one_mul]
  erw [Equiv.apply_symm_apply]
  simp only [wordKron, submatrix_apply, kroneckerMap_apply, Equiv.apply_symm_apply, hU, e0, mul_one, one_mul,
    Matrix.one_apply, OrderedCoordinateMatrix.ofEquiv_apply, wordAppend_nil]


/-- **The right multiplication of a word absorbs the identity of the word on its vector.** -/
theorem rightMulM_wordProj_mulVec (w : List σ) (v : F.word w → ℂ) :
    rightMulM (wordPairMul (mat (F.wordMul w))) (F.wordProj w *ᵥ v) =
      rightMulM (wordPairMul (mat (F.wordMul w))) v := by
  have EP : ∀ k' y c, ∑ y', ∑ c', mat (F.wordMul w) k' ((wordAppend (fun s => (F.code s).H) w w).symm (y', c')) *
      (F.wordProj w y' y * F.wordProj w c' c) =
      mat (F.wordMul w) k' ((wordAppend (fun s => (F.code s).H) w w).symm (y, c)) := by
    intro k' y c
    have h := congrFun (congrFun (F.mul_wordProj (mat_isDiagram (F.wordMul w))) k')
      ((wordAppend (fun s => (F.code s).H) w w).symm (y, c))
    rw [F.wordProj_append, Matrix.mul_apply, sum_word_append] at h
    simpa only [wordKron, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply] using h
  have PP : ∀ t' t, ∑ s, F.wordProj w t' s * F.wordProj w s t = F.wordProj w t' t := by
    intro t' t
    have h := congrFun (congrFun (F.wordProj_mul (F.isDiagram_wordProj w)) t') t
    rw [Matrix.mul_apply] at h
    exact h
  have key : ∀ k' k t, ∑ s, mat (F.wordMul w) k' ((wordAppend (fun s => (F.code s).H) w w).symm (k, s)) *
      F.wordProj w s t = mat (F.wordMul w) k' ((wordAppend (fun s => (F.code s).H) w w).symm (k, t)) := by
    intro k' k t
    conv_lhs => arg 2; ext s; rw [← EP k' k s, Finset.sum_mul]
    rw [← EP k' k t, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k'' _ => ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [← PP t' t, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  ext k' k
  simp only [rightMulM, Matrix.of_apply, wordPairMul, submatrix_apply, id, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← key k' k t, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring


omit [Fintype σ] [DecidableEq σ] in
/-- A reordering of four sums. -/
private theorem sum_four_reorder {A B : Type} [Fintype A] [Fintype B] (M : A → B → ℂ) (P : A → A → ℂ) (Q : B → B → ℂ)
    (f : A → ℂ) (g : B → ℂ) :
    ∑ a, ∑ b, (∑ a', ∑ b', M a' b' * (P a' a * Q b' b)) * (f a * g b) =
      ∑ a', ∑ b', M a' b' * ((∑ a, P a' a * f a) * (∑ b, Q b' b * g b)) := by
  calc _ = ∑ a, ∑ b, ∑ a', ∑ b', M a' b' * (P a' a * Q b' b) * (f a * g b) := by
        simp only [Finset.sum_mul]
    _ = ∑ a, ∑ a', ∑ b, ∑ b', M a' b' * (P a' a * Q b' b) * (f a * g b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a', ∑ a, ∑ b, ∑ b', M a' b' * (P a' a * Q b' b) * (f a * g b) := Finset.sum_comm
    _ = ∑ a', ∑ a, ∑ b', ∑ b, M a' b' * (P a' a * Q b' b) * (f a * g b) :=
        Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a', ∑ b', ∑ a, ∑ b, M a' b' * (P a' a * Q b' b) * (f a * g b) :=
        Finset.sum_congr rfl fun a' _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring

omit [Fintype σ] [DecidableEq σ] in
/-- A reordering of four sums. -/
private theorem sum_four_reorder' {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (M : A → B → ℂ)
    (P : A → C → ℂ) (α : A → ℂ) (β : B → ℂ) (Q : B → D → ℂ) (n : C → ℂ) (x : D → ℂ) :
    ∑ p, ∑ q, (∑ a, ∑ b, M a b * ((P a p * α a) * (β b * Q b q))) * (n p * x q) =
      ∑ a, ∑ b, M a b * (((∑ p, P a p * n p) * α a) * (β b * ∑ q, Q b q * x q)) := by
  calc _ = ∑ p, ∑ q, ∑ a, ∑ b, M a b * ((P a p * α a) * (β b * Q b q)) * (n p * x q) := by
        simp only [Finset.sum_mul]
    _ = ∑ p, ∑ a, ∑ q, ∑ b, M a b * ((P a p * α a) * (β b * Q b q)) * (n p * x q) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ a, ∑ p, ∑ q, ∑ b, M a b * ((P a p * α a) * (β b * Q b q)) * (n p * x q) := Finset.sum_comm
    _ = ∑ a, ∑ p, ∑ b, ∑ q, M a b * ((P a p * α a) * (β b * Q b q)) * (n p * x q) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ p, ∑ q, M a b * ((P a p * α a) * (β b * Q b q)) * (n p * x q) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
        ring

/-- **The product of a vector on the first part and a vector on the second part of an appended word**, each beside
the unit of the other part, is the identity of the word on the vector of both parts. -/
theorem wordMul_append_unitVecs (u w : List σ) (n : F.word u → ℂ) (x : F.word w → ℂ) (i : F.word (u ++ w)) :
    ∑ a, ∑ b, mat (F.wordMul (u ++ w)) i ((wordAppend (fun s => (F.code s).H) (u ++ w) (u ++ w)).symm (a, b)) *
        ((n (wordAppend _ u w a).1 * mat (F.wordUnit w) (wordAppend _ u w a).2 ()) *
          (mat (F.wordUnit u) (wordAppend _ u w b).1 () * x (wordAppend _ u w b).2)) =
      (F.wordProj (u ++ w) *ᵥ fun p => n (wordAppend _ u w p).1 * x (wordAppend _ u w p).2) i := by
  have EP : ∀ y c, ∑ y', ∑ c', mat (F.wordMul (u ++ w)) i
      ((wordAppend (fun s => (F.code s).H) (u ++ w) (u ++ w)).symm (y', c')) *
        (F.wordProj (u ++ w) y' y * F.wordProj (u ++ w) c' c) =
      mat (F.wordMul (u ++ w)) i ((wordAppend (fun s => (F.code s).H) (u ++ w) (u ++ w)).symm (y, c)) := by
    intro y c
    have h := congrFun (congrFun (F.mul_wordProj (mat_isDiagram (F.wordMul (u ++ w)))) i)
      ((wordAppend (fun s => (F.code s).H) (u ++ w) (u ++ w)).symm (y, c))
    rw [F.wordProj_append, Matrix.mul_apply, sum_word_append] at h
    simpa only [wordKron, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply] using h
  have EU : ∀ (v : List σ) a', ∑ a, F.wordProj v a' a * mat (F.wordUnit v) a () = mat (F.wordUnit v) a' () := by
    intro v a'
    have h := congrFun (congrFun (F.wordProj_mul (mat_isDiagram (F.wordUnit v))) a') ()
    rw [← h]
    rfl
  have PW : ∀ a1' a2' a1 a2, F.wordProj (u ++ w) ((wordAppend (fun s => (F.code s).H) u w).symm (a1', a2'))
      ((wordAppend (fun s => (F.code s).H) u w).symm (a1, a2)) = F.wordProj u a1' a1 * F.wordProj w a2' a2 := by
    intro a1' a2' a1 a2
    rw [F.wordProj_append]
    simp only [wordKron, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply]
  have D := fun p q => congrFun (congrFun (congrArg mat (F.wordMul_append_units u w)) i)
    ((wordAppend (fun s => (F.code s).H) (u ++ []) w).symm ((wordAppend (fun s => (F.code s).H) u []).symm (p, ()), q))
  have DL : ∀ p q, mat ((F.idLeft u (F.wordUnit w) ⊗ₘ F.idRight (F.wordUnit u) w) ≫ F.wordMul (u ++ w)) i
      ((wordAppend (fun s => (F.code s).H) (u ++ []) w).symm
        ((wordAppend (fun s => (F.code s).H) u []).symm (p, ()), q)) =
      ∑ a, ∑ b, mat (F.wordMul (u ++ w)) i ((wordAppend (fun s => (F.code s).H) (u ++ w) (u ++ w)).symm (a, b)) *
        ((F.wordProj u (wordAppend _ u w a).1 p * mat (F.wordUnit w) (wordAppend _ u w a).2 ()) *
          (mat (F.wordUnit u) (wordAppend _ u w b).1 () * F.wordProj w (wordAppend _ u w b).2 q)) := by
    intro p q
    rw [mat_comp, Matrix.mul_apply]
    refine (sum_word_append F (u ++ w) (u ++ w) _).trans ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    show (mat (F.idLeft u (F.wordUnit w)) ⊗ₖ mat (F.idRight (F.wordUnit u) w))
      (wordAppend _ (u ++ w) (u ++ w) ((wordAppend _ (u ++ w) (u ++ w)).symm (a, b)))
      (wordAppend _ (u ++ []) w ((wordAppend _ (u ++ []) w).symm ((wordAppend _ u []).symm (p, ()), q))) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, kroneckerMap_apply]
    congr 1
    · show (F.wordProj u ⊗ₖ mat (F.wordUnit w)) (wordAppend _ u w a)
        (wordAppend _ u [] ((wordAppend _ u []).symm (p, ()))) = _
      rw [Equiv.apply_symm_apply, kroneckerMap_apply]
  have DR : ∀ p q, mat (F.idRight (eqToHom (congrArg Diag.mk (List.append_nil u))) w) i
      ((wordAppend (fun s => (F.code s).H) (u ++ []) w).symm
        ((wordAppend (fun s => (F.code s).H) u []).symm (p, ()), q)) =
      F.wordProj (u ++ w) i ((wordAppend (fun s => (F.code s).H) u w).symm (p, q)) := by
    intro p q
    have hE : mat (eqToHom (congrArg Diag.mk (List.append_nil u)) : (⟨u ++ []⟩ : F.Diag) ⟶ ⟨u⟩) =
        (F.wordProj u).submatrix id (wordNil (fun s => (F.code s).H) u) := by
      rw [← Category.comp_id (eqToHom (congrArg Diag.mk (List.append_nil u))), mat_eqToHom_comp (List.append_nil u),
        equivCast_nil]
      rfl
    obtain ⟨⟨i1, i2⟩, rfl⟩ := (wordAppend (fun s => (F.code s).H) u w).symm.surjective i
    show (mat (eqToHom (congrArg Diag.mk (List.append_nil u))) ⊗ₖ F.wordProj w)
      (wordAppend _ u w ((wordAppend _ u w).symm (i1, i2)))
      (wordAppend _ (u ++ []) w ((wordAppend _ (u ++ []) w).symm ((wordAppend _ u []).symm (p, ()), q))) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, kroneckerMap_apply, hE, submatrix_apply, id,
      ← wordAppend_nil, Equiv.apply_symm_apply, PW]
  have hf : ∀ a', ∑ a, F.wordProj (u ++ w) a' a * (n (wordAppend _ u w a).1 * mat (F.wordUnit w)
      (wordAppend _ u w a).2 ()) = (∑ p, F.wordProj u (wordAppend _ u w a').1 p * n p) *
        mat (F.wordUnit w) (wordAppend _ u w a').2 () := by
    intro a'
    obtain ⟨⟨a1', a2'⟩, rfl⟩ := (wordAppend (fun s => (F.code s).H) u w).symm.surjective a'
    rw [sum_word_append]
    simp only [PW, Equiv.apply_symm_apply]
    rw [← EU w a2', Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  have hg : ∀ b', ∑ b, F.wordProj (u ++ w) b' b * (mat (F.wordUnit u) (wordAppend _ u w b).1 () *
      x (wordAppend _ u w b).2) = mat (F.wordUnit u) (wordAppend _ u w b').1 () *
        ∑ q, F.wordProj w (wordAppend _ u w b').2 q * x q := by
    intro b'
    obtain ⟨⟨b1', b2'⟩, rfl⟩ := (wordAppend (fun s => (F.code s).H) u w).symm.surjective b'
    rw [sum_word_append]
    simp only [PW, Equiv.apply_symm_apply]
    rw [← EU u b1', Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  conv_lhs => arg 2; ext a; arg 2; ext b; rw [← EP a b]
  refine (sum_four_reorder (fun a' b' => mat (F.wordMul (u ++ w)) i
    ((wordAppend (fun s => (F.code s).H) (u ++ w) (u ++ w)).symm (a', b'))) (F.wordProj (u ++ w))
    (F.wordProj (u ++ w)) (fun a => n (wordAppend _ u w a).1 * mat (F.wordUnit w) (wordAppend _ u w a).2 ())
    (fun b => mat (F.wordUnit u) (wordAppend _ u w b).1 () * x (wordAppend _ u w b).2)).trans ?_
  simp only [hf, hg]
  conv_rhs => rw [Matrix.mulVec, dotProduct]
  refine Eq.trans ?_ (sum_word_append F u w _).symm
  simp only [Equiv.apply_symm_apply]
  conv_rhs => arg 2; ext p; arg 2; ext q; rw [← DR p q, ← D p q, DL p q]
  exact (sum_four_reorder' _ _ _ _ _ _ _).symm


/-- **The right multiplication by a vector of both parts of an appended word** is the right multiplication by the
vector of the second part beside the unit of the first, after that by the vector of the first part beside the unit
of the second (Section 13: the units cross the letters of the other part, so the product of the two is the vector of
both parts, up to the identity of the word). -/
theorem rightMulM_append_parts (u w : List σ) (n : F.word u → ℂ) (x : F.word w → ℂ) :
    rightMulM (wordPairMul (mat (F.wordMul (u ++ w)))) (fun p => n (wordAppend _ u w p).1 * x (wordAppend _ u w p).2) =
      rightMulM (wordPairMul (mat (F.wordMul (u ++ w))))
          (fun p => mat (F.wordUnit u) (wordAppend _ u w p).1 () * x (wordAppend _ u w p).2) *
        rightMulM (wordPairMul (mat (F.wordMul (u ++ w))))
          (fun p => n (wordAppend _ u w p).1 * mat (F.wordUnit w) (wordAppend _ u w p).2 ()) := by
  rw [← rightMulM_wordMul, ← F.rightMulM_wordProj_mulVec (u ++ w)]
  congr 1
  funext i
  exact (F.wordMul_append_unitVecs u w n x i).symm

omit [Fintype σ] [DecidableEq σ] in
/-- The identity beside a matrix read on new coordinates, read on the new coordinates of the second factor. -/
theorem one_kronecker_submatrix {Y A B : Type} [DecidableEq Y] (M : Matrix A A ℂ) (e : B → A) :
    (1 : Matrix Y Y ℂ) ⊗ₖ M.submatrix e e = ((1 : Matrix Y Y ℂ) ⊗ₖ M).submatrix (Prod.map id e) (Prod.map id e) := by
  ext ⟨y, b⟩ ⟨y', b'⟩
  rfl

/-- **The right action through the cable of an appended word, at a vector carrying the unit on the first part**
(Theorem 13.16 and Lemma 13.19): the right multiplication by the unit on the first part beside the right action
through the cable of
the second part. -/
theorem cable_rightMulM_append_unitLeft {Y : Type} [Fintype Y] [DecidableEq Y] (W : F.Carrier Y) (u w : List σ)
    (x : F.word w → ℂ) :
    (W.cable (u ++ w))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (wordPairMul (mat (F.wordMul (u ++ w))))
        (fun p => mat (F.wordUnit u) (wordAppend _ u w p).1 () * x (wordAppend _ u w p).2)) * W.cable (u ++ w) =
      (mat (F.wordUnitRight u) ⊗ₖ ((W.cable w)ᴴ *
        ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (wordPairMul (mat (F.wordMul w))) x) * W.cable w)).submatrix
        (((wordAppend _ u w).prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc _ _ Y))
        (((wordAppend _ u w).prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc _ _ Y)) := by
  have hn : W.cable u * (mat (F.wordUnitRight u) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ mat (F.wordUnitRight u)) * W.cable u := W.cable_natural (mat_isDiagram _)
  have hD : (W.cable u)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ mat (F.wordUnitRight u)) * W.cable u =
      mat (F.wordUnitRight u) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [Matrix.mul_assoc, ← hn, ← Matrix.mul_assoc, (W.cable_unitary u).1, Matrix.one_mul]
  rw [rightMulM_append_unitLeft, W.cable_append u w, one_kronecker_submatrix, conjTranspose_submatrix]
  rw [show (Prod.map id (wordAppend (fun s => (F.code s).H) u w) : Y × F.word (u ++ w) → _) =
    Equiv.prodCongr (Equiv.refl Y) (wordAppend (fun s => (F.code s).H) u w) from rfl,
    submatrix_mul_equiv, submatrix_mul_equiv, successiveCablePassage_conj_kronecker _ _ _ _ hD,
    submatrix_submatrix]
  rfl

end Append

end FrobCodeFamily

/-! ### The old word of an outer opening -/

open SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame

namespace FrameChain

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G)

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
