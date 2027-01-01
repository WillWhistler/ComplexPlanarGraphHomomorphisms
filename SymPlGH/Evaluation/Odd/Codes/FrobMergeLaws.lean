module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedReaders

/-!
# The adjoint and the counit of the merges

Section 13 (a code is a special dagger Frobenius algebra: its adjoint product is its product beside its
cup `m^* η`), Lemma 13.19 (the slot embeddings `γ_x` carry the cup of a code to the cup of the regular frame, and
the copies of a coordinate of a code over the places of its sort sum to its counit).

* `FrobCode.cup`, `FrobCode.conjTranspose_m`, `FrobCode.star_m_apply`: the adjoint of the product of a code is its
  product beside the cup; `FrobCode.conjTranspose_rmul`: the adjoint of a right multiplication is the right
  multiplication by the starred vector `FrobCode.starVec`.
* `Coords.unit_adjoint_frameMerge`: the adjoint merge on the unit of the regular frame is the slot embedding beside the
  cup of the code (a diagram identity, read on the regular points; `FrobCodeFamily.idRightOne` is the slot embedding
  beside the identity of its letter); on the frame code `Coords.conjTranspose_merge_mul_η`, and the star of the frame
  code on a slot embedding `Coords.starVec_colAt_gmat`.
* `Coords.sum_frameEmb`, `Coords.sum_gmat`: the slot embeddings at all the places of a sort sum to the counit of the
  code times the unit of the regular frame.
* `FrameResolution.conjTranspose_z`: `(z_(h,x))ᴴ = Σ_h' cup(h', h) z_(h',x)`; `FrameResolution.sum_z`:
  `Σ_x z_(h,x) = conj(η_h) I`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

namespace FrobCode

variable (K : FrobCode)

/-- **The cup of a code** (Section 13, `m^* η`), at a pair of coordinates. -/
def cup (i q : K.H) : ℂ := (K.mᴴ * K.η) (i, q) ()

/-- The adjoint multiplication of a code absorbs its projection. -/
theorem conjTranspose_m_mul_P : K.mᴴ * K.P = K.mᴴ := by
  rw [← K.adj, ← Matrix.conjTranspose_mul, K.supp.output]

/-- **The adjoint of the product of a code is the product beside the cup** (Section 13; the Frobenius law at the
unit): `m^* = (m ⊗ I)(I ⊗ m^* η)`. -/
theorem conjTranspose_m :
    K.mᴴ = multiplyFirstPair K.m * ((1 : Matrix K.H K.H ℂ) ⊗ₖ (K.mᴴ * K.η)).submatrix id fun i => (i, ()) := by
  have e := congrArg (· * insertRightUnit K.η) K.frob.frobenius
  simp only [Matrix.mul_assoc] at e
  rw [K.frob.rightUnit, K.conjTranspose_m_mul_P, insertRightUnit, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one] at e
  refine e.trans ?_
  congr 1
  rw [show ((1 : Matrix K.H K.H ℂ) ⊗ₖ K.mᴴ) * ((1 : Matrix K.H K.H ℂ) ⊗ₖ K.η).submatrix id (fun i => (i, ())) =
      (((1 : Matrix K.H K.H ℂ) ⊗ₖ K.mᴴ) * ((1 : Matrix K.H K.H ℂ) ⊗ₖ K.η)).submatrix id (fun i => (i, ())) by
        ext a b
        rfl,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- The adjoint of the product of a code, entry by entry. -/
theorem star_m_apply (p v q : K.H) : star (K.m p (v, q)) = ∑ i, K.m v (p, i) * K.cup i q := by
  have h := congrFun (congrFun K.conjTranspose_m (v, q)) p
  rw [conjTranspose_apply] at h
  rw [h, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single q]
    · simp [multiplyFirstPair, cup]
    · intro b _ hb
      simp [multiplyFirstPair, Ne.symm hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [ha]
  · simp

/-- The cup of a code as a matrix. -/
def cupMat : Matrix K.H K.H ℂ := Matrix.of fun i q => K.cup i q

/-- The adjoint multiplication of a code is fixed by its projection on the second factor. -/
theorem one_kronecker_P_mul_conjTranspose_m : ((1 : Matrix K.H K.H ℂ) ⊗ₖ K.P) * K.mᴴ = K.mᴴ := by
  conv_rhs => rw [← K.supp.right_input]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, K.adj]

/-- The cup of a code lies on the code in its second coordinate. -/
theorem sum_P_mul_cup (i q : K.H) : ∑ q', K.P q q' * K.cup i q' = K.cup i q := by
  have e : (K.mᴴ * K.η) (i, q) () = (((1 : Matrix K.H K.H ℂ) ⊗ₖ K.P) * (K.mᴴ * K.η)) (i, q) () := by
    rw [← Matrix.mul_assoc, K.one_kronecker_P_mul_conjTranspose_m]
  symm
  rw [cup, e, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [kronecker_apply, one_apply_eq, one_mul, cup]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [kronecker_apply, one_apply_ne (Ne.symm ha), zero_mul, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **The starred vector** (for Theorem 12.6): `a^* = (I ⊗ a^*)(m^* η)`. -/
def starVec (a : Matrix K.H Unit ℂ) : Matrix K.H Unit ℂ := Matrix.of fun i _ => ∑ q, K.cup i q * star (a q ())

/-- **The adjoint of a right multiplication is the right multiplication by the starred vector.** -/
theorem conjTranspose_rmul (a : Matrix K.H Unit ℂ) : (K.rmul a)ᴴ = K.rmul (K.starVec a) := by
  ext v p
  rw [conjTranspose_apply, rmul_apply, rmul_apply, star_sum]
  simp only [star_mul', K.star_m_apply, starVec, of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

end FrobCode

section WordColumns

variable {σ : Type} {X : σ → Type} {w : List σ}

/-- A map into a word beside a map of a one-letter word, read on the coordinates of the letter. -/
theorem wordKron_eq_submatrix_wordSnoc {s : σ} (A : Matrix (wordOf X w) (wordOf X [s]) ℂ)
    (B : Matrix (wordOf X [s]) (wordOf X [s]) ℂ) :
    wordKron A B = (A.submatrix id (wordOne X s).symm ⊗ₖ B.submatrix (wordOne X s).symm (wordOne X s).symm).submatrix
      (wordSnoc X w s) (wordTwo X s s) := by
  ext u y
  simp only [wordKron, wordSnoc, submatrix_apply, kroneckerMap_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map, id, Equiv.coe_refl, Equiv.symm_apply_apply]
  rfl

end WordColumns

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)

/-- The matrix of the adjoint of a code diagram is the conjugate transpose. -/
theorem mat_adjoint {u u' : List σ} (f : (⟨u⟩ : F.Diag) ⟶ ⟨u'⟩) :
    mat ((Diag.monoidalDagger F).adjoint f) = (mat f)ᴴ := rfl

/-- A map of a one-letter word beside the identity of the letter, on the two-letter word. -/
def idRightOne {w : List σ} {s : σ} (f : (⟨[s]⟩ : F.Diag) ⟶ ⟨w⟩) : (⟨[s, s]⟩ : F.Diag) ⟶ ⟨w ++ [s]⟩ :=
  F.idRight f [s]

/-- The matrix of a one-letter diagram extended by the code projection is the Kronecker product of
    its matrix with the projection, reindexed by word coordinates. -/
theorem mat_idRightOne {w : List σ} {s : σ} (f : (⟨[s]⟩ : F.Diag) ⟶ ⟨w⟩) :
    mat (F.idRightOne f) = ((mat f).submatrix id (wordOne (fun t => (F.code t).H) s).symm ⊗ₖ (F.code s).P).submatrix
      (wordSnoc (fun t => (F.code t).H) w s) (wordTwo (fun t => (F.code t).H) s s) := by
  have e : mat (F.idRightOne f) = wordKron (mat f) (F.wordProj [s]) := rfl
  refine e.trans ((wordKron_eq_submatrix_wordSnoc _ _).trans ?_)
  rw [F.wordProj_single, projGen, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]

/-- The unit generator is the reindexed code unit. -/
theorem unitGen_eq_submatrix (s : σ) :
    F.unitGen s = (F.code s).η.submatrix (wordOne (fun t => (F.code t).H) s) (fun _ : F.word [] => ()) := by
  rw [← (F.code s).supp.unitSupport]
  rfl

/-- The matrix of the unit diagram of sort `s` is the unit generator. -/
theorem mat_unit (s : σ) : mat (F.unit s) = F.unitGen s := rfl

/-- The matrix of the multiplication diagram of sort `s` is the multiplication generator. -/
theorem mat_mulS (s : σ) : mat (F.mulS s) = F.mulGen s := rfl

namespace Coords

/-- The reading of a one-letter diagram extended on the right by the identity of its letter is the
    Kronecker product of its reading with the identity, reindexed by word coordinates. -/
theorem read_idRightOne {w : List σ} {s : σ} (f : (⟨[s]⟩ : F.Diag) ⟶ ⟨w⟩) :
    C.read [s, s] (w ++ [s]) (F.idRightOne f) =
      ((C.read [s] w f).submatrix id (wordOne C.X s).symm ⊗ₖ (1 : Matrix (C.X s) (C.X s) ℂ)).submatrix
        (wordSnoc C.X w s) (wordTwo C.X s s) := by
  have e : C.read [s, s] (w ++ [s]) (F.idRightOne f) = wordKron (C.read [s] w f) 1 := C.read_idRight f [s]
  refine e.trans ((wordKron_eq_submatrix_wordSnoc _ _).trans ?_)
  rw [submatrix_one_equiv]

/-! ### The counit of the slot embeddings -/

/-- **The slot embeddings at the places of a sort sum to the counit of its code** (Lemma 13.19): over the places of the
sort, the copies of a coordinate of the code give its counit times the unit of the regular frame. -/
theorem sum_frameEmb (s : σ) :
    ∑ x : C.X s, C.frameEmb s x =
      (Diag.monoidalDagger F).adjoint (F.unit s) ≫ F.wordUnit C.frameWord ≫ F.injProj C.frameWord :=
  C.read_injective _ _ (by
    rw [map_sum, C.read_comp]
    show ∑ x : C.X s, C.read [s] C.frameWord (C.frameEmb s x) =
      C.read [] C.frameWord (F.wordUnit C.frameWord ≫ F.injProj C.frameWord) *
        C.read [s] [] ((Diag.monoidalDagger F).adjoint (F.unit s))
    rw [read_regUnit, show C.read [s] [] ((Diag.monoidalDagger F).adjoint (F.unit s)) =
      (C.read [] [s] (F.unit s))ᴴ from C.read_adjoint (F.unit s), C.read_unit]
    show ∑ x : C.X s, C.read [s] C.frameWord (C.frameEmb s x) =
      (dInd (Regular C.X C.frameWord) * unitColumn (wordOf C.X C.frameWord)) *
        ((unitColumn (C.X s)).submatrix (wordOne C.X s) (id : Unit → Unit))ᴴ
    simp only [frameEmb, read_slotEmb]
    ext u c
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_unique (ι := Unit)]
    simp only [submatrix_apply, id_eq, diagonal_mul, graphMat, of_apply, conjTranspose_apply, star_one, mul_one]
    by_cases hR : Regular C.X C.frameWord u
    · simp only [hR, ↓reduceIte, one_mul]
      exact (Finset.sum_congr rfl fun x _ => if_congr eq_comm rfl rfl).trans
        (C.sum_slotVal_frame s u hR (wordOne C.X s c))
    · simp [hR])

/-- **The slot embeddings at the places of a sort sum to the counit of its code**, on the frame code. -/
theorem sum_gmat (s : σ) : ∑ x : C.X s, C.gmat s x = C.frameCode.η * (F.code s).ηᴴ := by
  have e0 := congrArg mat (C.sum_frameEmb s)
  rw [mat_sum] at e0
  rw [← (F.code s).supp.unitSupport]
  ext i h
  have e1 := congrFun (congrFun e0 (show F.word C.frameWord from i)) ((wordOne (fun t => (F.code t).H) s).symm h)
  rw [Matrix.sum_apply] at e1
  rw [Matrix.sum_apply]
  exact e1

/-! ### The cup of the slot embeddings -/

/-- COPY against the constant column: the indicator of the diagonal. -/
theorem conjTranspose_copyProduct_mul_unitColumn (Y : Type) [Fintype Y] [DecidableEq Y] :
    (copyProduct Y)ᴴ * unitColumn Y = Matrix.of fun ab _ => if ab.1 = ab.2 then 1 else 0 := by
  ext ⟨a, b⟩ ⟨⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · by_cases h : a = b
    · simp [copyProduct, h]
    · simp [copyProduct, h, Ne.symm h]
  · intro c _ hc
    simp [copyProduct, Ne.symm hc]
  · simp

/-- **The adjoint merge on the unit of the regular frame is the slot embedding beside the cup of the
code** (Lemma 13.19: the slot embeddings carry the star of a code to the star of the regular frame). -/
theorem unit_adjoint_frameMerge (s : σ) (x : C.X s) :
    (F.wordUnit C.frameWord ≫ F.injProj C.frameWord) ≫ (Diag.monoidalDagger F).adjoint (C.frameMerge s x) =
      (F.unit s ≫ (Diag.monoidalDagger F).adjoint (F.mulS s)) ≫ F.idRightOne (C.frameEmb s x) :=
  C.read_injective _ _ (by
    simp only [C.read_comp]
    show C.read C.frameWord (C.frameWord ++ [s]) ((Diag.monoidalDagger F).adjoint (C.frameMerge s x)) *
        (C.read C.frameWord C.frameWord (F.injProj C.frameWord) * C.read [] C.frameWord (F.wordUnit C.frameWord)) =
      C.read [s, s] (C.frameWord ++ [s]) (F.idRightOne (C.frameEmb s x)) *
        (C.read [s] [s, s] ((Diag.monoidalDagger F).adjoint (F.mulS s)) * C.read [] [s] (F.unit s))
    rw [C.read_adjoint, C.read_adjoint, C.read_injProj, C.read_wordUnit, frameMerge, read_mergeAt,
      C.read_idRightOne, read_mulS, C.read_unit, frameEmb, read_slotEmb, submatrix_submatrix, Equiv.self_comp_symm,
      Function.comp_id, submatrix_id_id]
    show ((dInd (Regular C.X C.frameWord) * graphMat fun v =>
          (v, C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) v)).submatrix id
            (wordSnoc C.X C.frameWord s))ᴴ * (dInd (Regular C.X C.frameWord) * unitColumn (wordOf C.X C.frameWord)) =
      ((dInd (Regular C.X C.frameWord) * graphMat (C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩))) ⊗ₖ
          (1 : Matrix (C.X s) (C.X s) ℂ)).submatrix (wordSnoc C.X C.frameWord s) (wordTwo C.X s s) *
        (((copyProduct (C.X s)).submatrix (wordOne C.X s) (wordTwo C.X s s))ᴴ *
          (unitColumn (C.X s)).submatrix (wordOne C.X s) (id : Unit → Unit))
    rw [conjTranspose_submatrix, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      ← Matrix.submatrix_id_id (dInd (Regular C.X C.frameWord) * unitColumn (wordOf C.X C.frameWord)),
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, conjTranspose_copyProduct_mul_unitColumn]
    congr 1
    ext ⟨u, y⟩ ⟨⟩
    have hL : ((dInd (Regular C.X C.frameWord) *
        graphMat fun v => (v, C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) v))ᴴ *
          (dInd (Regular C.X C.frameWord) * unitColumn (wordOf C.X C.frameWord))) (u, y) () =
        if Regular C.X C.frameWord u ∧ y = C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) u then 1 else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single u]
      · by_cases hR : Regular C.X C.frameWord u <;>
          by_cases hy : y = C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) u <;> simp [graphMat, hR, hy]
      · intro v _ hv
        have hne : ¬((u, y) = (v, C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) v)) :=
          fun e => hv (congrArg Prod.fst e).symm
        simp [graphMat, hne]
      · simp
    have hR' : ((dInd (Regular C.X C.frameWord) *
        graphMat (C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩))) ⊗ₖ (1 : Matrix (C.X s) (C.X s) ℂ) *
          Matrix.of fun (ab : C.X s × C.X s) (_ : Unit) => if ab.1 = ab.2 then (1 : ℂ) else 0) (u, y) () =
        if Regular C.X C.frameWord u ∧ y = C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) u then 1 else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_eq_single (C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) u)]
      · rw [Finset.sum_eq_single y]
        · by_cases hR : Regular C.X C.frameWord u <;>
            by_cases hy : y = C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) u <;>
              simp [graphMat, hR, hy, eq_comm]
        · intro b _ hb
          simp [Ne.symm hb]
        · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [graphMat, ha]
      · simp
    rw [hL, hR'])

/-- **The adjoint merge on the unit of the frame code** (Lemma 13.19): the slot embedding beside the cup of the code. -/
theorem conjTranspose_merge_mul_η (s : σ) (x : C.X s) :
    (C.merge s x)ᴴ * C.frameCode.η = (C.gmat s x ⊗ₖ (F.code s).P) * ((F.code s).mᴴ * (F.code s).η) := by
  have e := congrArg mat (C.unit_adjoint_frameMerge s x)
  simp only [mat_comp, mat_adjoint, mat_idRightOne, mat_unit, mat_mulS] at e
  rw [F.mulGen_eq, F.unitGen_eq_submatrix, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv] at e
  ext ⟨i, h⟩ ⟨⟩
  have e' := congrFun (congrFun e ((wordSnoc (fun t => (F.code t).H) C.frameWord s).symm
    (show F.word C.frameWord × (F.code s).H from (i, h)))) (show F.word [] from ())
  rw [submatrix_apply, Equiv.apply_symm_apply] at e'
  exact e'

/-- **The star of the frame code on a slot embedding** (Lemma 13.19): the starred slot embedding of a coordinate of the
code is the slot embedding of its star. -/
theorem starVec_colAt_gmat (s : σ) (x : C.X s) (h : (F.code s).H) :
    C.frameCode.starVec (colAt (C.gmat s x) h) = colAt (C.gmat s x * (F.code s).cupMat) h := by
  have hmerge : ∀ v i, C.merge s x v (i, h) = ∑ b, C.frameCode.m v (i, b) * C.gmat s x b h := by
    intro v i
    rw [C.merge_eq, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [ha]
    · simp
  ext i ⟨⟩
  have key := congrFun (congrFun (C.conjTranspose_merge_mul_η s x) (i, h)) ()
  have hL : ((C.merge s x)ᴴ * C.frameCode.η) (i, h) () =
      ∑ q, C.frameCode.cup i q * star (C.gmat s x q h) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, hmerge, star_sum, star_mul', FrobCode.cup, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun v _ => by ring
  have hR : ((C.gmat s x ⊗ₖ (F.code s).P) * ((F.code s).mᴴ * (F.code s).η)) (i, h) () =
      ∑ h1, C.gmat s x i h1 * (F.code s).cup h1 h := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h1 _ => ?_
    rw [← (F.code s).sum_P_mul_cup h1 h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h2 _ => ?_
    rw [kronecker_apply, FrobCode.cup]
    ring
  rw [hL, hR] at key
  simp only [FrobCode.starVec, colAt, of_apply, submatrix_apply, id_eq, Matrix.mul_apply, FrobCode.cupMat]
  exact key

namespace FrameResolution

variable {C} {k : ℕ} (R : C.FrameResolution k)

/-- The adjoint of the vector reader of `a` is the reader of the star of `a`. -/
theorem conjTranspose_zv (a : Matrix C.frameCode.H Unit ℂ) : (R.zv a)ᴴ = R.zv (C.frameCode.starVec a) := by
  rw [zv, zv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    FrobCode.conjTranspose_rmul, Matrix.mul_assoc]

/-- **The adjoint law of the slot readers** (Lemma 13.19): `(z_(h,x))ᴴ = Σ_h' cup(h', h) z_(h',x)`, the star of the code
in its coordinates. -/
theorem conjTranspose_z (s : σ) (h : (F.code s).H) (x : C.X s) :
    (R.z s h x)ᴴ = ∑ h', (F.code s).cup h' h • R.z s h' x := by
  simp only [R.z_eq_zv]
  rw [R.conjTranspose_zv, C.starVec_colAt_gmat, ← sum_smul_colAt, ← R.sum_smul_zv]
  rfl

/-- The vector reader is homogeneous. -/
theorem zv_smul (c : ℂ) (a : Matrix C.frameCode.H Unit ℂ) : R.zv (c • a) = c • R.zv a := by
  have e := R.sum_smul_zv (fun _ : Unit => c) (fun _ => a)
  simp only [Fintype.sum_unique] at e
  exact e.symm

/-- **The counit law of the slot readers** (Lemma 13.19): over the places of a sort, the slot readers of a coordinate
of its code sum to its counit. -/
theorem sum_z (s : σ) (h : (F.code s).H) :
    ∑ x, R.z s h x = star ((F.code s).η h ()) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  have e : ∑ x : C.X s, (1 : ℂ) • colAt (C.gmat s x) h = star ((F.code s).η h ()) • C.frameCode.η := by
    ext i ⟨⟩
    have hs := congrFun (congrFun (C.sum_gmat s) i) h
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, one_mul, colAt, submatrix_apply, id_eq] at hs ⊢
    rw [hs, Matrix.mul_apply, Fintype.sum_unique, conjTranspose_apply]
    exact mul_comm _ _
  simp only [R.z_eq_zv]
  rw [show ∑ x : C.X s, R.zv (colAt (C.gmat s x) h) = ∑ x : C.X s, (1 : ℂ) • R.zv (colAt (C.gmat s x) h) by
      simp only [one_smul],
    R.sum_smul_zv, e, R.zv_smul, R.zv_unit]

end FrameResolution

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
