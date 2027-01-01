module

public import SymPlGH.Evaluation.Odd.Codes.FrobCopyFrame
public import SymPlGH.Evaluation.Odd.Codes.FrobSlotFrame
public import SymPlGH.Evaluation.Odd.Fine.RefChainRealize
public import SymPlGH.Evaluation.Odd.Structure.OuterOpening
public import SymPlGH.Core.Matrix.MatrixColumnTensor
public import SymPlGH.Core.FrobeniusPointAdjoint
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks
public import SymPlGH.Evaluation.Odd.Fine.RegularCutAlgebra

/-!
# The chain of the old reference into the regular frame of the extended family (Theorem 13.16,
Lemma 13.19 and Section 15)

Section 13 (the regular frame of a family of codes, a special dagger Frobenius algebra on the regular part),
Lemma 13.19 (new codes beside the old ones; the passages of the frame through a carrier), Lemma 13.27 (the
slot permutations resolve the doubled frame), Lemma 15.17 (the lifted codes and the old codes form one family;
the old reference sits inside the extended one).

Let `F` be a family of COPY codes, `G` a family of codes with mixed crossings `M`, and `Φ = F.toFrob.sum G M` the
family of both. Fix an opening `O` of `F` on its full frame, coordinates `C` of the code diagrams of `Φ` and a
resolution `R''` of the regular frame of `Φ` on its frame word.

* `headMat`: the head diagram of a word `b` of new letters before the old word of `O`, carried to the frame word by a
  bijection `π` of the places keeping the letters, read on the tuples of `O`. It passes the regular projections
  (`headMat_regular`), is an isometry up to the number of regular points of `b` (`headMat_iso`), carries the regular
  unit to the unit of the regular frame (`headMat_unit`) and the frame product of `O` to its product (`headMat_mul`).
* `chainK`: the column map `R''.ιᴴ H O.res.ι`, multiplicative on columns (`chainK_mul`), unital (`chainK_unit`), with
  `Kᴴ K` the number of regular points of `b` (`chainK_iso`); it preserves the point adjoints (`chainK_star`) by the
  general `colMap_star`: a multiplicative unital column map with `Kᴴ K = c` between special dagger Frobenius
  algebras in the standard form preserves the point adjoints.
* The resolution of the regular frame has the standard form (`compUnit_std`): its dimension is the number of slot
  permutations (`card_slotPerm_eq`, the maps `π_g` resolving `K ⊗ K`), which is the number of regular points of the
  frame word (`card_regular_frameWord`, the slot permutations acting freely and transitively).
* `frameChain`: the chain of the old reference into the regular frame, a `Fine.RefChain`; `chainK_pass`: the compressed
  passage of the regular frame through a carrier, after the chain, is the chain after the passage of the old frame.
* `newWord`, `places`: the word of the points of the new codes and the places of the frame word, the new points first
  and the old ones at the slots of `O` (as many as the points, by the fullness of `O`); `frameChainOf` and
  `frameChainOf_pass` are the chain and its passage at these.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker ComplexOrder

namespace FrameChain

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords)
  (O : OuterOpening F) (b : List (σ ⊕ τ)) (π : Fin C.frameWord.length ≃ Fin (b ++ oldWord τ O.sort).length)
  (hπ : ∀ i, (b ++ oldWord τ O.sort).get (π i) = C.frameWord.get i)

/-- **The head diagram of the opening**: the regular unit of `b` before the old word of `O`, carried to the frame
word. -/
abbrev head : (⟨oldWord τ O.sort⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨C.frameWord⟩ :=
  (F.toFrob.sum G M).headDiag (oldWord τ O.sort) b C.frameWord π hπ

/-- **The head diagram on the tuples of the opening.** -/
def headMat : Matrix ((F.toFrob.sum G M).word C.frameWord) (F.Tup O.sort) ℂ :=
  (mat (head F G M C O b π hπ)).submatrix id (tupWord F G M O.sort).symm

/-- The regular projection of the frame word. -/
abbrev frameP : Matrix ((F.toFrob.sum G M).word C.frameWord) ((F.toFrob.sum G M).word C.frameWord) ℂ :=
  mat ((F.toFrob.sum G M).injProj C.frameWord)

/-- The product of the regular frame, on the pairs of points. -/
abbrev frameM : Matrix ((F.toFrob.sum G M).word C.frameWord)
    ((F.toFrob.sum G M).word C.frameWord × (F.toFrob.sum G M).word C.frameWord) ℂ :=
  wordPairMul (mat ((F.toFrob.sum G M).wordMul C.frameWord ≫ (F.toFrob.sum G M).injProj C.frameWord))

/-- The unit of the regular frame. -/
abbrev frameU : Matrix ((F.toFrob.sum G M).word C.frameWord) Unit ℂ :=
  mat ((F.toFrob.sum G M).wordUnit C.frameWord ≫ (F.toFrob.sum G M).injProj C.frameWord)

/-- The unit of the old word read on the tuples is the constant column. -/
theorem wordUnit_tup :
    (mat ((F.toFrob.sum G M).wordUnit (oldWord τ O.sort))).submatrix (tupWord F G M O.sort).symm id =
      Matrix.of fun (_ : F.Tup O.sort) (_ : Unit) => (1 : ℂ) := by
  ext x u
  cases u
  exact mat_wordUnit F G M O.sort x

/-- The product of the old word read on the tuples is the frame product. -/
theorem wordMul_tup :
    (mat ((F.toFrob.sum G M).wordMul (oldWord τ O.sort))).submatrix (tupWord F G M O.sort).symm
        (fun xy : F.Tup O.sort × F.Tup O.sort => apt F G M (oldWord τ O.sort) (oldWord τ O.sort)
          ((tupWord F G M O.sort).symm xy.1) ((tupWord F G M O.sort).symm xy.2)) =
      F.frameMul O.sort := by
  ext z ⟨x, y⟩
  exact mat_wordMul F G M O.sort z x y

/-- The regular projection of the old word read on the tuples is the regular projection of the frame. -/
theorem injProj_tup :
    (mat ((F.toFrob.sum G M).injProj (oldWord τ O.sort))).submatrix (tupWord F G M O.sort).symm
        (tupWord F G M O.sort).symm = F.regularProjectionOn O.sort :=
  tmat_injProj F G M O.sort

variable (hd : ∀ x ∈ b, x ∉ oldWord τ O.sort)

include hd in
/-- **The head diagram passes the regular projections.** -/
theorem headMat_regular :
    frameP F G M C * headMat F G M C O b π hπ = headMat F G M C O b π hπ * F.regularProjectionOn O.sort := by
  have e := congrArg mat (C.headDiag_injProj (w := C.frameWord) (π := π) (hπ := hπ) hd)
  simp only [mat_comp] at e
  rw [← injProj_tup F G M O, headMat, Matrix.submatrix_mul_equiv, e]
  ext y x
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

/-- **The head diagram is an isometry up to the number of regular points of `b`.** -/
theorem headMat_iso :
    (headMat F G M C O b π hπ)ᴴ * headMat F G M C O b π hπ =
      (Fintype.card {u // Regular C.X b u} : ℂ) • 1 := by
  have e := congrArg mat (C.headDiag_iso (a := oldWord τ O.sort) (b := b) (w := C.frameWord) (π := π) (hπ := hπ))
  rw [mat_comp, mat_adjoint] at e
  have e2 : (mat (head F G M C O b π hπ))ᴴ * mat (head F G M C O b π hπ) =
      (Fintype.card {u // Regular C.X b u} : ℂ) • 1 := by
    rw [e]
    show (Fintype.card {u // Regular C.X b u} : ℂ) • (F.toFrob.sum G M).wordProj (oldWord τ O.sort) = _
    rw [wordProj_oldWord]
  rw [headMat, conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, e2]
  ext i j
  simp [Matrix.one_apply]

include hd in
/-- **The head diagram carries the regular unit of the opening to the unit of the regular frame.** -/
theorem headMat_unit :
    headMat F G M C O b π hπ * F.regularProjectionOn O.sort *
        (Matrix.of fun (_ : F.Tup O.sort) (_ : Unit) => (1 : ℂ)) = frameU F G M C := by
  have e := congrArg mat (C.regUnit_headDiag (w := C.frameWord) (π := π) (hπ := hπ) hd)
  simp only [mat_comp] at e
  rw [← injProj_tup F G M O, headMat, Matrix.submatrix_mul_equiv]
  ext y u
  cases u
  have e' := congrFun (congrFun e y) (ept F G M)
  rw [← Matrix.mul_assoc, Matrix.mul_apply (M := mat (head F G M C O b π hπ) *
    mat ((F.toFrob.sum G M).injProj (oldWord τ O.sort))), sum_tup F G M O.sort] at e'
  simp only [mat_wordUnit F G M O.sort, mul_one] at e'
  rw [Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, mul_one, id]
  exact e'

/-- **The product of a word algebra on two copies of a map of words**, read on the pairs of points. -/
theorem wordPairMul_mul_kronecker {u w : List (σ ⊕ τ)} {T : Type} [Fintype T]
    (m : Matrix ((F.toFrob.sum G M).word w) ((F.toFrob.sum G M).word (w ++ w)) ℂ)
    (f : (⟨u⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨w⟩) (e : T ≃ (F.toFrob.sum G M).word u) :
    wordPairMul m * ((mat f).submatrix id e ⊗ₖ (mat f).submatrix id e) =
      (m * mat (f ⊗ₘ f)).submatrix id
        (fun xy : T × T => (wordAppend (fun s => ((F.toFrob.sum G M).code s).H) u u).symm (e xy.1, e xy.2)) := by
  ext z ⟨x, y⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id, wordPairMul]
  rw [← (wordAppend (fun s => ((F.toFrob.sum G M).code s).H) w w).sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Equiv.symm_apply_apply]
  show _ = m z q * wordKron (mat f) (mat f) q
    ((wordAppend (fun s => ((F.toFrob.sum G M).code s).H) u u).symm (e x, e y))
  unfold wordKron
  rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply]

include hd in
/-- **The head diagram carries the frame product of the opening to the product of the regular frame.** -/
theorem headMat_mul :
    frameM F G M C * (headMat F G M C O b π hπ ⊗ₖ headMat F G M C O b π hπ) =
      headMat F G M C O b π hπ * F.regularProjectionOn O.sort * F.frameMul O.sort := by
  have e1 := congrArg mat (C.headDiag_mul (a := oldWord τ O.sort) (b := b) (w := C.frameWord) (π := π) (hπ := hπ))
  simp only [mat_comp] at e1
  have e2 := congrArg mat (C.headDiag_injProj (w := C.frameWord) (π := π) (hπ := hπ) hd)
  simp only [mat_comp] at e2
  rw [← injProj_tup F G M O, ← wordMul_tup F G M O, headMat, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, e2, frameM, wordPairMul_mul_kronecker, mat_comp, Matrix.mul_assoc, e1,
    ← Matrix.mul_assoc]
  rfl

/-- The left multiplication by a column, applied to a column, is the product of the two columns. -/
theorem leftAction_mul {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ) (a x : Matrix X Unit ℂ) :
    frobeniusLeftAction m a * x = m * columnTensor a x := by
  rw [frobeniusLeftAction, Matrix.mul_assoc, insertLeftUnit_mul_column]

/-! ### Point adjoints along a column map -/

section Star

variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}

/-- For a special dagger Frobenius matrix algebra, the left action of `a` applied to the unit is
    `a`. -/
theorem leftAction_unit_right (laws : SpecialDaggerFrobeniusMatrix m η 1) (a : Matrix X Unit ℂ) :
    frobeniusLeftAction m a * η = a := by
  rw [frobeniusLeftAction_at_unit m a η 1 laws.rightUnit, Matrix.one_mul]

/-- The left action of the point adjoint of `a` is the adjoint of the left action of `a`. -/
theorem leftAction_pointAdjoint (laws : SpecialDaggerFrobeniusMatrix m η 1) (a : Matrix X Unit ℂ) :
    frobeniusLeftAction m ((frobeniusLeftAction m a)ᴴ * η) = (frobeniusLeftAction m a)ᴴ :=
  frobeniusLeftAction_adjoint_point a laws conjTranspose_one (Matrix.one_mul m)
    (by rw [one_kronecker_one, Matrix.mul_one]) (by rw [one_kronecker_one, Matrix.mul_one])

/-- The point adjoint is an involution. -/
theorem pointAdjoint_double (laws : SpecialDaggerFrobeniusMatrix m η 1) (a : Matrix X Unit ℂ) :
    (frobeniusLeftAction m ((frobeniusLeftAction m a)ᴴ * η))ᴴ * η = a := by
  rw [leftAction_pointAdjoint laws, conjTranspose_conjTranspose, leftAction_unit_right laws]

/-- **The inner product is the unit functional of the product with the point adjoint**: `⟨u, v⟩ = ε(u♯ v)`. -/
theorem inner_eq_unit (laws : SpecialDaggerFrobeniusMatrix m η 1) (u v : Matrix X Unit ℂ) :
    uᴴ * v = ηᴴ * (frobeniusLeftAction m ((frobeniusLeftAction m u)ᴴ * η) * v) := by
  rw [leftAction_pointAdjoint laws, ← Matrix.mul_assoc, ← conjTranspose_mul, leftAction_unit_right laws]

/-- **The unit functional is tracial** in the standard form: `ε(x y) = ε(y x)`. -/
theorem unit_comm (laws : SpecialDaggerFrobeniusMatrix m η 1)
    (std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace) (x y : Matrix X Unit ℂ) :
    (ηᴴ * (frobeniusLeftAction m x * y)) () () = (ηᴴ * (frobeniusLeftAction m y * x)) () () := by
  have hp : ∀ u v : Matrix X Unit ℂ, frobeniusLeftAction m (frobeniusLeftAction m u * v) =
      frobeniusLeftAction m u * frobeniusLeftAction m v := by
    intro u v
    have h := Structure.leftAction_product laws u v
    rwa [Structure.frobeniusProduct, ← leftAction_mul] at h
  rw [std, std, hp, hp, Matrix.trace_mul_comm]

/-- **A multiplicative unital column map with `Kᴴ K = c` between special dagger Frobenius algebras in the standard
form preserves the point adjoints** at the unit: `K (L_aᴴ η) = (L'_(K a))ᴴ η'`. The difference `u` of the two sides
has `⟨u, u⟩ = 0`: each of the four inner products is `c ⟨a, a⟩`, by `⟨u, v⟩ = ε(u♯ v)`, the traciality of `ε`,
`ε' ∘ K = c ε` and the multiplicativity of `K`. -/
theorem colMap_star {m' : Matrix X' (X' × X') ℂ} {η' : Matrix X' Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1) (laws' : SpecialDaggerFrobeniusMatrix m' η' 1)
    (std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace)
    (std' : ∀ a, (η'ᴴ * a) () () = (frobeniusLeftAction m' a).trace) (K : Matrix X' X ℂ)
    (mul : ∀ a b : Matrix X Unit ℂ, K * (frobeniusLeftAction m a * b) =
      frobeniusLeftAction m' (K * a) * (K * b))
    (unit : K * η = η') (c : ℕ) (iso : Kᴴ * K = (c : ℂ) • 1) (a : Matrix X Unit ℂ) :
    K * ((frobeniusLeftAction m a)ᴴ * η) = (frobeniusLeftAction m' (K * a))ᴴ * η' := by
  have hKK : ∀ u v : Matrix X Unit ℂ, (K * u)ᴴ * (K * v) = (c : ℂ) • (uᴴ * v) := by
    intro u v
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ, iso, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  -- the point adjoint of `a`, and its square norm
  have hS : ((frobeniusLeftAction m a)ᴴ * η)ᴴ * ((frobeniusLeftAction m a)ᴴ * η) = aᴴ * a := by
    rw [inner_eq_unit laws, pointAdjoint_double laws, inner_eq_unit laws a a]
    ext u v
    cases u
    cases v
    exact unit_comm laws std _ _
  -- `⟨t, K a♯⟩ = c ⟨a♯, a♯⟩`, `t` the point adjoint of `K a`
  have h2 : ((frobeniusLeftAction m' (K * a))ᴴ * η')ᴴ * (K * ((frobeniusLeftAction m a)ᴴ * η)) =
      (c : ℂ) • (((frobeniusLeftAction m a)ᴴ * η)ᴴ * ((frobeniusLeftAction m a)ᴴ * η)) := by
    conv_rhs => rw [inner_eq_unit laws, pointAdjoint_double laws]
    rw [inner_eq_unit laws', pointAdjoint_double laws', ← mul, ← unit, hKK]
  have h4 : ((frobeniusLeftAction m' (K * a))ᴴ * η')ᴴ * ((frobeniusLeftAction m' (K * a))ᴴ * η') =
      (c : ℂ) • (aᴴ * a) := by
    rw [inner_eq_unit laws', pointAdjoint_double laws', ← hKK, inner_eq_unit laws' (K * a) (K * a)]
    ext u v
    cases u
    cases v
    exact unit_comm laws' std' _ _
  have h3 : (K * ((frobeniusLeftAction m a)ᴴ * η))ᴴ * ((frobeniusLeftAction m' (K * a))ᴴ * η') =
      (c : ℂ) • (((frobeniusLeftAction m a)ᴴ * η)ᴴ * ((frobeniusLeftAction m a)ᴴ * η)) := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, star_natCast,
      Matrix.mul_assoc] using congrArg conjTranspose h2
  rw [← sub_eq_zero]
  set u := K * ((frobeniusLeftAction m a)ᴴ * η) - (frobeniusLeftAction m' (K * a))ᴴ * η' with hu
  have hnorm : uᴴ * u = 0 := by
    rw [hu, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hKK, h2, h3, h4, hS]
    abel
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hnorm, Matrix.trace_zero])

end Star

/-! ### The column chain -/

variable {k' : ℕ} (R'' : C.FrameResolution k')

/-- The coordinates of the resolution, on the points of the frame word. -/
def Jw : Matrix ((F.toFrob.sum G M).word C.frameWord) (Fin k') ℂ := R''.ι

/-- The chain isometry `Jw` is an isometry. -/
theorem Jw_iso : (Jw F G M C R'')ᴴ * Jw F G M C R'' = 1 := R''.iso

/-- The range projection of `Jw` is the frame projection. -/
theorem Jw_range : Jw F G M C R'' * (Jw F G M C R'')ᴴ = frameP F G M C := R''.range

/-- The compressed multiplication is the frame multiplication compressed by `Jw`. -/
theorem compMul_eq : C.compMul R''.ι = (Jw F G M C R'')ᴴ * frameM F G M C * (Jw F G M C R'' ⊗ₖ Jw F G M C R'') :=
  rfl

/-- The compressed unit is the frame unit compressed by `Jw`. -/
theorem compUnit_eq : C.compUnit R''.ι = (Jw F G M C R'')ᴴ * frameU F G M C := rfl

/-- **The column chain** `R''.ιᴴ H O.res.ι` of the old reference into the regular frame. -/
def chainK : Matrix (Fin k') (Fin O.k) ℂ :=
  (Jw F G M C R'')ᴴ * headMat F G M C O b π hπ * O.res.ι

/-- The regular projection fixes the restriction isometry. -/
theorem res_regular_ι : F.regularProjectionOn O.sort * O.res.ι = O.res.ι := by
  rw [← O.res.range, Matrix.mul_assoc, O.res.iso, Matrix.mul_one]

/-- The unit column of the restriction is the compressed all-ones column. -/
theorem unitCol_eq_ones : O.res.unitCol = O.res.ιᴴ * Matrix.of fun (_ : F.Tup O.sort) (_ : Unit) => (1 : ℂ) := by
  ext i u
  simp [CodeFamily.SlotResolution.unitCol, Matrix.mul_apply, dotProduct, CodeFamily.frameUnit, Matrix.mulVec]

include hd in
/-- **The column chain sends the unit to the unit.** -/
theorem chainK_unit : chainK F G M C O b π hπ R'' * O.res.unitCol = C.compUnit R''.ι := by
  rw [unitCol_eq_ones, chainK, compUnit_eq, ← headMat_unit F G M C O b π hπ hd, ← O.res.range]
  simp only [Matrix.mul_assoc]

include hd in
/-- **`Kᴴ K` is the number of regular points of `b`.** -/
theorem chainK_iso : (chainK F G M C O b π hπ R'')ᴴ * chainK F G M C O b π hπ R'' =
    (Fintype.card {u // Regular C.X b u} : ℂ) • 1 := by
  calc (chainK F G M C O b π hπ R'')ᴴ * chainK F G M C O b π hπ R''
      = O.res.ιᴴ * ((headMat F G M C O b π hπ)ᴴ * (frameP F G M C * headMat F G M C O b π hπ)) * O.res.ι := by
        rw [chainK, ← Jw_range F G M C R'']
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = O.res.ιᴴ * ((headMat F G M C O b π hπ)ᴴ * headMat F G M C O b π hπ) *
          (F.regularProjectionOn O.sort * O.res.ι) := by
        rw [headMat_regular F G M C O b π hπ hd]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [headMat_iso, res_regular_ι, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, O.res.iso]

include hd in
/-- **The column chain is multiplicative on columns.** -/
theorem chainK_mul (a x : Matrix (Fin O.k) Unit ℂ) :
    chainK F G M C O b π hπ R'' * (frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a * x) =
      frobeniusLeftAction (C.compMul R''.ι) (chainK F G M C O b π hπ R'' * a) *
        (chainK F G M C O b π hπ R'' * x) := by
  have hJ : ∀ y : Matrix (Fin O.k) Unit ℂ,
      Jw F G M C R'' * (chainK F G M C O b π hπ R'' * y) = headMat F G M C O b π hπ * (O.res.ι * y) := by
    intro y
    rw [chainK, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Jw_range,
      headMat_regular F G M C O b π hπ hd, Matrix.mul_assoc _ (F.regularProjectionOn O.sort), res_regular_ι]
    simp only [Matrix.mul_assoc]
  rw [leftAction_mul, leftAction_mul, ← F.compMul_eq_compMulOf, CodeFamily.compMul, compMul_eq]
  calc chainK F G M C O b π hπ R'' * (O.res.ιᴴ * F.frameMul O.sort * (O.res.ι ⊗ₖ O.res.ι) * columnTensor a x)
      = (Jw F G M C R'')ᴴ * (headMat F G M C O b π hπ * F.regularProjectionOn O.sort * F.frameMul O.sort) *
          columnTensor (O.res.ι * a) (O.res.ι * x) := by
        rw [chainK, ← O.res.range, Matrix.mul_assoc _ (O.res.ι ⊗ₖ O.res.ι), kronecker_mul_columnTensor]
        simp only [Matrix.mul_assoc]
    _ = (Jw F G M C R'')ᴴ * (frameM F G M C * (headMat F G M C O b π hπ ⊗ₖ headMat F G M C O b π hπ)) *
          columnTensor (O.res.ι * a) (O.res.ι * x) := by
        rw [headMat_mul F G M C O b π hπ hd]
    _ = (Jw F G M C R'')ᴴ * frameM F G M C *
          columnTensor (headMat F G M C O b π hπ * (O.res.ι * a)) (headMat F G M C O b π hπ * (O.res.ι * x)) := by
        rw [← kronecker_mul_columnTensor (headMat F G M C O b π hπ) (headMat F G M C O b π hπ) (O.res.ι * a)
          (O.res.ι * x)]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← hJ, ← hJ, ← kronecker_mul_columnTensor (Jw F G M C R'') (Jw F G M C R'')
          (chainK F G M C O b π hπ R'' * a) (chainK F G M C O b π hπ R'' * x)]
        simp only [Matrix.mul_assoc]

include hd in
/-- **The column chain preserves the point adjoints at the unit**, for a frame resolution in the standard form. -/
theorem chainK_star (std' : ∀ a, ((C.compUnit R''.ι)ᴴ * a) () () = (frobeniusLeftAction (C.compMul R''.ι) a).trace)
    (a : Matrix (Fin O.k) Unit ℂ) :
    chainK F G M C O b π hπ R'' * ((frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a)ᴴ * O.res.unitCol) =
      (frobeniusLeftAction (C.compMul R''.ι) (chainK F G M C O b π hπ R'' * a))ᴴ * C.compUnit R''.ι :=
  colMap_star O.res.specialDaggerFrobenius R''.frobenius O.res.unitValue_eq_leftTrace std'
    (chainK F G M C O b π hπ R'') (chainK_mul F G M C O b π hπ hd R'') (chainK_unit F G M C O b π hπ hd R'')
    (Fintype.card {u // Regular C.X b u}) (chainK_iso F G M C O b π hπ hd R'') a

/-! ### The standard form of the regular frame -/

/-- **The regular points of the frame word are as many as the slot permutations** (Lemma 13.27: these act freely and
transitively on the regular points). -/
theorem card_regular_frameWord :
    Fintype.card {u // Regular C.X C.frameWord u} = Fintype.card C.SlotPerm := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, Regular C.X C.frameWord x := ⟨_, C.regular_framePoint⟩
  have hreg : ∀ g x, Regular C.X C.frameWord (C.slotEquiv g x) ↔ Regular C.X C.frameWord x := fun g x =>
    regular_permEquiv C.X _ _ _ _ x
  symm
  refine Fintype.card_congr (Equiv.ofBijective (fun g => ⟨C.slotEquiv g x₀, (hreg g x₀).2 hx₀⟩) ⟨?_, ?_⟩)
  · intro g h hgh
    have e : C.slotEquiv g x₀ = C.slotEquiv h x₀ := congrArg Subtype.val hgh
    have e' : C.slotEquiv (h⁻¹ * g) x₀ = x₀ := by
      rw [C.slotEquiv_mul, Equiv.trans_apply, e, ← Equiv.trans_apply, ← C.slotEquiv_mul, inv_mul_cancel,
        C.slotEquiv_one, Equiv.refl_apply]
    exact (inv_mul_eq_one.mp (C.eq_one_of_slotEquiv_eq hx₀ e')).symm
  · rintro ⟨y, hy⟩
    obtain ⟨c, hc⟩ := C.exists_slotEquiv_eq hx₀ hy
    exact ⟨c, Subtype.ext hc⟩

include R'' in
/-- **The dimension of a resolution of the regular frame is the number of slot permutations** (Lemma 13.27: the maps
`π_g` resolve `K ⊗ K`, so `|Γ| k = k²`). -/
theorem card_slotPerm_eq (hk : 0 < k') : Fintype.card C.SlotPerm = k' := by
  have h := congrArg Matrix.trace R''.toResolvedFrame.pi_complete
  rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin] at h
  have h2 : ∀ g : C.SlotPerm, ((framePi R''.toResolvedFrame.mul R''.toResolvedFrame.α g)ᴴ *
      framePi R''.toResolvedFrame.mul R''.toResolvedFrame.α g).trace = k' := by
    intro g
    rw [Matrix.trace_mul_comm, R''.toResolvedFrame.pi_orth g g]
    simp
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  push_cast at h
  have hk' : (k' : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  exact_mod_cast mul_right_cancel₀ hk' h

/-- The unit of the regular frame is supported on the regular projection. -/
theorem frameP_frameU : frameP F G M C * frameU F G M C = frameU F G M C := C.frameCode.supp.unitSupport

include R'' in
/-- **A resolution of the regular frame is nonzero.** -/
theorem k_pos : 0 < k' := by
  rcases Nat.eq_zero_or_pos k' with h | h
  · exfalso
    subst h
    have h0 : frameP F G M C = 0 := by
      rw [← Jw_range F G M C R'']
      ext i j
      simp [Matrix.mul_apply]
    have hu : frameU F G M C = 0 := by rw [← frameP_frameU, h0, Matrix.zero_mul]
    have hn := (C.frameCode_unit_norm).2
    have e := (C.frameCode_unit_norm).1
    have e' : ((frameU F G M C)ᴴ * frameU F G M C) () () = 0 := by rw [hu]; simp
    rw [show ((frameU F G M C)ᴴ * frameU F G M C) () () = (C.frameCode.ηᴴ * C.frameCode.η) () () from rfl, e]
      at e'
    exact absurd (by exact_mod_cast e') hn.ne'
  · exact h

/-- **The unit of the resolution has squared norm its dimension.** -/
theorem compUnit_norm : ((C.compUnit R''.ι)ᴴ * C.compUnit R''.ι) () () = Fintype.card (Fin k') := by
  have e : (C.compUnit R''.ι)ᴴ * C.compUnit R''.ι = (frameU F G M C)ᴴ * frameU F G M C := by
    rw [compUnit_eq, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Jw F G M C R''), Jw_range, frameP_frameU]
  rw [e, show ((frameU F G M C)ᴴ * frameU F G M C) () () = (C.frameCode.ηᴴ * C.frameCode.η) () () from rfl,
    (C.frameCode_unit_norm).1, card_regular_frameWord, card_slotPerm_eq F G M C R'' (k_pos F G M C R''),
    Fintype.card_fin]

/-- **The resolution of the regular frame has the standard form**: its unit functional is the trace of the left
regular action. -/
theorem compUnit_std (a : Matrix (Fin k') Unit ℂ) :
    ((C.compUnit R''.ι)ᴴ * a) () () = (frobeniusLeftAction (C.compMul R''.ι) a).trace :=
  Fine.std_of_unitNorm R''.frobenius (compUnit_norm F G M C R'') a

/-! ### The chain of the reference -/

include hd in
/-- **The chain of the old reference into the regular frame** (Theorem 13.16, Lemma 13.19 and
Section 15): the column map
`R''.ιᴴ H O.res.ι`, multiplicative, unital, compatible with the point adjoints, with `Kᴴ K` the number of regular
points of `b`. -/
def frameChain (hb : 0 < Fintype.card {u // Regular C.X b u}) :
    Fine.RefChain O.res (C.compMul R''.ι) (C.compUnit R''.ι) where
  laws := R''.frobenius
  std := compUnit_std F G M C R''
  K := chainK F G M C O b π hπ R''
  mul := chainK_mul F G M C O b π hπ hd R''
  unit := chainK_unit F G M C O b π hπ hd R''
  star := chainK_star F G M C O b π hπ hd R'' (compUnit_std F G M C R'')
  c := (Fintype.card {u // Regular C.X b u} : ℂ)
  c_ne := by exact_mod_cast hb.ne'
  iso := chainK_iso F G M C O b π hπ hd R''

/-! ### The passage of the chain -/

section Pass

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Entries of `A (B ⊗ₖ 1)`. -/
theorem mul_kronecker_one_entry {T₁ T₂ T₃ : Type} [Fintype T₂] (A : Matrix (Y × T₁) (T₂ × Y) ℂ)
    (B : Matrix T₂ T₃ ℂ) (y' : Y) (c : T₁) (x : T₃) (y : Y) :
    (A * (B ⊗ₖ (1 : Matrix Y Y ℂ))) (y', c) (x, y) = ∑ q, A (y', c) (q, y) * B q x := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single y (fun z _ h => by rw [kroneckerMap_apply, Matrix.one_apply_ne h, mul_zero, mul_zero])
    (by simp), kroneckerMap_apply, Matrix.one_apply_eq, mul_one]

/-- Entries of `(1 ⊗ₖ B) A`. -/
theorem one_kronecker_mul_entry {T₀ T₁ T₂ : Type} [Fintype T₁] (A : Matrix (Y × T₁) (T₂ × Y) ℂ)
    (B : Matrix T₀ T₁ ℂ) (y' : Y) (c : T₀) (x : T₂) (y : Y) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ B) * A) (y', c) (x, y) = ∑ q, B c q * A (y', q) (x, y) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y' (fun z _ h => Finset.sum_eq_zero
    fun q _ => by rw [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm h), zero_mul, zero_mul]) (by simp)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [kroneckerMap_apply, Matrix.one_apply_eq, one_mul]

variable (V : F.Carrier Y) (W : (F.toFrob.sum G M).Carrier Y) (hW : ∀ c, W.pass (Sum.inl c) = V.pass c)

include hW in
/-- **The cable of the carrier over the frame word carries the head diagram to the passage of the old frame**
(Lemma 13.19: the cable passes every code diagram, and over the old word it is the passage of the old frame). -/
theorem cable_headMat :
    W.cable C.frameWord * (headMat F G M C O b π hπ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ headMat F G M C O b π hπ) * F.framePassage V O.sort := by
  have hn : W.cable C.frameWord * (mat (head F G M C O b π hπ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ mat (head F G M C O b π hπ)) * W.cable (oldWord τ O.sort) :=
    W.cable_natural (mat_isDiagram (head F G M C O b π hπ))
  rw [cable_oldWord F G M V W hW O.sort] at hn
  ext ⟨y', c⟩ ⟨x, y⟩
  have e := congrFun (congrFun hn (y', c)) ((tupWord F G M O.sort).symm x, y)
  rw [mul_kronecker_one_entry, one_kronecker_mul_entry] at e
  rw [mul_kronecker_one_entry, one_kronecker_mul_entry]
  refine e.trans ?_
  refine Fintype.sum_equiv (tupWord F G M O.sort) _ _ fun r => ?_
  simp only [headMat, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply]

include hd hW in
/-- **The passage tie** (Lemmas 13.19 and 15.17): the compressed passage of the regular frame through the carrier,
after the chain, is the chain after the compressed passage of the old frame. -/
theorem chainK_pass :
    passCompress R''.ι (C.framePass W) * (chainK F G M C O b π hπ R'' ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ chainK F G M C O b π hπ R'') * F.compPass V O.sort O.res.ι := by
  have hJK : Jw F G M C R'' * chainK F G M C O b π hπ R'' = headMat F G M C O b π hπ * O.res.ι := by
    rw [chainK, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Jw_range, headMat_regular F G M C O b π hπ hd,
      Matrix.mul_assoc, res_regular_ι]
  have hK : chainK F G M C O b π hπ R'' * O.res.ιᴴ =
      (Jw F G M C R'')ᴴ * headMat F G M C O b π hπ * F.regularProjectionOn O.sort := by
    rw [chainK, Matrix.mul_assoc _ O.res.ι, O.res.range]
  have hreg := F.framePassage_regular V O.sort
  have k1 : ∀ {A B : Type} [Fintype B] {D : Type} (P : Matrix A B ℂ) (Q : Matrix B D ℂ),
      (P ⊗ₖ (1 : Matrix Y Y ℂ)) * (Q ⊗ₖ (1 : Matrix Y Y ℂ)) = (P * Q) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    intro A B _ D P Q
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have k2 : ∀ {A B : Type} [Fintype B] {D : Type} (P : Matrix A B ℂ) (Q : Matrix B D ℂ),
      ((1 : Matrix Y Y ℂ) ⊗ₖ P) * ((1 : Matrix Y Y ℂ) ⊗ₖ Q) = (1 : Matrix Y Y ℂ) ⊗ₖ (P * Q) := by
    intro A B _ D P Q
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  show ((1 : Matrix Y Y ℂ) ⊗ₖ (Jw F G M C R'')ᴴ) * W.cable C.frameWord * (Jw F G M C R'' ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (chainK F G M C O b π hπ R'' ⊗ₖ (1 : Matrix Y Y ℂ)) =
    ((1 : Matrix Y Y ℂ) ⊗ₖ chainK F G M C O b π hπ R'') *
      (((1 : Matrix Y Y ℂ) ⊗ₖ O.res.ιᴴ) * F.framePassage V O.sort * (O.res.ι ⊗ₖ (1 : Matrix Y Y ℂ)))
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ (Jw F G M C R'')ᴴ) * W.cable C.frameWord * (Jw F G M C R'' ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (chainK F G M C O b π hπ R'' ⊗ₖ (1 : Matrix Y Y ℂ))
      = ((1 : Matrix Y Y ℂ) ⊗ₖ (Jw F G M C R'')ᴴ) * (W.cable C.frameWord *
          (headMat F G M C O b π hπ ⊗ₖ (1 : Matrix Y Y ℂ))) * (O.res.ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc _ (Jw F G M C R'' ⊗ₖ _), k1, hJK, ← k1]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ ((Jw F G M C R'')ᴴ * headMat F G M C O b π hπ)) * F.framePassage V O.sort *
          (O.res.ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [cable_headMat F G M C O b π hπ V W hW, ← k2]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ ((Jw F G M C R'')ᴴ * headMat F G M C O b π hπ)) *
          (((1 : Matrix Y Y ℂ) ⊗ₖ F.regularProjectionOn O.sort) * F.framePassage V O.sort) *
          (O.res.ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [← hreg]
        simp only [Matrix.mul_assoc]
        rw [k1, res_regular_ι]
    _ = _ := by
        rw [← Matrix.mul_assoc, k2, ← hK, ← k2]
        simp only [Matrix.mul_assoc]

end Pass

/-! ### The new word and the places of the frame word -/

section Places

/-- The points of the new codes, numbered. -/
def newPoint : Fin (Fintype.card (Σ t, C.X (Sum.inr t))) ≃ Σ t, C.X (Sum.inr t) := C.newEnum.symm

/-- **The new word**: the letters of the points of the new codes, one place for each point. -/
abbrev newWord : List (σ ⊕ τ) := List.ofFn fun i => (Sum.inr (newPoint F G M C i).1 : σ ⊕ τ)

/-- The places of the points of the new codes in the new word. -/
def newPos : (Σ t, C.X (Sum.inr t)) ≃ Fin (newWord F G M C).length :=
  (newPoint F G M C).symm.trans (finCongr List.length_ofFn.symm)

/-- The letter of the new word at the position of a new slot is its sort. -/
theorem newWord_get (a : Σ t, C.X (Sum.inr t)) : (newWord F G M C).get (newPos F G M C a) = Sum.inr a.1 := by
  rw [List.get_ofFn]
  simp [newPos]

omit [Fintype σ] [DecidableEq σ] in
/-- The letter of a sort word at a slot is the sort of the slot. -/
theorem sortWord_get {α : Type} : ∀ {N : ℕ} (s : Fin N → α) (i : Fin N),
    (sortWord s).get (Fin.cast (sortWord_length s).symm i) = s i
  | 0, _, i => i.elim0
  | N + 1, s, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have h := sortWord_get (fun k : Fin N => s k.succ) j
      simp only [List.get_eq_getElem, Fin.val_cast] at h ⊢
      simpa [sortWord] using h

/-- Every letter of an old word is an old sort. -/
theorem mem_oldWord {N : ℕ} (s : Fin N → σ) {x : σ ⊕ τ} (hx : x ∈ oldWord τ s) : ∃ c, x = Sum.inl c := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨s (Fin.cast (sortWord_length _) i), ?_⟩
  have h := sortWord_get (fun j => (Sum.inl (s j) : σ ⊕ τ)) (Fin.cast (sortWord_length _) i)
  simp only [Fin.cast_cast, Fin.cast_eq_self] at h
  exact h

/-- **The new word shares no letter with the old word.** -/
theorem newWord_disjoint : ∀ x ∈ newWord F G M C, x ∉ oldWord τ O.sort := by
  intro x hx hx'
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨c, hc⟩ := mem_oldWord O.sort hx'
  exact Sum.inr_ne_inl hc

/-- **The new word has a regular point**: each place carries its own point. -/
theorem newWord_regular : 0 < Fintype.card {u // Regular C.X (newWord F G M C) u} := by
  have hg : ∀ p, (⟨Sum.inr ((newPos F G M C).symm p).1, ((newPos F G M C).symm p).2⟩ : Σ c, C.X c).1 =
      (newWord F G M C).get p := by
    intro p
    have h := newWord_get F G M C ((newPos F G M C).symm p)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  refine Fintype.card_pos_iff.mpr ⟨⟨pointOf C.X _ _ hg, ?_⟩⟩
  rw [Regular, entry_pointOf]
  intro p q h
  have h' := congrArg (fun z : Σ c, C.X c => z) h
  simp only [Sigma.mk.injEq] at h'
  apply (newPos F G M C).symm.injective
  ext
  · exact Sum.inr_injective h'.1
  · exact h'.2

/-- The points of an old code are as many as the slots of its sort in the opening. -/
theorem card_old (s : σ) : Fintype.card (C.X (Sum.inl s)) = Fintype.card {j // O.sort j = s} := by
  have h1 := C.card_eq (Sum.inl s)
  have h2 : (((F.toFrob.sum G M).code (Sum.inl s)).ηᴴ * ((F.toFrob.sum G M).code (Sum.inl s)).η) () () =
      Fintype.card (F.X s) := by
    show ((unitColumn (F.X s))ᴴ * unitColumn (F.X s)) () () = _
    simp [unitColumn, Matrix.mul_apply]
  have h3 := O.full s
  rw [Fintype.card_subtype]
  have h4 : (Fintype.card (C.X (Sum.inl s)) : ℂ) = Fintype.card (F.X s) := h1.trans h2
  rw [← h3] at h4
  exact_mod_cast h4

/-- The places of the points of the old codes, at the slots of the opening. -/
def oldPos : (Σ s, C.X (Sum.inl s)) ≃ Fin (oldWord τ O.sort).length :=
  (Equiv.sigmaCongrRight fun s => Fintype.equivOfCardEq (card_old F G M C O s)).trans
    ((Equiv.sigmaFiberEquiv O.sort).trans (finCongr (sortWord_length _).symm))

/-- The letter of the old word at the position of an old slot is its sort. -/
theorem oldWord_get (a : Σ s, C.X (Sum.inl s)) :
    (oldWord τ O.sort).get (oldPos F G M C O a) = Sum.inl a.1 := by
  have h := sortWord_get (fun j => (Sum.inl (O.sort j) : σ ⊕ τ))
    ((Fintype.equivOfCardEq (card_old F G M C O a.1)) a.2).1
  rw [((Fintype.equivOfCardEq (card_old F G M C O a.1)) a.2).2] at h
  exact h

/-- **The places of the frame word**: the points of the new codes first, then those of the old codes at the slots of
the opening. -/
def places : Fin C.frameWord.length ≃ Fin (newWord F G M C ++ oldWord τ O.sort).length :=
  C.framePos.symm.trans ((Equiv.sumSigmaDistrib C.X).trans ((Equiv.sumComm _ _).trans
    (((newPos F G M C).sumCongr (oldPos F G M C O)).trans (finSumFinEquiv.trans
      (finCongr List.length_append.symm)))))

/-- **The places keep the letters.** -/
theorem places_get (i : Fin C.frameWord.length) :
    (newWord F G M C ++ oldWord τ O.sort).get (places F G M C O i) = C.frameWord.get i := by
  obtain ⟨a, rfl⟩ := C.framePos.surjective i
  rw [C.frameWord_get]
  rcases a with ⟨c | t, x⟩
  · have h := oldWord_get F G M C O ⟨c, x⟩
    simp only [places, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumSigmaDistrib_apply, Equiv.sumComm_apply,
      Sum.swap_inl, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, List.get_eq_getElem,
      finCongr_apply, Fin.val_cast, Fin.val_natAdd] at h ⊢
    rw [List.getElem_append_right (by omega)]
    simpa using h
  · have h := newWord_get F G M C ⟨t, x⟩
    simp only [places, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumSigmaDistrib_apply, Equiv.sumComm_apply,
      Sum.swap_inr, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, List.get_eq_getElem,
      finCongr_apply, Fin.val_cast, Fin.val_castAdd] at h ⊢
    rw [List.getElem_append_left]
    exact h

/-- **The chain of the old reference into the regular frame**, at the new word and the places of the frame word. -/
def frameChainOf : Fine.RefChain O.res (C.compMul R''.ι) (C.compUnit R''.ι) :=
  frameChain F G M C O (newWord F G M C) (places F G M C O) (places_get F G M C O)
    (newWord_disjoint F G M C O) R'' (newWord_regular F G M C)

end Places

section PlacesPass

variable {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) (W : (F.toFrob.sum G M).Carrier Y)
  (hW : ∀ c, W.pass (Sum.inl c) = V.pass c)

include hW in
/-- **The passage tie of the chain** at the new word and the places of the frame word. -/
theorem frameChainOf_pass :
    passCompress R''.ι (C.framePass W) * ((frameChainOf F G M C O R'').K ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (frameChainOf F G M C O R'').K) * F.compPass V O.sort O.res.ι :=
  chainK_pass F G M C O (newWord F G M C) (places F G M C O) (places_get F G M C O) (newWord_disjoint F G M C O)
    R'' V W hW

end PlacesPass

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
