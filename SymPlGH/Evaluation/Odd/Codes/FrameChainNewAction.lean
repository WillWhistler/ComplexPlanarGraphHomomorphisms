module

public import SymPlGH.Evaluation.Odd.Codes.FrameChainGenerators

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right action of an element of the new places on the range of the chain (Lemma 13.19 and Section 15)

Lemma 13.19 (the right action of the reference on the opening through the passage), Section 15.

The right multiplication by a vector cut by a central projection is the projection after the right multiplication
(`rightMulM_central`). So the right action of the regular frame through the passage of a carrier, at the element of a
vector of the frame word, restricted to the range of the chain, is the full right action of the vector through the cable
of the carrier over the frame word, between the head diagram on the old coordinates and the compression
(`openedRight_regElt_chain`).

At an element of the new places (the column `n` of `b` beside the unit of the old word), the permutation diagram of the
places carries this to the cable over `b` followed by the old word (`newCable`). The regular points of the frame word
have regular parts on both words (`permDiag_injProj_right`), so the compression after the permutation diagram absorbs
the regular projection of the old word, resolved by the columns of `b` beside the regular tuples (`placeMat`,
`sum_placeMat`); each such column compresses to the element of the new places at the column after the chain
(`ι_permMat_placeMat`, from `regElt_prodCol`). Hence the right action on the range of the chain is a sum over the
columns of `b` of these elements after the action of the new places on the old opening (`newPlaceAct`,
`openedRight_newElt_chain`), and a map of the old openings commuting with these actions realizes to a map natural at
the element on the range of the chain (`realizeMat_newElt_chain`). The action passes the new letter through the old
tuples by the passages of the old codes through the new codes; these can move the old points, so the action is not in
general a product of an action on the tuples and an action on the carrier.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

/-- **The right multiplication by a vector cut by a central projection** is the projection after the right
multiplication. -/
theorem rightMulM_central {G : Type} [Fintype G] [DecidableEq G] (m : Matrix G (G × G) ℂ) (P : Matrix G G ℂ)
    (hc : m * ((1 : Matrix G G ℂ) ⊗ₖ P) = P * m) (z : G → ℂ) : rightMulM m (P *ᵥ z) = P * rightMulM m z := by
  ext k' k
  have h : ∀ r, ∑ s, m k' (k, s) * P s r = ∑ j, P k' j * m j (k, r) := by
    intro r
    have e := congrFun (congrFun hc k') (k, r)
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, Finset.sum_ite_eq,
      Finset.sum_ite_eq'] using e
  simp only [rightMulM, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  calc ∑ s, ∑ r, m k' (k, s) * (P s r * z r) = ∑ r, (∑ s, m k' (k, s) * P s r) * z r := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ r, (∑ j, P k' j * m j (k, r)) * z r := by simp only [h]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

namespace FrameChain

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords)
  (O : OuterOpening F) {b : List (σ ⊕ τ)} {π : Fin C.frameWord.length ≃ Fin (b ++ oldWord τ O.sort).length}
  {hπ : ∀ i, (b ++ oldWord τ O.sort).get (π i) = C.frameWord.get i} {k' : ℕ} (R'' : C.FrameResolution k')

include hπ in
/-- The chain decompressed is the head diagram on the old coordinates. -/
theorem ι_mul_chainK (hd : ∀ x ∈ b, x ∉ oldWord τ O.sort) :
    R''.ι * chainK F G M C O b π hπ R'' = headMat F G M C O b π hπ * O.res.ι := by
  show Jw F G M C R'' * chainK F G M C O b π hπ R'' = headMat F G M C O b π hπ * O.res.ι
  rw [chainK, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Jw_range, headMat_regular F G M C O b π hπ hd,
    Matrix.mul_assoc, res_regular_ι]

/-- **The right action of the regular frame at the element of a vector, on the range of the chain**: the full right
action of the vector through the cable of the carrier over the frame word, between the decompressed chain and the
compression. -/
theorem openedRight_regElt_chain {Y : Type} [Fintype Y] [DecidableEq Y]
    (W : (F.toFrob.sum G M).Carrier Y) (v : Matrix C.frameCode.H Unit ℂ) :
    openedRight (C.compMul R''.ι) (C.compUnit R''.ι) (R''.carrierPass W)
        ((R''.regElt v : regularAlg (C.compMul R''.ι) R''.frobenius) : Matrix (Fin k') (Fin k') ℂ) *
        (chainK F G M C O b π hπ R'' ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (R''.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((C.framePass W)ᴴ *
        ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM C.fullMul (fun i => v i ())) * C.framePass W) *
        ((R''.ι * chainK F G M C O b π hπ R'') ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hTη : (R''.regElt v : Matrix (Fin k') (Fin k') ℂ) * C.compUnit R''.ι = R''.ιᴴ * v := by
    show frobeniusLeftAction (C.compMul R''.ι) (R''.ιᴴ * v) * C.compUnit R''.ι = R''.ιᴴ * v
    rw [frobeniusLeftAction_at_unit _ _ _ 1 R''.frobenius.rightUnit, Matrix.one_mul]
  have hv : (R''.ι *ᵥ fun i => ((R''.regElt v : Matrix (Fin k') (Fin k') ℂ) * C.compUnit R''.ι) i ()) =
      C.frameCode.P *ᵥ fun i => v i () := by
    rw [hTη, ← R''.range]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hR := rightMulM_central C.fullMul C.frameCode.P C.fullMul_mul_one_kronecker_P (fun i => v i ())
  have hreg : (C.framePass W)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ C.frameCode.P) =
      (C.frameCode.P ⊗ₖ (1 : Matrix Y Y ℂ)) * (C.framePass W)ᴴ := by
    have e := congrArg conjTranspose (R''.framePass_range W)
    rw [R''.range] at e
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, C.frameCode.adj] at e
    exact e.symm
  have h1 : (1 : Matrix Y Y ℂ) ⊗ₖ (C.frameCode.P * rightMulM C.fullMul (fun i => v i ())) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ C.frameCode.P) * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM C.fullMul (fun i => v i ())) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have h2 : (R''.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (C.frameCode.P ⊗ₖ (1 : Matrix Y Y ℂ)) =
      R''.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [← mul_kronecker_mul, R''.conjTranspose_ι_mul_P, Matrix.one_mul]
  have h3 : (R''.ι ⊗ₖ (1 : Matrix Y Y ℂ)) * (chainK F G M C O b π hπ R'' ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (R''.ι * chainK F G M C O b π hπ R'') ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [FrobCodeFamily.Coords.FrameResolution.openedRight_carrierPass, hv, hR, h1, ← Matrix.mul_assoc _ _
    ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM C.fullMul (fun i => v i ())), hreg, ← h3]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (R''.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)), h2]

/-! ### The right action at the elements of the new places, on the range of the chain -/

section NewPlaces

variable (b π hπ) in
/-- The matrix of the permutation diagram of the places, on the coordinates of the frame code. -/
abbrev permMatH : Matrix C.frameCode.H ((F.toFrob.sum G M).word (b ++ oldWord τ O.sort)) ℂ :=
  permMat F G M C O b π hπ

include hπ in
/-- **The regular points of the frame word have regular parts on the old word**: the regular projection of the old
word beside the identity of `b`, before the permutation diagram, is absorbed by the regular projection of the frame
word. -/
theorem permDiag_injProj_right (hd : ∀ x ∈ b, x ∉ oldWord τ O.sort) :
    (F.toFrob.sum G M).idLeft b ((F.toFrob.sum G M).injProj (oldWord τ O.sort)) ≫
        (F.toFrob.sum G M).permDiag C.frameWord (b ++ oldWord τ O.sort) π hπ ≫
          (F.toFrob.sum G M).injProj C.frameWord =
      (F.toFrob.sum G M).permDiag C.frameWord (b ++ oldWord τ O.sort) π hπ ≫
        (F.toFrob.sum G M).injProj C.frameWord := by
  apply C.read_injective
  simp only [C.read_comp, C.read_idLeft, C.read_permDiag, C.read_injProj]
  ext y x
  obtain ⟨⟨x1, x2⟩, rfl⟩ := (wordAppend C.X b (oldWord τ O.sort)).symm.surjective x
  simp only [dInd, Matrix.mul_apply, wordKron, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Equiv.apply_symm_apply,
    SymPlGH.OrderedCoordinateMatrix.ofEquiv_apply]
  by_cases hy : Regular C.X C.frameWord y
  · by_cases he : y = permEquiv C.X (b ++ oldWord τ O.sort) C.frameWord π hπ
        ((wordAppend C.X b (oldWord τ O.sort)).symm (x1, x2))
    · have hr := (regular_permEquiv C.X _ _ π hπ _).mp (he ▸ hy)
      have hb := ((regular_append_iff C.X b (oldWord τ O.sort) hd _).mp hr).2
      rw [Equiv.apply_symm_apply] at hb
      rw [Finset.sum_eq_single ((wordAppend C.X b (oldWord τ O.sort)).symm (x1, x2))]
      · simp [he, hb]
      · intro z _ hz
        have hz' : ∀ h1 : (wordAppend C.X b (oldWord τ O.sort) z).1 = x1,
            (wordAppend C.X b (oldWord τ O.sort) z).2 ≠ x2 :=
          fun h1 h2 => hz ((Equiv.eq_symm_apply _).mpr (Prod.ext h1 h2))
        by_cases h1 : (wordAppend C.X b (oldWord τ O.sort) z).1 = x1
        · simp [h1, hz' h1]
        · simp [h1]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp [he]
      · intro z _
        by_cases hz : z = (wordAppend C.X b (oldWord τ O.sort)).symm (x1, x2)
        · subst hz
          simp [he]
        · have hz' : ∀ h1 : (wordAppend C.X b (oldWord τ O.sort) z).1 = x1,
              (wordAppend C.X b (oldWord τ O.sort) z).2 ≠ x2 :=
            fun h1 h2 => hz ((Equiv.eq_symm_apply _).mpr (Prod.ext h1 h2))
          by_cases h1 : (wordAppend C.X b (oldWord τ O.sort) z).1 = x1
          · simp [h1, hz' h1]
          · simp [h1]
  · simp [hy]

variable (b) in
/-- **The tuples of the opening beside a column of the identity of `b`**: the matrix sending a tuple coordinate `ξ`
to the column of `b` at `β` (a column of the identity of the word `b`) beside the decompressed tuple `ι ξ`. -/
def placeMat (β : (F.toFrob.sum G M).word b) :
    Matrix ((F.toFrob.sum G M).word (b ++ oldWord τ O.sort)) (Fin O.k) ℂ :=
  Matrix.of fun p ξ => (F.toFrob.sum G M).wordProj b (wordAppend _ b (oldWord τ O.sort) p).1 β *
    O.res.ι (tupWord F G M O.sort (wordAppend _ b (oldWord τ O.sort) p).2) ξ

variable (b) in
/-- The column of the identity of `b` at `β`. -/
def placeColumn (β : (F.toFrob.sum G M).word b) : Matrix ((F.toFrob.sum G M).word b) Unit ℂ :=
  Matrix.of fun q _ => (F.toFrob.sum G M).wordProj b q β

/-- The placed matrix of a coordinate applied to a column is the product column. -/
theorem placeMat_mul (β : (F.toFrob.sum G M).word b) (x : Matrix (Fin O.k) Unit ℂ) :
    placeMat F G M O b β * x =
      prodCol F G M O b (placeColumn F G M b β) ((O.res.ι * x).submatrix (tupWord F G M O.sort) id) := by
  ext p u
  cases u
  simp only [placeMat, placeColumn, prodCol, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, id,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The columns of the identity of `b` beside the regular tuples resolve the regular projection of the old word.** -/
theorem sum_placeMat :
    ∑ β, placeMat F G M O b β * (placeMat F G M O b β)ᴴ =
      wordKron ((F.toFrob.sum G M).wordProj b) (mat ((F.toFrob.sum G M).injProj (oldWord τ O.sort))) := by
  have hP : (F.toFrob.sum G M).wordProj b * ((F.toFrob.sum G M).wordProj b)ᴴ = (F.toFrob.sum G M).wordProj b := by
    rw [(F.toFrob.sum G M).wordProj_conjTranspose, (F.toFrob.sum G M).wordProj_mul
      ((F.toFrob.sum G M).isDiagram_wordProj b)]
  have hR : ∀ p q, (O.res.ι * O.res.ιᴴ) (tupWord F G M O.sort p) (tupWord F G M O.sort q) =
      mat ((F.toFrob.sum G M).injProj (oldWord τ O.sort)) p q := by
    intro p q
    rw [O.res.range, ← injProj_tup F G M O]
    simp
  ext p q
  rw [Matrix.sum_apply]
  simp only [wordKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [← hR, ← hP]
  simp only [Matrix.mul_apply, placeMat, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul',
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ξ _ => by ring

include hπ in
/-- The compression after the permutation diagram absorbs the regular projection of the old word beside the identity
of `b`. -/
theorem ι_permMat_sum_placeMat (hd : ∀ x ∈ b, x ∉ oldWord τ O.sort) :
    R''.ιᴴ * permMatH F G M C O b π hπ * ∑ β, placeMat F G M O b β * (placeMat F G M O b β)ᴴ =
      R''.ιᴴ * permMatH F G M C O b π hπ := by
  have e := congrArg mat (permDiag_injProj_right F G M C O (π := π) (hπ := hπ) hd)
  simp only [mat_comp] at e
  rw [sum_placeMat, ← R''.conjTranspose_ι_mul_P]
  calc R''.ιᴴ * C.frameCode.P * permMatH F G M C O b π hπ *
        wordKron ((F.toFrob.sum G M).wordProj b) (mat ((F.toFrob.sum G M).injProj (oldWord τ O.sort)))
      = R''.ιᴴ * (C.frameCode.P * permMatH F G M C O b π hπ *
          wordKron ((F.toFrob.sum G M).wordProj b) (mat ((F.toFrob.sum G M).injProj (oldWord τ O.sort)))) := by
        simp only [Matrix.mul_assoc]
    _ = R''.ιᴴ * C.frameCode.P * permMatH F G M C O b π hπ := by
        rw [show C.frameCode.P * permMatH F G M C O b π hπ *
          wordKron ((F.toFrob.sum G M).wordProj b) (mat ((F.toFrob.sum G M).injProj (oldWord τ O.sort))) =
            C.frameCode.P * permMatH F G M C O b π hπ from e]
        simp only [Matrix.mul_assoc]

variable (b) in
/-- The regular unit of `b` before the identity of the old word, on the tuples. -/
def headPartMat : Matrix ((F.toFrob.sum G M).word (b ++ oldWord τ O.sort)) (F.Tup O.sort) ℂ :=
  (mat (headPart F G M O b)).submatrix id (tupWord F G M O.sort).symm

/-- The head diagram is the permutation diagram after the regular unit of `b`. -/
theorem headMat_eq : (headMat F G M C O b π hπ : Matrix C.frameCode.H (F.Tup O.sort) ℂ) =
    permMatH F G M C O b π hπ * headPartMat F G M O b := by
  ext y x
  simp only [headMat, headPartMat, Matrix.submatrix_apply, id]
  rfl

/-- The unit of the old word, as a column. -/
def oldUnitCol : Matrix ((F.toFrob.sum G M).word (oldWord τ O.sort)) Unit ℂ :=
  Matrix.of fun p _ => mat ((F.toFrob.sum G M).wordUnit (oldWord τ O.sort)) p ()

/-- The column of `n` beside the unit of the old word, as a vector. -/
def newVec (n : Matrix ((F.toFrob.sum G M).word b) Unit ℂ) : (F.toFrob.sum G M).word (b ++ oldWord τ O.sort) → ℂ :=
  fun q => prodCol F G M O b n (oldUnitCol F G M O) q ()

/-- **The full right action of an element of the new places through the cable of the appended word**: the column of
`n` beside the unit of the old word, through the cable of the carrier over `b` followed by the old word. -/
def newCable {Y : Type} [Fintype Y] [DecidableEq Y] (W : (F.toFrob.sum G M).Carrier Y)
    (n : Matrix ((F.toFrob.sum G M).word b) Unit ℂ) :
    Matrix ((F.toFrob.sum G M).word (b ++ oldWord τ O.sort) × Y) ((F.toFrob.sum G M).word (b ++ oldWord τ O.sort) × Y)
      ℂ :=
  (W.cable (b ++ oldWord τ O.sort))ᴴ *
    ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (wordPairMul (mat ((F.toFrob.sum G M).wordMul (b ++ oldWord τ O.sort))))
      (newVec F G M O n)) *
    W.cable (b ++ oldWord τ O.sort)

/-- **The action of an element of the new places on the old opening, at a column of `b`** (base-word form): the
full right action of the column of `n` beside the unit of the old word through the cable of the carrier over `b`
followed by the old word (`newCable`), between the regular unit of `b` before the decompressed tuples and the
compression to the tuples beside the column of the identity of `b` at `β`. -/
def newPlaceAct {Y : Type} [Fintype Y] [DecidableEq Y] (W : (F.toFrob.sum G M).Carrier Y)
    (n : Matrix ((F.toFrob.sum G M).word b) Unit ℂ) (β : (F.toFrob.sum G M).word b) :
    Matrix (Fin O.k × Y) (Fin O.k × Y) ℂ :=
  ((placeMat F G M O b β)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * newCable F G M O W n *
    ((headPartMat F G M O b * O.res.ι) ⊗ₖ (1 : Matrix Y Y ℂ))

include hπ in
/-- **The compressed column of `b` at `β` beside the regular tuples is the element of the new places after the
chain.** -/
theorem ι_permMat_placeMat (hd : ∀ x ∈ b, x ∉ oldWord τ O.sort) (hb : 0 < Fintype.card {u // Regular C.X b u})
    (β : (F.toFrob.sum G M).word b) :
    R''.ιᴴ * permMatH F G M C O b π hπ * placeMat F G M O b β =
      (newElt F G M C O b π hπ R'' (placeColumn F G M b β) : Matrix (Fin k') (Fin k') ℂ) *
        chainK F G M C O b π hπ R'' := by
  have key : ∀ x : Matrix (Fin O.k) Unit ℂ, R''.ιᴴ * permMatH F G M C O b π hπ * placeMat F G M O b β * x =
      (newElt F G M C O b π hπ R'' (placeColumn F G M b β) : Matrix (Fin k') (Fin k') ℂ) *
        chainK F G M C O b π hπ R'' * x := by
    intro x
    set a := (O.res.ι * x).submatrix (tupWord F G M O.sort) id
    have h1 := congrArg (fun t : regularAlg (C.compMul R''.ι) R''.frobenius =>
      (t : Matrix (Fin k') (Fin k') ℂ) * C.compUnit R''.ι)
      (regElt_prodCol F G M C O (π := π) (hπ := hπ) R'' hd hb (placeColumn F G M b β) a)
    have hl : (R''.regElt (permMat F G M C O b π hπ * prodCol F G M O b (placeColumn F G M b β) a) :
        Matrix (Fin k') (Fin k') ℂ) * C.compUnit R''.ι =
        R''.ιᴴ * (permMatH F G M C O b π hπ * prodCol F G M O b (placeColumn F G M b β) a) := by
      show frobeniusLeftAction (C.compMul R''.ι) _ * C.compUnit R''.ι = _
      rw [frobeniusLeftAction_at_unit _ _ _ 1 R''.frobenius.rightUnit, Matrix.one_mul]
    have hs : (oldElt F G M O a : Matrix (Fin O.k) (Fin O.k) ℂ) * O.res.unitCol = x := by
      show frobeniusLeftAction _ _ * O.res.unitCol = _
      rw [frobeniusLeftAction_at_unit _ _ _ 1 O.res.specialDaggerFrobenius.rightUnit, Matrix.one_mul]
      have ha : a.submatrix (tupWord F G M O.sort).symm id = O.res.ι * x := by
        ext i u
        simp [a]
      rw [ha, ← Matrix.mul_assoc, O.res.iso, Matrix.one_mul]
    have hr : (((newElt F G M C O b π hπ R'' (placeColumn F G M b β) *
        (frameChain F G M C O b π hπ hd R'' hb).oldImage (oldElt F G M O a) :
          regularAlg (C.compMul R''.ι) R''.frobenius) : Matrix (Fin k') (Fin k') ℂ)) * C.compUnit R''.ι =
        (newElt F G M C O b π hπ R'' (placeColumn F G M b β) : Matrix (Fin k') (Fin k') ℂ) *
          chainK F G M C O b π hπ R'' * x := by
      rw [Subalgebra.coe_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      refine congrArg (_ * ·) ?_
      show frobeniusLeftAction (C.compMul R''.ι) (chainK F G M C O b π hπ R'' *
        ((oldElt F G M O a : Matrix (Fin O.k) (Fin O.k) ℂ) * O.res.unitCol)) * C.compUnit R''.ι = _
      rw [frobeniusLeftAction_at_unit _ _ _ 1 R''.frobenius.rightUnit, Matrix.one_mul, hs]
    rw [Matrix.mul_assoc _ (placeMat F G M O b β), placeMat_mul, Matrix.mul_assoc, ← hl, h1, hr]
  ext i j
  have e := congrFun (congrFun (key (Matrix.single j () 1)) i) ()
  simpa [Matrix.mul_apply, Matrix.single_apply] using e

include hπ in
/-- **The right action of an element of the new places on the range of the chain** (Theorem 13.16,
Lemma 13.19 and Section 15): it
is the sum over the columns of `b` of the element of the new places at the column after the chain, after the action
of the new places on the old opening at the column (`newPlaceAct`). -/
theorem openedRight_newElt_chain (hd : ∀ x ∈ b, x ∉ oldWord τ O.sort) (hb : 0 < Fintype.card {u // Regular C.X b u})
    {Y : Type} [Fintype Y] [DecidableEq Y] (W : (F.toFrob.sum G M).Carrier Y)
    (n : Matrix ((F.toFrob.sum G M).word b) Unit ℂ) :
    openedRight (C.compMul R''.ι) (C.compUnit R''.ι) (R''.carrierPass W)
        ((newElt F G M C O b π hπ R'' n : regularAlg (C.compMul R''.ι) R''.frobenius) : Matrix (Fin k') (Fin k') ℂ) *
        (chainK F G M C O b π hπ R'' ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ β, (((newElt F G M C O b π hπ R'' (placeColumn F G M b β) : Matrix (Fin k') (Fin k') ℂ) *
        chainK F G M C O b π hπ R'') ⊗ₖ (1 : Matrix Y Y ℂ)) * newPlaceAct F G M O W n β := by
  have k1 : ∀ {A B D : Type} [Fintype B] (P : Matrix A B ℂ) (Q : Matrix B D ℂ),
      (P ⊗ₖ (1 : Matrix Y Y ℂ)) * (Q ⊗ₖ (1 : Matrix Y Y ℂ)) = (P * Q) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    intro A B D _ P Q
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hv : (fun i => (permMat F G M C O b π hπ *
      prodCol F G M O b n (oldUnitCol F G M O)) i ()) =
      permMatH F G M C O b π hπ *ᵥ
        newVec F G M O n := by
    ext i
    simp [newVec, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hB := cable_rightMulM_permDiag (F := F.toFrob.sum G M) C.frameWord (b ++ oldWord τ O.sort) π hπ W
    (newVec F G M O n)
  have hK : R''.ι * chainK F G M C O b π hπ R'' =
      permMatH F G M C O b π hπ * (headPartMat F G M O b * O.res.ι) := by
    rw [ι_mul_chainK F G M C O R'' hd, headMat_eq]
    exact Matrix.mul_assoc _ _ _
  have hmid : (C.framePass W)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM C.fullMul (fun i => (permMat F G M C O b π hπ *
      prodCol F G M O b n (oldUnitCol F G M O)) i ())) *
      C.framePass W * ((R''.ι * chainK F G M C O b π hπ R'') ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (permMatH F G M C O b π hπ ⊗ₖ (1 : Matrix Y Y ℂ)) * newCable F G M O W n *
        ((headPartMat F G M O b * O.res.ι) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    have e1 : (R''.ι * chainK F G M C O b π hπ R'') ⊗ₖ (1 : Matrix Y Y ℂ) =
        (permMatH F G M C O b π hπ ⊗ₖ (1 : Matrix Y Y ℂ)) *
          ((headPartMat F G M O b * O.res.ι) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
      rw [hK]
      exact (k1 _ _).symm
    have hB' : (C.framePass W)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM C.fullMul (permMatH F G M C O b π hπ *ᵥ
        newVec F G M O n)) * C.framePass W * (permMatH F G M C O b π hπ ⊗ₖ (1 : Matrix Y Y ℂ)) =
        (permMatH F G M C O b π hπ ⊗ₖ (1 : Matrix Y Y ℂ)) * newCable F G M O W n := hB
    rw [e1, hv, ← Matrix.mul_assoc, hB']
  rw [show newElt F G M C O b π hπ R'' n = R''.regElt (permMat F G M C O b π hπ *
      prodCol F G M O b n (oldUnitCol F G M O)) from rfl,
    openedRight_regElt_chain, Matrix.mul_assoc _ _ ((R''.ι * chainK F G M C O b π hπ R'') ⊗ₖ (1 : Matrix Y Y ℂ)),
    hmid]
  have hsum : (R''.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (((permMatH F G M C O b π hπ ⊗ₖ (1 : Matrix Y Y ℂ)) *
      newCable F G M O W n * ((headPartMat F G M O b * O.res.ι) ⊗ₖ (1 : Matrix Y Y ℂ)) :
        Matrix (C.frameCode.H × Y) (Fin O.k × Y) ℂ)) =
      ((R''.ιᴴ * permMatH F G M C O b π hπ * ∑ β, placeMat F G M O b β * (placeMat F G M O b β)ᴴ) ⊗ₖ
        (1 : Matrix Y Y ℂ)) * newCable F G M O W n * ((headPartMat F G M O b * O.res.ι) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [ι_permMat_sum_placeMat F G M C O (π := π) (hπ := hπ) R'' hd, ← k1 R''.ιᴴ (permMatH F G M C O b π hπ)]
    simp only [Matrix.mul_assoc]
  rw [hsum, Matrix.mul_sum, Fine.sum_kronecker_one]
  rw [Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hβ := ι_permMat_placeMat F G M C O (π := π) (hπ := hπ) R'' hd hb β
  rw [newPlaceAct, ← hβ, ← Matrix.mul_assoc (R''.ιᴴ * permMatH F G M C O b π hπ),
    ← k1 (R''.ιᴴ * permMatH F G M C O b π hπ * placeMat F G M O b β) (placeMat F G M O b β)ᴴ]
  simp only [Matrix.mul_assoc]

include hπ in
/-- **The realized map is natural at an element of the new places on the range of the chain** (Section 15), as soon
as the map of the old openings commutes with the actions of the new places on them (`newPlaceAct`) at every column
of `b`. -/
theorem realizeMat_newElt_chain (hd : ∀ x ∈ b, x ∉ oldWord τ O.sort) (hb : 0 < Fintype.card {u // Regular C.X b u})
    {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] (WY : (F.toFrob.sum G M).Carrier Y)
    (WZ : (F.toFrob.sum G M).Carrier Z) (n : Matrix ((F.toFrob.sum G M).word b) Unit ℂ)
    {f : Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ} (hf : LeftLin (F.compMulOf O.sort O.res.ι) f)
    (hN : ∀ β, f * newPlaceAct F G M O WY n β = newPlaceAct F G M O WZ n β * f) :
    (frameChain F G M C O b π hπ hd R'' hb).realizeMat f * openedRight (C.compMul R''.ι) (C.compUnit R''.ι)
        (R''.carrierPass WY)
        ((newElt F G M C O b π hπ R'' n : regularAlg (C.compMul R''.ι) R''.frobenius) : Matrix (Fin k') (Fin k') ℂ) *
        ((frameChain F G M C O b π hπ hd R'' hb).K ⊗ₖ (1 : Matrix Y Y ℂ)) =
      openedRight (C.compMul R''.ι) (C.compUnit R''.ι) (R''.carrierPass WZ)
        ((newElt F G M C O b π hπ R'' n : regularAlg (C.compMul R''.ι) R''.frobenius) : Matrix (Fin k') (Fin k') ℂ) *
        ((frameChain F G M C O b π hπ hd R'' hb).K ⊗ₖ (1 : Matrix Z Z ℂ)) * f := by
  have kY : ∀ (P : Matrix (Fin k') (Fin k') ℂ) (Q : Matrix (Fin k') (Fin O.k) ℂ),
      (P * Q) ⊗ₖ (1 : Matrix Y Y ℂ) = (P ⊗ₖ (1 : Matrix Y Y ℂ)) * (Q ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    intro P Q
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have kZ : ∀ (P : Matrix (Fin k') (Fin k') ℂ) (Q : Matrix (Fin k') (Fin O.k) ℂ),
      (P * Q) ⊗ₖ (1 : Matrix Z Z ℂ) = (P ⊗ₖ (1 : Matrix Z Z ℂ)) * (Q ⊗ₖ (1 : Matrix Z Z ℂ)) := by
    intro P Q
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, show (frameChain F G M C O b π hπ hd R'' hb).K = chainK F G M C O b π hπ R'' from rfl,
    openedRight_newElt_chain F G M C O R'' hd hb WY n, openedRight_newElt_chain F G M C O R'' hd hb WZ n,
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hL := (frameChain F G M C O b π hπ hd R'' hb).leftLin_realizeMat f
    (R''.ιᴴ * (permMat F G M C O b π hπ * prodCol F G M O b (placeColumn F G M b β) (oldUnitCol F G M O)))
  have hW := (frameChain F G M C O b π hπ hd R'' hb).realizeMat_wire hf
  rw [kY, kZ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    show ((newElt F G M C O b π hπ R'' (placeColumn F G M b β) : regularAlg (C.compMul R''.ι) R''.frobenius) :
      Matrix (Fin k') (Fin k') ℂ) = frobeniusLeftAction (C.compMul R''.ι) (R''.ιᴴ * (permMat F G M C O b π hπ *
        prodCol F G M O b (placeColumn F G M b β) (oldUnitCol F G M O))) from rfl, hL, Matrix.mul_assoc _ _
    (chainK F G M C O b π hπ R'' ⊗ₖ (1 : Matrix Y Y ℂ))]
  erw [hW]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hN β]
  simp only [Matrix.mul_assoc]
  rfl

end NewPlaces

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
