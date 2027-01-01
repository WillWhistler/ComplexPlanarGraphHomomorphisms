module

public import SymPlGH.Paper.Section15GradeZeroUnitGram
public import SymPlGH.Paper.Section15GradeZeroDualLetters
public import SymPlGH.Paper.Section15GradeZeroSortedStrings
public import SymPlGH.Paper.Section15GradeZeroKeepsAll

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii): the maps of `𝔉₁` of the induction, and their algebra

The maps between strings of fine classes used to carry a part of grade zero into a juxtaposition of parts of grade zero
of two letters, as maps of `𝔉₁` (`FineMap`):

* `fineMap_one_kron`: a map of `𝔉₁` beside the identity of a letter in front.
* `dualToLetter`, `fineMap_dualToLetter`: a dual letter turned into the letter of its side by the cups, the coproduct
  and the unit, `(1 ⊗ cup^*)(μ^* ⊗ 1)(𝟙 ⊗ 1)`, which is the identity of the coordinates.
* `unflagMat`, `fineMap_unflagMat`: every dual letter of a string turned into a letter.
* `fineMap_letterSwapAt`: the exchange of a letter of `F_L` and a following letter of `F_R`.
* `Swaps`, `swaps_insert`, `swaps_sort`: repeated exchanges carry a string without duals to a string whose letters of `F_R` come first.
* `fineMap_coproductSecond`, `fineMap_unitSecond`, `fineMap_twoUnits`: the coproduct of the second letter, the insertion
  of the unit, and the two units.
* `Emb`: a map of `𝔉₁` from a projection `P` to a projection `Q` with `Q g = g = g P` and `g^* g = r P`, `r > 0`;
  `Emb.comp`, `Emb.juxt`, `Emb.ofProj`, `Emb.ofUnitary`, `Emb.ofGram`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Projections

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The part of grade zero of a juxtaposition contains the product of the parts** (Lemma 15.29), for strings of
both sides and their duals: `P_{A B} (P_A ⊗ P_B) = P_A ⊗ P_B`. -/
theorem gradeZeroProj_append_juxtProj (A B : List FineLetter) :
    gradeZeroProj d (A ++ B) * juxtProj d A B = juxtProj d A B := by
  set SF := (sideZeroProj d false A ⊗ₖ sideZeroProj d false B).submatrix (stringAppendEquiv d A B)
    (stringAppendEquiv d A B) with hSF
  set ST := (sideZeroProj d true A ⊗ₖ sideZeroProj d true B).submatrix (stringAppendEquiv d A B)
    (stringAppendEquiv d A B) with hST
  have hJ1 : juxtProj d A B = SF * ST := by
    rw [juxtProj, hSF, hST, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
    rfl
  have hJ2 : juxtProj d A B = ST * SF := by
    rw [juxtProj, hSF, hST, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, gradeZeroProj, gradeZeroProj,
      sideZeroProj_comm d A, sideZeroProj_comm d B]
  have hF : sideZeroProj d false (A ++ B) * SF = SF := sideZeroProj_append_mul d false A B
  have hT : sideZeroProj d true (A ++ B) * ST = ST := sideZeroProj_append_mul d true A B
  unfold gradeZeroProj
  rw [Matrix.mul_assoc, hJ2, ← Matrix.mul_assoc (sideZeroProj d true (A ++ B)), hT, ← hJ2, hJ1, ← Matrix.mul_assoc, hF]

/-- The two readings of the coordinates of a juxtaposition agree. -/
theorem appendSplit_eq : ∀ A B : List FineLetter, appendSplit d A B = stringAppendEquiv d A B
  | [], _ => rfl
  | a :: A, B => by
    rw [appendSplit, appendSplit_eq A B]
    rfl

/-- The part of grade zero of a string of one side is the projection of that side. -/
theorem gradeZeroProj_eq_side (b : Bool) (L : List FineLetter) (h : ∀ l ∈ L, l.1 = b) :
    gradeZeroProj d L = sideZeroProj d b L := by
  unfold gradeZeroProj
  cases b
  · rw [sideZeroProj_of_none (d := d) true L (fun l hl => by rw [h l hl]; decide), Matrix.mul_one]
  · rw [sideZeroProj_of_none (d := d) false L (fun l hl => by rw [h l hl]; decide), Matrix.one_mul]

/-- The part of grade zero of the empty string is `1`. -/
theorem gradeZeroProj_nil : gradeZeroProj d [] = (1 : Matrix Unit Unit ℂ) := by
  ext ⟨⟩ ⟨⟩
  have h := congrFun (gradeZeroProj_ones d []) ()
  simp only [Matrix.mulVec, dotProduct, mul_one, Fintype.sum_unique] at h
  rw [Matrix.one_apply_eq]
  exact h

end Projections

section Maps

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- The juxtaposition with the identity of one letter in front is the identity of the letter beside the map. -/
theorem juxt_one_letter (l : FineLetter) {W W' : List FineLetter} (g : Matrix (stringWire d W') (stringWire d W) ℂ) :
    ((1 : Matrix (stringWire d [l]) (stringWire d [l]) ℂ) ⊗ₖ g).submatrix (stringAppendEquiv d [l] W')
        (stringAppendEquiv d [l] W) = ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ g) := by
  ext ⟨z, t⟩ ⟨z', t'⟩
  show ((1 : Matrix (stringWire d [l]) (stringWire d [l]) ℂ) ⊗ₖ g) ((z, ()), t) ((z', ()), t') = _
  simp only [kroneckerMap_apply, Matrix.one_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (congrArg Prod.fst h1) h2
  · exact absurd (by rw [h2]) h1
  · rfl

/-- **A map of `𝔉₁` beside the identity of a letter in front.** -/
theorem fineMap_one_kron (l : FineLetter) {W W' : List FineLetter} {g : Matrix (stringWire d W') (stringWire d W) ℂ}
    (hg : FineMap M d sort pc FP W W' g) :
    FineMap M d sort pc FP (l :: W) (l :: W') ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ g) := by
  have h := FineMap.juxt (FineMap.id (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [l]) hg
  rw [juxt_one_letter] at h
  exact h

/-- A map of `𝔉₁` is one for every equal matrix. -/
theorem FineMap.of_eq {W W' : List FineLetter} {g g' : Matrix (stringWire d W') (stringWire d W) ℂ}
    (hg : FineMap M d sort pc FP W W' g) (e : g = g') : FineMap M d sort pc FP W W' g' := e ▸ hg

variable (d) in
/-- **A dual letter turned into the letter of its side**: the identity of the coordinates. -/
def dualToLetter (b : Bool) : Matrix (stringWire d [(b, false)]) (stringWire d [(b, true)]) ℂ :=
  (1 : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ)

theorem dual_unit_factor (b : Bool) :
    (strUnit d b ⊗ₖ (1 : Matrix (stringWire d [(b, true)]) (stringWire d [(b, true)]) ℂ)).submatrix
        (stringAppendEquiv d [(b, false)] [(b, true)]) (stringAppendEquiv d [] [(b, true)]) =
      (Matrix.of fun (p : fineWire d b × (fineWire d b × Unit)) (r : fineWire d b × Unit) =>
        if p.2.1 = r.1 then (1 : ℂ) else 0) := by
  ext ⟨z₁, z₂, ⟨⟩⟩ ⟨x, ⟨⟩⟩
  show (strUnit d b ⊗ₖ (1 : Matrix (stringWire d [(b, true)]) (stringWire d [(b, true)]) ℂ)) ((z₁, ()), (z₂, ()))
    ((), (x, ())) = if z₂ = x then 1 else 0
  simp only [kroneckerMap_apply, Matrix.one_apply]
  show (1 : ℂ) * _ = _
  rw [one_mul]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (congrArg Prod.fst h1) h2
  · exact absurd (by rw [h2]) h1
  · rfl

theorem dual_mul_factor (b : Bool) :
    ((strMul d b)ᴴ ⊗ₖ (1 : Matrix (stringWire d [(b, true)]) (stringWire d [(b, true)]) ℂ)).submatrix
        (stringAppendEquiv d [(b, false), (b, false)] [(b, true)]) (stringAppendEquiv d [(b, false)] [(b, true)]) =
      (Matrix.of fun (p : fineWire d b × (fineWire d b × (fineWire d b × Unit))) (r : fineWire d b × (fineWire d b × Unit)) =>
        if p.1 = r.1 ∧ p.2.1 = r.1 ∧ p.2.2.1 = r.2.1 then (1 : ℂ) else 0) := by
  ext ⟨z₁, z₂, z₃, ⟨⟩⟩ ⟨x₁, x₂, ⟨⟩⟩
  show ((strMul d b)ᴴ ⊗ₖ (1 : Matrix (stringWire d [(b, true)]) (stringWire d [(b, true)]) ℂ)) ((z₁, (z₂, ())), (z₃, ()))
    ((x₁, ()), (x₂, ())) = if z₁ = x₁ ∧ z₂ = x₁ ∧ z₃ = x₂ then 1 else 0
  simp only [kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply]
  show star (if x₁ = z₁ ∧ x₁ = z₂ then (1 : ℂ) else 0) * _ = _
  split_ifs with hA hP hR hR hP hR hR <;> first
    | (exfalso; exact hR ⟨hA.1.symm, hA.2.symm, congrArg Prod.fst hP⟩)
    | (exfalso; exact hP (by rw [hR.2.2]))
    | (exfalso; exact hA ⟨hR.1.symm, hR.2.1.symm⟩)
    | simp

theorem dual_cup_factor (b : Bool) :
    ((1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ (strCup d b false)ᴴ).submatrix
        (stringAppendEquiv d [(b, false)] []) (stringAppendEquiv d [(b, false)] [(b, false), (b, !false)]) =
      (Matrix.of fun (p : fineWire d b × Unit) (r : fineWire d b × (fineWire d b × (fineWire d b × Unit))) =>
        if p.1 = r.1 ∧ r.2.1 = r.2.2.1 then (1 : ℂ) else 0) := by
  ext ⟨z, ⟨⟩⟩ ⟨x₁, x₂, x₃, ⟨⟩⟩
  show ((1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ (strCup d b false)ᴴ) ((z, ()), ())
    ((x₁, ()), (x₂, (x₃, ()))) = if z = x₁ ∧ x₂ = x₃ then 1 else 0
  simp only [kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply]
  show _ * star (if x₂ = x₃ then (1 : ℂ) else 0) = _
  split_ifs with hP hC hR hR hC hR hR <;> first
    | (exfalso; exact hR ⟨congrArg Prod.fst hP, hC⟩)
    | (exfalso; exact hP (by rw [hR.1]))
    | (exfalso; exact hC hR.2)
    | simp

theorem dual_composite (b : Bool) :
    (Matrix.of fun (p : fineWire d b × Unit) (r : fineWire d b × (fineWire d b × (fineWire d b × Unit))) =>
        if p.1 = r.1 ∧ r.2.1 = r.2.2.1 then (1 : ℂ) else 0) *
      ((Matrix.of fun (p : fineWire d b × (fineWire d b × (fineWire d b × Unit))) (r : fineWire d b × (fineWire d b × Unit)) =>
        if p.1 = r.1 ∧ p.2.1 = r.1 ∧ p.2.2.1 = r.2.1 then (1 : ℂ) else 0) *
      (Matrix.of fun (p : fineWire d b × (fineWire d b × Unit)) (r : fineWire d b × Unit) =>
        if p.2.1 = r.1 then (1 : ℂ) else 0)) = (1 : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ) := by
  ext ⟨z, ⟨⟩⟩ ⟨x, ⟨⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
    ite_and, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Fintype.univ_unit, Finset.sum_singleton,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **A dual letter is turned into a letter by a map of `𝔉₁`**: `(1 ⊗ cup^*)(μ^* ⊗ 1)(𝟙 ⊗ 1)`, the identity of the
coordinates. -/
theorem fineMap_dualToLetter (b : Bool) : FineMap M d sort pc FP [(b, true)] [(b, false)] (dualToLetter d b) := by
  have h1 := FineMap.juxt (FineMap.unit (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) b)
    (FineMap.id [(b, true)])
  have h2 := FineMap.juxt (FineMap.adjoint (FineMap.mul (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) b))
    (FineMap.id [(b, true)])
  have h3 := FineMap.juxt (FineMap.id (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (FineMap.adjoint (FineMap.cup b false))
  rw [dual_unit_factor] at h1
  rw [dual_mul_factor] at h2
  rw [dual_cup_factor] at h3
  exact (FineMap.comp (FineMap.comp h1 h2) h3).of_eq (dual_composite b)

variable (d) in
/-- **Every dual letter of a string turned into a letter**: the identity of the coordinates. -/
def unflagMat (L : List FineLetter) : Matrix (stringWire d (unflag L)) (stringWire d L) ℂ :=
  (1 : Matrix (stringWire d L) (stringWire d L) ℂ).submatrix (unflagEquiv d L) id

theorem unflagMat_nil : unflagMat d [] = (1 : Matrix Unit Unit ℂ) := rfl

theorem unflagMat_cons (l : FineLetter) (L : List FineLetter) :
    unflagMat d (l :: L) = (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ unflagMat d L := by
  ext ⟨z, t⟩ ⟨z', t'⟩
  show (1 : Matrix (fineWire d l.1 × stringWire d L) (fineWire d l.1 × stringWire d L) ℂ) (z, unflagEquiv d L t) (z', t') =
    (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) z z' *
      (1 : Matrix (stringWire d L) (stringWire d L) ℂ) (unflagEquiv d L t) t'
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : z = z' <;> by_cases h2 : unflagEquiv d L t = t' <;> simp [h1, h2]

theorem juxt_dual_eq (b : Bool) {L : List FineLetter} (g : Matrix (stringWire d (unflag L)) (stringWire d L) ℂ) :
    (dualToLetter d b ⊗ₖ g).submatrix (stringAppendEquiv d [(b, false)] (unflag L)) (stringAppendEquiv d [(b, true)] L) =
      ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ g) := by
  ext ⟨z, t⟩ ⟨z', t'⟩
  show (1 : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ) (z, ()) (z', ()) * g t t' =
    (1 : Matrix (fineWire d b) (fineWire d b) ℂ) z z' * g t t'
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : z = z' <;> simp [h1]

/-- **Every dual letter of a string is turned into a letter by a map of `𝔉₁`.** -/
theorem fineMap_unflagMat : ∀ L : List FineLetter, FineMap M d sort pc FP L (unflag L) (unflagMat d L)
  | [] => (FineMap.id []).of_eq (unflagMat_nil (d := d)).symm
  | (b, du) :: L => by
    rw [unflagMat_cons]
    cases du
    · exact fineMap_one_kron (b, false) (fineMap_unflagMat L)
    · exact (FineMap.juxt (fineMap_dualToLetter b) (fineMap_unflagMat L)).of_eq (juxt_dual_eq b _)

theorem unflagMat_iso (L : List FineLetter) : (unflagMat d L)ᴴ * unflagMat d L = 1 := by
  unfold unflagMat
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    ← Matrix.submatrix_mul _ _ _ _ _ (unflagEquiv d L).bijective, Matrix.one_mul, Matrix.submatrix_id_id]

theorem unflagMat_conj (L : List FineLetter) :
    unflagMat d L * gradeZeroProj d L * (unflagMat d L)ᴴ = gradeZeroProj d (unflag L) := by
  unfold unflagMat
  rw [gradeZeroProj_unflag, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    ← Matrix.submatrix_id_id (gradeZeroProj d L),
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul, Matrix.submatrix_id_id,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one]

theorem swap_nil_eq (B : List FineLetter) :
    (strPass d false true ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ)).submatrix
        (stringAppendEquiv d [(true, false), (false, false)] B) (stringAppendEquiv d [(false, false), (true, false)] B) =
      letterSwapAt d false false B [] := by
  ext ⟨y₁, y₂, t⟩ ⟨x₁, x₂, t'⟩
  rfl

/-- **The exchange of a letter of `F_L` and a following letter of `F_R` is a map of `𝔉₁`.** -/
theorem fineMap_letterSwapAt (B : List FineLetter) : ∀ A : List FineLetter,
    FineMap M d sort pc FP (A ++ (false, false) :: (true, false) :: B) (A ++ (true, false) :: (false, false) :: B)
      (letterSwapAt d false false B A)
  | [] => (FineMap.juxt (FineMap.pass false true) (FineMap.id B)).of_eq (swap_nil_eq B)
  | a :: A => fineMap_one_kron a (fineMap_letterSwapAt B A)

theorem coproduct_factor (b : Bool) (L : List FineLetter) :
    ((strMul d b)ᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)).submatrix
        (stringAppendEquiv d [(b, false), (b, false)] L) (stringAppendEquiv d [(b, false)] L) =
      dupWire (fineWire d b) (stringWire d L) := by
  ext ⟨z₁, z₂, t⟩ ⟨x, t'⟩
  show ((strMul d b)ᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) ((z₁, (z₂, ())), t) ((x, ()), t') =
    if z₁ = x ∧ z₂ = x ∧ t = t' then 1 else 0
  simp only [kroneckerMap_apply, Matrix.conjTranspose_apply]
  show star (if x = z₁ ∧ x = z₂ then (1 : ℂ) else 0) * (1 : Matrix (stringWire d L) (stringWire d L) ℂ) t t' = _
  rw [Matrix.one_apply]
  by_cases h1 : x = z₁
  · subst h1
    by_cases h2 : x = z₂
    · subst h2; by_cases h3 : t = t' <;> simp [h3]
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

/-- **The coproduct of the second letter is a map of `𝔉₁`.** -/
theorem fineMap_coproductSecond (b : Bool) (L : List FineLetter) :
    FineMap M d sort pc FP ((b, false) :: (b, false) :: L) ([(b, false), (b, false)] ++ (b, false) :: L)
      (coproductSecond d b L) :=
  fineMap_one_kron (b, false) ((FineMap.juxt (FineMap.adjoint (FineMap.mul b)) (FineMap.id L)).of_eq
    (coproduct_factor b L))

/-- **The insertion of the unit is a map of `𝔉₁`.** -/
theorem fineMap_unitSecond (b : Bool) :
    FineMap M d sort pc FP [(b, false)] [(b, false), (b, false)] (unitSecond d b) :=
  fineMap_one_kron (b, false) (FineMap.unit b)

variable (d) in
/-- The two units `𝟙 ⊗ 𝟙` on two letters of the side `b`. -/
def twoUnits (b : Bool) : Matrix (stringWire d [(b, false), (b, false)]) (stringWire d []) ℂ := Matrix.of fun _ _ => 1

theorem units_eq (b : Bool) :
    (strUnit d b ⊗ₖ strUnit d b).submatrix (stringAppendEquiv d [(b, false)] [(b, false)]) (stringAppendEquiv d [] []) =
      twoUnits d b := by
  ext ⟨z₁, z₂, ⟨⟩⟩ ⟨⟩
  show (1 : ℂ) * 1 = 1
  rw [one_mul]

/-- **The two units are a map of `𝔉₁`.** -/
theorem fineMap_twoUnits (b : Bool) : FineMap M d sort pc FP [] [(b, false), (b, false)] (twoUnits d b) :=
  (FineMap.juxt (FineMap.unit b) (FineMap.unit b)).of_eq (units_eq b)

variable (d) in
/-- **Repeated exchanges** of a letter of `F_L` and a following letter of `F_R`, with their composite. -/
inductive Swaps : (w v : List FineLetter) → Matrix (stringWire d v) (stringWire d w) ℂ → Prop
  | refl (w : List FineLetter) : Swaps w w 1
  | step {w : List FineLetter} (A B : List FineLetter)
      {S : Matrix (stringWire d (A ++ (false, false) :: (true, false) :: B)) (stringWire d w) ℂ} :
      Swaps w (A ++ (false, false) :: (true, false) :: B) S →
      Swaps w (A ++ (true, false) :: (false, false) :: B) (letterSwapAt d false false B A * S)

theorem Swaps.trans {w v u : List FineLetter} {S : Matrix (stringWire d v) (stringWire d w) ℂ}
    {S' : Matrix (stringWire d u) (stringWire d v) ℂ} (h : Swaps d w v S) (h' : Swaps d v u S') :
    Swaps d w u (S' * S) := by
  induction h' with
  | refl => rw [Matrix.one_mul]; exact h
  | @step A B S₁ _ ih => rw [Matrix.mul_assoc]; exact Swaps.step A B ih

theorem Swaps.cons (l : FineLetter) {w v : List FineLetter} {S : Matrix (stringWire d v) (stringWire d w) ℂ}
    (h : Swaps d w v S) : Swaps d (l :: w) (l :: v) ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ S) := by
  induction h with
  | refl => rw [Matrix.one_kronecker_one]; exact Swaps.refl _
  | @step A B S _ ih =>
    have e : (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ (letterSwapAt d false false B A * S) =
        ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ letterSwapAt d false false B A) *
          ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ S) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [e]
    exact Swaps.step (l :: A) B ih

/-- The exchanges are unitary maps of `𝔉₁` carrying the part of grade zero of the string to that of the exchanged
string. -/
theorem Swaps.props {w v : List FineLetter} {S : Matrix (stringWire d v) (stringWire d w) ℂ} (h : Swaps d w v S) :
    FineMap M d sort pc FP w v S ∧ Sᴴ * S = 1 ∧ S * gradeZeroProj d w * Sᴴ = gradeZeroProj d v := by
  induction h with
  | refl => exact ⟨FineMap.id _, by rw [Matrix.conjTranspose_one, Matrix.one_mul],
      by rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]⟩
  | @step A B S _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hu := letterSwapAt_unitary d false false B A
    refine ⟨FineMap.comp h1 (fineMap_letterSwapAt B A), ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (letterSwapAt d false false B A), hu.1,
        Matrix.one_mul, h2]
    · rw [Matrix.conjTranspose_mul, ← swap_gradeZeroProj false false B A, ← h3]
      simp only [Matrix.mul_assoc]

/-- **A letter of `F_L` is carried past the letters of `F_R` that follow it.** -/
theorem swaps_insert (B : List FineLetter) : ∀ A : List FineLetter, (∀ l ∈ A, l = (true, false)) →
    ∃ S, Swaps d ((false, false) :: (A ++ B)) (A ++ (false, false) :: B) S
  | [], _ => ⟨_, Swaps.refl _⟩
  | a :: A, h => by
    obtain rfl : a = (true, false) := h a (List.mem_cons_self ..)
    obtain ⟨S, hS⟩ := swaps_insert B A fun l hl => h l (List.mem_cons_of_mem _ hl)
    exact ⟨_, Swaps.trans (Swaps.step [] (A ++ B) (Swaps.refl _)) (Swaps.cons (true, false) hS)⟩

/-- **Repeated exchanges carry every string without duals to a string whose letters of `F_R` come first.** -/
theorem swaps_sort : ∀ w : List FineLetter, (∀ l ∈ w, l.2 = false) →
    ∃ (A B : List FineLetter) (S : Matrix (stringWire d (A ++ B)) (stringWire d w) ℂ),
      (∀ l ∈ A, l = (true, false)) ∧ (∀ l ∈ B, l = (false, false)) ∧ Swaps d w (A ++ B) S
  | [], _ => ⟨[], [], _, by simp, by simp, Swaps.refl []⟩
  | (b, du) :: w, h => by
    obtain rfl : du = false := h _ (List.mem_cons_self ..)
    obtain ⟨A, B, S, hA, hB, hS⟩ := swaps_sort w fun l hl => h l (List.mem_cons_of_mem _ hl)
    cases b
    · obtain ⟨S', hS'⟩ := swaps_insert B A hA
      refine ⟨A, (false, false) :: B, _, hA, ?_, Swaps.trans (Swaps.cons (false, false) hS) hS'⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · rfl
      · exact hB l hl
    · refine ⟨(true, false) :: A, B, _, ?_, hB, Swaps.cons (true, false) hS⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · rfl
      · exact hA l hl

variable (M d sort pc FP) in
/-- **A map of `𝔉₁` from the range of `P` into the range of `Q`, isometric up to a positive factor**:
`Q g = g = g P` and `g^* g = r P` with `r > 0`. -/
def Emb (w v : List FineLetter) (P : Matrix (stringWire d w) (stringWire d w) ℂ)
    (Q : Matrix (stringWire d v) (stringWire d v) ℂ) (g : Matrix (stringWire d v) (stringWire d w) ℂ) : Prop :=
  FineMap M d sort pc FP w v g ∧ Q * g = g ∧ g * P = g ∧ ∃ r : ℝ, 0 < r ∧ gᴴ * g = (r : ℂ) • P

theorem Emb.comp {w v u : List FineLetter} {P : Matrix (stringWire d w) (stringWire d w) ℂ}
    {Q : Matrix (stringWire d v) (stringWire d v) ℂ} {R : Matrix (stringWire d u) (stringWire d u) ℂ}
    {g : Matrix (stringWire d v) (stringWire d w) ℂ} {h : Matrix (stringWire d u) (stringWire d v) ℂ}
    (hg : Emb M d sort pc FP w v P Q g) (hh : Emb M d sort pc FP v u Q R h) : Emb M d sort pc FP w u P R (h * g) := by
  obtain ⟨g1, g2, g3, r, hr, g4⟩ := hg
  obtain ⟨h1, h2, h3, s, hs, h4⟩ := hh
  refine ⟨FineMap.comp g1 h1, by rw [← Matrix.mul_assoc, h2], by rw [Matrix.mul_assoc, g3], s * r, mul_pos hs hr, ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc hᴴ, h4, Matrix.smul_mul, Matrix.mul_smul, g2, g4,
    smul_smul]
  push_cast
  ring_nf

theorem Emb.juxt {w₁ v₁ w₂ v₂ : List FineLetter} {P₁ : Matrix (stringWire d w₁) (stringWire d w₁) ℂ}
    {Q₁ : Matrix (stringWire d v₁) (stringWire d v₁) ℂ} {g₁ : Matrix (stringWire d v₁) (stringWire d w₁) ℂ}
    {P₂ : Matrix (stringWire d w₂) (stringWire d w₂) ℂ} {Q₂ : Matrix (stringWire d v₂) (stringWire d v₂) ℂ}
    {g₂ : Matrix (stringWire d v₂) (stringWire d w₂) ℂ}
    (h₁ : Emb M d sort pc FP w₁ v₁ P₁ Q₁ g₁) (h₂ : Emb M d sort pc FP w₂ v₂ P₂ Q₂ g₂) :
    Emb M d sort pc FP (w₁ ++ w₂) (v₁ ++ v₂)
      ((P₁ ⊗ₖ P₂).submatrix (stringAppendEquiv d w₁ w₂) (stringAppendEquiv d w₁ w₂))
      ((Q₁ ⊗ₖ Q₂).submatrix (stringAppendEquiv d v₁ v₂) (stringAppendEquiv d v₁ v₂))
      ((g₁ ⊗ₖ g₂).submatrix (stringAppendEquiv d v₁ v₂) (stringAppendEquiv d w₁ w₂)) := by
  obtain ⟨a1, a2, a3, r, hr, a4⟩ := h₁
  obtain ⟨b1, b2, b3, s, hs, b4⟩ := h₂
  refine ⟨FineMap.juxt a1 b1, ?_, ?_, r * s, mul_pos hr hs, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, a2, b2]
  · rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, a3, b3]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, a4, b4, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring

theorem Emb.ofProj {v : List FineLetter} {Q : Matrix (stringWire d v) (stringWire d v) ℂ}
    (hQ : Anchored M d sort pc FP v Q) : Emb M d sort pc FP v v Q Q Q :=
  ⟨FineMap.anchored v Q hQ, hQ.2.2.1, hQ.2.2.1, 1, one_pos, by rw [hQ.2.1, hQ.2.2.1]; simp⟩

/-- **A unitary map of `𝔉₁` carrying one part of grade zero to another.** -/
theorem Emb.ofUnitary {w v : List FineLetter} {S : Matrix (stringWire d v) (stringWire d w) ℂ}
    (hS : FineMap M d sort pc FP w v S) (hu : Sᴴ * S = 1)
    (hc : S * gradeZeroProj d w * Sᴴ = gradeZeroProj d v) (hA : Anchored M d sort pc FP w (gradeZeroProj d w)) :
    Emb M d sort pc FP w v (gradeZeroProj d w) (gradeZeroProj d v) (S * gradeZeroProj d w) := by
  have hP := gradeZeroProj_idem d w
  refine ⟨FineMap.comp (FineMap.anchored w _ hA) hS, ?_, ?_, 1, one_pos, ?_⟩
  · rw [← hc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hu, Matrix.one_mul, hP]
  · rw [Matrix.mul_assoc, hP]
  · rw [Matrix.conjTranspose_mul, gradeZeroProj_herm, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hu, Matrix.one_mul, hP]
    simp

/-- **A map with a known Gram on the part of grade zero**: if `P (H^* Q H) P = r P`, `r > 0`, for anchored projections
`P`, `Q`, then `Q H P` is a map of `𝔉₁` from the range of `P` into that of `Q`, isometric up to the factor `r`. -/
theorem Emb.ofGram {w v : List FineLetter} {P : Matrix (stringWire d w) (stringWire d w) ℂ}
    {Q : Matrix (stringWire d v) (stringWire d v) ℂ} {H : Matrix (stringWire d v) (stringWire d w) ℂ}
    (hH : FineMap M d sort pc FP w v H) (hP : Anchored M d sort pc FP w P) (hQ : Anchored M d sort pc FP v Q)
    {r : ℝ} (hr : 0 < r) (hG : P * (Hᴴ * Q * H) * P = (r : ℂ) • P) :
    Emb M d sort pc FP w v P Q (Q * (H * P)) := by
  refine ⟨FineMap.comp (FineMap.comp (FineMap.anchored w P hP) hH) (FineMap.anchored v Q hQ), ?_, ?_, r, hr, ?_⟩
  · rw [← Matrix.mul_assoc, hQ.2.2.1]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, hP.2.2.1]
  · rw [← hG, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.2.1, hQ.2.1]
    calc P * Hᴴ * Q * (Q * (H * P)) = P * Hᴴ * (Q * Q) * (H * P) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ.2.2.1]; simp only [Matrix.mul_assoc]

end Maps

end SymPlGH.Paper.Section15Steps
