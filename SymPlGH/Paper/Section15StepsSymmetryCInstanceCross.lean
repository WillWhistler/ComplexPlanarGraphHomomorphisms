module

public import SymPlGH.Paper.Section15StepsSymmetryCInstanceWords
public import SymPlGH.Paper.Section15StepsLiftsSecondWayString

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii): the passages of the letters are maps that have lifts

The passage `c_{L,L'}` of a string `L` through a string `L'` (Lemma 15.44(ii)) is made of the passages of Step 1 of
the letters of `L` through those of `L'`, one after the other: the last letter of `L` passes first. Read on the
juxtaposed strings (`crossX`), it is the passage of the first letter through `L'` beside the rest
(`letterThrough`) after the passage of the rest (`crossX_cons`); the passage of a letter through `L'` is its passage
through the first letter of `L'` (`atomJ`) followed by its passage through the rest (`letterThrough_cons`). A
passage of Step 1 of a letter through a letter, with dual flags, is the passage `strPass` of their sides read
through the identities of the coordinates of a letter and its dual, which are maps of `𝔉₁`. So `c_{L,L'}` is a
map of `𝔉₁` (`fineMap_crossX`), and the passage of a letter of the calculus through a letter, cut to the parts of
grade zero, is a map between the words that has a lift (`isF0WordMap_xcrossW`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Codes MarkedRectangularOperator
  SymPlGH.Paper.Section15Steps.NumberedCalculus
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Entries

variable {U₀ X₀ Y₀ : Type} [Fintype U₀] [Fintype X₀] [Fintype Y₀]

theorem successiveCarrierPassage_entry (left : Matrix (X₀ × U₀) (U₀ × X₀) ℂ) (right : Matrix (Y₀ × U₀) (U₀ × Y₀) ℂ)
    (x : X₀) (y : Y₀) (u u' : U₀) (x' : X₀) (y' : Y₀) :
    successiveCarrierPassage left right ((x, y), u) (u', (x', y')) = ∑ w, left (x, w) (u', x') * right (y, u) (w, y') := by
  simp only [successiveCarrierPassage, successiveCablePassage, Matrix.conjTranspose_apply, passageBlock,
    Matrix.mul_apply, star_sum, star_mul', star_star]

theorem successiveCablePassage_apply (left : Matrix (Y₀ × U₀) (U₀ × Y₀) ℂ) (right : Matrix (Y₀ × X₀) (X₀ × Y₀) ℂ)
    (t' : Y₀) (u' : U₀) (s' : X₀) (u : U₀) (s : X₀) (t : Y₀) :
    successiveCablePassage left right (t', (u', s')) ((u, s), t) = ∑ w, left (t', u') (u, w) * right (w, s') (s, t) := by
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply]

end Entries

section Strings

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The passage of the fine class of the side `b` through a string, letter by letter (Step 1). -/
abbrev passThrough (b : Bool) (L' : List FineLetter) :
    Matrix (stringWire d L' × fineWire d b) (fineWire d b × stringWire d L') ℂ :=
  carrierString d (fun j => finePass d b j) L'

/-- **The passage of a letter through a string `L'`**, beside a string `R`: `l L' R → L' l R`. -/
def letterThrough (l : FineLetter) (L' R : List FineLetter) :
    Matrix (stringWire d (L' ++ l :: R)) (stringWire d (l :: (L' ++ R))) ℂ :=
  Matrix.of fun y x =>
    passThrough d l.1 L' ((stringAppendEquiv d L' (l :: R) y).1,
        (stringWireCons d l R (stringAppendEquiv d L' (l :: R) y).2).1)
      ((stringWireCons d l (L' ++ R) x).1, (stringAppendEquiv d L' R (stringWireCons d l (L' ++ R) x).2).1) *
    if (stringWireCons d l R (stringAppendEquiv d L' (l :: R) y).2).2 =
      (stringAppendEquiv d L' R (stringWireCons d l (L' ++ R) x).2).2 then 1 else 0

/-- **The passage of Step 1 of a letter through the next letter**, beside a string `T`: `l m T → m l T`. -/
def atomJ (l m : FineLetter) (T : List FineLetter) :
    Matrix (stringWire d (m :: l :: T)) (stringWire d (l :: m :: T)) ℂ :=
  Matrix.of fun y x =>
    finePass d l.1 m.1 ((stringWireCons d _ _ y).1, (stringWireCons d _ _ (stringWireCons d _ _ y).2).1)
      ((stringWireCons d _ _ x).1, (stringWireCons d _ _ (stringWireCons d _ _ x).2).1) *
    if (stringWireCons d _ _ (stringWireCons d _ _ y).2).2 = (stringWireCons d _ _ (stringWireCons d _ _ x).2).2
    then 1 else 0

/-- A map of strings beside the identity of a letter in front. -/
def consKron (m : FineLetter) {K K' : List FineLetter} (A : Matrix (stringWire d K') (stringWire d K) ℂ) :
    Matrix (stringWire d (m :: K')) (stringWire d (m :: K)) ℂ :=
  (1 : Matrix (fineWire d m.1) (fineWire d m.1) ℂ) ⊗ₖ A

/-- **The passage of a string through a string, on the juxtaposed strings**: `c_{L,L'} : L L' → L' L`. -/
def crossX (L L' : List FineLetter) : Matrix (stringWire d (L' ++ L)) (stringWire d (L ++ L')) ℂ :=
  (stringCross d L L').submatrix (stringAppendEquiv d L' L) (stringAppendEquiv d L L')

theorem letterThrough_nil (l : FineLetter) (R : List FineLetter) :
    letterThrough d l [] R = (1 : Matrix (stringWire d (l :: R)) (stringWire d (l :: R)) ℂ) := by
  ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
  show (if y₁ = x₁ then (1 : ℂ) else 0) * (if y₂ = x₂ then 1 else 0) =
    (1 : Matrix (fineWire d l.1 × stringWire d R) (fineWire d l.1 × stringWire d R) ℂ) (y₁, y₂) (x₁, x₂)
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : y₁ = x₁ <;> by_cases h2 : y₂ = x₂ <;> simp [h1, h2]

theorem letterThrough_cons (l m : FineLetter) (L'' R : List FineLetter) :
    letterThrough d l (m :: L'') R = consKron d m (letterThrough d l L'' R) * atomJ d l m (L'' ++ R) := by
  refine Matrix.ext fun y x => ?_
  rw [Matrix.mul_apply]
  obtain ⟨ym, y'⟩ := y
  obtain ⟨xl, xm, z⟩ := x
  change successiveCarrierPassage (finePass d l.1 m.1) (passThrough d l.1 L'')
      ((ym, (stringAppendEquiv d L'' (l :: R) y').1), (stringWireCons d l R (stringAppendEquiv d L'' (l :: R) y').2).1)
      (xl, (xm, (stringAppendEquiv d L'' R z).1)) *
    (if (stringWireCons d l R (stringAppendEquiv d L'' (l :: R) y').2).2 = (stringAppendEquiv d L'' R z).2
      then 1 else 0) = _
  rw [successiveCarrierPassage_entry, Finset.sum_mul]
  change _ = ∑ k : fineWire d m.1 × (fineWire d l.1 × stringWire d (L'' ++ R)), _
  rw [Fintype.sum_prod_type]
  symm
  refine (Finset.sum_eq_single ym ?_ ?_).trans ?_
  · intro k _ hk
    refine Finset.sum_eq_zero fun p _ => ?_
    change ((1 : Matrix (fineWire d m.1) (fineWire d m.1) ℂ) ym k * letterThrough d l L'' R y' p) *
      atomJ d l m (L'' ++ R) (k, p) (xl, xm, z) = 0
    rw [Matrix.one_apply_ne (Ne.symm hk), zero_mul, zero_mul]
  · intro h; exact absurd (Finset.mem_univ ym) h
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    refine (Finset.sum_eq_single z ?_ ?_).trans ?_
    · intro z' _ hz
      change ((1 : Matrix (fineWire d m.1) (fineWire d m.1) ℂ) ym ym * letterThrough d l L'' R y' (w, z')) *
        (finePass d l.1 m.1 (ym, w) (xl, xm) * if z' = z then 1 else 0) = 0
      rw [if_neg hz, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ z) h
    · change ((1 : Matrix (fineWire d m.1) (fineWire d m.1) ℂ) ym ym * letterThrough d l L'' R y' (w, z)) *
        (finePass d l.1 m.1 (ym, w) (xl, xm) * if z = z then 1 else 0) = _
      rw [Matrix.one_apply_eq, one_mul, if_pos rfl, mul_one]
      change (passThrough d l.1 L'' ((stringAppendEquiv d L'' (l :: R) y').1,
          (stringWireCons d l R (stringAppendEquiv d L'' (l :: R) y').2).1) (w, (stringAppendEquiv d L'' R z).1) *
        (if (stringWireCons d l R (stringAppendEquiv d L'' (l :: R) y').2).2 = (stringAppendEquiv d L'' R z).2
          then 1 else 0)) * finePass d l.1 m.1 (ym, w) (xl, xm) = _
      ring

theorem passThrough_herm (b : Bool) (L' : List FineLetter) :
    ∀ u u', (passageBlock (passThrough d b L') u u').IsHermitian :=
  (carrierString_blocks (fun j => finePass_checkerboard d b j) L').hermitian

theorem stringCross_cons (l : FineLetter) (L L' : List FineLetter) :
    stringCross d (l :: L) L' = successiveCablePassage (passThrough d l.1 L') (stringCross d L L') := by
  show successiveCablePassage (letterPass d (stringWireA d L').pass l) (stringPass d (stringWireA d L').pass L) = _
  rw [letterPass_of_herm (fun b => passThrough_herm d b L')]
  rfl

theorem crossX_cons (l : FineLetter) (L L' : List FineLetter) :
    crossX d (l :: L) L' = letterThrough d l L' L * consKron d l (crossX d L L') := by
  refine Matrix.ext fun y x => ?_
  rw [Matrix.mul_apply]
  obtain ⟨xl, z⟩ := x
  change stringCross d (l :: L) L' (stringAppendEquiv d L' (l :: L) y)
    (((xl, (stringAppendEquiv d L L' z).1), (stringAppendEquiv d L L' z).2)) = _
  rw [stringCross_cons]
  set t' := (stringAppendEquiv d L' (l :: L) y).1
  set u' := (stringWireCons d l L (stringAppendEquiv d L' (l :: L) y).2).1
  set s' := (stringWireCons d l L (stringAppendEquiv d L' (l :: L) y).2).2
  have hy : stringAppendEquiv d L' (l :: L) y = (t', (u', s')) := rfl
  rw [hy]
  refine (successiveCablePassage_apply _ _ t' u' s' xl _ _).trans ?_
  change _ = ∑ k : fineWire d l.1 × stringWire d (L' ++ L), _
  rw [Fintype.sum_prod_type]
  symm
  refine (Finset.sum_eq_single xl ?_ ?_).trans ?_
  · intro k _ hk
    refine Finset.sum_eq_zero fun p _ => ?_
    change _ * ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) k xl * _) = 0
    rw [Matrix.one_apply_ne hk, zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ xl) h
  · rw [← (stringAppendEquiv d L' L).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    refine (Finset.sum_eq_single s' ?_ ?_).trans ?_
    · intro s'' _ hs
      change (passThrough d l.1 L' (t', u')
          (xl, (stringAppendEquiv d L' L ((stringAppendEquiv d L' L).symm (w, s''))).1) *
        (if s' = (stringAppendEquiv d L' L ((stringAppendEquiv d L' L).symm (w, s''))).2 then 1 else 0)) * _ = 0
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [if_neg (Ne.symm hs), mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ s') h
    · change letterThrough d l L' L y (xl, (stringAppendEquiv d L' L).symm (w, s')) *
        ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) xl xl *
          crossX d L L' ((stringAppendEquiv d L' L).symm (w, s')) z) = _
      change (passThrough d l.1 L' (t', u')
          (xl, (stringAppendEquiv d L' L ((stringAppendEquiv d L' L).symm (w, s'))).1) *
        (if s' = (stringAppendEquiv d L' L ((stringAppendEquiv d L' L).symm (w, s'))).2 then 1 else 0)) *
        ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) xl xl *
          stringCross d L L' (stringAppendEquiv d L' L ((stringAppendEquiv d L' L).symm (w, s')))
            (stringAppendEquiv d L L' z)) = _
      rw [Equiv.apply_symm_apply, Matrix.one_apply_eq]
      dsimp only
      rw [if_pos rfl]
      ring

theorem crossX_nil (L' : List FineLetter) (y : stringWire d (L' ++ [])) (x : stringWire d L') :
    crossX d [] L' y x = (1 : Matrix (stringWire d L') (stringWire d L') ℂ) (strCast d (List.append_nil L') y) x := by
  change stringPass d (stringWireA d L').pass [] (stringAppendEquiv d L' [] y) ((), x) = _
  rw [stringAppendEquiv_nil, Matrix.one_apply]
  rfl


theorem wordPartProj_pair (a b : Bool × List Bool) :
    wordPartProj d [a, b] = (famProj d a ⊗ₖ famProj d b).submatrix (wordPairEquiv d a b) (wordPairEquiv d a b) := by
  ext ⟨x, y, u⟩ ⟨x', y', u'⟩
  show famProj d a x x' * (famProj d b y y' * (1 : Matrix Unit Unit ℂ) u u') = famProj d a x x' * famProj d b y y'
  rw [show (1 : Matrix Unit Unit ℂ) u u' = 1 from Matrix.one_apply_eq (), mul_one]

theorem wordStringEquiv_pair (a b : Bool × List Bool) (x : famX d a) (y : famX d b) :
    strCast d (congrArg (sideString a.1 a.2 ++ ·) (List.append_nil (sideString b.1 b.2)))
        (wordStringEquiv d [a, b] (x, (y, ()))) =
      (stringAppendEquiv d (sideString a.1 a.2) (sideString b.1 b.2)).symm (x, y) := by
  change strCast d _ ((stringAppendEquiv d (sideString a.1 a.2) (sideString b.1 b.2 ++ [])).symm
    (x, (stringAppendEquiv d (sideString b.1 b.2) []).symm (y, ()))) = _
  rw [stringAppendEquiv_cast_right]
  congr 2
  have h := stringAppendEquiv_nil d (sideString b.1 b.2) ((stringAppendEquiv d (sideString b.1 b.2) []).symm (y, ()))
  rw [Equiv.apply_symm_apply] at h
  exact (congrArg Prod.fst h).symm

end Strings

section Lifts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

theorem fineMap_atomJ_nil (l m : FineLetter) : FineMap M d sort pc FP [l, m] [m, l] (atomJ d l m []) := by
  have h := FineMap.comp (FineMap.comp (fineMap_unflagMat (M := M) (sort := sort) (pc := pc) (FP := FP) [l, m])
    (FineMap.pass l.1 m.1)) (FineMap.adjoint (fineMap_unflagMat [m, l]))
  refine h.of_eq ?_
  show ((1 : Matrix (stringWire d [(m.1, false), (l.1, false)]) (stringWire d [(m.1, false), (l.1, false)]) ℂ)ᴴ *
      (strPass d l.1 m.1 *
        (1 : Matrix (stringWire d [(l.1, false), (m.1, false)]) (stringWire d [(l.1, false), (m.1, false)]) ℂ))) = _
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  ext ⟨y₁, y₂, ⟨⟩⟩ ⟨x₁, x₂, ⟨⟩⟩
  show finePass d l.1 m.1 (y₁, y₂) (x₁, x₂) = finePass d l.1 m.1 (y₁, y₂) (x₁, x₂) * (if () = () then 1 else 0)
  rw [if_pos rfl, mul_one]

theorem fineMap_atomJ (l m : FineLetter) (T : List FineLetter) :
    FineMap M d sort pc FP (l :: m :: T) (m :: l :: T) (atomJ d l m T) := by
  refine (FineMap.juxt (fineMap_atomJ_nil (M := M) (sort := sort) (pc := pc) (FP := FP) l m)
    (FineMap.id T)).of_eq ?_
  ext ⟨y₁, y₂, t⟩ ⟨x₁, x₂, t'⟩
  show finePass d l.1 m.1 (y₁, y₂) (x₁, x₂) * (if () = () then (1 : ℂ) else 0) *
      (1 : Matrix (stringWire d T) (stringWire d T) ℂ) t t' =
    finePass d l.1 m.1 (y₁, y₂) (x₁, x₂) * (if t = t' then 1 else 0)
  rw [Matrix.one_apply, if_pos rfl, mul_one]

theorem fineMap_letterThrough (l : FineLetter) :
    ∀ L' R : List FineLetter, FineMap M d sort pc FP (l :: (L' ++ R)) (L' ++ l :: R) (letterThrough d l L' R)
  | [], R => (FineMap.id (l :: R)).of_eq (letterThrough_nil d l R).symm
  | m :: L'', R => by
    rw [letterThrough_cons]
    exact FineMap.comp (fineMap_atomJ l m (L'' ++ R)) (fineMap_one_kron m (fineMap_letterThrough l L'' R))

/-- **The passage of a string through a string is a map of `𝔉₁`.** -/
theorem fineMap_crossX : ∀ L L' : List FineLetter, FineMap M d sort pc FP (L ++ L') (L' ++ L) (crossX d L L')
  | [], L' => by
    have h := FineMap.cast M d sort pc FP (rfl : L' = L') (List.append_nil L').symm
      (FineMap.id (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) L')
    refine h.of_eq ?_
    ext y x
    rw [crossX_nil, Matrix.submatrix_apply, strCast_symm, strCast_symm]
    rfl
  | l :: L, L' => by
    rw [crossX_cons]
    exact FineMap.comp (fineMap_one_kron l (fineMap_crossX L L')) (fineMap_letterThrough l L' L)


/-- The passage of the string of `a` through that of `b`, on the strings of the words `[a, b]` and `[b, a]`. -/
def crossWordString (a b : Bool × List Bool) :
    Matrix (stringWire d (wordString [b, a])) (stringWire d (wordString [a, b])) ℂ :=
  (crossX d (sideString a.1 a.2) (sideString b.1 b.2)).submatrix
    (strCast d (congrArg (sideString b.1 b.2 ++ ·) (List.append_nil (sideString a.1 a.2)).symm)).symm
    (strCast d (congrArg (sideString a.1 a.2 ++ ·) (List.append_nil (sideString b.1 b.2)).symm)).symm

theorem crossWordString_words (a b : Bool × List Bool) :
    (crossWordString (d := d) a b).submatrix (wordStringEquiv d [b, a]) (wordStringEquiv d [a, b]) =
      (stringCross d (sideString a.1 a.2) (sideString b.1 b.2)).submatrix (wordPairEquiv d b a) (wordPairEquiv d a b) := by
  ext ⟨y, x, ⟨⟩⟩ ⟨x', y', ⟨⟩⟩
  change stringCross d (sideString a.1 a.2) (sideString b.1 b.2)
      (stringAppendEquiv d (sideString b.1 b.2) (sideString a.1 a.2)
        ((strCast d (congrArg (sideString b.1 b.2 ++ ·) (List.append_nil (sideString a.1 a.2)).symm)).symm
          (wordStringEquiv d [b, a] (y, (x, ())))))
      (stringAppendEquiv d (sideString a.1 a.2) (sideString b.1 b.2)
        ((strCast d (congrArg (sideString a.1 a.2 ++ ·) (List.append_nil (sideString b.1 b.2)).symm)).symm
          (wordStringEquiv d [a, b] (x', (y', ()))))) =
    stringCross d (sideString a.1 a.2) (sideString b.1 b.2) (y, x) (x', y')
  rw [strCast_symm, strCast_symm, wordStringEquiv_pair, wordStringEquiv_pair, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- **The passage of a letter through a letter, cut to the parts of grade zero, has a lift**: it is the
compression of the passage of their strings, a map of `𝔉₁` keeping the parts of grade zero. -/
theorem isF0WordMap_xcrossW (a b : Bool × List Bool) : IsF0WordMap M d sort pc FP [a, b] [b, a] (xcrossW d a b) := by
  have hf := FineMap.cast M d sort pc FP (congrArg (sideString a.1 a.2 ++ ·) (List.append_nil (sideString b.1 b.2)).symm)
    (congrArg (sideString b.1 b.2 ++ ·) (List.append_nil (sideString a.1 a.2)).symm)
    (fineMap_crossX (M := M) (sort := sort) (pc := pc) (FP := FP) (sideString a.1 a.2) (sideString b.1 b.2))
  refine ⟨crossWordString a b, hf, ?_, ?_⟩
  · rw [crossWordString_words, wordPartProj_pair, wordPartProj_pair, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv]
    congr 1
    exact xcross_eq _ _
  · rw [crossWordString_words, wordPartProj_pair, wordPartProj_pair, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, xcrossW]
    congr 1
    rw [Matrix.mul_assoc, show stringCross d (sideString a.1 a.2) (sideString b.1 b.2) *
      (famProj d a ⊗ₖ famProj d b) = xcross d (sideString a.1 a.2) (sideString b.1 b.2) from rfl, xcross_eq,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, gradeZeroProj_idem, gradeZeroProj_idem]

end Lifts

end SymPlGH.Paper.Section15Steps
