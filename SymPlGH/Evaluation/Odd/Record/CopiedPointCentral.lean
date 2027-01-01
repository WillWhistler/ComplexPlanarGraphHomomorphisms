module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosAvailable
public import SymPlGH.Evaluation.Odd.Record.FrobRootPieces

/-!
# The copied-point position is central at the final reference (Section 15)

Lemma 15.16 (the cuts by `z` at the positions of the distinguished points), Section 15 (every descended
probe keeps all old positions; the self-passages of the
outer codes with both point flips), Lemma 13.19 (moving `γ_i(d)` from the left to the right of `Y` by `c_Y`
is passing `d` through `Y` and merging it into the same slot there), Lemma 13.27 (`α_g γ_i = γ_(g_s(i))`),
Theorem 15.1 (the root below the position, and at the moved positions).

A point `p` of a code `a` crosses a code `c` literally when the crossing, cut to the codes, takes `e_p ⊗ e_h` to
`P_c e_h ⊗ e_p`.

* `crossGen_point`, `mat_crossOver_point`: a point crossing every code literally crosses every word of codes
  literally, the line crossing over the word taking `e_p ⊗ e_u` to `P_w e_u ⊗ e_p`;
* `lineCableMat_point`, `m_gmat_point_comm`, `frameMul_frameSlotState_flip`: so its slot state commutes with every
  vector of the frame for the regular product of the frame;
* `copyImage_central`: and its image at a place is central in the regular frame;
* `pointFlips_cross_col`, `FrobNewCodes.copiedPoint_crosses`: the copied points of the outer codes cross the outer codes
  literally by the point flips of the outer codes, and the new codes by the mixed point flips;
* `FrobNewCodes.copiedPointPattern_central`, `FrobNewCodes.Placement.copiedPointPattern_central_of_mix`,
  `FrobNewCodes.Placement.copiedPointPattern_frameAvailable_of_mix`: the copied-point pattern is central, and an
  available projection of the frame, under the mixed point flips;
* `frameAvailable_slotAction`, `CodeRanges.rangeFrameAct_slotAction`, `minimalAvailableProj_slotAction`,
  `FrobNewCodes.copiedPointPattern_slotAction`: a slot permutation preserves the actual elements, carries available
  and minimal available projections to available and minimal available projections, and moves the pattern to the
  pattern at the moved places.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily (mat)
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open SymPlGH.Even.Record
open scoped Kronecker

/-! ### A point crossing every code literally -/

section CrossPoint

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ) {a : σ} {p : (F.code a).H}

/-- **A point crossing a code literally, on the words of the codes**: the crossing cut to the codes takes
`e_p ⊗ e_h` to `P_c e_h ⊗ e_p`. -/
theorem crossGen_point (hp : ∀ x, (F.code a).P x p = if x = p then 1 else 0) {c : σ}
    (hT : ∀ (y : (F.code c).H) (x : (F.code a).H) (h : (F.code c).H),
      ∑ q, F.T a c (y, x) (p, q) * (F.code c).P q h = (F.code c).P y h * if x = p then 1 else 0)
    (y : (F.code c).H) (x : (F.code a).H) (h : (F.code c).H) :
    F.crossGen a c (y, (x, ())) (p, (h, ())) = (F.code c).P y h * if x = p then 1 else 0 := by
  show (F.T a c * ((F.code a).P ⊗ₖ (F.code c).P)) (y, x) (p, h) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type, ← hT y x h,
    Finset.sum_eq_single p (fun q₁ _ hq => Finset.sum_eq_zero fun q₂ _ => by
      simp [Matrix.kroneckerMap_apply, hp q₁, hq]) (fun h' => absurd (Finset.mem_univ p) h')]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [Matrix.kroneckerMap_apply, hp p]

/-- **A point crossing every code literally crosses every word literally** (Lemma 13.19): the crossing of its line
over a word takes `e_p ⊗ e_u` to `P_w e_u ⊗ e_p`. -/
theorem mat_crossOver_point (hp : ∀ x, (F.code a).P x p = if x = p then 1 else 0)
    (hT : ∀ c (y : (F.code c).H) (x : (F.code a).H) (h : (F.code c).H),
      ∑ q, F.T a c (y, x) (p, q) * (F.code c).P q h = (F.code c).P y h * if x = p then 1 else 0) :
    ∀ (w : List σ) (v : F.word (w ++ [a])) (u : F.word w),
      mat (F.crossOver a w) v ((p, u) : F.word (a :: w)) =
        F.wordProj w (wordSnoc (fun t => (F.code t).H) w a v).1 u *
          if (wordSnoc (fun t => (F.code t).H) w a v).2 = p then 1 else 0
  | [], v, u => by
      obtain ⟨x, ⟨⟩⟩ := v
      show F.wordProj [a] (x, ()) (p, u) = _
      show (F.code a).P x p * 1 = 1 * if x = p then 1 else 0
      rw [hp x, mul_one, one_mul]
  | b :: w, v, u => by
      obtain ⟨y, v'⟩ := v
      obtain ⟨h, u'⟩ := u
      have ih := mat_crossOver_point hp hT w
      show ((id (wordKron (F.wordProj [b]) (mat (F.crossOver a w))) :
          Matrix (F.word (b :: (w ++ [a]))) (F.word (b :: a :: w)) ℂ) *
        (id (wordKron (F.crossGen a b) (F.wordProj w)) : Matrix (F.word (b :: a :: w)) (F.word (a :: b :: w)) ℂ))
          (y, v') (p, (h, u')) =
          (F.code b).P y h * F.wordProj w (wordSnoc (fun t => (F.code t).H) w a v').1 u' *
            if (wordSnoc (fun t => (F.code t).H) w a v').2 = p then 1 else 0
      show ∑ z : (F.code b).H × ((F.code a).H × F.word w),
          ((F.code b).P y z.1 * 1) * mat (F.crossOver a w) v' z.2 *
            (F.crossGen a b (z.1, (z.2.1, ())) (p, (h, ())) * F.wordProj w z.2.2 u') = _
      have hW : ∀ x : F.word w, ∑ m₃, F.wordProj w x m₃ * F.wordProj w m₃ u' = F.wordProj w x u' := by
        intro x
        have hi := congrFun (congrFun (F.wordProj_mul (F.isDiagram_wordProj w)) x) u'
        rwa [Matrix.mul_apply] at hi
      have hPb : ∑ m₁, (F.code b).P y m₁ * (F.code b).P m₁ h = (F.code b).P y h := by
        have hi := congrFun (congrFun (F.code b).idem y) h
        rwa [Matrix.mul_apply] at hi
      have key : ∀ m₁ : (F.code b).H, ∑ r : (F.code a).H × F.word w,
          ((F.code b).P y m₁ * 1) * mat (F.crossOver a w) v' r *
            (F.crossGen a b (m₁, (r.1, ())) (p, (h, ())) * F.wordProj w r.2 u') =
          ((F.code b).P y m₁ * (F.code b).P m₁ h) *
            (F.wordProj w (wordSnoc (fun t => (F.code t).H) w a v').1 u' *
              if (wordSnoc (fun t => (F.code t).H) w a v').2 = p then 1 else 0) := by
        intro m₁
        rw [Fintype.sum_prod_type, Finset.sum_eq_single p
          (fun m₂ _ hm₂ => Finset.sum_eq_zero fun m₃ _ => by
            simp [crossGen_point F hp (hT b), hm₂])
          (fun h' => absurd (Finset.mem_univ p) h')]
        simp only [crossGen_point F hp (hT b), ↓reduceIte, mul_one, ih v']
        rw [← hW, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₃ _ => ?_
        ring
      rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun m₁ _ => key m₁, ← Finset.sum_mul, hPb]
      ring

end CrossPoint

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords) {s : σ} {p : (F.code s).H}

/-- **The cable of a code line over the frame word at a point crossing every code literally.** -/
theorem lineCableMat_point (hp : ∀ x, (F.code s).P x p = if x = p then 1 else 0)
    (hT : ∀ c (y : (F.code c).H) (x : (F.code s).H) (h : (F.code c).H),
      ∑ q, F.T s c (y, x) (p, q) * (F.code c).P q h = (F.code c).P y h * if x = p then 1 else 0)
    (t' : C.frameCode.H) (p' : (F.code s).H) (t : C.frameCode.H) :
    C.lineCableMat s (t', p') (p, t) = F.wordProj C.frameWord t' t * if p' = p then 1 else 0 := by
  have h := mat_crossOver_point F hp hT C.frameWord
    ((wordSnoc (fun t => (F.code t).H) C.frameWord s).symm (t', p')) t
  simp only [Equiv.apply_symm_apply] at h
  exact h

/-- **The slot state of a point crossing every code literally commutes with every vector of the frame** (Lemma 13.19:
moving `γ_i(d)` from the left to the right of `Y` is passing `d` through `Y` and merging it into the same
slot). -/
theorem m_gmat_point_comm (x : C.X s) (hp : ∀ x, (F.code s).P x p = if x = p then 1 else 0)
    (hT : ∀ c (y : (F.code c).H) (x : (F.code s).H) (h : (F.code c).H),
      ∑ q, F.T s c (y, x) (p, q) * (F.code c).P q h = (F.code c).P y h * if x = p then 1 else 0)
    (Wc : Matrix C.frameCode.H Unit ℂ) :
    C.frameCode.m * ((C.gmat s x * Matrix.of fun d (_ : Unit) => if d = p then (1 : ℂ) else 0) ⊗ₖ Wc) =
      C.frameCode.m * (Wc ⊗ₖ (C.gmat s x * Matrix.of fun d (_ : Unit) => if d = p then (1 : ℂ) else 0)) := by
  set ep : Matrix (F.code s).H Unit ℂ := Matrix.of fun d (_ : Unit) => if d = p then (1 : ℂ) else 0 with hep
  set Wp : Matrix C.frameCode.H C.frameCode.H ℂ := id (F.wordProj C.frameWord) with hWp
  have hcab : C.lineCableMat s * (ep ⊗ₖ Wc) = (Wp * Wc) ⊗ₖ ep := by
    ext ⟨t', p'⟩ ⟨⟨⟩, ⟨⟩⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p
      (fun h' _ hh => Finset.sum_eq_zero fun t _ => by simp [hep, hh])
      (fun h' => absurd (Finset.mem_univ p) h'), Matrix.kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.kroneckerMap_apply, lineCableMat_point C hp hT]
    simp only [hep, hWp, id, Matrix.of_apply, ↓reduceIte, one_mul]
    ring
  have key := congrArg (fun X : Matrix C.frameCode.H ((F.code s).H × C.frameCode.H) ℂ => X * (ep ⊗ₖ Wc))
    (C.m_mul_gmat_kronecker_one s x)
  simp only [Matrix.mul_assoc] at key
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hcab, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at key
  rw [key]
  have hsplit : (Wp * Wc) ⊗ₖ (C.gmat s x * ep) = (Wp ⊗ₖ (C.gmat s x * ep)) * (Wc ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hab : C.frameCode.m * (Wp ⊗ₖ (C.gmat s x * ep)) = C.frameCode.m * (1 ⊗ₖ (C.gmat s x * ep)) :=
    FrobCodeFamily.Coords.wordPairMul_mul_wordProj_kronecker (F := F) (C.gmat s x * ep)
  have e2 : ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ (C.gmat s x * ep)) * (Wc ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      Wc ⊗ₖ (C.gmat s x * ep) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  calc C.frameCode.m * ((Wp * Wc) ⊗ₖ (C.gmat s x * ep))
      = C.frameCode.m * (Wp ⊗ₖ (C.gmat s x * ep)) * (Wc ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
        rw [hsplit, Matrix.mul_assoc]
    _ = C.frameCode.m * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ (C.gmat s x * ep)) *
          (Wc ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by rw [hab]; rfl
    _ = C.frameCode.m * (Wc ⊗ₖ (C.gmat s x * ep)) := by rw [Matrix.mul_assoc, e2]

end Frame

/-! ### Central elements of a product -/

section Central

variable {k : ℕ} (m : Matrix (Fin k) (Fin k × Fin k) ℂ)

/-- **A product with a fixed right factor is the right multiplication.** -/
theorem vecProd_eq_rightMulM_mulVec (a b : Fin k → ℂ) : vecProd m a b = rightMulM m b *ᵥ a := by
  funext i
  simp only [vecProd, rightMulM, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- **An element commuting with every element for the product has equal left and right multiplications.** -/
theorem leftMulM_eq_rightMulM_of_comm {z : Fin k → ℂ} (h : ∀ w, vecProd m z w = vecProd m w z) :
    leftMulM m z = rightMulM m z := by
  ext i j
  have e := congrFun (h (Pi.single j 1)) i
  rw [vecProd_eq_leftMulM_mulVec, vecProd_eq_rightMulM_mulVec] at e
  simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] using e

/-- **An element with equal left and right multiplications commutes with every element.** -/
theorem vecProd_comm_of_central {z : Fin k → ℂ} (h : leftMulM m z = rightMulM m z) (w : Fin k → ℂ) :
    vecProd m z w = vecProd m w z := by
  rw [vecProd_eq_leftMulM_mulVec, h, ← vecProd_eq_rightMulM_mulVec]

end Central

/-! ### The image of a point crossing every code literally is central -/

section Copy

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {s : σ} {p : (F.code s).H}

/-- **The slot state of a point crossing every code literally commutes with every vector of the frame**, for the
regular product of the frame. -/
theorem frameMul_frameSlotState_flip (x : C.X s) (hp : ∀ x, (F.code s).P x p = if x = p then 1 else 0)
    (hT : ∀ c (y : (F.code c).H) (x : (F.code s).H) (h : (F.code c).H),
      ∑ q, F.T s c (y, x) (p, q) * (F.code c).P q h = (F.code c).P y h * if x = p then 1 else 0)
    (W : C.frameCode.H → ℂ) :
    C.frameCode.m *ᵥ (fun tt => frameSlotState C s x p tt.1 * W tt.2) =
      C.frameCode.m *ᵥ (fun tt => W tt.1 * frameSlotState C s x p tt.2) := by
  have h := m_gmat_point_comm C x hp hT (Matrix.of fun t (_ : Unit) => W t)
  funext r
  have e := congrFun (congrFun h r) ((), ())
  rw [Matrix.mul_apply, Matrix.mul_apply] at e
  simp only [Matrix.kroneckerMap_apply, Matrix.of_apply] at e
  simp only [Matrix.mulVec, dotProduct, frameSlotState, pointCol]
  exact e

/-- **The image of a point crossing every code literally commutes with every element of the regular frame.** -/
theorem vecProd_copyImage_flip (i : Fin (Fintype.card (C.X s))) (hp : ∀ x, (F.code s).P x p = if x = p then 1 else 0)
    (hT : ∀ c (y : (F.code c).H) (x : (F.code s).H) (h : (F.code c).H),
      ∑ q, F.T s c (y, x) (p, q) * (F.code c).P q h = (F.code c).P y h * if x = p then 1 else 0)
    (w : Fin k → ℂ) :
    vecProd R.toSlotFrame.mul (R.copyImage s i p) w = vecProd R.toSlotFrame.mul w (R.copyImage s i p) := by
  have hw : w = R.ιᴴ *ᵥ (R.ι *ᵥ w) := by rw [Matrix.mulVec_mulVec, R.iso, Matrix.one_mulVec]
  rw [hw, copyImage_eq, vecProd_compress_frame, vecProd_compress_frame,
    frameMul_frameSlotState_flip _ hp hT]

/-- **The image of a point crossing every code literally is central in the regular frame** (Lemma 13.19). -/
theorem copyImage_central (i : Fin (Fintype.card (C.X s))) (hp : ∀ x, (F.code s).P x p = if x = p then 1 else 0)
    (hT : ∀ c (y : (F.code c).H) (x : (F.code s).H) (h : (F.code c).H),
      ∑ q, F.T s c (y, x) (p, q) * (F.code c).P q h = (F.code c).P y h * if x = p then 1 else 0) :
    leftMulM R.toSlotFrame.mul (R.copyImage s i p) = rightMulM R.toSlotFrame.mul (R.copyImage s i p) :=
  leftMulM_eq_rightMulM_of_comm _ (vecProd_copyImage_flip R i hp hT)

end Copy

/-! ### A point with the point flips of a family of COPY codes -/

section Flips

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : SymPlGH.Evaluation.Frames.CodeFamily σ)

/-- **A point with the point flips crosses every code of the family literally** (Lemma 13.19 and
Theorem 15.11): the column of the crossing at `e_p ⊗ e_h` is `e_h ⊗ e_p`. -/
theorem pointFlips_cross_col {b : σ} {pt : F.X b} (hflip : F.PointFlips b pt) (b' : σ) (y : F.X b') (x : F.X b)
    (h : F.X b') :
    ∑ r, F.cross b b' (y, x) (pt, r) * (1 : Matrix (F.X b') (F.X b') ℂ) r h =
      (1 : Matrix (F.X b') (F.X b') ℂ) y h * if x = pt then 1 else 0 := by
  rw [Finset.sum_eq_single h (fun r _ hr => by rw [Matrix.one_apply_ne hr, mul_zero])
    (fun h' => absurd (Finset.mem_univ h) h'), Matrix.one_apply_eq, mul_one, F.opposite b' b,
    Matrix.conjTranspose_apply, hflip b' h (y, x)]
  by_cases h1 : y = h <;> by_cases h2 : x = pt <;> simp [h1, h2, Matrix.one_apply]

end Flips

/-! ### The copied-point pattern of the extended family is central -/

section Pattern

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable (N : FrobNewCodes S)

/-- **The copied point of an outer code crosses every code of the extended family literally**
(Section 15 and Lemma 15.16): it flips through the outer codes by the point flips of the outer
codes, and through the new codes by the
mixed point flips. -/
theorem copiedPoint_crosses (b : Bool) (pt : (S.outer.toFrob.code b).H) (hflip : S.outer.PointFlips b pt)
    (hmix : ∀ t, N.mixed.mix b t * (Matrix.single pt () (1 : ℂ) ⊗ₖ (N.G.code t).P) =
      ((N.G.code t).P ⊗ₖ Matrix.single pt () (1 : ℂ)).submatrix id (Equiv.prodComm _ _)) :
    ∀ c (y : (N.family.code c).H) (x : (S.outer.toFrob.code b).H) (h : (N.family.code c).H),
      ∑ r, N.family.T (Sum.inl b) c (y, x) (pt, r) * (N.family.code c).P r h =
        (N.family.code c).P y h * if x = pt then 1 else 0
  | Sum.inl b', y, x, h => pointFlips_cross_col S.outer hflip b' y x h
  | Sum.inr t, y, x, h => by
      show ∑ r, N.mixed.mix b t (y, x) (pt, r) * (N.G.code t).P r h = (N.G.code t).P y h * if x = pt then 1 else 0
      have e := congrFun (congrFun (hmix t) (y, x)) ((), h)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single pt
        (fun j _ hj => Finset.sum_eq_zero fun j₂ _ => by simp [Ne.symm hj])
        (fun h' => absurd (Finset.mem_univ pt) h')] at e
      simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, and_self, ↓reduceIte, one_mul,
        Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, id_eq, and_true] at e
      rw [e]
      congr 1
      exact if_congr eq_comm rfl rfl

/-- **The copied-point pattern is central** (Section 15 and Lemma 15.16): when the copied points of
the outer codes cross
the
new codes literally (the mixed point flips), each image is central, and so is their product. This is the centrality
hypothesis of `FrobNewCodes.Placement.copiedPointPattern_frameAvailable`. -/
theorem copiedPointPattern_central {Cd : N.family.Coords} {k : ℕ} (R : Cd.FrameResolution k)
    (l₀' : Fin (Fintype.card (Cd.X (Sum.inl false)))) (r₀' : Fin (Fintype.card (Cd.X (Sum.inl true))))
    (hflipL : S.outer.PointFlips false (oneSlotRefPt S).1) (hflipR : S.outer.PointFlips true (oneSlotRefPt S).2)
    (hmixL : ∀ t, N.mixed.mix false t * (Matrix.single (id (oneSlotRefPt S).1 : (S.outer.toFrob.code false).H) ()
        (1 : ℂ) ⊗ₖ (N.G.code t).P) = ((N.G.code t).P ⊗ₖ Matrix.single (id (oneSlotRefPt S).1 :
        (S.outer.toFrob.code false).H) () (1 : ℂ)).submatrix id (Equiv.prodComm _ _))
    (hmixR : ∀ t, N.mixed.mix true t * (Matrix.single (id (oneSlotRefPt S).2 : (S.outer.toFrob.code true).H) ()
        (1 : ℂ) ⊗ₖ (N.G.code t).P) = ((N.G.code t).P ⊗ₖ Matrix.single (id (oneSlotRefPt S).2 :
        (S.outer.toFrob.code true).H) () (1 : ℂ)).submatrix id (Equiv.prodComm _ _)) :
    leftMulM R.toSlotFrame.mul (N.copiedPointPattern R l₀' r₀') =
      rightMulM R.toSlotFrame.mul (N.copiedPointPattern R l₀' r₀') := by
  have hp : ∀ (b : Bool) (pt : (N.family.code (Sum.inl b)).H) (x : (N.family.code (Sum.inl b)).H),
      (N.family.code (Sum.inl b)).P x pt = if x = pt then 1 else 0 := fun _ _ _ => Matrix.one_apply
  have cL := copyImage_central R l₀' (hp false _) (N.copiedPoint_crosses false _ hflipL hmixL)
  have cR := copyImage_central R r₀' (hp true _) (N.copiedPoint_crosses true _ hflipR hmixR)
  apply leftMulM_eq_rightMulM_of_comm
  intro w
  unfold copiedPointPattern
  rw [vecProd_assoc_of R.toSlotFrame.mul_assoc, vecProd_comm_of_central _ cR,
    ← vecProd_assoc_of R.toSlotFrame.mul_assoc, vecProd_comm_of_central _ cL, vecProd_assoc_of R.toSlotFrame.mul_assoc]

end FrobNewCodes


namespace FrobNewCodes.Placement

variable {N : FrobNewCodes S}

/-- **The copied-point pattern is central at a support pair** (Section 15): the copied points of the outer
codes carry the point flips at a cyclic datum with finite raw type and conjugation roots, so the mixed point flips
alone give the centrality. -/
theorem copiedPointPattern_central_of_mix (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    {Cd : N.family.Coords} {k : ℕ} (R : Cd.FrameResolution k)
    (l₀' : Fin (Fintype.card (Cd.X (Sum.inl false)))) (r₀' : Fin (Fintype.card (Cd.X (Sum.inl true))))
    (hmixL : ∀ t, N.mixed.mix false t * (Matrix.single (id (oneSlotRefPt S).1 : (S.outer.toFrob.code false).H) ()
        (1 : ℂ) ⊗ₖ (N.G.code t).P) = ((N.G.code t).P ⊗ₖ Matrix.single (id (oneSlotRefPt S).1 :
        (S.outer.toFrob.code false).H) () (1 : ℂ)).submatrix id (Equiv.prodComm _ _))
    (hmixR : ∀ t, N.mixed.mix true t * (Matrix.single (id (oneSlotRefPt S).2 : (S.outer.toFrob.code true).H) ()
        (1 : ℂ) ⊗ₖ (N.G.code t).P) = ((N.G.code t).P ⊗ₖ Matrix.single (id (oneSlotRefPt S).2 :
        (S.outer.toFrob.code true).H) () (1 : ℂ)).submatrix id (Equiv.prodComm _ _)) :
    leftMulM R.toSlotFrame.mul (N.copiedPointPattern R l₀' r₀') =
      rightMulM R.toSlotFrame.mul (N.copiedPointPattern R l₀' r₀') := by
  obtain ⟨hR, hL⟩ := OddSupportPair.outerPointFlips_of_cyclic C finite pair S.charts conj keep roots S.hL S.hR
  exact N.copiedPointPattern_central R l₀' r₀' hL hR hmixL hmixR

end FrobNewCodes.Placement

end Pattern

/-! ### The slot permutations move the pattern and the available projections -/

section Slots

variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] {k : ℕ} (Fr : ResolvedFrame Γ k)

/-- The slot action is invertible on vectors. -/
theorem frame_α_mulVec_inv (g : Γ) (w : Fin k → ℂ) : Fr.α g *ᵥ (Fr.α g⁻¹ *ᵥ w) = w := by
  rw [Matrix.mulVec_mulVec, ← Fr.α_mul, mul_inv_cancel, Fr.α_one, Matrix.one_mulVec]

/-- **A slot permutation carries available projections to available projections** when it preserves the actual
elements (Lemma 13.27: the slot action is an automorphism of the frame algebra). -/
theorem frameAvailable_slotAction {Act : (Fin k → ℂ) → Prop} (hAct : ∀ g z, Act z → Act (Fr.α g *ᵥ z)) (g : Γ)
    {e : Fin k → ℂ} (he : frameAvailable Fr.mul Act e) : frameAvailable Fr.mul Act (Fr.α g *ᵥ e) := by
  obtain ⟨hc, hi, ha⟩ := he
  refine ⟨leftMulM_eq_rightMulM_of_comm _ fun w => ?_, ?_, ?_⟩
  · rw [← frame_α_mulVec_inv Fr g w, ← frame_α_mulVec_vecProd, ← frame_α_mulVec_vecProd,
      vecProd_comm_of_central _ hc]
  · have e1 : vecProd Fr.mul e e = e := hi
    change vecProd Fr.mul (Fr.α g *ᵥ e) (Fr.α g *ᵥ e) = Fr.α g *ᵥ e
    rw [← frame_α_mulVec_vecProd, e1]
  · rcases ha with h0 | hA
    · left; rw [h0, Matrix.mulVec_zero]
    · exact Or.inr (hAct g e hA)

end Slots

section PatternSlots

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable (N : FrobNewCodes S)

end FrobNewCodes

end PatternSlots

/-! ### The slot permutations preserve the actual elements and the minimal available projections -/

section ActSlots

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

namespace CodeRanges

variable {τ : Type} [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily τ} {V W : ℕ → F.Carrier (Fin q)}
  (Cr : CodeRanges D period F V W)

/-- **The slot permutations preserve the actual elements of the compressed frame** (Section 13: the slot products,
units, adjoints and permutations of the full frame are actual). -/
theorem rangeFrameAct_slotAction (ew : EmptyWire D period) (Cd : F.Coords) {k : ℕ} (R : Cd.FrameResolution k)
    (g : SymPlGH.Evaluation.Frames.SlotPerm fun s => Fintype.card (Cd.X s)) (z : Fin k → ℂ)
    (hz : Cr.rangeFrameAct Cd R z) : Cr.rangeFrameAct Cd R (R.toSlotFrame.α g *ᵥ z) := by
  obtain ⟨w, hw, rfl⟩ := hz
  set g' : Cd.SlotPerm := typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) g with hg'
  refine ⟨Cd.exchMat g' *ᵥ w, ?_, ?_⟩
  · have h := ResiduePalette.scaledMem_series (Cr.wordChart_iso _) hw
      (ResiduePalette.scaledMem_of_mem (Cr.exchMat_mem ew Cd g'))
    refine (congrArg (· ∈ _) ?_).mp h
    ext t u
    rfl
  · have key : R.ιᴴ * Cd.exchMat g' * R.ι * R.ιᴴ = R.ιᴴ * Cd.exchMat g' := by
      rw [Matrix.mul_assoc (R.ιᴴ * Cd.exchMat g'), Matrix.mul_assoc, R.exchMat_mul_ι_mul_conjTranspose g',
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, R.iso, Matrix.one_mul]
    have hvec : ∀ v : Cd.frameCode.H → ℂ,
        R.toSlotFrame.α g *ᵥ (R.ιᴴ *ᵥ v) = R.ιᴴ *ᵥ (Cd.exchMat g' *ᵥ v) := by
      intro v
      rw [R.toSlotFrame_α g, R.α_eq g', Matrix.mulVec_mulVec, key, ← Matrix.mulVec_mulVec]
    exact hvec w

end CodeRanges

end ActSlots

section MinimalSlots

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} (Fr : ResolvedFrame (SlotPerm slots) k)

/-- **A slot permutation carries a minimal nonzero available projection to a minimal nonzero available projection**
when the slot permutations preserve the actual elements (Theorem 15.1 at the moved position;
Lemma 13.27: the permutation
and its inverse are actual and preserve the regular pattern). -/
theorem minimalAvailableProj_slotAction {letters : ℕ} {dim : Fin letters → ℕ} {dual : Fin letters → Fin letters}
    (Lt : ResolvedLetters Fr letters dim) (I : ResolvedRecordInputs slots k letters dim dual)
    {Act : (Fin k → ℂ) → Prop} (hAct : ∀ g z, Act z → Act (Fr.α g *ᵥ z)) (g : SlotPerm slots)
    {h : Fin k → ℂ} (hh : ComplexRecordData.MinimalAvailableProj (C := resolvedData Fr Lt I) Act h) :
    ComplexRecordData.MinimalAvailableProj (C := resolvedData Fr Lt I) Act (Fr.α g *ᵥ h) := by
  obtain ⟨hav, hne, hmin⟩ := hh
  have back : ∀ w : Fin k → ℂ, Fr.α g⁻¹ *ᵥ (Fr.α g *ᵥ w) = w := fun w => by
    simpa only [inv_inv] using frame_α_mulVec_inv Fr g⁻¹ w
  refine ⟨frameAvailable_slotAction Fr hAct g hav, fun h0 => hne ?_, fun p hp hph => ?_⟩
  · calc h = Fr.α g⁻¹ *ᵥ (Fr.α g *ᵥ h) := (back h).symm
      _ = Fr.α g⁻¹ *ᵥ 0 := congrArg (Fr.α g⁻¹ *ᵥ ·) h0
      _ = 0 := Matrix.mulVec_zero _
  · have hp' := frameAvailable_slotAction Fr hAct g⁻¹ hp
    have e : vecProd Fr.mul p (Fr.α g *ᵥ h) = p := hph
    have hph' : vecProd Fr.mul (Fr.α g⁻¹ *ᵥ p) h = Fr.α g⁻¹ *ᵥ p := by
      calc vecProd Fr.mul (Fr.α g⁻¹ *ᵥ p) h
          = vecProd Fr.mul (Fr.α g⁻¹ *ᵥ p) (Fr.α g⁻¹ *ᵥ (Fr.α g *ᵥ h)) :=
            congrArg (vecProd Fr.mul (Fr.α g⁻¹ *ᵥ p)) (back h).symm
        _ = Fr.α g⁻¹ *ᵥ vecProd Fr.mul p (Fr.α g *ᵥ h) := (frame_α_mulVec_vecProd Fr g⁻¹ p _).symm
        _ = Fr.α g⁻¹ *ᵥ p := congrArg (Fr.α g⁻¹ *ᵥ ·) e
    rcases hmin _ hp' hph' with h0 | h1
    · exact Or.inl (((frame_α_mulVec_inv Fr g p).symm.trans (congrArg (Fr.α g *ᵥ ·) h0)).trans
        (Matrix.mulVec_zero _))
    · exact Or.inr ((frame_α_mulVec_inv Fr g p).symm.trans (congrArg (Fr.α g *ᵥ ·) h1))

end MinimalSlots

end SymPlGH.Evaluation.Odd.Record
