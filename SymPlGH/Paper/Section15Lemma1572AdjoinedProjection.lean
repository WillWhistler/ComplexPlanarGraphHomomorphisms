module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLaws
public import SymPlGH.Paper.Section15StepsLifts
public import SymPlGH.Paper.Section15StepsLiftsTraces
public import SymPlGH.Paper.Section15StepsLiftsEmpty
public import SymPlGH.Paper.Section15Lemma1572WholeListPrinted
public import SymPlGH.Paper.Section15BundlesNormalizedRealisation

/-!
# Lemma 15.72(iii): a central projection of the numbering algebra presented over the adjoined frame

Let `J = i Jw` be the presentation `i` of the frame word over the old slots with one pair for each new point
(`FrameChain.adjoinedPresent`), composed with the coordinates `Jw` of a resolution of the regular frame. For a
projection `L` of the regular frame, `E = J L Jᴴ` is the projection of the adjoined frame beside the cell word of the
new points that the projection rule is applied to (proof of Lemma 15.72(iii), the realisable central projections).

* `wordLegs`, `wordLegsEquiv`: a word in the two leg letters read as a string of legs, `wordTy ≃ strType`;
* `presentJ`, `presentJ_iso`: `J` is an isometry, `Jᴴ J = 1` (`adjoinedPresent_iso` and `wordProj_mul_Jw`);
* `presentProj`, `presentProj_idem`, `presentProj_herm`: `E = J L Jᴴ` is idempotent when `L` is, self-adjoint when
  `L` is.

Paper: Lemma 15.72(iii) (realisable central projections lie in `𝒞`); Lemma 15.17.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Codes.FrameChain SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Words in the leg letters as strings of legs -/

section Legs

variable (q : ℕ)

/-- **The string of legs of a word in the two leg letters** (`true` for `V`, `false` for `Vᵛ`), read left to right. -/
def wordLegs : Word Bool → List Bool
  | .empty => []
  | .letter b => [b]
  | .tensor u v => wordLegs u ++ wordLegs v

/-- **The word of a string of legs**: its letters, right-nested. -/
def legWord : List Bool → Word Bool
  | [] => .empty
  | b :: T => .tensor (.letter b) (legWord T)

/-- **The coordinates of the word of a string of legs are the coordinates of the string.** -/
def legWordEquiv : ∀ T : List Bool, Fine.wordTy (fun _ : Bool => Fin q) (legWord T) ≃ strType q T
  | [] => Equiv.refl _
  | _ :: T => (Equiv.refl (Fin q)).prodCongr (legWordEquiv T)

/-- **The coordinates of a word in the leg letters are the coordinates of its string of legs.** -/
def wordLegsEquiv : ∀ w : Word Bool, Fine.wordTy (fun _ : Bool => Fin q) w ≃ strType q (wordLegs w)
  | .empty => Equiv.refl _
  | .letter b => (Equiv.prodPUnit (Fin q)).symm
  | .tensor u v => ((wordLegsEquiv u).prodCongr (wordLegsEquiv v)).trans (strAppendEquiv (q := q) _ _).symm

end Legs


/-! ### The passage of the lists through a string of legs and through its word -/

section LegPassages

open SymPlGH.TwoSorted SymPlGH.CopyPartition

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (s : Fin N → Bool)

/-- **The passage of the lists through two strings of legs side by side** is the passage through the first, then
through the second. -/
theorem framePassage_strCarrier_append : ∀ (T T' : List Bool) (x₁ x₁' : strType q T) (x₂ x₂' : strType q T')
    (A C : F.Tup s),
    F.framePassage (K.strCarrier (T ++ T')) s ((strAppendEquiv T T').symm (x₁, x₂), A)
        (C, (strAppendEquiv T T').symm (x₁', x₂')) =
      ∑ H : F.Tup s, F.framePassage (K.strCarrier T) s (x₁, H) (C, x₁') *
        F.framePassage (K.strCarrier T') s (x₂, A) (H, x₂')
  | [], T', x₁, x₁', x₂, x₂', A, C => by
    show F.framePassage (K.strCarrier T') s (x₂, A) (C, x₂') = _
    have hu : ∀ H : F.Tup s, F.framePassage (K.strCarrier []) s (x₁, H) (C, x₁') = if H = C then 1 else 0 :=
      fun H => framePassage_unitC_apply (sort := s) x₁ x₁' H C
    simp only [hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | b :: T, T', x₁, x₁', x₂, x₂', A, C => by
    obtain ⟨x₀, x₁⟩ := x₁
    obtain ⟨x₀', x₁'⟩ := x₁'
    show F.framePassage ((K.legCarrier b).tensor (K.strCarrier (T ++ T'))) s
        ((x₀, (strAppendEquiv T T').symm (x₁, x₂)), A) (C, (x₀', (strAppendEquiv T T').symm (x₁', x₂'))) = _
    rw [framePassage_tensor_apply]
    simp only [framePassage_strCarrier_append T T']
    show _ = ∑ H : F.Tup s, F.framePassage ((K.legCarrier b).tensor (K.strCarrier T)) s ((x₀, x₁), H) (C, (x₀', x₁')) *
        F.framePassage (K.strCarrier T') s (x₂, A) (H, x₂')
    simp only [framePassage_tensor_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The passage of the lists through the string of legs of a word is its passage through the word**, read through
the coordinates of the string. -/
theorem framePassage_wordLegs : ∀ (w : Word Bool) (y y' : Fine.wordTy (fun _ : Bool => Fin q) w) (A C : F.Tup s),
    F.framePassage (K.strCarrier (wordLegs w)) s (wordLegsEquiv q w y, A) (C, wordLegsEquiv q w y') =
      F.framePassage (Fine.wordCar K.legCarrier w) s (y, A) (C, y')
  | .empty, y, y', A, C => rfl
  | .letter b, y, y', A, C => by
    show F.framePassage ((K.legCarrier b).tensor (K.strCarrier [])) s ((y, ()), A) (C, (y', ())) = _
    rw [framePassage_tensor_apply]
    have hu : ∀ H : F.Tup s, F.framePassage (K.strCarrier []) s ((), A) (H, ()) = if A = H then 1 else 0 :=
      fun H => framePassage_unitC_apply (sort := s) () () A H
    simp only [hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  | .tensor u v, ⟨y₁, y₂⟩, ⟨y₁', y₂'⟩, A, C => by
    show F.framePassage (K.strCarrier (wordLegs u ++ wordLegs v)) s
        ((strAppendEquiv (wordLegs u) (wordLegs v)).symm (wordLegsEquiv q u y₁, wordLegsEquiv q v y₂), A)
        (C, (strAppendEquiv (wordLegs u) (wordLegs v)).symm (wordLegsEquiv q u y₁', wordLegsEquiv q v y₂')) =
      F.framePassage ((Fine.wordCar K.legCarrier u).tensor (Fine.wordCar K.legCarrier v)) s ((y₁, y₂), A) (C, (y₁', y₂'))
    rw [framePassage_strCarrier_append, framePassage_tensor_apply]
    simp only [framePassage_wordLegs u, framePassage_wordLegs v]

end LegPassages

/-! ### The presentation of the regular frame over the adjoined frame -/

section Present

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  {k' : ℕ} (R'' : C.FrameResolution k')

/-- **The presentation `J = i Jw` of the regular frame** over the old slots with one pair for each new point, beside
the cell word of the new points. -/
def presentJ :
    Matrix (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) × Fine.wordTy Yl (newCellWord F G M C lw))
      (Fin k') ℂ :=
  adjoinedPresent F G M C O Pcar emb lw eI * Jw F G M C R''

/-- **`J` is an isometry**: `Jᴴ J = Jwᴴ iᴴ i Jw = Jwᴴ Jw = 1`, the presentation being an isometry onto the codes,
which contain the regular frame. -/
theorem presentJ_iso (hemb : ∀ t, (emb t)ᴴ * emb t = 1) :
    (presentJ F G M C O Pcar emb lw eI R'')ᴴ * presentJ F G M C O Pcar emb lw eI R'' = 1 := by
  unfold presentJ
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (adjoinedPresent F G M C O Pcar emb lw eI)ᴴ,
    adjoinedPresent_iso F G M C O Pcar emb lw eI hemb, wordProj_mul_Jw, Jw_iso]

/-- **The presentation on the regular part is `J` compressed to the regular old slots**: `i_R = (ι′ᴴ ⊗ 1) J`. -/
theorem adjoinedPresentReg_eq_presentJ :
    adjoinedPresentReg F G M C O Pcar emb lw eI R'' =
      ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
      presentJ F G M C O Pcar emb lw eI R'' := by
  unfold adjoinedPresentReg presentJ
  rw [Matrix.mul_assoc]

/-- **The projection `E = J L Jᴴ`** of the adjoined frame beside the cell word presented from `L`. -/
def presentProj (Lz : Matrix (Fin k') (Fin k') ℂ) :
    Matrix (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) × Fine.wordTy Yl (newCellWord F G M C lw))
      (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) × Fine.wordTy Yl (newCellWord F G M C lw)) ℂ :=
  presentJ F G M C O Pcar emb lw eI R'' * Lz * (presentJ F G M C O Pcar emb lw eI R'')ᴴ

/-- **`E` is idempotent**: `J L Jᴴ J L Jᴴ = J L² Jᴴ = J L Jᴴ`. -/
theorem presentProj_idem (hemb : ∀ t, (emb t)ᴴ * emb t = 1) {Lz : Matrix (Fin k') (Fin k') ℂ} (hL : Lz * Lz = Lz) :
    presentProj F G M C O Pcar emb lw eI R'' Lz * presentProj F G M C O Pcar emb lw eI R'' Lz =
      presentProj F G M C O Pcar emb lw eI R'' Lz := by
  unfold presentProj
  have h := presentJ_iso F G M C O Pcar emb lw eI R'' hemb
  calc presentJ F G M C O Pcar emb lw eI R'' * Lz * (presentJ F G M C O Pcar emb lw eI R'')ᴴ *
        (presentJ F G M C O Pcar emb lw eI R'' * Lz * (presentJ F G M C O Pcar emb lw eI R'')ᴴ)
      = presentJ F G M C O Pcar emb lw eI R'' * Lz *
          ((presentJ F G M C O Pcar emb lw eI R'')ᴴ * presentJ F G M C O Pcar emb lw eI R'') * Lz *
          (presentJ F G M C O Pcar emb lw eI R'')ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc _ Lz Lz, hL]

/-- **`E` is self-adjoint** when `L` is. -/
theorem presentProj_herm {Lz : Matrix (Fin k') (Fin k') ℂ} (hL : Lzᴴ = Lz) :
    (presentProj F G M C O Pcar emb lw eI R'' Lz)ᴴ = presentProj F G M C O Pcar emb lw eI R'' Lz := by
  unfold presentProj
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hL, Matrix.mul_assoc]

end Present



/-! ### Renumbering the slots of a sort along an equality of lengths -/

section Cast

variable {F : CodeFamily Bool}

/-- **A sort read along an equality of lengths.** -/
def sortCast {N N' : ℕ} (h : N = N') (s : Fin N → Bool) : Fin N' → Bool := fun i => s (Fin.cast h.symm i)

/-- The tuples of a sort are the tuples of the sort read along an equality of lengths. -/
def tupCast {N N' : ℕ} (h : N = N') (s : Fin N → Bool) : F.Tup s ≃ F.Tup (sortCast h s) := by
  subst h
  exact Equiv.refl _

/-- **A map of a list beside two strings, read along an equality of lengths.** -/
def matCast {N N' : ℕ} (h : N = N') (s : Fin N → Bool) {Y Y' : Type}
    (E : Matrix (F.Tup s × Y') (F.Tup s × Y) ℂ) : Matrix (F.Tup (sortCast h s) × Y') (F.Tup (sortCast h s) × Y) ℂ :=
  E.submatrix (Prod.map (tupCast h s).symm id) (Prod.map (tupCast h s).symm id)

theorem matCast_mul {N N' : ℕ} (h : N = N') (s : Fin N → Bool) {Y Y' Y'' : Type} [Fintype Y'] 
    (E : Matrix (F.Tup s × Y'') (F.Tup s × Y') ℂ) (E' : Matrix (F.Tup s × Y') (F.Tup s × Y) ℂ) :
    matCast h s E * matCast h s E' = matCast h s (E * E') := by
  subst h
  rfl

end Cast

/-! ### The presentation at the joint family of the bundles -/

section Bundles

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

/-- **The string of legs of a bundle**: `(Vᵛ V Vᵛ V)ⁿ`, `n` the length of the word of its object. -/
abbrev bundleLegs (t : ι) : List Bool := realPow (wordLen (W t).B.X.word)

/-- **The cell word of a bundle**: its string of legs as a word in the leg letters. -/
abbrev bundleCellWord (t : ι) : Word Bool := legWord (bundleLegs M xfer roots conj keep positive d W t)

/-- **The ambient coordinates of a bundle** opened as its pair of points beside its cell word. -/
def bundleCellEquiv (t : ι) :
    (shoreFamily M).Tup bundleSort × strType q (bundleLegs M xfer roots conj keep positive d W t) ≃
      ((shoreFamily M).X false × (shoreFamily M).X true) ×
        Fine.wordTy (fun _ : Bool => Fin q) (bundleCellWord M xfer roots conj keep positive d W t) :=
  (pairTupEquiv' (shoreFamily M)).prodCongr (legWordEquiv q _).symm

/-- **The carriers of the leg letters**: the passages of the coarse label wires through the leg and its dual. -/
abbrev bundleLetterCarrier (b : Bool) : (shoreFamily M).Carrier (Fin q) := (shoreKindCharts M).legCarrier b

/-- **The normalized realisation embedding of a bundle**: `ν^{-1/2} ρ`, an isometry from the bundle into its
string. -/
def bundleEmb (t : ι) :
    Matrix ((shoreFamily M).Tup bundleSort × strType q (bundleLegs M xfer roots conj keep positive d W t))
      ((bundleFamily lxfer W).code t).H ℂ :=
  (((Real.sqrt (placeScale pair (W t).B.X.word) : ℝ) : ℂ)⁻¹) •
    bundleReal M xfer roots conj keep positive d hpc (W t).B.X (W t).B.i (W t).B.hi (W t).B.hii

/-- **The normalized realisation embedding is an isometry**: `ρᴴ ρ = ν`. -/
theorem bundleEmb_iso (t : ι) :
    (bundleEmb M xfer roots conj keep positive d lxfer W t)ᴴ * bundleEmb M xfer roots conj keep positive d lxfer W t =
      1 := by
  obtain ⟨⟨h0, h1, -, -⟩, -⟩ := longer_baseRealisation M xfer roots conj keep positive d (s := bundleSort) hpc
    (W t).B.X (W t).B.i (W t).B.hi (W t).B.hii
  have h1' : (bundleReal M xfer roots conj keep positive d hpc (W t).B.X (W t).B.i (W t).B.hi (W t).B.hii)ᴴ *
      bundleReal M xfer roots conj keep positive d hpc (W t).B.X (W t).B.i (W t).B.hi (W t).B.hii =
        ((placeScale pair (W t).B.X.word : ℝ) : ℂ) • 1 := h1
  have hs : (((Real.sqrt (placeScale pair (W t).B.X.word) : ℝ) : ℂ)⁻¹) *
      (((Real.sqrt (placeScale pair (W t).B.X.word) : ℝ) : ℂ)⁻¹) * ((placeScale pair (W t).B.X.word : ℝ) : ℂ) = 1 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h0.le]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h0.ne')
  unfold bundleEmb
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h1', smul_smul, smul_smul, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, hs, one_smul]

variable {k : ℕ} {Cs : (jointFamily lxfer W).Coords} (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))

/-- **The string of legs of the cell word of the new points.** -/
abbrev adjoinedLegs (Cs : (jointFamily lxfer W).Coords) : List Bool :=
  wordLegs (newCellWord (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs
    (bundleCellWord M xfer roots conj keep positive d W))

/-- The coordinates of the cell word of the new points are those of its string of legs. -/
abbrev adjoinedLegsEquiv (Cs : (jointFamily lxfer W).Coords) :
    Fine.wordTy (fun _ : Bool => Fin q) (newCellWord (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs
      (bundleCellWord M xfer roots conj keep positive d W)) ≃
      strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) :=
  wordLegsEquiv q _

/-- **The sort of the adjoined frame**: the old slots of the opening and one pair for each new point. -/
abbrev adjoinedSortOf (Cs : (jointFamily lxfer W).Coords) (O : OuterOpening (shoreFamily M)) :
    Fin (O.n + 2 * Fintype.card (Σ t, Cs.X (Sum.inr t)) + 2) → Bool :=
  adjoinedSort (shoreFamily M) O (Fintype.card (Σ t, Cs.X (Sum.inr t)))

/-- **The presentation `J = i Jw` of the regular frame of the joint family** over the adjoined frame beside the string
of legs of the new points. -/
def adjoinedJ :
    Matrix ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
      strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)) (Fin k) ℂ :=
  (presentJ (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M)
    (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W)
    (bundleCellEquiv M xfer roots conj keep positive d W) R).submatrix
    (Prod.map id (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm) id

/-- **`J` is an isometry.** -/
theorem adjoinedJ_iso :
    (adjoinedJ M xfer roots conj keep positive d lxfer W R O)ᴴ * adjoinedJ M xfer roots conj keep positive d lxfer W R O
      = 1 := by
  unfold adjoinedJ
  have e : (Prod.map id (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm :
      (shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
        strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) → _) =
      ((Equiv.refl _).prodCongr (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm) := rfl
  rw [e, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  exact presentJ_iso _ _ _ _ _ _ _ _ _ _ (bundleEmb_iso M xfer roots conj keep positive d lxfer W)

/-- **The projection `E'' = J L_z Jᴴ`** of the adjoined frame beside the string of legs of the new points, for an
element `z` of the algebra of numberings. -/
def adjoinedProj (z : Fin k → ℂ) :
    Matrix ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
      strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs))
      ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
      strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)) ℂ :=
  adjoinedJ M xfer roots conj keep positive d lxfer W R O * leftMulR (frobRegAlg R) z *
    (adjoinedJ M xfer roots conj keep positive d lxfer W R O)ᴴ

/-- **`E''` is idempotent** for an idempotent `z`: `Jᴴ J = 1` and `L_z² = L_{z²} = L_z`. -/
theorem adjoinedProj_idem {z : Fin k → ℂ} (hzz : regAlgProd (frobRegAlg R) z z = z) :
    adjoinedProj M xfer roots conj keep positive d lxfer W R O z *
        adjoinedProj M xfer roots conj keep positive d lxfer W R O z =
      adjoinedProj M xfer roots conj keep positive d lxfer W R O z := by
  have hL : leftMulR (frobRegAlg R) z * leftMulR (frobRegAlg R) z = leftMulR (frobRegAlg R) z := by
    rw [← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hzz]
  have h := adjoinedJ_iso M xfer roots conj keep positive d lxfer W R O
  unfold adjoinedProj
  calc adjoinedJ M xfer roots conj keep positive d lxfer W R O * leftMulR (frobRegAlg R) z *
        (adjoinedJ M xfer roots conj keep positive d lxfer W R O)ᴴ *
        (adjoinedJ M xfer roots conj keep positive d lxfer W R O * leftMulR (frobRegAlg R) z *
        (adjoinedJ M xfer roots conj keep positive d lxfer W R O)ᴴ)
      = adjoinedJ M xfer roots conj keep positive d lxfer W R O * leftMulR (frobRegAlg R) z *
          ((adjoinedJ M xfer roots conj keep positive d lxfer W R O)ᴴ * adjoinedJ M xfer roots conj keep positive d
            lxfer W R O) * leftMulR (frobRegAlg R) z * (adjoinedJ M xfer roots conj keep positive d lxfer W R O)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc _ (leftMulR _ z) (leftMulR _ z), hL]

/-- **Realisability is read along an equality of lengths.** -/
theorem realisable_matCast {N N' : ℕ} (h : N = N') (s : Fin N → Bool) (T : List Bool)
    {E : Matrix ((shoreFamily M).Tup s × strType q T) ((shoreFamily M).Tup s × strType q T) ℂ}
    (hE : (shoreKindCharts M).Realisable s T T E) :
    (shoreKindCharts M).Realisable (sortCast h s) T T (matCast h s E) := by
  subst h
  exact hE

/-- **Commuting with the two actions is read along an equality of lengths.** -/
theorem actsCommute_matCast {N N' : ℕ} (h : N = N') (s : Fin N → Bool) (T : List Bool)
    {E : Matrix ((shoreFamily M).Tup s × strType q T) ((shoreFamily M).Tup s × strType q T) ℂ}
    (hE : ActsCommute M s T T E) : ActsCommute M (sortCast h s) T T (matCast h s E) := by
  subst h
  exact hE

/-- **The sort of the adjoined frame in the form `k + 1 + 2`.** -/
abbrev adjoinedSortK {k' : ℕ} (h : O.n + 2 * Fintype.card (Σ t, Cs.X (Sum.inr t)) = k' + 1) : Fin (k' + 1 + 2) → Bool :=
  sortCast (show O.n + 2 * Fintype.card (Σ t, Cs.X (Sum.inr t)) + 2 = k' + 1 + 2 by omega)
    (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)

/-- The sort in the form `k + 1 + 2` reads the adjoined sort along the equality of lengths. -/
theorem adjoinedSortK_apply {k' : ℕ} (h : O.n + 2 * Fintype.card (Σ t, Cs.X (Sum.inr t)) = k' + 1)
    (i : Fin (k' + 1 + 2)) :
    adjoinedSortK M xfer roots conj keep positive d lxfer W O h i =
      adjoinedSort (shoreFamily M) O (Fintype.card (Σ t, Cs.X (Sum.inr t))) (Fin.cast (by omega) i) := rfl

/-- **`E''` at the sort in the form `k + 1 + 2`.** -/
def adjoinedProjK {k' : ℕ} (h : O.n + 2 * Fintype.card (Σ t, Cs.X (Sum.inr t)) = k' + 1) (z : Fin k → ℂ) :
    Matrix ((shoreFamily M).Tup (adjoinedSortK M xfer roots conj keep positive d lxfer W O h) ×
      strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs))
      ((shoreFamily M).Tup (adjoinedSortK M xfer roots conj keep positive d lxfer W O h) ×
      strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)) ℂ :=
  matCast _ _ (adjoinedProj M xfer roots conj keep positive d lxfer W R O z)

/-- **`E''` is idempotent at the sort in the form `k + 1 + 2`.** -/
theorem adjoinedProjK_idem {k' : ℕ} (h : O.n + 2 * Fintype.card (Σ t, Cs.X (Sum.inr t)) = k' + 1) {z : Fin k → ℂ}
    (hzz : regAlgProd (frobRegAlg R) z z = z) :
    adjoinedProjK M xfer roots conj keep positive d lxfer W R O h z *
        adjoinedProjK M xfer roots conj keep positive d lxfer W R O h z =
      adjoinedProjK M xfer roots conj keep positive d lxfer W R O h z := by
  unfold adjoinedProjK
  rw [matCast_mul, adjoinedProj_idem M xfer roots conj keep positive d lxfer W R O hzz]

end Bundles

end SymPlGH.Paper.Section15Steps
