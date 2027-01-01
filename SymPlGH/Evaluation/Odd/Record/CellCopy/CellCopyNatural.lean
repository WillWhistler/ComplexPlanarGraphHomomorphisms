module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The old cable of the vacuum lift of a cell through a word of all the shores is natural (Lemmas 15.16 and 15.17)

Lemma 15.16 (the square `r_{T'}(1_X ⊗ f) = (f ⊗ 1_X) r_T` of its rules), Lemma 15.17 (the base change and the
naturality for another copy; the transported `X^c` with its passage), Lemma 15.16 (the passage of one lift `X^c`
through the presentation), Lemmas 13.19 and 13.25.

The proof of `cellOld_wordNatural` on the words of all the shores (`CellCopyOld`, `CellCopyTransport`):

* `copyStrand_natural_of_wordNatural`, `copyStrandPassF_natural`: the strand of the lift passes a map whose
  realization is natural for the word passages of the lift;
* `copyTransportPairs_natural`, `copyOldPairs_natural`, `copyOldPass_natural`: at an abstract reading (a transport
  taking composites to products and tensor products to the two tensor rules), the transported passages and the old
  cable read by `pairsLetterPass` are natural, the transports of the identities being absorbed;
* `copyTensorTransport_natural`: the transported passages at the words of all the shores;
* `copyOld_wordNatural`: **the old cable `copyOld x U` is natural for the transport of every map `f : U ⟶ U'` whose
  realization the word passages of the vacuum lift of the cell are natural for**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl

/-! ### The old cable -/

/-- **The strand of the vacuum lift of the cell passes a map of words of all the shores natural for the word passages
of the lift** (Lemma 15.16, the square of rules (a)–(b) on words). -/
theorem copyStrand_natural_of_wordNatural (x : Bool) {U U' : Detectors.Alpha.AWords (FObjY)} (f : U ⟶ U')
    (hf : Detectors.WordNatural ((FVacY) (cellLiftSide Y.M Y.O (cellPair₀ Y) x)).wordPassage
      ((FAlphY).realize f.hom)) :
    (copyLiftLetter Y x ◁ f) ≫ (copyStrand Y x).pass U' = (copyStrand Y x).pass U ≫ (f ▷ copyLiftLetter Y x) :=
  InducedCategory.hom_ext ((FAlphY).relates_of_realize ((FFamY).rule (cellLiftSide Y.M Y.O (cellPair₀ Y) x)) f.hom hf)

/-- **The passage of the strand of the vacuum lift of the cell, as a map of words of all the shores, is natural for a
map whose realization is natural for the word passages of the lift.** -/
theorem copyStrandPassF_natural (x : Bool) {U U' : Detectors.Alpha.AWords (FObjY)} (f : U ⟶ U')
    (hf : Detectors.WordNatural ((FVacY) (cellLiftSide Y.M Y.O (cellPair₀ Y) x)).wordPassage
      ((FAlphY).realize f.hom)) :
    (copyLiftLetter Y x ◁ f) ≫ copyStrandPassF Y x U' = copyStrandPassF Y x U ≫ (f ▷ copyLiftLetter Y x) :=
  copyStrand_natural_of_wordNatural Y x f hf

/-- **A square of passages read with the rows reassociated**: if `T' L = R T` and `R` reassociated is `g ⊗ 1`, then
the passages with their rows reassociated satisfy `C' L = (g ⊗ 1) C`. -/
theorem copy_cable_rows_square {T Yu Yu' Z : Type} [Fintype T] [DecidableEq T] [Fintype Yu] [DecidableEq Yu]
    [Fintype Yu'] [DecidableEq Yu'] [Fintype Z] [DecidableEq Z]
    {Tp : Matrix (T × (Yu × Z)) (T × (Z × Yu)) ℂ} {Tp' : Matrix (T × (Yu' × Z)) (T × (Z × Yu')) ℂ}
    {C : Matrix ((T × Yu) × Z) (T × (Z × Yu)) ℂ} {C' : Matrix ((T × Yu') × Z) (T × (Z × Yu')) ℂ}
    {L : Matrix (T × (Z × Yu')) (T × (Z × Yu)) ℂ} {g : Matrix (T × Yu') (T × Yu) ℂ}
    {Rm : Matrix (T × (Yu' × Z)) (T × (Yu × Z)) ℂ}
    (hC' : C' = Tp'.submatrix (Equiv.prodAssoc T Yu' Z) id) (hC : C = Tp.submatrix (Equiv.prodAssoc T Yu Z) id)
    (hR : Rm.submatrix (Equiv.prodAssoc T Yu' Z) (Equiv.prodAssoc T Yu Z) = g ⊗ₖ (1 : Matrix Z Z ℂ))
    (key : Tp' * L = Rm * Tp) : C' * L = (g ⊗ₖ (1 : Matrix Z Z ℂ)) * C := by
  subst hC' hC
  rw [← hR, Matrix.submatrix_mul_equiv, ← key]
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

/-! ### Naturality of transported passages, at an abstract reading -/

section Generic

variable {Ca : Type*} [Category Ca] [MonoidalCategory Ca] [Preadditive Ca] [Linear ℂ Ca]
  [MonoidalPreadditive Ca] [MonoidalLinear ℂ Ca] {La : Type} {fa : La → Ca} {k : ℕ} {Wd : Type}
  (Yt : Wd → Type)
  [∀ w, Fintype (Yt w)] [∀ w, DecidableEq (Yt w)] (bw : Detectors.Alpha.AWords fa → Wd)
  (T : ∀ {U W : Detectors.Alpha.AWords fa}, (U ⟶ W) → Matrix (Fin k × Yt (bw W)) (Fin k × Yt (bw U)) ℂ)
  (ae : ∀ A B : Detectors.Alpha.AWords fa, Yt (bw (A ⊗ B)) ≃ Yt (bw A) × Yt (bw B))
  (Lt : ∀ (W : Detectors.Alpha.AWords fa) {u v : Wd}, Matrix (Fin k × Yt v) (Fin k × Yt u) ℂ →
    Matrix (Fin k × (Yt (bw W) × Yt v)) (Fin k × (Yt (bw W) × Yt u)) ℂ)
  (Rt : ∀ (W : Detectors.Alpha.AWords fa) {u v : Wd}, Matrix (Fin k × Yt v) (Fin k × Yt u) ℂ →
    Matrix (Fin k × (Yt v × Yt (bw W))) (Fin k × (Yt u × Yt (bw W))) ℂ)
  (hcomp : ∀ {U U' W : Detectors.Alpha.AWords fa} (g : U ⟶ U') (h : U' ⟶ W), T (g ≫ h) = T h * T g)
  (hten : ∀ {A B A' B' : Detectors.Alpha.AWords fa} (g : A ⟶ A') (h : B ⟶ B'),
    (T (g ⊗ₘ h)).submatrix (Prod.map id (ae A' B').symm) (Prod.map id (ae A B).symm) = Lt A' (T h) * Rt B (T g))
  (hten' : ∀ {A B A' B' : Detectors.Alpha.AWords fa} (g : A ⟶ A') (h : B ⟶ B'),
    (T (g ⊗ₘ h)).submatrix (Prod.map id (ae A' B').symm) (Prod.map id (ae A B).symm) = Rt B' (T g) * Lt A (T h))
  (hLmul : ∀ (W : Detectors.Alpha.AWords fa) {u v w : Wd} (g : Matrix (Fin k × Yt v) (Fin k × Yt u) ℂ)
    (h : Matrix (Fin k × Yt w) (Fin k × Yt v) ℂ), Lt W h * Lt W g = Lt W (h * g))

include hcomp hten hten' hLmul in
/-- **The transports of a family of passages through objects are natural for the transport of a map that the passages
are natural for**, on the pairs of coordinates Lemma 13.25, for a transport that takes composites to products and
tensor products to the two tensor rules: for `(Z ◁ f) ≫ g' = g ≫ (f ▷ Z)`, `T(g') L(T f) = R(T f) T(g)`. -/
theorem copyTransportPairs_natural (Z : Detectors.Alpha.AWords fa) {U U' : Detectors.Alpha.AWords fa} (f : U ⟶ U')
    (g : Z ⊗ U ⟶ U ⊗ Z) (g' : Z ⊗ U' ⟶ U' ⊗ Z)
    (hsq : (Z ◁ f) ≫ g' = g ≫ (f ▷ Z)) :
    (T g').submatrix (Prod.map id (ae U' Z).symm) (Prod.map id (ae Z U').symm) * Lt Z (T f) =
      Rt Z (T f) * (T g).submatrix (Prod.map id (ae U Z).symm) (Prod.map id (ae Z U).symm) := by
  have tcomp : ∀ {A B A' B' A'' B'' : Detectors.Alpha.AWords fa} (a : A ⊗ B ⟶ A' ⊗ B') (b : A' ⊗ B' ⟶ A'' ⊗ B''),
      (T (a ≫ b)).submatrix (Prod.map id (ae A'' B'').symm) (Prod.map id (ae A B).symm) =
        (T b).submatrix (Prod.map id (ae A'' B'').symm) (Prod.map id (ae A' B').symm) *
          (T a).submatrix (Prod.map id (ae A' B').symm) (Prod.map id (ae A B).symm) := by
    intro A B A' B' A'' B'' a b
    rw [hcomp]
    exact (Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl (Fin k)).prodCongr (ae A' B').symm) _).symm
  have idm : ∀ {V V' : Detectors.Alpha.AWords fa} (h : V ⟶ V'), T (𝟙 V') * T h = T h := fun h => by
    rw [← hcomp, Category.comp_id]
  -- the transport of `Z ◁ f`
  have hw : (T (Z ◁ f)).submatrix (Prod.map id (ae Z U').symm) (Prod.map id (ae Z U).symm) =
      Rt U' (T (𝟙 Z)) * Lt Z (T f) := by
    rw [← MonoidalCategory.id_tensorHom, hten']
  -- the entry of `g'` absorbs the identities
  have hentry : (T g').submatrix (Prod.map id (ae U' Z).symm) (Prod.map id (ae Z U').symm) *
      (Rt U' (T (𝟙 Z)) * Lt Z (T (𝟙 U'))) =
        (T g').submatrix (Prod.map id (ae U' Z).symm) (Prod.map id (ae Z U').symm) := by
    rw [← hten', ← tcomp, MonoidalCategory.id_tensorHom_id, Category.id_comp]
  -- the exit of `g` absorbs the identities
  have hexit : Lt U (T (𝟙 Z)) * Rt Z (T (𝟙 U)) *
      (T g).submatrix (Prod.map id (ae U Z).symm) (Prod.map id (ae Z U).symm) =
        (T g).submatrix (Prod.map id (ae U Z).symm) (Prod.map id (ae Z U).symm) := by
    rw [← hten, ← tcomp, MonoidalCategory.id_tensorHom_id, Category.comp_id]
  have hfz : (T (f ▷ Z)).submatrix (Prod.map id (ae U' Z).symm) (Prod.map id (ae U Z).symm) =
      Rt Z (T f) * Lt U (T (𝟙 Z)) := by
    rw [← MonoidalCategory.tensorHom_id, hten']
  set G := (T g).submatrix (Prod.map id (ae U Z).symm) (Prod.map id (ae Z U).symm) with hG
  set G' := (T g').submatrix (Prod.map id (ae U' Z).symm) (Prod.map id (ae Z U').symm) with hG'
  have hLg : Lt U (T (𝟙 Z)) * G = G :=
    calc Lt U (T (𝟙 Z)) * G = Lt U (T (𝟙 Z)) * (Lt U (T (𝟙 Z)) * Rt Z (T (𝟙 U)) * G) := by rw [hexit]
      _ = Lt U (T (𝟙 Z) * T (𝟙 Z)) * Rt Z (T (𝟙 U)) * G := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLmul]
      _ = G := by rw [idm, hexit]
  calc G' * Lt Z (T f) = G' * (Rt U' (T (𝟙 Z)) * Lt Z (T (𝟙 U'))) * Lt Z (T f) := by rw [hentry]
    _ = G' * (Rt U' (T (𝟙 Z)) * Lt Z (T f)) := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hLmul, idm]
    _ = G' * (T (Z ◁ f)).submatrix (Prod.map id (ae Z U').symm) (Prod.map id (ae Z U).symm) := by rw [hw]
    _ = (T ((Z ◁ f) ≫ g')).submatrix (Prod.map id (ae U' Z).symm) (Prod.map id (ae Z U).symm) :=
        (tcomp _ _).symm
    _ = (T (g ≫ (f ▷ Z))).submatrix (Prod.map id (ae U' Z).symm) (Prod.map id (ae Z U).symm) := by rw [hsq]
    _ = (T (f ▷ Z)).submatrix (Prod.map id (ae U' Z).symm) (Prod.map id (ae U Z).symm) * G := tcomp _ _
    _ = Rt Z (T f) * (Lt U (T (𝟙 Z)) * G) := by rw [hfz, Matrix.mul_assoc]
    _ = Rt Z (T f) * G := by rw [hLg]

include hcomp hten hten' hLmul in
/-- **The old cable of a lift through a word is natural for the transport of a map the passages of the lift are natural
for** (Lemmas 15.16 and 15.17), at an abstract reading: for passages `p U : Z ⊗ U ⟶ U ⊗ Z` with
`(Z ◁ f) ≫ p U' = p U ≫ (f ▷ Z)`, the lift `Z` passing the frame (`Π`, carrying `1 ⊗ M` to the left tensor rule) and
then the transported passage, read on the pairs of coordinates, is natural for `T f`. -/
theorem copyOldPairs_natural (Z : Detectors.Alpha.AWords fa) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (Pf : ∀ U, Matrix (Fin k × (Yt (bw Z) × Yt (bw U))) (Yt (bw Z) × (Fin k × Yt (bw U))) ℂ)
    (hPf : ∀ {U U' : Detectors.Alpha.AWords fa} (M : Matrix (Fin k × Yt (bw U')) (Fin k × Yt (bw U)) ℂ),
      Pf U' * ((1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ) ⊗ₖ M) = Lt Z M * Pf U)
    (hRa : ∀ {U U' : Detectors.Alpha.AWords fa} (M : Matrix (Fin k × Yt (bw U')) (Fin k × Yt (bw U)) ℂ),
      (Rt Z M).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) = M ⊗ₖ (1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ))
    {U U' : Detectors.Alpha.AWords fa} (f : U ⟶ U') (hsq : (Z ◁ f) ≫ p U' = p U ≫ (f ▷ Z)) :
    ((T (p U')).submatrix (Prod.map id (ae U' Z).symm) (Prod.map id (ae Z U').symm)).submatrix
        (Equiv.prodAssoc _ _ _) id * Pf U' * ((1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ) ⊗ₖ T f) =
      (T f ⊗ₖ (1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ)) *
        (((T (p U)).submatrix (Prod.map id (ae U Z).symm) (Prod.map id (ae Z U).symm)).submatrix
          (Equiv.prodAssoc _ _ _) id * Pf U) := by
  have key := copyTransportPairs_natural Yt bw T ae Lt Rt hcomp hten hten' hLmul Z f (p U) (p U') hsq
  rw [Matrix.mul_assoc, hPf, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * Pf U) (copy_cable_rows_square rfl rfl (hRa (T f)) key)

include hcomp hten hten' hLmul in
/-- **The old cable of a lift through a word is natural for the transport of a map the passages of the lift are natural
for**, `copyOldPairs_natural` with the transported passage read by `pairsLetterPass`. -/
theorem copyOldPass_natural (Z : Detectors.Alpha.AWords fa) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (Pf : ∀ U, Matrix (Fin k × (Yt (bw Z) × Yt (bw U))) (Yt (bw Z) × (Fin k × Yt (bw U))) ℂ)
    (hPf : ∀ {U U' : Detectors.Alpha.AWords fa} (M : Matrix (Fin k × Yt (bw U')) (Fin k × Yt (bw U)) ℂ),
      Pf U' * ((1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ) ⊗ₖ M) = Lt Z M * Pf U)
    (hRa : ∀ {U U' : Detectors.Alpha.AWords fa} (M : Matrix (Fin k × Yt (bw U')) (Fin k × Yt (bw U)) ℂ),
      (Rt Z M).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) = M ⊗ₖ (1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ))
    {U U' : Detectors.Alpha.AWords fa} (f : U ⟶ U') (hsq : (Z ◁ f) ≫ p U' = p U ≫ (f ▷ Z)) :
    pairsLetterPass Yt bw T ae Z p U' * Pf U' * ((1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ) ⊗ₖ T f) =
      (T f ⊗ₖ (1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ)) * (pairsLetterPass Yt bw T ae Z p U * Pf U) := by
  have e : ∀ V : Detectors.Alpha.AWords fa, pairsLetterPass Yt bw T ae Z p V =
      ((T (p V)).submatrix (Prod.map id (ae V Z).symm) (Prod.map id (ae Z V).symm)).submatrix
        (Equiv.prodAssoc _ _ _) id := fun _ => rfl
  rw [e, e]
  exact copyOldPairs_natural Yt bw T ae Lt Rt hcomp hten hten' hLmul Z p Pf hPf hRa f hsq

end Generic

/-! ### The transport on the pairs of coordinates of the factors -/

/-- **The left tensor rule at the base word of a word of all the shores**, on the pairs of coordinates: `g` moved past
the base word of `W` by the passage of the frame. -/
abbrev copyLTensor (W : Detectors.Alpha.AWords (FObjY)) {u v : Word (ShoreCharged ⊕ Bool)}
    (g : Matrix (Fin Y.O.k × Fine.wordTy (YB) v) (Fin Y.O.k × Fine.wordTy (YB) u) ℂ) :
    Matrix (Fin Y.O.k × (FYw[W] × Fine.wordTy (YB) v)) (Fin Y.O.k × (FYw[W] × Fine.wordTy (YB) u)) ℂ :=
  Fine.ltensor Y.O.res (PcY) ((FBaseY) W) g

/-- **The right tensor rule at the base word of a word of all the shores**, on the pairs of coordinates: `g ⊗ 1`. -/
abbrev copyRTensor (W : Detectors.Alpha.AWords (FObjY)) {u v : Word (ShoreCharged ⊕ Bool)}
    (g : Matrix (Fin Y.O.k × Fine.wordTy (YB) v) (Fin Y.O.k × Fine.wordTy (YB) u) ℂ) :
    Matrix (Fin Y.O.k × (Fine.wordTy (YB) v × FYw[W])) (Fin Y.O.k × (Fine.wordTy (YB) u × FYw[W])) ℂ :=
  Fine.rtensor ((FBaseY) W) g

/-- **The left tensor rule at a word is multiplicative**, the passage of the frame past its base word being unitary. -/
theorem copyLTensor_mul (W : Detectors.Alpha.AWords (FObjY)) {u v w : Word (ShoreCharged ⊕ Bool)}
    (g : Matrix (Fin Y.O.k × Fine.wordTy (YB) v) (Fin Y.O.k × Fine.wordTy (YB) u) ℂ)
    (h : Matrix (Fin Y.O.k × Fine.wordTy (YB) w) (Fin Y.O.k × Fine.wordTy (YB) v) ℂ) :
    copyLTensor Y W h * copyLTensor Y W g = copyLTensor Y W (h * g) :=
  (ltensorMat_mul _ (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) ((FBaseY) W))).2 g h).symm

/-! ### The lift passing the old frame beside a word -/

/-- A strand passing the old regular frame beside a word is the adjoint of the passage of the frame past the
realization word of the strand beside the word. -/
theorem strandCopyFramePassW_eq (Z U : Detectors.Alpha.AWords (FObjY)) :
    strandCopyFramePassW Y Z U =
      (passInMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) Z)) Y.O.sort Y.O.res.ι) FYw[U])ᴴ := by
  ext ⟨t, z, y⟩ ⟨z', t', y'⟩
  simp only [strandCopyFramePassW, strandCopyFramePass, passInMat, Matrix.submatrix_apply, Matrix.kronecker_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.prodAssoc_symm_apply, star_mul', Matrix.one_apply]
  split_ifs <;> simp_all

/-- **A strand passing the old frame beside a word carries `1 ⊗ g` to the left tensor rule of `g`** through the
passage of the frame past the realization word of the strand (`Π_X(U')(1 ⊗ g) = L(g) Π_X(U)`, the passage
unitary). -/
theorem strandCopyFramePassW_mul_one_kronecker (Z : Detectors.Alpha.AWords (FObjY))
    {U U' : Detectors.Alpha.AWords (FObjY)} (g : Matrix (Fin Y.O.k × FYw[U']) (Fin Y.O.k × FYw[U]) ℂ) :
    strandCopyFramePassW Y Z U' * ((1 : Matrix FYw[Z] FYw[Z] ℂ) ⊗ₖ g) =
      copyLTensor Y Z g * strandCopyFramePassW Y Z U := by
  rw [strandCopyFramePassW_eq, strandCopyFramePassW_eq]
  rw [show copyLTensor Y Z g =
    ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) Z)) Y.O.sort Y.O.res.ι) g from
      ltensor_eq_ltensorMat Y _ g]
  unfold ltensorMat
  rw [Matrix.mul_assoc _ (passInMat _ _) _, passInMat_mul_adj _ (Y.O.res.compPass_unitary'
    (P := Fine.wordCar (PcY) ((FBaseY) Z))).2, Matrix.mul_one]

/-- The lift passing the old regular frame beside a word is the adjoint of the passage of the frame past the
realization word of the lift beside the word. -/
theorem copyFramePassW_eq (x : Bool) (U : Detectors.Alpha.AWords (FObjY)) :
    copyFramePassW Y x U = (passInMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) FXl[x])) Y.O.sort Y.O.res.ι)
      FYw[U])ᴴ :=
  strandCopyFramePassW_eq Y FXl[x] U

/-- **The lift passing the old frame beside a word carries `1 ⊗ g` to the left tensor rule of `g`** through the
passage of the frame past the realization word of the lift (`Π_X(U')(1 ⊗ g) = L(g) Π_X(U)`, the passage unitary). -/
theorem copyFramePassW_mul_one_kronecker (x : Bool) {U U' : Detectors.Alpha.AWords (FObjY)}
    (g : Matrix (Fin Y.O.k × FYw[U']) (Fin Y.O.k × FYw[U]) ℂ) :
    copyFramePassW Y x U' * ((1 : Matrix FYw[FXl[x]] FYw[FXl[x]] ℂ) ⊗ₖ g) =
      copyLTensor Y FXl[x] g * copyFramePassW Y x U :=
  strandCopyFramePassW_mul_one_kronecker Y FXl[x] g

/-! ### The old cable -/
/-- The right tensor rule of a map, reassociated, is the map beside the identity. -/
theorem copyRTensor_submatrix_prodAssoc (Z : Detectors.Alpha.AWords (FObjY)) {U U' : Detectors.Alpha.AWords (FObjY)}
    (g : Matrix (Fin Y.O.k × FYw[U']) (Fin Y.O.k × FYw[U]) ℂ) :
    (copyRTensor Y Z g).submatrix (Equiv.prodAssoc (Fin Y.O.k) FYw[U'] FYw[Z])
        (Equiv.prodAssoc (Fin Y.O.k) FYw[U] FYw[Z]) =
      g ⊗ₖ (1 : Matrix FYw[Z] FYw[Z] ℂ) := by
  ext ⟨⟨t, y⟩, z⟩ ⟨⟨t', y'⟩, z'⟩
  rfl

/-- **The old cable of a strand is natural for the maps its passages are natural for** (Lemma 15.16, the square of
its rules; Lemma 15.17, the naturality for another copy): for `f : U ⟶ U'` of words over the alphabet of all the
shores with `(Z ◁ f) ≫ p U' = p U ≫ (f ▷ Z)`, `Old U' (1 ⊗ CT f) = (CT f ⊗ 1) Old U`. -/
theorem strandCopyOld_natural (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    {U U' : Detectors.Alpha.AWords (FObjY)} (f : U ⟶ U') (hsq : (Z ◁ f) ≫ p U' = p U ≫ (f ▷ Z)) :
    strandCopyOld Y Z p U' * ((1 : Matrix FYw[Z] FYw[Z] ℂ) ⊗ₖ (FCTY) f) =
      ((FCTY) f ⊗ₖ (1 : Matrix FYw[Z] FYw[Z] ℂ)) * strandCopyOld Y Z p U := by
  unfold strandCopyOld strandCopyLetterPass
  exact copyOldPass_natural (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
    (copyLTensor Y) (copyRTensor Y) (copyTransport_comp Y) (copyTransport_realize_tensorHom Y)
    (copyTransport_realize_tensorHom' Y) (copyLTensor_mul Y) Z p
    (fun U => strandCopyFramePassW Y Z U) (fun M => strandCopyFramePassW_mul_one_kronecker Y Z M)
    (fun M => copyRTensor_submatrix_prodAssoc Y Z M) f hsq

/-- **The old cable of a vacuum lift is natural for the maps natural for its word passages** (Lemma 15.16, the square
of its rules; Lemma 15.17, the naturality for another copy): for `f : U ⟶ U'` of words over the
alphabet of all the shores whose
realization satisfies `r_{T'}(1_X ⊗ f) = (f ⊗ 1_X) r_T` for the word passages of the lift `x`,
`copyOld U' (1 ⊗ CT f) = (CT f ⊗ 1) copyOld U`. -/
theorem copyOld_wordNatural (x : Bool) {U U' : Detectors.Alpha.AWords (FObjY)} (f : U ⟶ U')
    (hf : Detectors.WordNatural ((FVacY) (cellLiftSide Y.M Y.O (cellPair₀ Y) x)).wordPassage
      ((FAlphY).realize f.hom)) :
    copyOld Y x U' * ((1 : Matrix FYw[FXl[x]] FYw[FXl[x]] ℂ) ⊗ₖ (FCTY) f) =
      ((FCTY) f ⊗ₖ (1 : Matrix FYw[FXl[x]] FYw[FXl[x]] ℂ)) * copyOld Y x U :=
  strandCopyOld_natural Y FXl[x] (copyStrandPassF Y x) f (copyStrandPassF_natural Y x f hf)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
