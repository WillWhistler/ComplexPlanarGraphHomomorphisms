module


public import SymPlGH.Paper.Section15Lemma1575ReadingLaws
public import SymPlGH.Paper.Section15Lemma1575ReadingOne
public import SymPlGH.Paper.Section15PiecesChartSingleMap
public import SymPlGH.Paper.Section15PiecesChartSinglePass
public import SymPlGH.Paper.Section15Lemma1575ReadingChain

/-!
# Lemma 15.75 (T2a), (T2b): the transport of a map of the lifts of single bundles at the one-letter words

The lift of the one-letter word `[X]` is the lift of the bundle `X` with its coordinates reindexed by the empty tail:
its passages through the pieces and along a string are those of `X`, and the transport rule along a string at the
one-letter words is the rule at the bundles. So the transport `tp_{T₁}(g) ẽ` of a map `g` of the lifts of single
bundles, read at the one-letter words, is the transport of its cut.

* `carriedPast_submatrix`: carrying past a carrier commutes with reindexing the factor carried;
* `datumStringPass_reindex`: the passages along a string of two lifts identified by a reindexing of their coordinates;
* `datumPiecePass_single`, `datumStringPass_single`: the one-letter word and its bundle;
* `strRule_of_strRelW_single`: the rule at the one-letter words gives the rule at the bundles;
* `singleTransportLaw_of_chain`: **`SingleTransportLaw`** along a chain of cuts.

Paper: Lemma 15.75 (T2a), (T2b); the proof, *properties* ((L1), letter by letter).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)


set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

section Reindex

variable {Y T T' S S' : Type} [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
  [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']

/-- **Carrying past a carrier commutes with reindexing the factor carried.** -/
theorem carriedPast_submatrix (V : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Carrier Y)
    (f : Matrix (Fin k × T') (Fin k × T) ℂ) (a : S' ≃ T') (b : S ≃ T) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R V
        (f.submatrix (Equiv.prodCongr (Equiv.refl _) a) (Equiv.prodCongr (Equiv.refl _) b)) =
      (carriedPast M xfer roots conj keep positive d lxfer hpc R V f).submatrix
        (Equiv.prodCongr (Equiv.refl _) a) (Equiv.prodCongr (Equiv.refl _) b) := by
  ext ⟨⟨i, y⟩, s⟩ ⟨⟨j, y'⟩, s'⟩
  simp only [carriedPast, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, Matrix.one_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => ?_
  refine congrArg (· * R.carrierPass V (x, x₁) (j, y')) ?_
  rw [Fintype.sum_eq_single x (fun b hb => by simp [hb]), Fintype.sum_eq_single x (fun b hb => by simp [hb])]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  rw [Fintype.sum_eq_single s (fun b hb => by simp [Ne.symm hb]),
    Fintype.sum_eq_single (a s) (fun b hb => by simp [Ne.symm hb])]
  simp

end Reindex

section Datum

variable {X₁ X₂ : PassDatum M xfer roots conj keep positive d lxfer hpc R} (σ : X₁.Y ≃ X₂.Y)

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem kron_one_submatrix {A A' B B' Z : Type} [Fintype Z] [DecidableEq Z] (F : Matrix A' A ℂ) (u : B' → A')
    (v : B → A) :
    (F.submatrix u v) ⊗ₖ (1 : Matrix Z Z ℂ) = (F ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Prod.map u id) (Prod.map v id) := by
  ext ⟨a, z⟩ ⟨b, z'⟩
  simp [Matrix.kroneckerMap_apply]

/-- **The passages along a string of two lifts identified by a reindexing of their coordinates**: when the passages
through every piece agree up to the reindexing, so do the passages along every string. -/
theorem datumStringPass_reindex
    (hP : ∀ x, datumPiecePass X₁ x = (datumPiecePass X₂ x).submatrix (Equiv.prodCongr (Equiv.refl _) σ)
      (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) σ) (Equiv.refl _))) :
    ∀ xs : List (Cs.X pieceSort), datumStringPass M xfer roots conj keep positive d lxfer hpc R X₁ xs =
      (datumStringPass M xfer roots conj keep positive d lxfer hpc R X₂ xs).submatrix (Equiv.prodCongr (Equiv.refl _) σ)
        (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) σ) (Equiv.refl _))
  | [] => by
    ext ⟨⟨i, u⟩, b⟩ ⟨⟨j, b'⟩, u'⟩
    simp [datumStringPass]
  | x :: xs => by
    have ih := datumStringPass_reindex hP xs
    let m : (Fin k × DW) × (X₁.Y × strType q (doubledWord xs.length)) ≃
        (Fin k × DW) × (X₂.Y × strType q (doubledWord xs.length)) :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr σ (Equiv.refl _))
    have h1 : (datumStringPass M xfer roots conj keep positive d lxfer hpc R X₁ xs).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm =
        ((datumStringPass M xfer roots conj keep positive d lxfer hpc R X₂ xs).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm).submatrix (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) σ))
          (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr σ (Equiv.refl _))) := by
      rw [ih]; rfl
    have h2 : ((datumPiecePass X₁ x ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm id) =
        ((datumPiecePass X₂ x ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm id).submatrix m
          (Prod.map (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) σ) (Equiv.refl _)) id) := by
      rw [hP x, kron_one_submatrix]; rfl
    rw [datumStringPass.eq_2, datumStringPass.eq_2, h1, h2, carriedPast_submatrix,
      ← Matrix.submatrix_mul _ _ _ m _ m.bijective, Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
    rfl

end Datum

section Single

variable (B : LiftObj M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sw" => chartSingleWord M xfer roots conj keep positive d hpc B

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem afterCarrier_submatrix {U U' T : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] [Fintype T]
    [DecidableEq T] (c : Matrix (U × Fin k) (Fin k × U) ℂ) (w : U' ≃ U) (X : Matrix (Fin k × T) (Fin k × T) ℂ) :
    afterCarrier (c.submatrix (Equiv.prodCongr w (Equiv.refl _)) (Equiv.prodCongr (Equiv.refl _) w)) X =
      (afterCarrier c X).submatrix (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) w) (Equiv.refl _))
        (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) w) (Equiv.refl _)) := by
  ext ⟨⟨i, u⟩, t⟩ ⟨⟨j, u'⟩, t'⟩
  simp only [afterCarrier_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq]
  exact Equiv.sum_comp w (fun u₁ => ∑ h, ∑ h', star (c (u₁, h) (i, w u)) * X (h, t) (h', t') * c (u₁, h') (j, w u'))

/-- The passage of the one-letter word `[X]` through the doubled wire is that of `X`. -/
theorem wordDWPass_single :
    wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d)
        (hpc := hpc) [B] =
      (bundlePassB M xfer roots conj keep positive d B [false, true]).submatrix (Equiv.prodCongr (Equiv.refl _) sw)
        (Equiv.prodCongr sw (Equiv.refl _)) := by
  ext ⟨s, ⟨b, u⟩⟩ ⟨⟨b', u'⟩, s'⟩
  simp [wordDWPass, dwTensorPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, chartSingleWord]
  rfl

/-- **The passage of the one-letter word `[X]` through a piece is that of `X`**, in the coordinates of the bundle. -/
theorem datumPiecePass_single (x : Cs.X pieceSort) :
    datumPiecePass (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R [B]) x =
      (datumPiecePass (PassDatum.ofBundle M xfer roots conj keep positive d lxfer hpc R B) x).submatrix
        (Equiv.prodCongr (Equiv.refl _) sw) (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) sw) (Equiv.refl _)) := by
  have hc : R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [B]) =
      (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)).submatrix
        (Equiv.prodCongr sw (Equiv.refl _)) (Equiv.prodCongr (Equiv.refl _) sw) :=
    chartSingle_pass M xfer roots conj keep positive d lxfer hpc R B
  have hs : liftStrandPass (k := k) (wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) (hpc := hpc) [B]) =
      (liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d B [false, true])).submatrix
        (Equiv.prodCongr (Equiv.refl _) sw) (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) sw) (Equiv.refl _)) := by
    rw [wordDWPass_single]
    ext ⟨⟨i, s⟩, u⟩ ⟨⟨j, u'⟩, s'⟩
    simp [liftStrandPass, Matrix.kroneckerMap_apply]
  have e1 : datumPiecePass (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R [B]) x =
      liftStrandPass (k := k) (wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) (hpc := hpc) [B]) *
      afterCarrier (R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [B]))
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) := rfl
  have e2 : datumPiecePass (PassDatum.ofBundle M xfer roots conj keep positive d lxfer hpc R B) x =
      liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d B [false, true]) *
      afterCarrier (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) := rfl
  rw [e1, e2, hs, hc, afterCarrier_submatrix]
  exact Matrix.submatrix_mul_equiv _ _ _ _ _

/-- The passage of the lift of one bundle along a string is `stringLiftPass`. -/
theorem datumStringPass_ofBundle : ∀ xs : List (Cs.X pieceSort),
    datumStringPass M xfer roots conj keep positive d lxfer hpc R
        (PassDatum.ofBundle M xfer roots conj keep positive d lxfer hpc R B) xs =
      stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs
  | [] => by
    ext
    simp [datumStringPass, stringLiftPass]
  | x :: xs => by
    rw [datumStringPass.eq_2, stringLiftPass.eq_2, datumStringPass_ofBundle xs, datumPiecePass_ofBundle]
    rfl

/-- **The passage of the one-letter word `[X]` along a string is that of `X`.** -/
theorem datumStringPass_single (xs : List (Cs.X pieceSort)) :
    datumStringPass M xfer roots conj keep positive d lxfer hpc R
        (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R [B]) xs =
      (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix
        (Equiv.prodCongr (Equiv.refl _) sw) (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) sw) (Equiv.refl _)) := by
  have h := datumStringPass_reindex M xfer roots conj keep positive d lxfer hpc R
    (X₁ := PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R [B])
    (X₂ := PassDatum.ofBundle M xfer roots conj keep positive d lxfer hpc R B) sw
    (datumPiecePass_single M xfer roots conj keep positive d lxfer hpc R B) xs
  rw [datumStringPass_ofBundle M xfer roots conj keep positive d lxfer hpc R B xs] at h
  exact h

end Single

section Rule

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem kronOne_submatrix_reindex {A A' B B' Z : Type} [Fintype Z] [DecidableEq Z] (F : Matrix A' A ℂ) (u : B' ≃ A')
    (v : B ≃ A) :
    (F.submatrix u v) ⊗ₖ (1 : Matrix Z Z ℂ) =
      (F ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodCongr u (Equiv.refl _)) (Equiv.prodCongr v (Equiv.refl _)) := by
  ext ⟨a, z⟩ ⟨b, z'⟩
  simp [Matrix.kroneckerMap_apply]

/-- The operator `1_T ⊗_𝒩 n` with its entries reindexed. -/
theorem besideStr_submatrix {X X' Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype Y]
    [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (N : ℕ) (n : X' → X → (Fin k → ℂ)) (a : Y' ≃ X') (b : Y ≃ X) :
    besideStr M xfer roots conj keep positive d lxfer hpc R N (fun y' y => n (a y') (b y)) =
      (besideStr M xfer roots conj keep positive d lxfer hpc R N n).submatrix (Equiv.prodCongr (Equiv.refl _) a)
        (Equiv.prodCongr (Equiv.refl _) b) := by
  ext ⟨p, y'⟩ ⟨p', y⟩
  simp only [besideStr, Matrix.sum_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_refl, id_eq, Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [← Equiv.sum_comp a]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp b]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [EmbeddingLike.apply_eq_iff_eq]

variable {B B' : LiftObj M xfer roots conj keep positive d hpc}

set_option quotPrecheck false in
set_option hygiene false in
local notation "swB" => chartSingleWord M xfer roots conj keep positive d hpc B

set_option quotPrecheck false in
set_option hygiene false in
local notation "swB'" => chartSingleWord M xfer roots conj keep positive d hpc B'

/-- **The rule along a string at the one-letter words gives the rule at the bundles.** -/
theorem strRule_of_strRelW_single (xs : List (Cs.X pieceSort)) (e : Fin k → ℂ)
    (H₀ : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ)
    (h' : Matrix (Fin k × wordL M xfer roots conj keep positive d hpc [B']) (Fin k × wordL M xfer roots conj keep positive d hpc [B]) ℂ)
    (r : StrRelW M xfer roots conj keep positive d lxfer hpc R xs [B] [B'] e
      (H₀.submatrix (chartSingleLift M xfer roots conj keep positive d hpc k B')
        (chartSingleLift M xfer roots conj keep positive d hpc k B)) h') :
    StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs H₀
      (fun y' y => entriesOf M xfer roots conj keep positive d lxfer hpc R h' ((Equiv.symm swB') y') ((Equiv.symm swB) y)) e := by
  unfold StrRelW DatumStrRule at r
  have hE : (leftMulR (frobRegAlg R) e ⊗ₖ
        (1 : Matrix (wordL M xfer roots conj keep positive d hpc [B]) (wordL M xfer roots conj keep positive d hpc [B]) ℂ)) =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix (Equiv.prodCongr (Equiv.refl _) swB)
        (Equiv.prodCongr (Equiv.refl _) swB) :=
    chartSingle_left M xfer roots conj keep positive d lxfer hpc R B e
  have hN : entriesOf M xfer roots conj keep positive d lxfer hpc R h' =
      fun a b => (fun y' y => entriesOf M xfer roots conj keep positive d lxfer hpc R h' ((Equiv.symm swB') y') ((Equiv.symm swB) y))
        (swB' a) (swB b) := by
    funext a b; simp
  have hH : H₀.submatrix (chartSingleLift M xfer roots conj keep positive d hpc k B')
      (chartSingleLift M xfer roots conj keep positive d hpc k B) =
      H₀.submatrix (Equiv.prodCongr (Equiv.refl _) swB') (Equiv.prodCongr (Equiv.refl _) swB) := rfl
  have r' := r
  rw [datumStringPass_single, datumStringPass_single, hH, hN,
    besideStr_submatrix M xfer roots conj keep positive d lxfer hpc R xs.length
      (fun y' y => entriesOf M xfer roots conj keep positive d lxfer hpc R h' ((Equiv.symm swB') y') ((Equiv.symm swB) y))
      swB' swB,
    kronOne_submatrix_reindex, hE, kronOne_submatrix_reindex, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv] at r'
  have r'' := congrArg (fun A => A.submatrix
    (Equiv.prodCongr (Equiv.refl (Fin k × strType q (doubledWord xs.length))) swB').symm
    (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl (Fin k)) swB) (Equiv.refl (strType q (doubledWord xs.length)))).symm) r'
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at r''
  exact r''

end Rule

section Law

/-- The right multiplication with reindexed entries. -/
theorem rightMulMat_submatrix {X X' Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype Y]
    [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (n : X' → X → (Fin k → ℂ)) (a : Y' ≃ X') (b : Y ≃ X) :
    rightMulMat (frobRegAlg R) (fun y' y => n (a y') (b y)) =
      (rightMulMat (frobRegAlg R) n).submatrix (Equiv.prodCongr (Equiv.refl _) a) (Equiv.prodCongr (Equiv.refl _) b) := by
  ext ⟨p, y'⟩ ⟨p', y⟩
  simp only [rightMulMat, Matrix.sum_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_refl, id_eq, Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [← Equiv.sum_comp a]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp b]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [EmbeddingLike.apply_eq_iff_eq]

variable {O : OuterOpening (shoreFamily M)}

/-- **`SingleTransportLaw` along a chain of cuts**: the transport of a map of the lifts of single bundles, read at the
one-letter words, is the transport of its cut. -/
theorem singleTransportLaw_of_chain (hone : OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O)
    (xs : List (Cs.X pieceSort)) {e f : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hf : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R f)
    (hch : WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f) :
    SingleTransportLaw M xfer roots conj keep positive d lxfer hpc hper R xs e f := by
  intro B B' g hg
  set sw := chartSingleWord M xfer roots conj keep positive d hpc B
  set sw' := chartSingleWord M xfer roots conj keep positive d hpc B'
  have hm := chartSingle_mem M xfer roots conj keep positive d lxfer hpc hper R B B' g hg e
  obtain ⟨h', hh', r⟩ := strW_exists_on hone xs e f he hch _ hm
  have hs := strRule_of_strRelW_single M xfer roots conj keep positive d lxfer hpc R xs e _ h' r
  set n₀ : B'.L → B.L → (Fin k → ℂ) := fun y' y =>
    entriesOf M xfer roots conj keep positive d lxfer hpc R h' (sw'.symm y') (sw.symm y) with hn₀
  -- the rule for `g` itself
  have hEE : leftMulR (frobRegAlg R) e * leftMulR (frobRegAlg R) e = leftMulR (frobRegAlg R) e := by
    rw [← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he.2.1]
  have hgE : (liftLeft M xfer roots conj keep positive d lxfer hpc R B' e * g) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ) *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) =
      (g ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) := by
    rw [← hg.2.1 e, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]
    unfold liftLeft
    rw [kronOne_mul_kronOne, hEE]
  have hs' : StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n₀ e := by
    unfold StrRule at hs ⊢
    rw [Matrix.mul_assoc, ← hgE, ← Matrix.mul_assoc]
    exact hs
  -- the transport of `g`
  have hex : ∃ n, StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n e := ⟨n₀, hs'⟩
  have huniq := strRule_unique M xfer roots conj keep positive d lxfer hpc R xs g _ n₀ he
    (cutChain_of_wordChain M xfer roots conj keep positive d lxfer hpc R xs e f hch) hex.choose_spec hs'
  have htp : tpString M xfer roots conj keep positive d lxfer hpc R B B' xs e f g =
      rightMulMat (frobRegAlg R) fun x' x => regAlgProd (frobRegAlg R) (n₀ x' x) f := by
    unfold tpString
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    congr 1
    funext x' x
    exact huniq x' x
  have hl' := (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R hf hh').1
  have hr' := eq_rightMulMat_entriesOf M xfer roots conj keep positive d lxfer hpc R h' hl'
  have hcut' := calcW_mul_cut M xfer roots conj keep positive d lxfer hpc hper R hf hh'
  have hsub : (tpString M xfer roots conj keep positive d lxfer hpc R B B' xs e f g).submatrix
      (chartSingleLift M xfer roots conj keep positive d hpc k B') (chartSingleLift M xfer roots conj keep positive d hpc k B) =
      h' := by
    rw [htp]
    change (rightMulMat (frobRegAlg R) fun x' x => regAlgProd (frobRegAlg R) (n₀ x' x) f).submatrix
      (Equiv.prodCongr (Equiv.refl _) sw') (Equiv.prodCongr (Equiv.refl _) sw) = h'
    rw [← rightMulMat_submatrix]
    simp only [hn₀, Equiv.symm_apply_apply]
    rw [rightMulMat_cut M xfer roots conj keep positive d lxfer hpc R _ hf.1, ← hr']
    exact hcut'
  rw [hsub]
  exact ⟨hm, hh', r⟩

end Law

end SymPlGH.Paper.Section15Steps
