module

public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsCalc
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsHex
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtTransfer

/-!
# The crossings of the words of the calculus of words over the lifts

The proof of Lemma 15.72 (*the calculus of the lifts*), read in the calculus of words of Lemma 15.44(iii): the crossing
of two words `u`, `v` of the calculus of words (the cabled passages of the letters) is the cut passage
`(L_e ⊗ 1) c_{U,V}` of the lifts of the two words of bundles, read in the words (`crossM_wordLiftCalc`).

* `wordAssoc_eq_cast`, `wordAppend_nil_fst`: the regroupings of words are identifications of equal words;
* `eqToHom_val_wordLiftCalc`, `idw_eq_liftTT`: identifications and identities, read in the lifts;
* `crossing_val_wordLiftCalc`: **the cabled passage of a word through a word** is the cut passage of the lifts.

Paper: Lemma 15.44(iii); the proof of Lemma 15.72 (*the calculus of the lifts*); Lemmas 15.67 and 15.75.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps.SignedCoordsAt

open CategoryTheory MonoidalCategory
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15Steps.NumberedCalculus SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWC" => liftWordCross M xfer roots conj keep positive d hpc (k := k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

variable (E : LiftCut M xfer roots conj keep positive d lxfer hpc R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "wAs" => wordAssoc M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "wA" => wordAppend M xfer roots conj keep positive d hpc

/-! ### Regroupings as identifications of equal words -/

/-- **The regrouping of a triple concatenation is the identification of equal words.** -/
theorem wordAssoc_eq_cast : ∀ (U V W : List LO) (x : WL ((U ++ V) ++ W)),
    wAs U V W x = Equiv.cast (congrArg (fun X => WL X) (List.append_assoc U V W)) x
  | [], V, W, x => rfl
  | B :: U, V, W, ⟨z, x⟩ =>
    (congrArg (Prod.mk z) (wordAssoc_eq_cast U V W x)).trans
      (wordL_cast_cons M xfer roots conj keep positive d hpc B (L := (U ++ V) ++ W) (L' := U ++ (V ++ W))
        (List.append_assoc (B :: U) V W) z x).symm

/-- The first coordinate of a word with the empty word adjoined is the identification of equal words. -/
theorem wordAppend_nil_fst : ∀ (U : List LO) (x : WL (U ++ [])),
    (wA U [] x).1 = Equiv.cast (congrArg (fun X => WL X) (List.append_nil U)) x
  | [], x => rfl
  | B :: U, ⟨z, x⟩ =>
    (congrArg (Prod.mk z) (wordAppend_nil_fst U x)).trans
      (wordL_cast_cons M xfer roots conj keep positive d hpc B (L := U ++ []) (L' := U)
        (congrArg (B :: ·) (List.append_nil U)) z x).symm

theorem wordAssoc_symm_eq_cast (U V W : List LO) (x : WL (U ++ (V ++ W))) :
    (wAs U V W).symm x = Equiv.cast (congrArg (fun X => WL X) (List.append_assoc U V W).symm) x := by
  rw [Equiv.symm_apply_eq, wordAssoc_eq_cast]
  simp

/-- The coordinates of the lifts along an equality of words. -/
abbrev lcast {U U' : List LO} (h : U = U') : LL k U → LL k U' :=
  Prod.map id (Equiv.cast (congrArg (fun X => WL X) h))

theorem one_sub_lcast_mul {U U' : List LO} {X : Type} (h : U' = U) (Mx : Matrix (LL k U) X ℂ) :
    (1 : Matrix (LL k U) (LL k U) ℂ).submatrix (lcast M xfer roots conj keep positive d hpc h) id * Mx =
      Mx.submatrix (lcast M xfer roots conj keep positive d hpc h) id := by
  subst h
  exact Matrix.one_mul Mx

theorem mul_one_sub_lcast {U U' : List LO} {X : Type} [Fintype X] (h : U' = U) (Mx : Matrix X (LL k U') ℂ) :
    Mx * (1 : Matrix (LL k U) (LL k U) ℂ).submatrix (lcast M xfer roots conj keep positive d hpc h) id =
      Mx.submatrix id (lcast M xfer roots conj keep positive d hpc h.symm) := by
  subst h
  exact Matrix.mul_one Mx

theorem wordLeft_one_sub_lcast {U U' : List LO} (h : U' = U) (z : Fin k → ℂ) :
    Lf U' z * (1 : Matrix (LL k U) (LL k U) ℂ).submatrix (lcast M xfer roots conj keep positive d hpc h) id =
      (1 : Matrix (LL k U) (LL k U) ℂ).submatrix (lcast M xfer roots conj keep positive d hpc h) id * Lf U z := by
  subst h
  exact (Matrix.mul_one _).trans (Matrix.one_mul _).symm

/-- The passage of the empty word through a word is the identification of equal words. -/
theorem liftWordCross_nil_left_eq (V : List LO) :
    LWC [] V = (1 : Matrix (LL k V) (LL k V) ℂ).submatrix
      (lcast M xfer roots conj keep positive d hpc (List.append_nil V)) id := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [liftWordCross_eq, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, wordCross, Matrix.of_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, lcast, Matrix.one_apply, Prod.mk.injEq]
  rw [wordAppend_nil_fst]
  exact (ite_zero_mul_ite_zero _ _ _ _).trans (by rw [one_mul]; rfl)

variable {κ : Type} (gl : κ → LiftObj M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "TT" => liftTT M xfer roots conj keep positive d lxfer hpc R gl E

set_option quotPrecheck false in
set_option hygiene false in
local notation "LD" => wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E gl

set_option quotPrecheck false in
set_option hygiene false in
local notation "LK" => liftPassages M xfer roots conj keep positive d lxfer hpc hper R E gl

/-! ### Identifications and identities, read in the lifts -/

/-- The identity of a word, read in the lifts of any word of bundles equal to its word. -/
theorem idw_eq_liftTT {u : List κ} {U : List LO} (hu : u.map gl = U) : idw LD u = TT hu hu (Lf U E.e) := by
  subst hu
  exact idw_wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E u

/-- **An identification of equal words, read in the lifts**: the cut beside the identification of the coordinates. -/
theorem eqToHom_val_wordLiftCalc {X Y : Obj LC} (h : X = Y) {U U' : List LO} (hUU' : U' = U)
    (hX : X.word.map gl = U) (hY : Y.word.map gl = U') :
    (eqToHom h).1 = TT hX hY ((1 : Matrix (LL k U) (LL k U) ℂ).submatrix
      (lcast M xfer roots conj keep positive d hpc hUU') id * Lf U E.e) := by
  subst h hUU' hX
  rw [one_sub_lcast_mul]
  exact idw_wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E X.word

/-! ### The cabled passages, read in the lifts -/

theorem lcast_eq_wordAssoc (U V W : List LO) (h : (U ++ V) ++ W = U ++ (V ++ W)) :
    lcast M xfer roots conj keep positive d hpc (k := k) h = Prod.map id (wAs U V W) := by
  funext ⟨i, x⟩
  simp only [lcast, Prod.map_apply, id, wordAssoc_eq_cast]

theorem lcast_eq_wordAssoc_symm (U V W : List LO) (h : U ++ (V ++ W) = (U ++ V) ++ W) :
    lcast M xfer roots conj keep positive d hpc (k := k) h = Prod.map id (wAs U V W).symm := by
  funext ⟨i, x⟩
  simp only [lcast, Prod.map_apply, id, wordAssoc_symm_eq_cast]

/-- **The hexagon with the identifications**: the passage of a concatenation through a word, the passages of the
factors joined by identifications of equal words. -/
theorem liftWordCross_append_left_cast (a₁ a₂ y : List LO) (h5 : y ++ (a₁ ++ a₂) = (y ++ a₁) ++ a₂)
    (h3 : (a₁ ++ y) ++ a₂ = a₁ ++ (y ++ a₂)) (h1 : a₁ ++ (a₂ ++ y) = (a₁ ++ a₂) ++ y) :
    (1 : Matrix (LL k ((y ++ a₁) ++ a₂)) (LL k ((y ++ a₁) ++ a₂)) ℂ).submatrix
          (lcast M xfer roots conj keep positive d hpc h5) id *
        LWP (LWC a₁ y) (1 : Matrix (LL k a₂) (LL k a₂) ℂ) *
        (1 : Matrix (LL k (a₁ ++ (y ++ a₂))) (LL k (a₁ ++ (y ++ a₂))) ℂ).submatrix
          (lcast M xfer roots conj keep positive d hpc h3) id *
        LWP (1 : Matrix (LL k a₁) (LL k a₁) ℂ) (LWC a₂ y) *
        (1 : Matrix (LL k ((a₁ ++ a₂) ++ y)) (LL k ((a₁ ++ a₂) ++ y)) ℂ).submatrix
          (lcast M xfer roots conj keep positive d hpc h1) id =
      LWC (a₁ ++ a₂) y := by
  rw [liftWordCross_append_left M xfer roots conj keep positive d lxfer hpc R a₁ a₂ y, one_sub_lcast_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, one_sub_lcast_mul, mul_one_sub_lcast, Matrix.submatrix_submatrix,
    lcast_eq_wordAssoc_symm, lcast_eq_wordAssoc, lcast_eq_wordAssoc]
  rfl

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZL" => (LK).centralLetters (liftPassages_naturalGen M xfer roots conj keep positive d lxfer hpc hper R E gl)

/-- The cut absorbed through a product, from the left: `P L L X = P X L′` forms. -/
theorem cut_cut_absorb {X : Type} {U : List LO} (P : Matrix X (LL k U) ℂ) :
    P * Lf U E.e * Lf U E.e = P * Lf U E.e := by
  rw [Matrix.mul_assoc, wordLeft_cut_idem]

theorem mul_comm_of {X : Type} {U U' : List LO} (P : Matrix X (LL k U') ℂ) (A : Matrix (LL k U') (LL k U') ℂ)
    (B : Matrix (LL k U') (LL k U) ℂ) (A' : Matrix (LL k U) (LL k U) ℂ) (h : A * B = B * A') :
    P * A * B = P * B * A' := by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc]

include hper in
/-- The cut passages of two words joined by the identifications of equal words, in the lifts. -/
theorem cross_tensor_lift (a₁ a₂ y : List LO) (h5 : y ++ (a₁ ++ a₂) = (y ++ a₁) ++ a₂)
    (h3 : (a₁ ++ y) ++ a₂ = a₁ ++ (y ++ a₂)) (h1 : a₁ ++ (a₂ ++ y) = (a₁ ++ a₂) ++ y) :
    (1 : Matrix (LL k ((y ++ a₁) ++ a₂)) (LL k ((y ++ a₁) ++ a₂)) ℂ).submatrix
          (lcast M xfer roots conj keep positive d hpc h5) id * Lf ((y ++ a₁) ++ a₂) E.e *
        (Lf ((y ++ a₁) ++ a₂) E.e * LWP (LWC a₁ y) (1 : Matrix (LL k a₂) (LL k a₂) ℂ)) *
        ((1 : Matrix (LL k (a₁ ++ (y ++ a₂))) (LL k (a₁ ++ (y ++ a₂))) ℂ).submatrix
          (lcast M xfer roots conj keep positive d hpc h3) id * Lf (a₁ ++ (y ++ a₂)) E.e) *
        (Lf (a₁ ++ (y ++ a₂)) E.e * LWP (1 : Matrix (LL k a₁) (LL k a₁) ℂ) (LWC a₂ y)) *
        ((1 : Matrix (LL k ((a₁ ++ a₂) ++ y)) (LL k ((a₁ ++ a₂) ++ y)) ℂ).submatrix
          (lcast M xfer roots conj keep positive d hpc h1) id * Lf ((a₁ ++ a₂) ++ y) E.e) =
      Lf (y ++ (a₁ ++ a₂)) E.e * LWC (a₁ ++ a₂) y := by
  have hc₁ := isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R a₁ y
  have hc₂ := isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R a₂ y
  have one_l : ∀ (X : List LO) z, (1 : Matrix (LL k X) (LL k X) ℂ) * Lf X z = Lf X z * 1 :=
    fun X z => by rw [Matrix.one_mul, Matrix.mul_one]
  have one_r : ∀ (X : List LO) w, (1 : Matrix (LL k X) (LL k X) ℂ) *
      wordRight M xfer roots conj keep positive d lxfer hpc R X w =
      wordRight M xfer roots conj keep positive d lxfer hpc R X w * 1 :=
    fun X w => by rw [Matrix.one_mul, Matrix.mul_one]
  have hX4 := (liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R (V := a₂) hc₁.2.1 hc₁.2.2.1
    (one_l a₂) E.e).symm
  have hX2 := (liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R (U := a₁) (one_l a₁) (one_r a₁)
    hc₂.2.1 E.e).symm
  simp only [← Matrix.mul_assoc]
  rw [cut_cut_absorb]
  rw [mul_comm_of (h := hX4)]
  rw [mul_comm_of (h := wordLeft_one_sub_lcast M xfer roots conj keep positive d lxfer hpc R h3 E.e)]
  rw [cut_cut_absorb]
  rw [mul_comm_of (h := hX2)]
  rw [mul_comm_of (h := wordLeft_one_sub_lcast M xfer roots conj keep positive d lxfer hpc R h1 E.e)]
  rw [cut_cut_absorb]
  rw [mul_comm_of (h := hX4),
    mul_comm_of (h := wordLeft_one_sub_lcast M xfer roots conj keep positive d lxfer hpc R h3 E.e),
    mul_comm_of (h := hX2),
    mul_comm_of (h := wordLeft_one_sub_lcast M xfer roots conj keep positive d lxfer hpc R h1 E.e), cut_cut_absorb]
  rw [liftWordCross_append_left_cast, liftWordCross_wordLeft]

/-- **The cabled passage of a word through a word of the calculus of words is the cut passage of the lifts.** -/
theorem crossing_val_wordLiftCalc : ∀ (A : SymPlGH.Decision.Spaces.Word κ) (Y : Obj LC) {a y : List LO}
    (ha : (real (fun c : κ => Obj.letterWord (Cc := LC) c) A).word.map gl = a) (hy : Y.word.map gl = y),
    ((ZL).crossing A Y).1 =
      TT (map_append_of M xfer roots conj keep positive d hpc gl ha hy)
        (map_append_of M xfer roots conj keep positive d hpc gl hy ha) (Lf (y ++ a) E.e * LWC a y)
  | .empty, Y, a, y, ha, hy => by
    subst ha
    change ((ρ_ Y).inv).1 * ((λ_ Y).hom).1 = _
    rw [Obj.leftUnitor_hom, Obj.rightUnitor_inv,
      eqToHom_val_wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E gl _ rfl
        (map_append_of M xfer roots conj keep positive d hpc gl (rfl : ([] : List κ).map gl = []) hy) hy,
      eqToHom_val_wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E gl _ (List.append_nil y) hy
        (map_append_of M xfer roots conj keep positive d hpc gl hy (rfl : ([] : List κ).map gl = [])),
      liftTT_mul]
    congr 1
    rw [Matrix.mul_assoc, one_sub_lcast_mul M xfer roots conj keep positive d hpc (U' := [] ++ y) (U := y) rfl]
    change (1 : Matrix (LL k y) (LL k y) ℂ).submatrix
        (lcast M xfer roots conj keep positive d hpc (List.append_nil y)) id * (Lf y E.e * Lf y E.e) =
      Lf (y ++ []) E.e * LWC [] y
    rw [wordLeft_cut_idem, liftWordCross_nil_left_eq, wordLeft_one_sub_lcast]
  | .letter c, ⟨w⟩, a, y, ha, hy => by
    subst ha hy
    exact letterCable_liftPassages M xfer roots conj keep positive d lxfer hpc hper R E gl c w
  | .tensor A B, Y, a, y, ha, hy => by
    obtain ⟨a₁, ha₁⟩ : ∃ a₁, (real (fun c : κ => Obj.letterWord (Cc := LC) c) A).word.map gl = a₁ := ⟨_, rfl⟩
    obtain ⟨a₂, ha₂⟩ : ∃ a₂, (real (fun c : κ => Obj.letterWord (Cc := LC) c) B).word.map gl = a₂ := ⟨_, rfl⟩
    have ha' : a = a₁ ++ a₂ := ha.symm.trans (map_append_of M xfer roots conj keep positive d hpc gl ha₁ ha₂)
    subst ha'
    have ihA := crossing_val_wordLiftCalc A Y ha₁ hy
    have ihB := crossing_val_wordLiftCalc B Y ha₂ hy
    have hc₁ := isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R a₁ y
    have hc₂ := isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R a₂ y
    have mA := fun {X Y' Z : List κ} {U V W : List LO} (hX : X.map gl = U) (hY : Y'.map gl = V) (hZ : Z.map gl = W) =>
      map_append_of M xfer roots conj keep positive d hpc gl hX (map_append_of M xfer roots conj keep positive d hpc gl hY hZ)
    have mB := fun {X Y' Z : List κ} {U V W : List LO} (hX : X.map gl = U) (hY : Y'.map gl = V) (hZ : Z.map gl = W) =>
      map_append_of M xfer roots conj keep positive d hpc gl (map_append_of M xfer roots conj keep positive d hpc gl hX hY) hZ
    have e1 := eqToHom_val_wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E gl
      (Obj.ext (List.append_assoc _ _ _) : (real _ A ⊗ real _ B) ⊗ Y = real _ A ⊗ (real _ B ⊗ Y))
      (List.append_assoc a₁ a₂ y).symm (mB ha₁ ha₂ hy) (mA ha₁ ha₂ hy)
    have e3 := eqToHom_val_wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E gl
      (Obj.ext (List.append_assoc _ _ _).symm : real _ A ⊗ (Y ⊗ real _ B) = (real _ A ⊗ Y) ⊗ real _ B)
      (List.append_assoc a₁ y a₂) (mA ha₁ hy ha₂) (mB ha₁ hy ha₂)
    have e5 := eqToHom_val_wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E gl
      (Obj.ext (List.append_assoc _ _ _) : (Y ⊗ real _ A) ⊗ real _ B = Y ⊗ (real _ A ⊗ real _ B))
      (List.append_assoc y a₁ a₂).symm (mB hy ha₁ ha₂) (mA hy ha₁ ha₂)
    have e2 : (real (fun c : κ => Obj.letterWord (Cc := LC) c) A ◁ (ZL).crossing B Y).1 =
        TT (mA ha₁ ha₂ hy) (mA ha₁ hy ha₂)
          (LWP (Lf a₁ E.e) (Lf (y ++ a₂) E.e * LWC a₂ y)) := by
      rw [Obj.whiskerLeft_val, ihB, idw_eq_liftTT M xfer roots conj keep positive d lxfer hpc R E gl ha₁,
        bTens_liftTT M xfer roots conj keep positive d lxfer hpc R gl E _ _ _ _ _ _
          (isLiftBimod_cut M xfer roots conj keep positive d lxfer hpc hper R E hc₂).1]
    have e4 : ((ZL).crossing A Y ▷ real (fun c : κ => Obj.letterWord (Cc := LC) c) B).1 =
        TT (mB ha₁ hy ha₂) (mB hy ha₁ ha₂)
          (LWP (Lf (y ++ a₁) E.e * LWC a₁ y) (Lf a₂ E.e)) := by
      rw [Obj.whiskerRight_val, ihA, idw_eq_liftTT M xfer roots conj keep positive d lxfer hpc R E gl ha₂,
        bTens_liftTT M xfer roots conj keep positive d lxfer hpc R gl E _ _ _ _ _ _
          (wordLeft_cut_comm M xfer roots conj keep positive d lxfer hpc R E a₂)]
    change ((α_ Y (real (fun c : κ => Obj.letterWord (Cc := LC) c) A)
        (real (fun c : κ => Obj.letterWord (Cc := LC) c) B)).hom).1 *
      ((ZL).crossing A Y ▷ real (fun c : κ => Obj.letterWord (Cc := LC) c) B).1 *
      ((α_ (real (fun c : κ => Obj.letterWord (Cc := LC) c) A) Y
        (real (fun c : κ => Obj.letterWord (Cc := LC) c) B)).inv).1 *
      (real (fun c : κ => Obj.letterWord (Cc := LC) c) A ◁ (ZL).crossing B Y).1 *
      ((α_ (real (fun c : κ => Obj.letterWord (Cc := LC) c) A) (real (fun c : κ => Obj.letterWord (Cc := LC) c) B)
        Y).hom).1 = _
    rw [Obj.associator_hom, Obj.associator_inv, Obj.associator_hom, e1, e2, e3, e4, e5, liftTT_mul, liftTT_mul,
      liftTT_mul, liftTT_mul]
    congr 1
    rw [liftWordProd_cut_one_left M xfer roots conj keep positive d lxfer hpc hper R E,
      liftWordProd_cut_one_right M xfer roots conj keep positive d lxfer hpc hper R E _ hc₁.2.2.1]
    exact cross_tensor_lift M xfer roots conj keep positive d lxfer hpc hper R E a₁ a₂ y _ _ _

theorem treeOf_word_map (u : List κ) :
    (real (fun c : κ => Obj.letterWord (Cc := LC) c) (treeOf u)).word.map gl = u.map gl :=
  congrArg (fun X : Obj LC => X.word.map gl) (NumberedCalculus.real_treeOf (Cc := LC) u)

theorem comp_val_wordLiftCalc {X Y W : Obj LC} (f : X ⟶ Y) (g : Y ⟶ W) : (f ≫ g).1 = g.1 * f.1 := rfl

/-- **The crossing of two words of the calculus of words is the cut passage of the lifts**, read in the words:
`c_{u,v} = (L_e ⊗ 1) c_{U,V}` for the words of bundles `U`, `V` of `u`, `v`. -/
theorem crossM_wordLiftCalc (u v : List κ) :
    crossM LK (liftPassages_naturalGen M xfer roots conj keep positive d lxfer hpc hper R E gl) u v =
      TT (List.map_append (f := gl) (l₁ := u) (l₂ := v)) (List.map_append (f := gl) (l₁ := v) (l₂ := u))
        (Lf (v.map gl ++ u.map gl) E.e * LWC (u.map gl) (v.map gl)) := by
  have hu := treeOf_word_map M xfer roots conj keep positive d lxfer hpc hper R E gl u
  have hv := treeOf_word_map M xfer roots conj keep positive d lxfer hpc hper R E gl v
  have hc := crossing_val_wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E gl (treeOf u)
    (real (fun c : κ => Obj.letterWord (Cc := LC) c) (treeOf v)) hu hv
  have hcm := isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R (u.map gl) (v.map gl)
  unfold crossM ListRealization.cross
  rw [comp_val_wordLiftCalc, comp_val_wordLiftCalc, hc, eqToHom_val_wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E gl _ rfl
      (List.map_append (f := gl) (l₁ := u) (l₂ := v)) (map_append_of M xfer roots conj keep positive d hpc gl hu hv),
    eqToHom_val_wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E gl _ rfl
      (map_append_of M xfer roots conj keep positive d hpc gl hv hu) (List.map_append (f := gl) (l₁ := v) (l₂ := u)),
    liftTT_mul, liftTT_mul]
  congr 1
  rw [one_sub_lcast_mul, one_sub_lcast_mul]
  change Lf (v.map gl ++ u.map gl) E.e * (Lf (v.map gl ++ u.map gl) E.e * LWC (u.map gl) (v.map gl)) *
    Lf (u.map gl ++ v.map gl) E.e = _
  rw [← Matrix.mul_assoc, wordLeft_cut_idem, Matrix.mul_assoc, liftWordCross_wordLeft, ← Matrix.mul_assoc,
    wordLeft_cut_idem]

end SymPlGH.Paper.Section15Steps.SignedCoordsAt
