module

public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLifts
public import SymPlGH.Paper.Section15PiecesCalcAdjoint

/-!
# The printed calculus of words over the lifts, and the passages of its letters

The proof of Lemma 15.72 (*the calculus of the lifts*), read in the calculus of words of Lemma 15.44(iii), for a family
`gl : κ → LiftObj` of bundles (the letters of the generating wire) and a cut `E` (`LiftCut`):

* `wordLiftCalc gl E`: **the calculus of words over the lifts** (`NumberedCalculus.NCalc`): the generating maps are the
  cuts `(L_e ⊗ 1) g` of the maps `g` of the lifts of words (`IsWordLiftMap`), read in the words;
* `liftTT_mem_mors`, `exists_of_isMor`: the maps of the calculus of words are exactly the maps of the calculus of the
  lifts at the cut, read in the words;
* `wordLiftCalc_closedScalars`: the closed diagrams are scalars when those of the calculus of the lifts at the cut are;
* `liftPassages gl E`: **the passages of two letters** (`LetterPassages`), the cut passages `(L_e ⊗ 1) c_{a,b}` of the
  lifts; the passage of a letter through a word is the cut passage of its lift through the word of lifts
  (`letterCable_liftPassages`), and every generating map commutes with it (`liftPassages_naturalGen`).

Paper: Lemma 15.44(iii); the proof of Lemma 15.72 (*the calculus of the lifts*); Lemmas 15.67 and 15.75
(eq. 15.liftsymm).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15Steps.NumberedCalculus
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

/-! ### Maps of bimodules of the lifts -/

/-- **A map of bimodules of the lifts of words**: commuting with the two actions of `𝒩`. -/
def IsLiftBimod {U U' : List (LiftObj M xfer roots conj keep positive d hpc)} (h : Matrix (LL k U') (LL k U) ℂ) :
    Prop :=
  (∀ z, h * Lf U z = Lf U' z * h) ∧ ∀ w, h * Rt U w = Rt U' w * h

theorem wordLeft_cut_comm (W : List (LiftObj M xfer roots conj keep positive d hpc)) (z : Fin k → ℂ) :
    Lf W E.e * Lf W z = Lf W z * Lf W E.e := by
  unfold wordLeft
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R),
    ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), regAlgProd_comm_of_central E.central.1]

theorem wordLeft_cut_herm (W : List (LiftObj M xfer roots conj keep positive d hpc)) : (Lf W E.e)ᴴ = Lf W E.e := by
  unfold wordLeft
  rw [Matrix.conjTranspose_kronecker, E.leftMulR_herm, Matrix.conjTranspose_one]

theorem wordLeft_cut_idem (W : List (LiftObj M xfer roots conj keep positive d hpc)) :
    Lf W E.e * Lf W E.e = Lf W E.e :=
  wordLeft_idem M xfer roots conj keep positive d lxfer hpc R E.central.2.1 W

theorem isLiftBimod_cut {U U' : List (LiftObj M xfer roots conj keep positive d hpc)} {g : Matrix (LL k U') (LL k U) ℂ}
    (hg : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g) :
    IsLiftBimod M xfer roots conj keep positive d lxfer hpc R (Lf U' E.e * g) :=
  ⟨fun z => by rw [Matrix.mul_assoc, hg.2.1 z, ← Matrix.mul_assoc, wordLeft_cut_comm, Matrix.mul_assoc],
    fun w => by rw [Matrix.mul_assoc, hg.2.2.1 w, ← Matrix.mul_assoc,
      wordLeft_wordRight_comm M xfer roots conj keep positive d lxfer hpc R, Matrix.mul_assoc]⟩

/-- **The maps of the calculus of the lifts at the cut are maps of bimodules.** -/
theorem isLiftBimod_of_mem {U U' : List (LiftObj M xfer roots conj keep positive d hpc)}
    {h : Matrix (LL k U') (LL k U) ℂ} (hh : h ∈ (CL E.e).maps U U') :
    IsLiftBimod M xfer roots conj keep positive d lxfer hpc R h := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact isLiftBimod_cut M xfer roots conj keep positive d lxfer hpc hper R E hg
  | zero => exact ⟨fun z => by rw [Matrix.zero_mul, Matrix.mul_zero], fun w => by rw [Matrix.zero_mul, Matrix.mul_zero]⟩
  | add x y _ _ hx hy =>
    exact ⟨fun z => by rw [Matrix.add_mul, Matrix.mul_add, hx.1, hy.1],
      fun w => by rw [Matrix.add_mul, Matrix.mul_add, hx.2, hy.2]⟩
  | smul c x _ hx =>
    exact ⟨fun z => by rw [Matrix.smul_mul, Matrix.mul_smul, hx.1],
      fun w => by rw [Matrix.smul_mul, Matrix.mul_smul, hx.2]⟩

variable {κ : Type} (gl : κ → LiftObj M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "TT" => liftTT M xfer roots conj keep positive d lxfer hpc R gl E

set_option quotPrecheck false in
set_option hygiene false in
local notation "LD" => wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E

/-- A map of bimodules of the lifts, read in the words, is a map of bimodules of the calculus of words. -/
theorem bimod_liftTT {u v : List κ} {h : Matrix (LL k (v.map gl)) (LL k (u.map gl)) ℂ}
    (hh : IsLiftBimod M xfer roots conj keep positive d lxfer hpc R h) : Bimod LD (TT rfl rfl h) :=
  ⟨fun x => by
    rw [lb_kron_wordLiftData, lb_kron_wordLiftData, liftTT_mul, liftTT_mul, hh.1],
   fun n => by
    rw [wordR_wordLiftData, wordR_wordLiftData, liftTT_mul, liftTT_mul, hh.2]⟩

/-! ### The calculus of words over the lifts -/

/-- **The generating maps**: the cuts `(L_e ⊗ 1) g` of the maps `g` of the lifts, read in the words. -/
def liftGen (u v : List κ) : Set (Matrix (wordSpace LD v) (wordSpace LD u) ℂ) :=
  {f | ∃ g : Matrix (LL k (v.map gl)) (LL k (u.map gl)) ℂ, IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g ∧
    f = TT rfl rfl (Lf (v.map gl) E.e * g)}

/-- **The printed calculus of words over the lifts** (Lemma 15.44(iii) at the lifts; the proof of Lemma 15.72): the
letters of the generating wire with the numbering adjoined, the generating maps the cut maps of the lifts. -/
abbrev wordLiftCalc : NCalc where
  D := LD
  Gen := liftGen M xfer roots conj keep positive d lxfer hpc hper R E gl
  gen_bimod := by
    rintro u v f ⟨g, hg, rfl⟩
    exact bimod_liftTT M xfer roots conj keep positive d lxfer hpc R E gl
      (isLiftBimod_cut M xfer roots conj keep positive d lxfer hpc hper R E hg)
  gen_cut := by
    rintro u v f ⟨g, hg, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [idw_wordLiftData, liftTT_mul, ← Matrix.mul_assoc, wordLeft_cut_idem]
    · rw [idw_wordLiftData, liftTT_mul, Matrix.mul_assoc, hg.2.1 E.e, ← Matrix.mul_assoc, wordLeft_cut_idem]

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E gl

theorem wordLiftCalc_D : (LC).D = LD := rfl

/-- **The maps of the calculus of the lifts at the cut are maps of the calculus of words.** -/
theorem liftTT_mem_mors {u v : List κ} {h : Matrix (LL k (v.map gl)) (LL k (u.map gl)) ℂ}
    (hh : h ∈ (CL E.e).maps (u.map gl) (v.map gl)) : TT rfl rfl h ∈ mors LC u v := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact IsMor.gen ⟨g, hg, rfl⟩
  | zero => exact IsMor.zero
  | add x y _ _ hx hy => exact IsMor.add hx hy
  | smul c x _ hx => exact IsMor.smul c hx

/-- **Every map of the calculus of words is a map of the calculus of the lifts at the cut**, read in the words. -/
theorem exists_of_isMor {u v : List (LC).D.ι} {f : Matrix (wordSpace (LC).D v) (wordSpace (LC).D u) ℂ} (hf : IsMor LC f) :
    ∃ (U V : List (LiftObj M xfer roots conj keep positive d hpc)) (hu : u.map gl = U) (hv : v.map gl = V)
      (h : Matrix (LL k V) (LL k U) ℂ), h ∈ (CL E.e).maps U V ∧ f = TT hu hv h := by
  induction hf with
  | gen h =>
    obtain ⟨g, hg, rfl⟩ := h
    exact ⟨_, _, rfl, rfl, _, Submodule.subset_span ⟨g, hg, rfl⟩, rfl⟩
  | idw u =>
    exact ⟨_, _, rfl, rfl, _, cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R E.e _,
      idw_wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E u⟩
  | comp _ _ ihf ihg =>
    obtain ⟨U, V, hu, hv, h, hh, rfl⟩ := ihf
    obtain ⟨V', W, hv', hw, h', hh', rfl⟩ := ihg
    subst hu hv hv' hw
    exact ⟨_, _, rfl, rfl, _, cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1 hh hh',
      liftTT_mul M xfer roots conj keep positive d lxfer hpc R gl E _ _ _ _ _⟩
  | bTens _ _ ihf ihg =>
    obtain ⟨U, U', hu, hu', h, hh, rfl⟩ := ihf
    obtain ⟨V, V', hv, hv', h', hh', rfl⟩ := ihg
    exact ⟨_, _, _, _, _, cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1
        E.central.1 E.alike hh hh',
      bTens_liftTT M xfer roots conj keep positive d lxfer hpc R gl E hu hu' hv hv' h h'
        (isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hh').1⟩
  | adj _ ih =>
    obtain ⟨U, V, hu, hv, h, hh, rfl⟩ := ih
    exact ⟨_, _, _, _, _, cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.2 hh,
      liftTT_conjTranspose M xfer roots conj keep positive d lxfer hpc R gl E hu hv h⟩
  | add _ _ ihf ihg =>
    obtain ⟨U, V, hu, hv, h, hh, rfl⟩ := ihf
    obtain ⟨U', V', hu', hv', h', hh', rfl⟩ := ihg
    subst hu hv hu' hv'
    exact ⟨_, _, rfl, rfl, _, Submodule.add_mem _ hh hh', rfl⟩
  | smul c _ ih =>
    obtain ⟨U, V, hu, hv, h, hh, rfl⟩ := ih
    exact ⟨_, _, hu, hv, _, Submodule.smul_mem _ c hh, rfl⟩
  | zero => exact ⟨_, _, rfl, rfl, 0, Submodule.zero_mem _, rfl⟩

/-- **The closed diagrams of the calculus of words are scalars** when the closed diagrams of the calculus of the
lifts at the cut are scalars on the cut. -/
theorem wordLiftCalc_closedScalars
    (hcl : ∀ h ∈ (CL E.e).maps [] [], ∃ c : ℂ, h = c • Lf [] E.e) : ClosedScalars LC := by
  intro f hf
  obtain ⟨U, V, hu, hv, h, hh, rfl⟩ := exists_of_isMor M xfer roots conj keep positive d lxfer hpc hper R E gl hf
  subst hu hv
  obtain ⟨c, rfl⟩ := hcl h hh
  refine ⟨c, ?_⟩
  show _ = c • idw LD []
  rw [idw_wordLiftData]
  rfl

/-! ### Identities of the cut passages of the lifts -/

section LiftIdentities

include lxfer hper

theorem cut_mul_cut {U U' U'' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (X : Matrix (LL k U'') (LL k U') ℂ) (Y : Matrix (LL k U') (LL k U) ℂ)
    (hX : X * Lf U' E.e = Lf U'' E.e * X) : Lf U'' E.e * X * (Lf U' E.e * Y) = Lf U'' E.e * (X * Y) := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (Lf U'' E.e) X, hX, ← Matrix.mul_assoc, wordLeft_cut_idem, Matrix.mul_assoc]

theorem liftWordProd_cut_one_left {U V V' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (g' : Matrix (LL k V') (LL k V) ℂ) :
    LWP (Lf U E.e) (Lf V' E.e * g') = Lf (U ++ V') E.e * LWP (1 : Matrix (LL k U) (LL k U) ℂ) g' := by
  have h := liftWordProd_cut M xfer roots conj keep positive d lxfer hpc R E.central.2.1 E.central.1 E.alike
    (g := (1 : Matrix (LL k U) (LL k U) ℂ)) (g' := g') (fun w => by rw [Matrix.one_mul, Matrix.mul_one])
  rwa [Matrix.mul_one] at h

theorem liftWordProd_cut_one_right {U U' V : List (LiftObj M xfer roots conj keep positive d hpc)}
    (g : Matrix (LL k U') (LL k U) ℂ) (hgr : ∀ w, g * Rt U w = Rt U' w * g) :
    LWP (Lf U' E.e * g) (Lf V E.e) = Lf (U' ++ V) E.e * LWP g (1 : Matrix (LL k V) (LL k V) ℂ) := by
  have h := liftWordProd_cut M xfer roots conj keep positive d lxfer hpc R E.central.2.1 E.central.1 E.alike
    (g := g) (g' := (1 : Matrix (LL k V) (LL k V) ℂ)) hgr
  rwa [Matrix.mul_one] at h

theorem liftWordCross_single_nil (A : LiftObj M xfer roots conj keep positive d hpc) :
    LWC [A] [] = (1 : Matrix (LL k [A]) (LL k [A]) ℂ) := by
  have h := liftWordCross_symm M xfer roots conj keep positive d lxfer hpc (k := k) [A] []
  rwa [liftWordCross_nil_left, Matrix.one_mul] at h

/-- **The hexagon for a letter passing a word**: `c_{A, B W} = (1_B ⊗_𝒩 c_{A,W})(c_{A,B} ⊗_𝒩 1_W)`. -/
theorem liftWordCross_single_cons (A B : LiftObj M xfer roots conj keep positive d hpc)
    (W : List (LiftObj M xfer roots conj keep positive d hpc)) :
    LWC [A] (B :: W) =
      @HMul.hMul (Matrix (LL k ([B] ++ (W ++ [A]))) (LL k ([B] ++ ([A] ++ W))) ℂ)
        (Matrix (LL k ([B] ++ ([A] ++ W))) (LL k (([A] ++ [B]) ++ W)) ℂ)
        (Matrix (LL k ([B] ++ (W ++ [A]))) (LL k (([A] ++ [B]) ++ W)) ℂ) _
        (@id (Matrix (LL k ([B] ++ (W ++ [A]))) (LL k ([B] ++ ([A] ++ W))) ℂ)
          (LWP (1 : Matrix (LL k [B]) (LL k [B]) ℂ) (LWC [A] W)))
        (@id (Matrix (LL k (([B] ++ [A]) ++ W)) (LL k (([A] ++ [B]) ++ W)) ℂ)
          (LWP (LWC [A] [B]) (1 : Matrix (LL k W) (LL k W) ℂ))) := by
  rw [← liftWordCross_conjTranspose M xfer roots conj keep positive d lxfer hpc (k := k) (B :: W) [A],
    liftWordCross_cons M xfer roots conj keep positive d lxfer hpc R B A W]
  simp only [id, Matrix.conjTranspose_mul, liftWordProd_one_right_conjTranspose,
    liftWordProd_one_left_conjTranspose]
  rw [liftWordCross_conjTranspose M xfer roots conj keep positive d lxfer hpc (k := k) W [A],
    liftWordCross_conjTranspose M xfer roots conj keep positive d lxfer hpc (k := k) [B] [A]]

theorem liftCross_cut_inv (A B : LiftObj M xfer roots conj keep positive d hpc) :
    (Lf ([A] ++ [B]) E.e * LWC [B] [A]) * (Lf ([B] ++ [A]) E.e * LWC [A] [B]) = Lf ([A] ++ [B]) E.e := by
  rw [cut_mul_cut M xfer roots conj keep positive d lxfer hpc hper R E _ _
      ((isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R [B] [A]).2.1 E.e),
    liftWordCross_symm M xfer roots conj keep positive d lxfer hpc, Matrix.mul_one]

theorem liftCross_cut_adj (A B : LiftObj M xfer roots conj keep positive d hpc) :
    (Lf ([B] ++ [A]) E.e * LWC [A] [B])ᴴ = Lf ([A] ++ [B]) E.e * LWC [B] [A] := by
  rw [Matrix.conjTranspose_mul, wordLeft_cut_herm, liftWordCross_conjTranspose M xfer roots conj keep positive d lxfer hpc,
    (isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R [B] [A]).2.1 E.e]

/-- The cabled cut passage of a letter through a word with a first letter, letter by letter. -/
theorem liftCross_cut_cons (A B : LiftObj M xfer roots conj keep positive d hpc)
    (W : List (LiftObj M xfer roots conj keep positive d hpc)) :
    @HMul.hMul (Matrix (LL k ([B] ++ (W ++ [A]))) (LL k ([B] ++ ([A] ++ W))) ℂ)
        (Matrix (LL k ([B] ++ ([A] ++ W))) (LL k (([A] ++ [B]) ++ W)) ℂ)
        (Matrix (LL k ([B] ++ (W ++ [A]))) (LL k (([A] ++ [B]) ++ W)) ℂ) _
        (@id (Matrix (LL k ([B] ++ (W ++ [A]))) (LL k ([B] ++ ([A] ++ W))) ℂ)
          (LWP (Lf [B] E.e) (Lf (W ++ [A]) E.e * LWC [A] W)))
        (@id (Matrix (LL k (([B] ++ [A]) ++ W)) (LL k (([A] ++ [B]) ++ W)) ℂ)
          (LWP (Lf ([B] ++ [A]) E.e * LWC [A] [B]) (Lf W E.e))) =
      Lf ((B :: W) ++ [A]) E.e * LWC [A] (B :: W) := by
  simp only [id]
  have hc := isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R [A] [B]
  have hw := isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R [A] W
  rw [liftWordProd_cut_one_left M xfer roots conj keep positive d lxfer hpc hper R E, liftWordProd_cut_one_right M xfer roots conj keep positive d lxfer hpc hper R E _ hc.2.2.1,
    liftWordCross_single_cons M xfer roots conj keep positive d lxfer hpc hper R A B W]
  refine cut_mul_cut M xfer roots conj keep positive d lxfer hpc hper R E _ _ ?_
  exact liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R
    (fun z => by rw [Matrix.one_mul, Matrix.mul_one]) (fun w => by rw [Matrix.one_mul, Matrix.mul_one]) hw.2.1 E.e

/-- **The cut passage of a letter commutes with every cut map of the lifts.** -/
theorem liftCross_cut_natural (A : LiftObj M xfer roots conj keep positive d hpc)
    {U V : List (LiftObj M xfer roots conj keep positive d hpc)} {g : Matrix (LL k V) (LL k U) ℂ}
    (hg : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g) :
    (Lf (V ++ [A]) E.e * LWC [A] V) * LWP (Lf [A] E.e) (Lf V E.e * g) =
      LWP (Lf V E.e * g) (Lf [A] E.e) * (Lf (U ++ [A]) E.e * LWC [A] U) := by
  have hV := isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R [A] V
  rw [liftWordProd_cut_one_left M xfer roots conj keep positive d lxfer hpc hper R E, liftWordProd_cut_one_right M xfer roots conj keep positive d lxfer hpc hper R E _ hg.2.2.1,
    cut_mul_cut M xfer roots conj keep positive d lxfer hpc hper R E _ _ (hV.2.1 E.e),
    cut_mul_cut M xfer roots conj keep positive d lxfer hpc hper R E _ _
      (liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R hg.2.1 hg.2.2.1
        (fun z => by rw [Matrix.one_mul, Matrix.mul_one]) E.e)]
  congr 1
  have hp := hg.2.2.2 A
  have s1 := liftWordCross_symm M xfer roots conj keep positive d lxfer hpc (k := k) [A] U
  have s2 := liftWordCross_symm M xfer roots conj keep positive d lxfer hpc (k := k) V [A]
  calc LWC [A] V * LWP (1 : Matrix (LL k [A]) (LL k [A]) ℂ) g
      = LWC [A] V * (LWP (1 : Matrix (LL k [A]) (LL k [A]) ℂ) g * LWC U [A]) * LWC [A] U := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, s1, Matrix.mul_one]
    _ = LWC [A] V * LWC V [A] * LWP g (1 : Matrix (LL k [A]) (LL k [A]) ℂ) * LWC [A] U := by
        rw [← hp]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [s2, Matrix.one_mul]

theorem liftCross_cut_nil (A : LiftObj M xfer roots conj keep positive d hpc) :
    Lf ([] ++ [A]) E.e * LWC [A] [] = Lf [A] E.e := by
  rw [liftWordCross_single_nil M xfer roots conj keep positive d lxfer hpc hper A, Matrix.mul_one]
  rfl

end LiftIdentities

/-! ### The passages of two letters -/

/-- **The passages of two letters of the calculus of words**: the cut passages `(L_e ⊗ 1) c_{a,b}` of their lifts,
inverse to the opposite passages and with the opposite passages as adjoints (eq. 15.liftsymm). -/
abbrev liftPassages : LetterPassages LC where
  cross a b := TT rfl rfl (Lf ([gl b] ++ [gl a]) E.e * LWC [gl a] [gl b])
  isMor a b := IsMor.gen ⟨_, isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R [gl a] [gl b],
    rfl⟩
  inv a b := by
    rw [liftTT_mul, idw_wordLiftData]
    exact congrArg _ (liftCross_cut_inv M xfer roots conj keep positive d lxfer hpc hper R E (gl a) (gl b))
  adj a b := by
    rw [liftTT_conjTranspose]
    exact congrArg _ (liftCross_cut_adj M xfer roots conj keep positive d lxfer hpc hper R E (gl a) (gl b))

set_option quotPrecheck false in
set_option hygiene false in
local notation "LK" => liftPassages M xfer roots conj keep positive d lxfer hpc hper R E gl

/-- **The passage of a letter through a word is the cut passage of its lift through the word of lifts.** -/
theorem letterCable_liftPassages (a : κ) : ∀ W : List κ,
    (LK).letterCable a W =
      TT (map_append_of M xfer roots conj keep positive d hpc gl (rfl : [a].map gl = [gl a]) (rfl : W.map gl = W.map gl))
        (map_append_of M xfer roots conj keep positive d hpc gl (rfl : W.map gl = W.map gl) (rfl : [a].map gl = [gl a]))
        (Lf (W.map gl ++ [gl a]) E.e * LWC [gl a] (W.map gl))
  | [] => by
    show idw LD [a] = _
    rw [idw_wordLiftData]
    exact congrArg _ (liftCross_cut_nil M xfer roots conj keep positive d lxfer hpc hper R E (gl a)).symm
  | b :: W => by
    rw [LetterPassages.letterCable, letterCable_liftPassages a W]
    dsimp only [liftPassages, wordLiftCalc]
    rw [idw_wordLiftData, idw_wordLiftData]
    rw [bTens_liftTT M xfer roots conj keep positive d lxfer hpc R gl E _ _ _ _ _ _
        (isLiftBimod_cut M xfer roots conj keep positive d lxfer hpc hper R E
          (isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R [gl a] (W.map gl))).1,
      bTens_liftTT M xfer roots conj keep positive d lxfer hpc R gl E _ _ _ _ _ _ (wordLeft_cut_comm M xfer roots conj keep
        positive d lxfer hpc R E (W.map gl))]
    refine (liftTT_mul M xfer roots conj keep positive d lxfer hpc R gl E _ _ _ _ _).trans ?_
    exact congrArg _ (liftCross_cut_cons M xfer roots conj keep positive d lxfer hpc hper R E (gl a) (gl b) (W.map gl))

/-- **The generating maps commute with the passages of the letters** (`LetterPassages.NaturalGen`). -/
theorem liftPassages_naturalGen : (LK).NaturalGen := by
  intro a U V f hf
  obtain ⟨g, hg, rfl⟩ := hf
  rw [letterCable_liftPassages, letterCable_liftPassages]
  dsimp only [wordLiftCalc]
  rw [idw_wordLiftData,
    bTens_liftTT M xfer roots conj keep positive d lxfer hpc R gl E _ _ _ _ _ _
      (isLiftBimod_cut M xfer roots conj keep positive d lxfer hpc hper R E hg).1,
    bTens_liftTT M xfer roots conj keep positive d lxfer hpc R gl E _ _ _ _ _ _
      (wordLeft_cut_comm M xfer roots conj keep positive d lxfer hpc R E ([a].map gl))]
  refine ((liftTT_mul M xfer roots conj keep positive d lxfer hpc R gl E _ _ _ _ _).trans ?_).trans
    (liftTT_mul M xfer roots conj keep positive d lxfer hpc R gl E _ _ _ _ _).symm
  exact congrArg _ (liftCross_cut_natural M xfer roots conj keep positive d lxfer hpc hper R E (gl a) hg)

/-- The cut of the calculus of words is not zero when `e ≠ 0`. -/
theorem wordLiftCalc_e_ne (he : E.e ≠ 0) : (LC).D.e ≠ 0 := he

end SymPlGH.Paper.Section15Steps.SignedCoordsAt
