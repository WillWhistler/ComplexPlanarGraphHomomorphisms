module

public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsCross

/-!
# The generation isometries of the lifts

The proof of Lemma 15.72 (*the calculus of the lifts*): every bundle `B` is carried into a word `t_B` of the
generating wire by a map `E_B` of the calculus of the lifts at the cut with `E_B^* E_B = 1_{[B]}` (Lemma 15.44(iii),
`liftGenerators_iso`); a word `W` of bundles is carried into the word `t_W` of its letters by the product
`E_W = E_{B₁} ⊗_𝒩 ⋯ ⊗_𝒩 E_{Bₙ}`.

* `genT`, `genE`, `genEW`: the words of the generating wire and the isometries;
* `genEW_mem`, `genEW_iso`, `genEW_append`: they are maps of the calculus, isometries, and products on products;
* `cutLiftCalc_liftPassed`, `liftWordProd_conjTranspose_of_mem`: the maps of the calculus at the cut are passed by
  every lift, and the adjoint of a product is the product of the adjoints.

Paper: Lemma 15.44(iii); the proof of Lemma 15.72 (*the calculus of the lifts*); Lemma 15.75.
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


/-! ### The maps of the calculus at the cut -/

include hper in
theorem cutLiftCalc_cut_left {U U' : List LO} {h : Matrix (LL k U') (LL k U) ℂ} (hh : h ∈ (CL E.e).maps U U') :
    Lf U' E.e * h = h := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, _, rfl⟩ := hx
    rw [← Matrix.mul_assoc, wordLeft_cut_idem]
  | zero => rw [Matrix.mul_zero]
  | add x y _ _ hx hy => rw [Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.mul_smul, hx]

include hper in
theorem cutLiftCalc_cut_right {U U' : List LO} {h : Matrix (LL k U') (LL k U) ℂ} (hh : h ∈ (CL E.e).maps U U') :
    h * Lf U E.e = h := by
  rw [(isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hh).1,
    cutLiftCalc_cut_left M xfer roots conj keep positive d lxfer hpc hper R E hh]

include hper in
/-- **The maps of the calculus at the cut are passed by the lift of every object of grade zero.** -/
theorem cutLiftCalc_liftPassed {U U' : List LO} {h : Matrix (LL k U') (LL k U) ℂ} (hh : h ∈ (CL E.e).maps U U') :
    LiftPassed M xfer roots conj keep positive d lxfer hpc R h := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    intro Z
    rw [liftWordProd_mul_one, ← wordLeft_append, ← Matrix.mul_assoc (LWC U' [Z]),
      liftWordCross_wordLeft, Matrix.mul_assoc, hg.2.2.2 Z, liftWordProd_one_mul, ← E.alike U',
      ← wordRight_append, E.alike]
    simp only [Matrix.mul_assoc]
  | zero =>
    intro Z
    rw [liftWordProd_zero_left, liftWordProd_zero_right, Matrix.mul_zero, Matrix.zero_mul]
  | add x y _ _ hx hy =>
    intro Z
    rw [liftWordProd_add_left, liftWordProd_add_right, Matrix.mul_add, Matrix.add_mul, hx Z, hy Z]
  | smul c x _ hx =>
    intro Z
    rw [liftWordProd_smul_left, liftWordProd_smul_right, Matrix.mul_smul, Matrix.smul_mul, hx Z]

include hper in
/-- **The adjoint of a product of maps of the calculus is the product of the adjoints.** -/
theorem liftWordProd_conjTranspose_of_mem {U U' V V' : List LO} {f : Matrix (LL k U') (LL k U) ℂ}
    {g : Matrix (LL k V') (LL k V) ℂ} (hf : f ∈ (CL E.e).maps U U') (hg : g ∈ (CL E.e).maps V V') :
    (LWP f g)ᴴ = LWP fᴴ gᴴ := by
  have hf' := isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E
    (cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.2 hf)
  have hg' := isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E
    (cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.2 hg)
  rw [liftWordProd_split, Matrix.conjTranspose_mul, liftWordProd_one_right_conjTranspose,
    liftWordProd_one_left_conjTranspose, ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R _ _ _ _ hf'.2
      hg'.1, Matrix.one_mul, Matrix.mul_one]

/-! ### The generation isometries -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "GB" => genBundle M xfer roots conj keep positive d hpc

/-- **The word of the generating wire of a bundle** (Lemma 15.44(iii)). -/
def genT (B : LO) : List Bool :=
  (liftGenerators_iso M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1 E.leftMulR_herm B).choose

/-- **The generation isometry of a bundle**: a map of the calculus at the cut into the lift of its word of the
generating wire, with `E_B^* E_B = 1_{[B]}`. -/
def genE (B : LO) : Matrix (LL k ((genT M xfer roots conj keep positive d lxfer hpc hper R E B).map GB)) (LL k [B]) ℂ :=
  (liftGenerators_iso M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1 E.leftMulR_herm B).choose_spec.choose

theorem genE_mem (B : LO) : genE M xfer roots conj keep positive d lxfer hpc hper R E B ∈
    (CL E.e).maps [B] ((genT M xfer roots conj keep positive d lxfer hpc hper R E B).map GB) :=
  (liftGenerators_iso M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1 E.leftMulR_herm
    B).choose_spec.choose_spec.1

theorem genE_iso (B : LO) : (genE M xfer roots conj keep positive d lxfer hpc hper R E B)ᴴ *
    genE M xfer roots conj keep positive d lxfer hpc hper R E B = Lf [B] E.e :=
  (liftGenerators_iso M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1 E.leftMulR_herm
    B).choose_spec.choose_spec.2

set_option quotPrecheck false in
set_option hygiene false in
local notation "gT" => genT M xfer roots conj keep positive d lxfer hpc hper R E

/-- The word of bundles of the generating wire of a word: the words of its letters, joined. -/
def genV : List LO → List LO
  | [] => []
  | B :: W => (gT B).map GB ++ genV W

theorem genV_append : ∀ W₁ W₂ : List LO, genV M xfer roots conj keep positive d lxfer hpc hper R E (W₁ ++ W₂) =
    genV M xfer roots conj keep positive d lxfer hpc hper R E W₁ ++ genV M xfer roots conj keep positive d lxfer hpc hper R E W₂
  | [], _ => rfl
  | B :: W₁, W₂ => by
    show (gT B).map GB ++ genV M xfer roots conj keep positive d lxfer hpc hper R E (W₁ ++ W₂) =
      ((gT B).map GB ++ genV M xfer roots conj keep positive d lxfer hpc hper R E W₁) ++ _
    rw [genV_append W₁ W₂, List.append_assoc]

theorem flatW_map_genV : ∀ W : List LO, (flatW gT W).map GB = genV M xfer roots conj keep positive d lxfer hpc hper R E W
  | [] => rfl
  | B :: W => by
    show ((gT B) ++ flatW gT W).map GB = (gT B).map GB ++ _
    rw [List.map_append, flatW_map_genV W]

set_option quotPrecheck false in
set_option hygiene false in
local notation "gV" => genV M xfer roots conj keep positive d lxfer hpc hper R E

/-- **The generation isometry of a word**: the product over `𝒩` of those of its letters. -/
def genEW : ∀ W : List LO, Matrix (LL k (gV W)) (LL k W) ℂ
  | [] => Lf [] E.e
  | B :: W => LWP (genE M xfer roots conj keep positive d lxfer hpc hper R E B) (genEW W)

set_option quotPrecheck false in
set_option hygiene false in
local notation "gE" => genEW M xfer roots conj keep positive d lxfer hpc hper R E

theorem genEW_mem : ∀ W : List LO, gE W ∈ (CL E.e).maps W (gV W)
  | [] => cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R E.e []
  | B :: W => cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1 E.central.1
      E.alike (genE_mem M xfer roots conj keep positive d lxfer hpc hper R E B) (genEW_mem W)

theorem genEW_iso : ∀ W : List LO, (gE W)ᴴ * gE W = Lf W E.e
  | [] => by
    show (Lf [] E.e)ᴴ * Lf [] E.e = Lf [] E.e
    rw [wordLeft_cut_herm, wordLeft_cut_idem]
  | B :: W => by
    have hB := genE_mem M xfer roots conj keep positive d lxfer hpc hper R E B
    have hW := genEW_mem M xfer roots conj keep positive d lxfer hpc hper R E W
    have hBb := isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hB
    have hWb := isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hW
    have hBa := isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E
      (cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.2 hB)
    have hWa := isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E
      (cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.2 hW)
    show (LWP (genE M xfer roots conj keep positive d lxfer hpc hper R E B) (gE W))ᴴ *
      LWP (genE M xfer roots conj keep positive d lxfer hpc hper R E B) (gE W) = Lf ([B] ++ W) E.e
    rw [liftWordProd_conjTranspose_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hB hW,
      ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R _ _ _ _ hBb.2 hWa.1,
      genE_iso, genEW_iso W]
    have hc := liftWordProd_cut M xfer roots conj keep positive d lxfer hpc R E.central.2.1 E.central.1
        E.alike (g := (1 : Matrix (LL k [B]) (LL k [B]) ℂ)) (g' := (1 : Matrix (LL k W) (LL k W) ℂ))
        (fun w => by rw [Matrix.one_mul, Matrix.mul_one])
    rwa [Matrix.mul_one, Matrix.mul_one, liftWordProd_one, Matrix.mul_one] at hc

theorem lcast_comp {U V W : List LO} (h₂ : U = V) (h₁ : V = W) :
    lcast M xfer roots conj keep positive d hpc (k := k) h₁ ∘ lcast M xfer roots conj keep positive d hpc h₂ =
      lcast M xfer roots conj keep positive d hpc (h₂.trans h₁) := by
  subst h₂ h₁
  rfl

theorem liftWordProd_submatrix_lcast_right {U U' V V' V'' : List LO} (f : Matrix (LL k U') (LL k U) ℂ)
    (g : Matrix (LL k V') (LL k V) ℂ) (h : V'' = V') :
    LWP f (g.submatrix (lcast M xfer roots conj keep positive d hpc h) id) =
      (LWP f g).submatrix (lcast M xfer roots conj keep positive d hpc (congrArg (U' ++ ·) h)) id := by
  subst h
  rfl

/-- **The generation isometry of a concatenation is the product of those of the two words.** -/
theorem genEW_append : ∀ W₁ W₂ : List LO, gE (W₁ ++ W₂) =
    (LWP (gE W₁) (gE W₂)).submatrix
      (lcast M xfer roots conj keep positive d hpc (genV_append M xfer roots conj keep positive d lxfer hpc hper R E W₁ W₂)) id
  | [], W₂ => by
    have hW := genEW_mem M xfer roots conj keep positive d lxfer hpc hper R E W₂
    change gE W₂ = (LWP (Lf [] E.e) (gE W₂)).submatrix id id
    rw [Matrix.submatrix_id_id, ← cutLiftCalc_cut_left M xfer roots conj keep positive d lxfer hpc hper R E hW,
      liftWordProd_cut_one_left M xfer roots conj keep positive d lxfer hpc hper R E, liftWordProd_nil_left]
    rfl
  | B :: W₁, W₂ => by
    change LWP (genE M xfer roots conj keep positive d lxfer hpc hper R E B) (gE (W₁ ++ W₂)) =
      (LWP (LWP (genE M xfer roots conj keep positive d lxfer hpc hper R E B) (gE W₁)) (gE W₂)).submatrix
        (lcast M xfer roots conj keep positive d hpc (genV_append M xfer roots conj keep positive d lxfer hpc hper R E (B :: W₁) W₂)) id
    rw [genEW_append W₁ W₂, liftWordProd_submatrix_lcast_right, liftWordProd_assoc, Matrix.submatrix_submatrix,
      ← lcast_eq_wordAssoc M xfer roots conj keep positive d hpc _ _ _ (List.append_assoc _ _ _),
      ← lcast_eq_wordAssoc M xfer roots conj keep positive d hpc _ _ _ (List.append_assoc _ _ _), lcast_comp]
    rfl

/-! ### The generation isometries, read in the words of the generating wire -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "TT" => liftTT M xfer roots conj keep positive d lxfer hpc R GB E

set_option quotPrecheck false in
set_option hygiene false in
local notation "LD" => wordLiftData M xfer roots conj keep positive d lxfer hpc R GB E

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E GB

set_option quotPrecheck false in
set_option hygiene false in
local notation "LK" => liftPassages M xfer roots conj keep positive d lxfer hpc hper R E GB

/-- **The generation isometry of a word, into the word of the generating wire.** -/
def genIso (W : List LO) : Matrix (wordSpace LD (flatW gT W)) (LL k W) ℂ :=
  (gE W).submatrix (liftSpaceEq M xfer roots conj keep positive d lxfer hpc R GB E
    (flatW_map_genV M xfer roots conj keep positive d lxfer hpc hper R E W)) id

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem submatrix_mul_conj' {α α' β γ γ' δ : Type} [Fintype β] [Fintype δ] (A : Matrix α' β ℂ) (Y : Matrix β δ ℂ)
    (B : Matrix γ' δ ℂ) (e : α → α') (e' : γ → γ') :
    A.submatrix e id * Y * (B.submatrix e' id)ᴴ = (A * Y * Bᴴ).submatrix e e' := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem genIso_sandwich {W W' : List LO} (f : Matrix (LL k W') (LL k W) ℂ) :
    genIso M xfer roots conj keep positive d lxfer hpc hper R E W' * f *
        (genIso M xfer roots conj keep positive d lxfer hpc hper R E W)ᴴ =
      TT (flatW_map_genV M xfer roots conj keep positive d lxfer hpc hper R E W)
        (flatW_map_genV M xfer roots conj keep positive d lxfer hpc hper R E W') (gE W' * f * (gE W)ᴴ) :=
  submatrix_mul_conj' _ _ _ _ _

theorem genIso_proj (W : List LO) :
    genIso M xfer roots conj keep positive d lxfer hpc hper R E W *
        (genIso M xfer roots conj keep positive d lxfer hpc hper R E W)ᴴ =
      TT (flatW_map_genV M xfer roots conj keep positive d lxfer hpc hper R E W)
        (flatW_map_genV M xfer roots conj keep positive d lxfer hpc hper R E W) (gE W * (gE W)ᴴ) := by
  have h := genIso_sandwich M xfer roots conj keep positive d lxfer hpc hper R E (1 : Matrix (LL k W) (LL k W) ℂ)
  rwa [Matrix.mul_one, Matrix.mul_one] at h

theorem liftTT_mem_mors_of {u v : List Bool} {U V : List LO} (hu : u.map GB = U) (hv : v.map GB = V)
    {h : Matrix (LL k V) (LL k U) ℂ} (hh : h ∈ (CL E.e).maps U V) : TT hu hv h ∈ mors LC u v := by
  subst hu hv
  exact liftTT_mem_mors M xfer roots conj keep positive d lxfer hpc hper R E GB hh

theorem liftTT_submatrix_lcast {u v : List Bool} {U V U₀ V₀ : List LO} (hu : u.map GB = U) (hv : v.map GB = V)
    (ha : U = U₀) (hb : V = V₀) (X : Matrix (LL k V₀) (LL k U₀) ℂ) :
    TT hu hv (X.submatrix (lcast M xfer roots conj keep positive d hpc hb) (lcast M xfer roots conj keep positive d hpc ha)) =
      TT (hu.trans ha) (hv.trans hb) X := by
  subst ha hb
  rfl

theorem rx_liftTT {u u' v v' : List Bool} {U V : List LO} (h₁ : u = u') (h₂ : v = v') (hu : u.map GB = U)
    (hv : v.map GB = V) (X : Matrix (LL k V) (LL k U) ℂ) :
    rx h₁ h₂ (TT hu hv X) = TT (h₁ ▸ hu) (h₂ ▸ hv) X := by
  subst h₁ h₂
  rfl

theorem crossM_wordLiftCalc_of {u v : List Bool} {U V : List LO} (hu : u.map GB = U) (hv : v.map GB = V) :
    crossM LK (liftPassages_naturalGen M xfer roots conj keep positive d lxfer hpc hper R E GB) u v =
      TT (map_append_of M xfer roots conj keep positive d hpc GB hu hv)
        (map_append_of M xfer roots conj keep positive d hpc GB hv hu) (Lf (V ++ U) E.e * LWC U V) := by
  subst hu hv
  exact crossM_wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E GB u v

section Iso

set_option quotPrecheck false in
set_option hygiene false in
local notation "hKL" => liftPassages_naturalGen M xfer roots conj keep positive d lxfer hpc hper R E GB

set_option quotPrecheck false in
set_option hygiene false in
local notation "gI" => genIso M xfer roots conj keep positive d lxfer hpc hper R E

set_option quotPrecheck false in
set_option hygiene false in
local notation "hVf" => flatW_map_genV M xfer roots conj keep positive d lxfer hpc hper R E

theorem genEW_bimod (W : List LO) :
    IsLiftBimod M xfer roots conj keep positive d lxfer hpc R (gE W) ∧
      IsLiftBimod M xfer roots conj keep positive d lxfer hpc R (gE W)ᴴ :=
  ⟨isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E
      (genEW_mem M xfer roots conj keep positive d lxfer hpc hper R E W),
    isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E
      (cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.2
        (genEW_mem M xfer roots conj keep positive d lxfer hpc hper R E W))⟩

/-- The product of two maps of the calculus with the product of the adjoints. -/
theorem liftWordProd_sandwich {U U' V V' : List LO} {f : Matrix (LL k U') (LL k U) ℂ}
    {g : Matrix (LL k V') (LL k V) ℂ} (hf : f ∈ (CL E.e).maps U U') (hg : g ∈ (CL E.e).maps V V')
    {U'' V'' : List LO} {x : Matrix (LL k U'') (LL k U) ℂ} {y : Matrix (LL k V'') (LL k V) ℂ}
    (hx : IsLiftBimod M xfer roots conj keep positive d lxfer hpc R x) (hy : IsLiftBimod M xfer roots conj keep positive d lxfer hpc R y) :
    LWP x y * (LWP f g)ᴴ = LWP (x * fᴴ) (y * gᴴ) := by
  have hf' := isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E
    (cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.2 hf)
  rw [liftWordProd_conjTranspose_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hf hg,
    ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R _ _ _ _ hf'.2 hy.1]

theorem genEW_proj_mem (W : List LO) : gE W * (gE W)ᴴ ∈ (CL E.e).maps (gV W) (gV W) :=
  cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1
    (cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.2
      (genEW_mem M xfer roots conj keep positive d lxfer hpc hper R E W))
    (genEW_mem M xfer roots conj keep positive d lxfer hpc hper R E W)

/-- **The passages of words commute with the generation isometries**:
`c_{V_W, V_{W′}} (E_W ⊗_𝒩 E_{W′}) = (E_{W′} ⊗_𝒩 E_W) c_{W,W′}`. -/
theorem liftWordCross_genEW (W W' : List LO) :
    LWC (gV W) (gV W') * LWP (gE W) (gE W') = LWP (gE W') (gE W) * LWC W W' := by
  have gm := genEW_mem M xfer roots conj keep positive d lxfer hpc hper R E
  have bA := isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E (gm W)
  have bA' := isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E (gm W')
  rw [liftWordProd_split, ← Matrix.mul_assoc,
    liftWordCross_natural M xfer roots conj keep positive d lxfer hpc R
      (cutLiftCalc_liftPassed M xfer roots conj keep positive d lxfer hpc hper R E (gm W)) (gV W'),
    Matrix.mul_assoc,
    liftWordCross_natural_left M xfer roots conj keep positive d lxfer hpc R
      (cutLiftCalc_liftPassed M xfer roots conj keep positive d lxfer hpc hper R E (gm W')) W,
    ← Matrix.mul_assoc, ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R _ _ _ _ bA'.2 bA.1,
    Matrix.one_mul, Matrix.mul_one]

/-- **The generation isometries of the calculus of the lifts at the cut** (the proof of Lemma 15.72, *the calculus
of the lifts*): every word of bundles is read through the product of the generation isometries of its letters into
the word of the generating wire. -/
def genIsometries : GenIsometries LK hKL (CL E.e) where
  t := gT
  E := gI
  iso W := by
    unfold genIso
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      genEW_iso M xfer roots conj keep positive d lxfer hpc hper R E W]
    rfl
  idm_herm W := wordLeft_cut_herm M xfer roots conj keep positive d lxfer hpc R E W
  idm_idem W := wordLeft_cut_idem M xfer roots conj keep positive d lxfer hpc R E W
  idm_mem W := cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R E.e W
  absorb f hf := ⟨cutLiftCalc_cut_left M xfer roots conj keep positive d lxfer hpc hper R E hf,
    cutLiftCalc_cut_right M xfer roots conj keep positive d lxfer hpc hper R E hf⟩
  mem f hf := by
    rw [genIso_sandwich]
    exact liftTT_mem_mors_of M xfer roots conj keep positive d lxfer hpc hper R E _ _
      (cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1
        (cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.2
          (genEW_mem M xfer roots conj keep positive d lxfer hpc hper R E _))
        (cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1 hf
          (genEW_mem M xfer roots conj keep positive d lxfer hpc hper R E _)))
  Pl B := TT rfl rfl (genE M xfer roots conj keep positive d lxfer hpc hper R E B *
    (genE M xfer roots conj keep positive d lxfer hpc hper R E B)ᴴ)
  Pl_mem B := liftTT_mem_mors M xfer roots conj keep positive d lxfer hpc hper R E GB
    (cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1
      (cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.2
        (genE_mem M xfer roots conj keep positive d lxfer hpc hper R E B))
      (genE_mem M xfer roots conj keep positive d lxfer hpc hper R E B))
  Pl_herm B := by
    rw [liftTT_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  Pl_idem B := by
    rw [liftTT_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (genE M xfer roots conj keep positive d lxfer hpc hper R E B),
      genE_iso, ← Matrix.mul_assoc, cutLiftCalc_cut_right M xfer roots conj keep positive d lxfer hpc hper R E
        (genE_mem M xfer roots conj keep positive d lxfer hpc hper R E B)]
  nil := by
    rw [genIso_proj]
    show TT (hVf []) (hVf []) (Lf [] E.e * (Lf [] E.e)ᴴ) = idw LD []
    rw [wordLeft_cut_herm, wordLeft_cut_idem]
    exact (idw_eq_liftTT M xfer roots conj keep positive d lxfer hpc R E GB (u := []) rfl).symm
  cons B W := by
    have hB := genE_mem M xfer roots conj keep positive d lxfer hpc hper R E B
    have hW := genEW_mem M xfer roots conj keep positive d lxfer hpc hper R E W
    rw [genIso_proj, genIso_proj, bTens_liftTT M xfer roots conj keep positive d lxfer hpc R GB E _ _ _ _ _ _
      (isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E
        (genEW_proj_mem M xfer roots conj keep positive d lxfer hpc hper R E W)).1]
    exact congrArg _ (liftWordProd_sandwich M xfer roots conj keep positive d lxfer hpc hper R E hB hW
      (isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hB)
      (isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hW))
  prod {W₁ W₁' W₂ W₂'} f g hf hg := by
    have bm := fun {U U' : List LO} {h : Matrix (LL k U') (LL k U) ℂ} (hh : h ∈ (CL E.e).maps U U') =>
      isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hh
    have cm := fun {U U' U'' : List LO} {h : Matrix (LL k U') (LL k U) ℂ} {h' : Matrix (LL k U'') (LL k U') ℂ}
        (hh : h ∈ (CL E.e).maps U U') (hh' : h' ∈ (CL E.e).maps U' U'') =>
      cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1 hh hh'
    have am := fun {U U' : List LO} {h : Matrix (LL k U') (LL k U) ℂ} (hh : h ∈ (CL E.e).maps U U') =>
      cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.2 hh
    have gm := genEW_mem M xfer roots conj keep positive d lxfer hpc hper R E
    rw [genIso_sandwich, genIso_sandwich, genIso_sandwich,
      bTens_liftTT M xfer roots conj keep positive d lxfer hpc R GB E _ _ _ _ _ _ (bm (cm (am (gm W₂)) (cm hg (gm W₂')))).1,
      rx_liftTT, genEW_append, genEW_append, submatrix_mul_conj', liftTT_submatrix_lcast]
    congr 1
    rw [← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R _ _ _ _ (bm hf).2 (bm (gm W₂')).1,
      liftWordProd_sandwich M xfer roots conj keep positive d lxfer hpc hper R E (gm W₁) (gm W₂)
        (bm (cm hf (gm W₁'))) (bm (cm hg (gm W₂')))]
  cross W W' := by
    have gm := genEW_mem M xfer roots conj keep positive d lxfer hpc hper R E
    have bA := isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E (gm W)
    have bA' := isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E (gm W')
    rw [genIso_sandwich, genIso_proj, genIso_proj, crossM_wordLiftCalc_of M xfer roots conj keep positive d lxfer hpc
        hper R E (hVf W) (hVf W'),
      bTens_liftTT M xfer roots conj keep positive d lxfer hpc R GB E _ _ _ _ _ _
        (isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E
          (genEW_proj_mem M xfer roots conj keep positive d lxfer hpc hper R E W')).1,
      liftTT_mul, rx_liftTT, genEW_append, genEW_append, submatrix_mul_conj', liftTT_submatrix_lcast]
    congr 1
    have hL := liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R bA'.1 bA'.2 bA.1 E.e
    rw [show (CL E.e).cross W W' = Lf (W' ++ W) E.e * LWC W W' from rfl, ← Matrix.mul_assoc (LWP (gE W') (gE W)), hL, Matrix.mul_assoc (Lf _ E.e),
      ← liftWordCross_genEW, Matrix.mul_assoc, Matrix.mul_assoc,
      liftWordProd_sandwich M xfer roots conj keep positive d lxfer hpc hper R E (gm W) (gm W') bA bA',
      Matrix.mul_assoc]
  cutTrace := congrArg Matrix.trace
    (ecut_wordLiftData M xfer roots conj keep positive d lxfer hpc R GB E).symm

end Iso

end SymPlGH.Paper.Section15Steps.SignedCoordsAt
