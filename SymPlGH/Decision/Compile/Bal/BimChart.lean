module

public import SymPlGH.Decision.Compile.Bal.CornerRdCalc
public import SymPlGH.Decision.Compile.Bal.Carrier
public import SymPlGH.Decision.Spaces.Pair.EnvelopeRealization
public import SymPlGH.Decision.Spaces.Pair.BimCorner

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bimodule reading in the coordinates of the realized words

Section 43 (the balanced product is used with its unitary identifications suppressed, and
equalities of actual matrices are checked in these conventions).

The bimodule reading `bimRead G hz f` of a map `f` between two words of a realized category is the
flat reading of its strictification. Carrying the realized object of each word into the Kronecker
coordinates of its letters by the composite tensorator and the flat coordinates of the balanced
product gives an isometric chart of the word (`bimChart`, `bimChart_iso`), and the reading is the matrix
of the realization `G.map f` in the charts of the two words (`bflat_bimΦ`, `bimRead_eq_chart`).

For a realization of the self-adjoint ranges, the matrix of a map of ranges, cut by the range inclusions,
is the matrix of the underlying map (`rmap_chart`); for the realization of a matrix envelope, the block
of the realized map between the inclusions of two summands is the realization of the entry
(`envelope_chart`). For the realization of a corner, the chart of a range is the inclusion of its realized
range followed by a chart of the underlying range (`cornerChartOf`), and in these charts the realized map of
a map of ranges of the corner is read as its underlying map is read in the underlying charts
(`cornerChartOf_map`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Matrix Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Compile
open SymPlGH.CompactOpening SymPlGH.ComplexDagger

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

universe u v

section EqToHom

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The matrix of the inverse transport is the conjugate transpose of the matrix of a transport
    along an equality. -/
theorem mat_eqToHom_conjTranspose {M N : BimCat F} (h : M = N) :
    (mat (eqToHom h))ᴴ = mat (eqToHom h.symm) := by
  subst h
  simp only [eqToHom_refl, mat_id, conjTranspose_one]

/-- The matrix of the identification `eqToHom h` between equal bimodules is an isometry. -/
theorem mat_eqToHom_iso {M N : BimCat F} (h : M = N) :
    (mat (eqToHom h))ᴴ ⬝ mat (eqToHom h) = 1 := by
  subst h
  simp only [eqToHom_refl, mat_id, conjTranspose_one, Matrix.one_mul]

/-- The underlying bimodule map of the identification between equal balanced objects is the
    identification between their bimodules. -/
theorem balObj_hom_eqToHom {L : Type} {A : L → BimCat F} {P P' : BalObj A} (h : P = P') :
    BalObj.hom (eqToHom h) = eqToHom (congrArg BalObj.bo h) := by
  subst h
  rfl

end EqToHom

/-- A product of four matrices with orthonormal columns has orthonormal columns. -/
theorem chain4_iso {n₀ n₁ n₂ n₃ n₄ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃] [Fintype n₄]
    [Fintype n₀] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [DecidableEq n₄]
    (a : Matrix n₀ n₁ ℂ) (b : Matrix n₁ n₂ ℂ) (c : Matrix n₂ n₃ ℂ) (e : Matrix n₃ n₄ ℂ)
    (ha : aᴴ ⬝ a = 1) (hb : bᴴ ⬝ b = 1) (hc : cᴴ ⬝ c = 1) (he : eᴴ ⬝ e = 1) :
    (a ⬝ b ⬝ c ⬝ e)ᴴ ⬝ (a ⬝ b ⬝ c ⬝ e) = 1 := by
  calc (a ⬝ b ⬝ c ⬝ e)ᴴ ⬝ (a ⬝ b ⬝ c ⬝ e) = eᴴ ⬝ (cᴴ ⬝ (bᴴ ⬝ (aᴴ ⬝ a) ⬝ b) ⬝ c) ⬝ e := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [ha, Matrix.mul_one, hb, Matrix.mul_one, hc, Matrix.mul_one, he]

section Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) (z : C)

/-- The balanced word of a realized word. -/
abbrev bimP (X : Word (Bool ⊕ κ)) : BalObj (bimA G R D z) :=
  real (balW (bimA G R D z) (bimE G R D z)) X

/-- The strict balanced word of a realized word, on the relabelled letters. -/
abbrev bimP' (X : Word (Bool ⊕ κ)) : BalObj (bimA G R D z) :=
  real (G.toWord (numW R D z)).letterObj (wmap (lcode (bimE G R D z)) X)

/-- The two descriptions `bimP` and `bimP'` of the bimodule reading of a word agree. -/
theorem bimP_eq (X : Word (Bool ⊕ κ)) : bimP G R D z X = bimP' G R D z X :=
  real_comp_wmap (W' := (G.toWord (numW R D z)).letterObj) (σ := lcode (bimE G R D z)) X

/-- Realizing a word in the numbered letters, after renaming its letters by their codes, is
    realizing it in the letters of the pair data. -/
theorem bimQ_eq (X : Word (Bool ⊕ κ)) :
    real (numW R D z) (wmap (lcode (bimE G R D z)) X) = real (gl R D) X :=
  real_wmap_of (numW_bimE G R D z) X

/-- The composite tensorator of a realized word, on the relabelled letters. -/
def bimTau (X : Word (Bool ⊕ κ)) :
    G.obj (real (numW R D z) (wmap (lcode (bimE G R D z)) X)) ≅ (bimP' G R D z X).bo :=
  (G.toWord (numW R D z)).tau (wmap (lcode (bimE G R D z)) X)

/-- **The chart of a realized word**: the realized object carried by the composite tensorator into the
balanced product of the letters, and by the flat coordinates of the balanced product into the Kronecker
coordinates of the letters. -/
def bimChart (X : Word (Bool ⊕ κ)) :
    Matrix (BalObj.balIx (bimA G R D z) (bimP G R D z X).word) (G.obj (real (gl R D) X)).bim.ι ℂ :=
  BalObj.bQ (bimP G R D z X) ⬝ mat (eqToHom (congrArg BalObj.bo (bimP_eq G R D z X).symm)) ⬝
    mat (bimTau G R D z X).hom ⬝ mat (eqToHom (congrArg G.obj (bimQ_eq G R D z X).symm))

/-- The conjugate transpose of the matrix of the comparison isomorphism is the matrix of its
    inverse. -/
theorem mat_bimTau_conjTranspose (X : Word (Bool ⊕ κ)) :
    (mat (bimTau G R D z X).hom)ᴴ = mat (bimTau G R D z X).inv := by
  rw [← mat_adj]
  exact congrArg mat (BimWordRealization.tau_unitary _ _)

/-- **The chart of a word is an isometry.** -/
theorem bimChart_iso (X : Word (Bool ⊕ κ)) : (bimChart G R D z X)ᴴ ⬝ bimChart G R D z X = 1 := by
  have hτ : (mat (bimTau G R D z X).hom)ᴴ ⬝ mat (bimTau G R D z X).hom = 1 := by
    rw [mat_bimTau_conjTranspose, ← mat_comp, Iso.hom_inv_id, mat_id]
  exact chain4_iso _ _ _ _ (BalObj.bQ_iso _) (mat_eqToHom_iso _) hτ (mat_eqToHom_iso _)

/-- The conjugate transpose of the bimodule chart is the product of the inverse transports,
    comparison and projection in reverse order. -/
theorem bimChart_conjTranspose (X : Word (Bool ⊕ κ)) :
    (bimChart G R D z X)ᴴ = mat (eqToHom (congrArg G.obj (bimQ_eq G R D z X))) ⬝
      mat (bimTau G R D z X).inv ⬝ mat (eqToHom (congrArg BalObj.bo (bimP_eq G R D z X))) ⬝
      (BalObj.bQ (bimP G R D z X))ᴴ := by
  unfold bimChart
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, mat_eqToHom_conjTranspose,
    mat_bimTau_conjTranspose, mat_eqToHom_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- **The flat reading of the strictification is the realized matrix in the charts of the words.** -/
theorem bflat_bimΦ {X Y : Word (Bool ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) :
    BalObj.bflat ((bimΦ G R D z).map f) =
      bimChart G R D z Y ⬝ mat (G.map f) ⬝ (bimChart G R D z X)ᴴ := by
  have hΦ : BalObj.hom ((bimΦ G R D z).map f) =
      BalObj.hom (eqToHom (bimP_eq G R D z X)) ≫ (bimTau G R D z X).inv ≫
        G.map (eqToHom (bimQ_eq G R D z X)) ≫ G.map f ≫ G.map (eqToHom (bimQ_eq G R D z Y).symm) ≫
        (bimTau G R D z Y).hom ≫ BalObj.hom (eqToHom (bimP_eq G R D z Y).symm) := by
    change BalObj.hom (eqToHom (bimP_eq G R D z X)) ≫ ((bimTau G R D z X).inv ≫
        G.map (eqToHom (bimQ_eq G R D z X) ≫ f ≫ eqToHom (bimQ_eq G R D z Y).symm) ≫
        (bimTau G R D z Y).hom) ≫ BalObj.hom (eqToHom (bimP_eq G R D z Y).symm) = _
    rw [G.map_comp, G.map_comp]
    simp only [Category.assoc]
  have hmat : mat (BalObj.hom ((bimΦ G R D z).map f)) =
      mat (eqToHom (congrArg BalObj.bo (bimP_eq G R D z Y).symm)) ⬝ mat (bimTau G R D z Y).hom ⬝
        mat (eqToHom (congrArg G.obj (bimQ_eq G R D z Y).symm)) ⬝ mat (G.map f) ⬝
        mat (eqToHom (congrArg G.obj (bimQ_eq G R D z X))) ⬝ mat (bimTau G R D z X).inv ⬝
        mat (eqToHom (congrArg BalObj.bo (bimP_eq G R D z X))) := by
    rw [hΦ, balObj_hom_eqToHom, balObj_hom_eqToHom, bimFunctor_map_eqToHom, bimFunctor_map_eqToHom]
    simp only [mat_comp, Matrix.mul_assoc]
  unfold BalObj.bflat
  rw [hmat, bimChart_conjTranspose]
  unfold bimChart
  simp only [Matrix.mul_assoc]

/-- A reading is fixed by the projection of its target codes. -/
theorem fProgram_mul_bimRead (hz : 𝟙 z = 0) {Y Z : Word (Bool ⊕ κ)} (g : real (gl R D) Y ⟶ real (gl R D) Z) :
    fmul (bimSz G R D hz (gcodes (bimE G R D z) Z)) (bimSz G R D hz (gcodes (bimE G R D z) Z))
      (bimSz G R D hz (gcodes (bimE G R D z) Y)) ((bimBal G R D hz).flatCat.fP (gcodes (bimE G R D z) Z))
      (bimRead G hz g) = bimRead G hz g :=
  (fmul_congr' (sz_bim G R D hz Z).symm (sz_bim G R D hz Z).symm (sz_bim G R D hz Y).symm
    (congrArg (bimBal G R D hz).flatCat.fP (ol_bim G R D hz Z).symm) rfl).trans
    ((bimBal G R D hz).flatCat.read_mul_id ((bimΦ G R D z).map g))

/-- **A reading between words with given codes is a reading between any two words with these codes.** -/
theorem exists_bimRead_of_cornerRd (hz : 𝟙 z = 0) {X₀ Y₀ : Word (Bool ⊕ κ)} {M : FM}
    (hM : CornerRd G R D hz (gcodes (bimE G R D z) X₀) (gcodes (bimE G R D z) Y₀) M) :
    ∃ f : real (gl R D) X₀ ⟶ real (gl R D) Y₀, bimRead G hz f = M := by
  obtain ⟨X, Y, f, hX, hY, rfl⟩ := hM
  obtain ⟨e₁, he₁⟩ := exists_coh_read G R D hz (X := X₀) (Y := X) hX.symm
  obtain ⟨e₂, he₂⟩ := exists_coh_read G R D hz (X := Y) (Y := Y₀) hY
  refine ⟨e₁ ≫ f ≫ e₂, ?_⟩
  have h2 : bimRead G hz (f ≫ e₂) = bimRead G hz f := by
    rw [bimRead_comp, he₂, ← hY]
    exact fProgram_mul_bimRead G R D z hz f
  rw [bimRead_comp, h2, he₁, ← hX, ← hY]
  exact bimRead_mul_fP G R D hz f

/-- **The reading of a map is its realized matrix in the charts of the words**, numbered row-major. -/
theorem bimRead_eq_chart (hz : 𝟙 z = 0) {X Y : Word (Bool ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) :
    bimRead G hz f = matE ((bimBal G R D hz).bnum (bimP G R D z Y).word)
      ((bimBal G R D hz).bnum (bimP G R D z X).word)
      (bimChart G R D z Y ⬝ mat (G.map f) ⬝ (bimChart G R D z X)ᴴ) :=
  congrArg (matE ((bimBal G R D hz).bnum (bimP G R D z Y).word)
    ((bimBal G R D hz).bnum (bimP G R D z X).word)) (bflat_bimΦ G R D z f)

end Corner

/-! ### Charts of ranges and of envelopes -/

section Steps

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **The chart step of the ranges**: the realized map of a map of ranges, cut by the inclusions of the
two realized ranges, is the realization of the underlying map. -/
theorem rmap_chart {α β : Type*} [Fintype α] [Fintype β] {P Q : TargetRanges d} (f : P ⟶ Q)
    (κP : Matrix (G.obj P.obj.X).bim.ι α ℂ) (κQ : Matrix (G.obj Q.obj.X).bim.ι β ℂ) :
    (mat (adj (G.rι Q)) ⬝ κQ)ᴴ ⬝ mat (G.rmap f) ⬝ (mat (adj (G.rι P)) ⬝ κP) =
      κQᴴ ⬝ mat (G.map f.hom.f) ⬝ κP := by
  have hP : mat (G.rι P) ⬝ mat (adj (G.rι P)) = mat (G.rq P) := by
    rw [← mat_comp, G.rι_range]
  have hQ : (mat (adj (G.rι Q)))ᴴ ⬝ mat (adj (G.rι Q)) = mat (G.rq Q) := by
    rw [← mat_adj, BimWordRealization.adj_adj, ← mat_comp, G.rι_range]
  have hf : mat (G.rq Q) ⬝ mat (G.map f.hom.f) ⬝ mat (G.rq P) = mat (G.map f.hom.f) := by
    rw [← mat_comp, ← mat_comp, G.rq_map]
  have hr : mat (G.rmap f) = mat (adj (G.rι Q)) ⬝ mat (G.map f.hom.f) ⬝ mat (G.rι P) := by
    unfold BimFunctor.rmap
    simp only [mat_comp, Matrix.mul_assoc]
  rw [hr, conjTranspose_mul]
  calc κQᴴ ⬝ (mat (adj (G.rι Q)))ᴴ ⬝ (mat (adj (G.rι Q)) ⬝ mat (G.map f.hom.f) ⬝ mat (G.rι P)) ⬝
        (mat (adj (G.rι P)) ⬝ κP)
      = κQᴴ ⬝ (((mat (adj (G.rι Q)))ᴴ ⬝ mat (adj (G.rι Q))) ⬝ mat (G.map f.hom.f) ⬝
          (mat (G.rι P) ⬝ mat (adj (G.rι P)))) ⬝ κP := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hP, hQ, hf]

/-- **The chart step of the envelope**: the block of the realized map between the inclusions of two
summands is the realization of the entry. -/
theorem envelope_chart {X Y : Mat_ C} (f : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    (mat (inclOf (G.summ Y) j))ᴴ ⬝ mat (G.envelope.map f) ⬝ mat (inclOf (G.summ X) i) =
      mat (G.map (f i j)) :=
  calc (mat (inclOf (G.summ Y) j))ᴴ ⬝ mat (G.envelope.map f) ⬝ mat (inclOf (G.summ X) i)
      = mat (inclOf (G.summ X) i ≫ G.envelope.map f ≫ adj (inclOf (G.summ Y) j)) := rfl
    _ = mat (G.map (f i j)) := congrArg mat (G.envelope_block f i j)

end Steps

section Sandwich

/-- **Two isometric charts on both sides cancel** in a sandwich. -/
theorem sandwich_iso {a b c e a' b' c' e' : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype a']
    [Fintype b'] [Fintype c'] [DecidableEq b] [DecidableEq b']
    (Ωm : Matrix a b ℂ) (Um : Matrix b c ℂ) (κm : Matrix c e ℂ) (M : Matrix b b' ℂ)
    (Ωn : Matrix a' b' ℂ) (Un : Matrix b' c' ℂ) (κn : Matrix c' e' ℂ)
    (hm : Ωmᴴ ⬝ Ωm = 1) (hn : Ωnᴴ ⬝ Ωn = 1) :
    (Ωm ⬝ Um ⬝ κm)ᴴ ⬝ (Ωm ⬝ M ⬝ Ωnᴴ) ⬝ (Ωn ⬝ Un ⬝ κn) = κmᴴ ⬝ (Umᴴ ⬝ M ⬝ Un) ⬝ κn := by
  calc (Ωm ⬝ Um ⬝ κm)ᴴ ⬝ (Ωm ⬝ M ⬝ Ωnᴴ) ⬝ (Ωn ⬝ Un ⬝ κn)
      = κmᴴ ⬝ (Umᴴ ⬝ ((Ωmᴴ ⬝ Ωm) ⬝ M ⬝ (Ωnᴴ ⬝ Ωn)) ⬝ Un) ⬝ κn := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hm, hn, Matrix.one_mul, Matrix.mul_one]

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear ℂ E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] {e : MonoidalDagger E}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor e F)

/-- **A realized map read through charts that compose isometric charts with realized maps**: the
realized maps on both sides are absorbed into the map. -/
theorem chart_sandwich {Xm Xn Pm Pn : E} (wm : Pm ⟶ Xm) (wn : Pn ⟶ Xn) (f : Xn ⟶ Xm)
    {a a' c c' : Type*} [Fintype a] [Fintype a'] [Fintype c] [Fintype c']
    (Ωm : Matrix a (G.obj Xm).bim.ι ℂ) (Ωn : Matrix a' (G.obj Xn).bim.ι ℂ)
    (hm : Ωmᴴ ⬝ Ωm = 1) (hn : Ωnᴴ ⬝ Ωn = 1)
    (κm : Matrix (G.obj Pm).bim.ι c ℂ) (κn : Matrix (G.obj Pn).bim.ι c' ℂ) :
    (Ωm ⬝ mat (G.map wm) ⬝ κm)ᴴ ⬝ (Ωm ⬝ mat (G.map f) ⬝ Ωnᴴ) ⬝ (Ωn ⬝ mat (G.map wn) ⬝ κn) =
      κmᴴ ⬝ mat (G.map (wn ≫ f ≫ e.adjoint wm)) ⬝ κn := by
  rw [sandwich_iso _ _ _ _ _ _ _ hm hn, G.map_comp, G.map_comp, G.map_adjoint, mat_comp, mat_comp, mat_adj]

/-- **The read at a point through the charts**: a sandwich of `B` between two charts read by `H₂` and `Hₙ` is the
read of the map `Y` of the charts. -/
theorem sandwich_read {p q b₂ bₙ c₂ cₙ r t : Type*} [Fintype q] [Fintype b₂] [Fintype bₙ] [Fintype c₂]
    [Fintype cₙ] [Fintype r] (s : ℂ) (E₂ : Matrix p q ℂ) (H₂ : Matrix q b₂ ℂ) (W₂ : Matrix c₂ b₂ ℂ)
    (B : Matrix c₂ cₙ ℂ) (Wₙ : Matrix cₙ bₙ ℂ) (Hₙ : Matrix bₙ r ℂ) (Eₙ : Matrix t r ℂ)
    {Y : Matrix b₂ bₙ ℂ} (h : W₂ᴴ ⬝ B ⬝ Wₙ = Y) :
    (s • (E₂ ⬝ H₂ ⬝ W₂ᴴ)) ⬝ B ⬝ (Wₙ ⬝ Hₙ ⬝ Eₙᴴ) = s • (E₂ ⬝ (H₂ ⬝ Y ⬝ Hₙ) ⬝ Eₙᴴ) := by
  rw [← h]
  simp only [Matrix.smul_mul, Matrix.mul_assoc]

/-- A row selection and a column around a sandwich. -/
theorem mul_sandwich_assoc {p q b c t s : Type*} [Fintype q] [Fintype b] [Fintype c] [Fintype t]
    (J : Matrix p q ℂ) (D : Matrix q b ℂ) (B : Matrix b c ℂ) (E : Matrix c t ℂ) (v : Matrix t s ℂ)
    {C : Matrix q t ℂ} (h : D ⬝ B ⬝ E = C) : (J ⬝ D) ⬝ B ⬝ (E ⬝ v) = J ⬝ C ⬝ v := by
  rw [← h]
  simp only [Matrix.mul_assoc]

/-- **Three flat matrices of matrices in chosen numberings multiply as the matrices.** -/
theorem fmul_matE_three {γ₁ β₂ βₙ γ₂ : Type*} [Fintype γ₁] [Fintype β₂] [Fintype βₙ] [Fintype γ₂]
    [DecidableEq γ₁] [DecidableEq β₂] [DecidableEq βₙ] [DecidableEq γ₂] {r n₂ nₙ c : ℕ}
    (e₁ : γ₁ ≃ Fin r) (b₂ : β₂ ≃ Fin n₂) (bₙ : βₙ ≃ Fin nₙ) (e₂ : γ₂ ≃ Fin c)
    (X : Matrix γ₁ β₂ ℂ) (Y : Matrix β₂ βₙ ℂ) (Z : Matrix βₙ γ₂ ℂ) :
    fmul r n₂ c (matE e₁ b₂ X) (fmul n₂ nₙ c (matE b₂ bₙ Y) (matE bₙ e₂ Z)) = matE e₁ e₂ (X ⬝ Y ⬝ Z) := by
  rw [← matE_mul b₂ bₙ e₂ Y Z, ← matE_mul e₁ b₂ e₂ X (Y * Z), Matrix.mul_assoc]

end Sandwich

section CornerRead

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) (z : C)

/-- **A flat reading between two words, multiplied by flat matrices on both sides**, is the flat matrix of the
product with the realized matrix of a map between the words in their charts (Lemma 43.3). -/
theorem fmul_read_chart (hz : 𝟙 z = 0) {X Y : Word (Bool ⊕ κ)} {M : FM}
    (hM : CornerRd G R D hz (gcodes (bimE G R D z) X) (gcodes (bimE G R D z) Y) M)
    {γ₁ γ₂ : Type} [Fintype γ₁] [Fintype γ₂] [DecidableEq γ₁] [DecidableEq γ₂] {r c : ℕ}
    (e₁ : γ₁ ≃ Fin r) (e₂ : γ₂ ≃ Fin c)
    (P : Matrix γ₁ (BalObj.balIx (bimA G R D z) (bimP G R D z Y).word) ℂ)
    (Q : Matrix (BalObj.balIx (bimA G R D z) (bimP G R D z X).word) γ₂ ℂ) :
    ∃ f : real (gl R D) X ⟶ real (gl R D) Y,
      fmul r (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z Y).word)) c
        (matE e₁ ((bimBal G R D hz).bnum (bimP G R D z Y).word) P)
        (fmul (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z Y).word))
          (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z X).word)) c M
          (matE ((bimBal G R D hz).bnum (bimP G R D z X).word) e₂ Q)) =
      matE e₁ e₂ (P ⬝ (bimChart G R D z Y ⬝ mat (G.map f) ⬝ (bimChart G R D z X)ᴴ) ⬝ Q) := by
  obtain ⟨f, rfl⟩ := exists_bimRead_of_cornerRd G R D z hz hM
  exact ⟨f, (congrArg (fun A => fmul r (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z Y).word)) c
    (matE e₁ ((bimBal G R D hz).bnum (bimP G R D z Y).word) P)
    (fmul (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z Y).word))
      (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z X).word)) c A
      (matE ((bimBal G R D hz).bnum (bimP G R D z X).word) e₂ Q))) (bimRead_eq_chart G R D z hz f)).trans
    (fmul_matE_three _ _ _ _ _ _ _)⟩

end CornerRead

section CornerStep

open SymPlGH.Evaluation.Odd.Fine

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData A V} {hp : V * Vᴴ ∈ A} {F : RefFrobenius A}
  (G : BimFunctor d F) {o : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d o)]
  (Fo : RefFrobenius (cornerAlg hV)) (hl : CornerLink G o hp)

/-- The range of the target under a range of the corner. -/
abbrev cornerUnder (P : TargetRanges (Corner.dagger (d := d) (o := o))) : TargetRanges d := P.obj.X.obj

/-- The underlying map of ranges of the target of a map of ranges of the corner. -/
abbrev cornerUnderHom {P Q : TargetRanges (Corner.dagger (d := d) (o := o))} (f : P ⟶ Q) :
    cornerUnder P ⟶ cornerUnder Q :=
  f.hom.f.hom

variable {ι : TargetRanges d → Type*} {α : ∀ P, ι P → Type*} [∀ P i, Fintype (α P i)]

/-- **The chart of a range of the corner**: the inclusion of its realized range followed by a chart `κ` of
the underlying range. -/
def cornerChartOf (κ : ∀ (P : TargetRanges d) (i : ι P), Matrix (G.robj P).bim.ι (α P i) ℂ)
    (P : TargetRanges (Corner.dagger (d := d) (o := o))) (i : ι (cornerUnder P)) :
    Matrix ((cornerFunctor Fo hl).robj P).bim.ι (α (cornerUnder P) i) ℂ :=
  mat (adj ((cornerFunctor Fo hl).rι P)) ⬝ κ (cornerUnder P) i

/-- **The chart step of the corner**: for charts `κ` of the ranges of the target in which the compressed
realized maps are given by `M`, the realized map of a map of ranges of the corner, read in the charts of the
corner, is given by `M` at the underlying map. -/
theorem cornerChartOf_map (κ : ∀ (P : TargetRanges d) (i : ι P), Matrix (G.robj P).bim.ι (α P i) ℂ)
    (M : ∀ {P Q : TargetRanges d}, (P ⟶ Q) → ∀ (i : ι P) (j : ι Q), Matrix (α Q j) (α P i) ℂ)
    (hκ : ∀ {P Q : TargetRanges d} (g : P ⟶ Q) (i : ι P) (j : ι Q),
      (κ Q j)ᴴ ⬝ mat (G.rmap g) ⬝ κ P i = M g i j)
    {P Q : TargetRanges (Corner.dagger (d := d) (o := o))} (f : P ⟶ Q) (i : ι (cornerUnder P))
    (j : ι (cornerUnder Q)) :
    (cornerChartOf G Fo hl κ Q j)ᴴ ⬝ mat ((cornerFunctor Fo hl).ranges.map f) ⬝ cornerChartOf G Fo hl κ P i =
      M (cornerUnderHom f) i j :=
  (rmap_chart (cornerFunctor Fo hl) f (κ (cornerUnder P) i) (κ (cornerUnder Q) j)).trans
    (hκ (cornerUnderHom f) i j)

end CornerStep

end SymPlGH.Decision.Compile.Bal
