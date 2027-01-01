module

public import SymPlGH.Evaluation.Frames.FrameRouteMaps
public import SymPlGH.Evaluation.Frames.FrameTowerGen
public import SymPlGH.Decision.Compile.Bal.OrdPal.FrameLeaves

/-!
# The generators of the words in a range of the corner from generated maps passing the cut crossing

Section 43 (every generated map `f` has free image `1_{K'} ⊗ f`).

A matrix between two words is carried to equal words by the coordinates of the equalities (`castWordMat`); this keeps
it generated (`castWordMat_mem`) and passing the cut crossing (`castWordMat_cut`), and keeps its flat matrix in the
numbers carried along (`matE_castWordMat`).

At the detector `Z` of the frame ambient, when the code lies below `P`, a generated matrix passing the crossing of the
pair cut by `P`, between the words of the summands of two objects with one summand each and the identity projection,
is the entry `1 ⊗ f` of an arrow between them satisfying the naturality equation for `Z`
(`exists_cutSingle`). For general detectors
this is the hypothesis `CutNatural` on the maps of the component, which holds at `Z` (`cutNatural_zXs`).

In a corner of the component, the words in a range `L` over one summand with the identity projection under it have
the identity projection under them (`tcUnder_real_p`). Under `CutNatural`, a generated matrix passing the cut crossing
between the summands under two ranges of the corner is the entry of a map of the component; when the projections are
realized as left multiplication by the projection of the link, the lift of this map to the corner intertwines the
encoders at the unit of the frame, and so does its adjoint (`exists_cutLift`). On the words `L^n` and `L^m` its
generator is read on the encodings of the replicated code of the letter as the flat matrix of the generated matrix in
the row-major numbers of the letter, and so is its adjoint (`frame_genRead`, Rows (I)): the read-back of generators
(`bimRead_encV_towerGen`) holds with the summands under the words unfolded (`towerWordSum_unfold`,
`bimRead_encV_towerGen_sum`, `bimRead_encV_towerGen_sum_adj`), and the numbers of the coordinates of the words in `L`
are the row-major numbers of the right-nested powers (`matE_towerWordNum_cast`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open CategoryTheory MonoidalCategory Matrix Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope
open SymPlGH.CompactOpening SymPlGH.ComplexDagger OrderedCoordinateMatrix
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.FrameCat SymPlGH.Evaluation.Structural
open scoped Matrix Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

section Cast

/-- **A matrix of words carried to equal words.** -/
def castWordMat {dim : Unit → ℕ} {V V' W W' : Word Unit} (hV : V = V') (hW : W = W') (f : Word.Mat dim V W) :
    Word.Mat dim V' W' :=
  ofEquiv (eqIdx dim hW) * f * ofEquiv (eqIdx dim hV).symm

/-- Casting a word matrix along reflexivity does nothing. -/
theorem castWordMat_rfl {dim : Unit → ℕ} {V W : Word Unit} (f : Word.Mat dim V W) :
    castWordMat (rfl : V = V) (rfl : W = W) f = f := by
  unfold castWordMat
  rw [show eqIdx dim (rfl : W = W) = Equiv.refl _ from rfl, show (eqIdx dim (rfl : V = V)).symm = Equiv.refl _ from rfl,
    ofEquiv_refl, ofEquiv_refl, Matrix.one_mul, Matrix.mul_one]

/-- Casting a word matrix keeps it in the span of the alphabet. -/
theorem castWordMat_mem (F : Alphabet Unit) {V V' W W' : Word Unit} (hV : V = V') (hW : W = W')
    {f : Word.Mat F.dim V W} (hf : f ∈ F.homSpan V W) : castWordMat hV hW f ∈ F.homSpan V' W' := by
  subst hV hW
  rw [castWordMat_rfl]
  exact hf

/-- The flat matrix of a matrix carried to equal words, in numbers carried along. -/
theorem matE_castWordMat {dim : Unit → ℕ} {qA : ℕ} (e : Fin (dim ()) ≃ Fin qA) {V V' W W' : Word Unit}
    (hV : V = V') (hW : W = W') (f : Word.Mat dim V W) {r c : ℕ} (NV : Word.Index dim V' ≃ Fin c)
    (NW : Word.Index dim W' ≃ Fin r) (hNV : ∀ x, (NV x : ℕ) = treeNum e V ((eqIdx dim hV).symm x))
    (hNW : ∀ y, (NW y : ℕ) = treeNum e W ((eqIdx dim hW).symm y)) :
    matE NW NV (castWordMat hV hW f) = matE (treeNum e W) (treeNum e V) f := by
  subst hV hW
  rw [castWordMat_rfl]
  exact (matE_congr_left NW (treeNum e W) NV f hNW).trans (matE_congr_right (treeNum e W) NV (treeNum e V) f hNV)

/-- Casting a word matrix keeps its cut crossing identity. -/
theorem castWordMat_cut {U : FrameCat.Input} {P : Word.Mat U.F₁.dim pair pair} {V V' W W' : Word Unit}
    (hV : V = V') (hW : W = W') {f : Word.Mat U.F₁.dim V W}
    (hcut : U.Φ.passage.c pair W ⬝ (P ⊗ₖ f) =
      (f ⊗ₖ (1 : Word.Mat U.F₁.dim pair pair)) ⬝ U.Φ.passage.c pair V ⬝ (P ⊗ₖ (1 : Word.Mat U.F₁.dim V V))) :
    U.Φ.passage.c pair W' ⬝ (P ⊗ₖ castWordMat hV hW f) =
      (castWordMat hV hW f ⊗ₖ (1 : Word.Mat U.F₁.dim pair pair)) ⬝ U.Φ.passage.c pair V' ⬝
        (P ⊗ₖ (1 : Word.Mat U.F₁.dim V' V')) := by
  subst hV hW
  rw [castWordMat_rfl]
  exact hcut

end Cast

section Single

variable {U : FrameCat.Input} {P : Word.Mat U.F₁.dim pair pair} (hP : P ∈ U.F₁.homSpan pair pair) (hPP : P ⬝ P = P)
  (hPs : Pᴴ = P)

/-- **An arrow of the frame ambient from a generated matrix passing the crossing of the pair cut by `P`**, between
objects with one summand each and the identity projection whose summands carry the words of the matrix: it satisfies
(8.2.1) for `Z`, and its entry is the opening of the matrix. -/
theorem exists_cutSingle (hK : P ⬝ U.Kin.code = U.Kin.code) {A B : Ambient U pair} (hA : A.obj.obj.p = 𝟙 _)
    (hB : B.obj.obj.p = 𝟙 _) [Subsingleton A.obj.obj.X.ι] [Subsingleton B.obj.obj.X.ι] (i₀ : A.obj.obj.X.ι)
    (j₀ : B.obj.obj.X.ι) {V W : Word Unit} (hV : word (A.obj.obj.X.X i₀) = V) (hW : word (B.obj.obj.X.X j₀) = W)
    {f : Word.Mat U.F₁.dim V W} (hf : f ∈ U.alph.homSpan V W)
    (hcut : U.Φ.passage.c pair W ⬝ (P ⊗ₖ f) =
      (f ⊗ₖ (1 : Word.Mat U.F₁.dim pair pair)) ⬝ U.Φ.passage.c pair V ⬝ (P ⊗ₖ (1 : Word.Mat U.F₁.dim V V))) :
    ∃ g : A ⟶ B, (zDetector hP hPP hPs).Natural g ∧
      U.B.frameMat U.D U.m U.hD ((natRangeUnd g) i₀ j₀).hom =
        (1 : Matrix (Fin U.N) (Fin U.N) ℂ) ⊗ₖ castWordMat hV.symm hW.symm f := by
  have hf' := castWordMat_mem U.alph hV.symm hW.symm hf
  have hcut' := castWordMat_cut hV.symm hW.symm hcut
  refine ⟨natRangeRoute hA hB (singleEquiv i₀ j₀) (singleEntry (A := A.obj.obj.X) (B := B.obj.obj.X) i₀ j₀
      (codeHom hf' (passCode_of_cut hK hcut'))),
    zDetector_natural_single hP hPP hPs hA hB i₀ j₀ (h := codeHom hf' (passCode_of_cut hK hcut'))
      (realization_codeHom hf' (passCode_of_cut hK hcut')) hcut', ?_⟩
  exact (congrArg (fun k : A.obj.obj.X.X i₀ ⟶ B.obj.obj.X.X j₀ => U.B.frameMat U.D U.m U.hD k.hom)
    (route_single_apply i₀ j₀ (codeHom hf' (passCode_of_cut hK hcut')))).trans
      (realization_codeHom hf' (passCode_of_cut hK hcut'))

end Single

section CutNat

variable {U : FrameCat.Input} {S : Word Unit} {Ξ : Type}

/-- **Generated matrices passing the cut crossing are entries of maps of the component** (for
Theorem 43.9): every generated
matrix passing the crossing of `S` cut by `P`, between the words of the summands of two objects of the component with
one summand each and the identity projection, is the entry of a map of the component between them, carried to the
words of the summands. -/
structure CutNatural (Xs : Ξ → DetectorPassage (natRangeDagger (envDetector U S))) (gens : Set (NaturalCat Xs))
    (P : Word.Mat U.F₁.dim S S) : Prop where
  /-- The map of the component with a given opened entry. -/
  lift : ∀ {A B : NaturalComponent Xs gens}, A.obj.obj.obj.obj.p = 𝟙 _ → B.obj.obj.obj.obj.p = 𝟙 _ →
    ∀ [Subsingleton A.obj.obj.obj.obj.X.ι] [Subsingleton B.obj.obj.obj.obj.X.ι] (i₀ : A.obj.obj.obj.obj.X.ι)
      (j₀ : B.obj.obj.obj.obj.X.ι) {V W : Word Unit} (hV : word (A.obj.obj.obj.obj.X.X i₀) = V)
      (hW : word (B.obj.obj.obj.obj.X.X j₀) = W) {f : Word.Mat U.F₁.dim V W}, f ∈ U.alph.homSpan V W →
      U.Φ.passage.c S W ⬝ (P ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S V ⬝ (P ⊗ₖ (1 : Word.Mat U.F₁.dim V V)) →
      ∃ φ : A ⟶ B, U.B.frameMat U.D U.m U.hD ((natRangeUnd φ.hom.hom) i₀ j₀).hom =
        (1 : Matrix (Fin U.N) (Fin U.N) ℂ) ⊗ₖ castWordMat hV.symm hW.symm f

end CutNat

section CutNatZ

variable {U : FrameCat.Input} {P : Word.Mat U.F₁.dim pair pair} (hP : P ∈ U.F₁.homSpan pair pair) (hPP : P ⬝ P = P)
  (hPs : Pᴴ = P)

/-- **At the detector `Z` of the frame ambient, generated matrices passing the cut crossing are entries of maps of the
component** when the code lies below `P` (`exists_cutSingle`). -/
theorem cutNatural_zXs (hK : P ⬝ U.Kin.code = U.Kin.code) (gens : Set (NaturalCat (zXs hP hPP hPs))) :
    CutNatural (zXs hP hPP hPs) gens P :=
  ⟨fun hA hB _ _ i₀ j₀ _ _ hV hW _ hf hcut =>
    (exists_cutSingle hP hPP hPs hK hA hB i₀ j₀ hV hW hf hcut).elim fun g hg =>
      ⟨ObjectProperty.homMk ⟨g, fun _ => hg.1⟩, hg.2⟩⟩

end CutNatZ

section TowerUnit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {Z : DetectorPassage (Envelope.monoidalDagger d)}
  {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger Z)} {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]

/-- **The projections of the ranges of the envelope under the words in a range of the corner are identities** when
the projection of the range under the range is. -/
theorem tcUnder_real_p (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))
    (hLB : (tcUnder (cornerUnder L)).obj.p = 𝟙 _) {Λ : Type} :
    ∀ W : Word Λ, (tcUnder (cornerUnder (real (fun _ : Λ => L) W))).obj.p = 𝟙 _ := by
  intro W
  induction W with
  | empty => rfl
  | letter _ => exact hLB
  | tensor W₁ W₂ h₁ h₂ =>
    exact (congrArg₂ (· ⊗ₘ ·) h₁ h₂).trans (MonoidalCategory.id_tensorHom_id _ _)

/-- The summand under the word `L^n`, unfolded. -/
theorem towerWordSum_unfold (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))
    (idxL : (towerSum Xs gens o L).ι) {κ : Type} (ℓ : Bool ⊕ κ) (n : ℕ) :
    towerWordSum Xs gens o L idxL ℓ n =
      (towerSum Xs gens o (real (fun _ : Bool ⊕ κ => L) (lwA ℓ n))).X
        (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA ℓ n)) :=
  rfl

end TowerUnit

section TowerGlue

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Xr : Type} [Fintype Xr] [DecidableEq Xr] {A : StarSubalgebra ℂ (Matrix Xr Xr ℂ)} {F : RefFrobenius A}
  (G : BimFunctor d F) {Z : DetectorPassage (Envelope.monoidalDagger d)}
  {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger Z)} {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  {r : ℕ} {V : Matrix Xr (Fin r) ℂ} {hV : CornerData A V} {hp : V * Vᴴ ∈ A} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR G Z Xs gens) o hp)
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
  (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) {iA : κ} (w : L ⟶ Rm iA)

section Read

variable {β : C → Type} [∀ X, Fintype (β X)] [∀ X, DecidableEq (β X)]
  (eβ : ∀ X Y : C, β (X ⊗ Y) ≃ β X × β Y) (e0 : Unit ≃ β (𝟙_ C)) {q : ℕ}
  (e1 : β (towerWordSum Xs gens o L idxL (.inr iA) 1) ≃ Fin q)

/-- **The read-back of a generator** (`bimRead_encV_towerGen`) with the realized entry and the matrix stated on the
summands under the words in `L`. -/
theorem bimRead_encV_towerGen_sum (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ)
    (henc : ∀ X Y : C, mat (G.μ X Y).hom ⬝ (bc (G.obj X) (G.obj Y)).Eᴴ ⬝ (enc X ⊗ₖ enc Y) =
      (enc (X ⊗ Y)).submatrix id (eβ X Y).symm)
    (henc0 : mat G.ε.hom ⬝ refOne F = (enc (𝟙_ C)).submatrix id e0)
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0)
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    [Subsingleton (towerSum Xs gens o L).ι] {n m : ℕ}
    (ℓ : real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n) ⟶ real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))
    {M : Matrix (β ((towerSum Xs gens o (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))).X
        (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m))))
      (β ((towerSum Xs gens o (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n))).X
        (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n)))) ℂ}
    (hM : towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)) ⬝
        mat (G.map (towerHom (Xs := Xs) (gens := gens) (o := o) ℓ
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)))) ⬝
        enc ((towerSum Xs gens o (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n))).X
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n))) =
      towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)) ⬝
        enc ((towerSum Xs gens o (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))).X
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m))) ⬝ M) :
    fmul (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
          (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m)).word))
        (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
          (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n)).word))
        (repSz q n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
        (bimRead (cornerFunctor Fo hl).ranges hz (towerGen L D w ℓ))
        (encV (cornerFunctor Fo hl).ranges Rm D hz (fun _ => towerWordJ G Fo hl L idxL D w eβ e0 e1 enc hz)
          (fun _ => q) (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))) =
      fmul (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
          (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m)).word))
        (repSz q m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
        (repSz q n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
        (encV (cornerFunctor Fo hl).ranges Rm D hz (fun _ => towerWordJ G Fo hl L idxL D w eβ e0 e1 enc hz)
          (fun _ => q) (List.replicate m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))
        (matE (towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 m)
          (towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 n) M) :=
  bimRead_encV_towerGen G Fo hl L idxL D w eβ e0 e1 enc henc henc0 hz hw ℓ hM

/-- **The read-back of the adjoint of a generator** (`bimRead_encV_towerGen_adj`) with the realized entry and the
matrix stated on the summands under the words in `L`. -/
theorem bimRead_encV_towerGen_sum_adj (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ)
    (henc : ∀ X Y : C, mat (G.μ X Y).hom ⬝ (bc (G.obj X) (G.obj Y)).Eᴴ ⬝ (enc X ⊗ₖ enc Y) =
      (enc (X ⊗ Y)).submatrix id (eβ X Y).symm)
    (henc0 : mat G.ε.hom ⬝ refOne F = (enc (𝟙_ C)).submatrix id e0)
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0)
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    [Subsingleton (towerSum Xs gens o L).ι] {n m : ℕ}
    (ℓ : real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n) ⟶ real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))
    {M : Matrix (β ((towerSum Xs gens o (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))).X
        (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m))))
      (β ((towerSum Xs gens o (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n))).X
        (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n)))) ℂ}
    (hM : towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n)) ⬝
        (mat (G.map (towerHom (Xs := Xs) (gens := gens) (o := o) ℓ
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)))))ᴴ ⬝
        enc ((towerSum Xs gens o (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))).X
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m))) =
      towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n)) ⬝
        enc ((towerSum Xs gens o (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n))).X
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n))) ⬝ Mᴴ) :
    fmul (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
          (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n)).word))
        (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
          (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m)).word))
        (repSz q m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
        (fadj (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
            (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m)).word))
          (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
            (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n)).word))
          (bimRead (cornerFunctor Fo hl).ranges hz (towerGen L D w ℓ)))
        (encV (cornerFunctor Fo hl).ranges Rm D hz (fun _ => towerWordJ G Fo hl L idxL D w eβ e0 e1 enc hz)
          (fun _ => q) (List.replicate m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))) =
      fmul (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
          (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n)).word))
        (repSz q n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
        (repSz q m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
        (encV (cornerFunctor Fo hl).ranges Rm D hz (fun _ => towerWordJ G Fo hl L idxL D w eβ e0 e1 enc hz)
          (fun _ => q) (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))
        (fadj (repSz q m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
          (repSz q n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
          (matE (towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 m)
            (towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 n) M)) :=
  bimRead_encV_towerGen_adj G Fo hl L idxL D w eβ e0 e1 enc henc henc0 hz hw ℓ hM

end Read

/-- **The numbers of the coordinates of the words in `L` are row-major numbers of right-nested powers** in flat
matrices: for a word function sending the summand under `L^k` to the right-nested power of the letter, along which
the numbers `towerWordNum` are the row-major numbers, a matrix between right-nested powers carried to the summands
under `L^n` and `L^m` has the same flat matrix in both numberings. -/
theorem matE_towerWordNum_cast {dim : Unit → ℕ} (wd : C → Word Unit)
    (eβ : ∀ X Y : C, Word.Index dim (wd (X ⊗ Y)) ≃ Word.Index dim (wd X) × Word.Index dim (wd Y))
    (e0 : Unit ≃ Word.Index dim (wd (𝟙_ C))) {q : ℕ}
    (e1 : Word.Index dim (wd (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin q) (c : ℕ) {qA : ℕ}
    (e : Fin (dim ()) ≃ Fin qA)
    (hw : ∀ k, wd (towerWordSum Xs gens o L idxL (.inr iA) k) = canonL (List.replicate k ()))
    (hcanon : ∀ k (x : Word.Index dim (wd (towerWordSum Xs gens o L idxL (.inr iA) k))),
      (towerWordNum (β := fun X => Word.Index dim (wd X)) L idxL eβ e0 c e1 k x : ℕ) =
        treeNum e (canonL (List.replicate k ())) (eqIdx dim (hw k) x))
    {n m : ℕ} (f : Word.Mat dim (canonL (List.replicate n ())) (canonL (List.replicate m ()))) :
    matE (towerWordNum (β := fun X => Word.Index dim (wd X)) L idxL eβ e0 c e1 m)
        (towerWordNum (β := fun X => Word.Index dim (wd X)) L idxL eβ e0 c e1 n)
        (castWordMat (V' := wd ((towerSum Xs gens o (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n))).X
            (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n))))
          (W' := wd ((towerSum Xs gens o (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))).X
            (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)))) (hw n).symm (hw m).symm f) =
      matE (treeNum e (canonL (List.replicate m ()))) (treeNum e (canonL (List.replicate n ()))) f :=
  matE_castWordMat e (hw n).symm (hw m).symm f _ _ (hcanon n) (hcanon m)

end TowerGlue

section Tower

variable {U : FrameCat.Input} {S : Word Unit} {Ξ : Type}
  {Xs : Ξ → DetectorPassage (natRangeDagger (envDetector U S))} {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ} {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V}
  {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR (realization U) (envDetector U S) Xs gens) o hp)
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
  (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) {iA : κ} (w : L ⟶ Rm iA)
  {P : Word.Mat U.F₁.dim S S}

/-- **A generated matrix passing the cut crossing between the summands under two ranges of the corner lifts to a map
of the component whose lift to the corner intertwines the encoders at the unit of the frame** (Rows (I), Theorem 43.4):
for ranges over one summand each, with the identity projection under them, whose projections and the projections of
the ranges of `Tc` under them are realized as left multiplication by the projection of the link, the realized entry of
the lift carries the encoder of the source to the encoder of the target times the matrix, in the chart of the target,
and its adjoint carries them back times the adjoint matrix, in the chart of the source. -/
theorem exists_cutLift (hcn : CutNatural Xs gens P)
    {Pc Qc : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
    (hPB : (tcUnder (cornerUnder Pc)).obj.p = 𝟙 _) (hQB : (tcUnder (cornerUnder Qc)).obj.p = 𝟙 _)
    [Subsingleton (towerSum Xs gens o Pc).ι] [Subsingleton (towerSum Xs gens o Qc).ι]
    (hPt : cornerProjT Pc = (cornerUnder Pc).obj.p)
    (hPq : (towerR (realization U) (envDetector U S) Xs gens).map (cornerUnder Pc).obj.p =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder Pc).obj.X) hp hV)
    (hQt : cornerProjT Qc = (cornerUnder Qc).obj.p)
    (hQq : (towerR (realization U) (envDetector U S) Xs gens).map (cornerUnder Qc).obj.p =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder Qc).obj.X) hp hV)
    {i : (towerSum Xs gens o Pc).ι} {j : (towerSum Xs gens o Qc).ι} {Vn Vm : Word Unit}
    (hVn : word ((towerSum Xs gens o Pc).X i) = Vn) (hVm : word ((towerSum Xs gens o Qc).X j) = Vm)
    {f : Word.Mat U.F₁.dim Vn Vm} (hf : f ∈ U.alph.homSpan Vn Vm)
    (hcut : U.Φ.passage.c S Vm ⬝ (P ⊗ₖ f) =
      (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S Vn ⬝ (P ⊗ₖ (1 : Word.Mat U.F₁.dim Vn Vn))) :
    ∃ φ : (cornerUnder Pc).obj.X ⟶ (cornerUnder Qc).obj.X,
      towerChart (realization U) Fo hl Qc j ⬝
          mat ((realization U).map (towerHom (Xs := Xs) (gens := gens) (o := o) (cornerLift φ) i j)) ⬝
          frameEncoder ((towerSum Xs gens o Pc).X i) =
        towerChart (realization U) Fo hl Qc j ⬝ frameEncoder ((towerSum Xs gens o Qc).X j) ⬝
          castWordMat hVn.symm hVm.symm f ∧
      towerChart (realization U) Fo hl Pc i ⬝
          (mat ((realization U).map (towerHom (Xs := Xs) (gens := gens) (o := o) (cornerLift φ) i j)))ᴴ ⬝
          frameEncoder ((towerSum Xs gens o Qc).X j) =
        towerChart (realization U) Fo hl Pc i ⬝ frameEncoder ((towerSum Xs gens o Pc).X i) ⬝
          (castWordMat hVn.symm hVm.symm f)ᴴ := by
  have hPp := (congrArg (towerR (realization U) (envDetector U S) Xs gens).map hPt).trans hPq
  have hQp := (congrArg (towerR (realization U) (envDetector U S) Xs gens).map hQt).trans hQq
  have hx := hcn.lift (A := (cornerUnder Pc).obj.X) (B := (cornerUnder Qc).obj.X) hPB hQB i j hVn hVm hf hcut
  exact hx.elim fun φ hφ =>
    ⟨φ, frame_towerChart_cornerLift Fo hl φ hPp hPq hQq hQp i j hφ,
      frame_towerChart_cornerLift_adj Fo hl φ hPp hPq hQq hQp i j hφ⟩

/-- **The read-back of a generated matrix passing the cut crossing, as a generator of the words in `L`** (Rows (I),
Theorem 43.4): for detectors at which generated matrices passing the crossing of `S` cut by `P` are entries of natural
maps, and a range `L` of the corner over one summand `A` with the identity projection, whose projections along the
words are realized as left multiplication by the projection of the link, a generated matrix `f` between the
right-nested words `A^n` and `A^m` passing the cut crossing is read, through a generator between `L^n` and `L^m`, as
its flat matrix in the row-major numbers of the letter, on the encodings `encV` of the replicated code of the letter;
and so is its adjoint. -/
theorem frame_genRead (hcn : CutNatural Xs gens P)
    [Subsingleton (towerSum Xs gens o L).ι] (hLB : (tcUnder (cornerUnder L)).obj.p = 𝟙 _)
    (hA : word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    (hLp : ∀ W : Word (Bool ⊕ κ), (towerR (realization U) (envDetector U S) Xs gens).map
        (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.p =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj
        (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.X) hp hV)
    (hLq : ∀ W : Word (Bool ⊕ κ),
      cornerProjT (real (fun _ : Bool ⊕ κ => L) W) = (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.p)
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    {q : ℕ} (e1 : Word.Index U.F₁.dim (word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin q)
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0) {n m : ℕ}
    {f : Word.Mat U.F₁.dim (canonL (List.replicate n ())) (canonL (List.replicate m ()))}
    (hf : f ∈ U.alph.homSpan _ _)
    (hcut : U.Φ.passage.c S (canonL (List.replicate m ())) ⬝ (P ⊗ₖ f) =
      (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate n ())) ⬝
        (P ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate n ())) (canonL (List.replicate n ()))))) :
    ∃ g : real (gl Rm D) (lwA (.inr iA) n) ⟶ real (gl Rm D) (lwA (.inr iA) m),
      fmul (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
            (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m)).word))
          (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
            (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n)).word))
          (repSz q n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
          (bimRead (cornerFunctor Fo hl).ranges hz g)
          (encV (cornerFunctor Fo hl).ranges Rm D hz
            (fun _ => towerWordJ (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L
              idxL D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) hz)
            (fun _ => q) (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))) =
        fmul (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
            (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m)).word))
          (repSz q m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
          (repSz q n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
          (encV (cornerFunctor Fo hl).ranges Rm D hz
            (fun _ => towerWordJ (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L
              idxL D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) hz)
            (fun _ => q) (List.replicate m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))
          (matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate m ())))
            (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate n ()))) f) ∧
      fmul (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
            (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n)).word))
          (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
            (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m)).word))
          (repSz q m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
          (fadj (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
              (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m)).word))
            (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
              (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n)).word))
            (bimRead (cornerFunctor Fo hl).ranges hz g))
          (encV (cornerFunctor Fo hl).ranges Rm D hz
            (fun _ => towerWordJ (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L
              idxL D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) hz)
            (fun _ => q) (List.replicate m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))) =
        fmul (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
            (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n)).word))
          (repSz q n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
          (repSz q m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
          (encV (cornerFunctor Fo hl).ranges Rm D hz
            (fun _ => towerWordJ (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L
              idxL D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) hz)
            (fun _ => q) (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))
          (fadj (repSz q m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
            (repSz q n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
            (matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate m ())))
              (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate n ()))) f)) := by
  have hsn := towerSum_real_subsingleton (Xs := Xs) (gens := gens) o L (lwA (.inr iA) n)
  have hsm := towerSum_real_subsingleton (Xs := Xs) (gens := gens) o L (lwA (.inr iA) m)
  have hVn := (congrArg word (towerWordSum_unfold (Xs := Xs) (gens := gens) (o := o) L idxL (.inr iA) n)).symm.trans
    (word_towerWordSum_of_one L idxL hA n)
  have hVm := (congrArg word (towerWordSum_unfold (Xs := Xs) (gens := gens) (o := o) L idxL (.inr iA) m)).symm.trans
    (word_towerWordSum_of_one L idxL hA m)
  have hx := exists_cutLift Fo hl hcn (tcUnder_real_p L hLB (lwA (.inr iA) n))
    (tcUnder_real_p L hLB (lwA (.inr iA) m)) (hLq (lwA (.inr iA) n)) (hLp (lwA (.inr iA) n))
    (hLq (lwA (.inr iA) m)) (hLp (lwA (.inr iA) m)) hVn hVm hf hcut
  have hE := matE_towerWordNum_cast (Xs := Xs) (gens := gens) (o := o) L idxL (iA := iA)
    (FrameCat.word (U := U)) (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1
    (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) ((eqIdx U.F₁.dim hA).symm.trans e1)
    (word_towerWordSum_of_one L idxL hA)
    (towerWordNum_canon L idxL hA e1 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)) f
  exact hx.elim fun φ hφ => ⟨towerGen L D w (cornerLift φ),
    (bimRead_encV_towerGen_sum (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl
      L idxL D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X)
      (fun X Y => frameEncoder_tensor X Y) frameEncoder_unit hz hw (cornerLift φ) hφ.1).trans
      (congrArg (fmul _ _ _ _) hE),
    (bimRead_encV_towerGen_sum_adj (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl
      L idxL D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X)
      (fun X Y => frameEncoder_tensor X Y) frameEncoder_unit hz hw (cornerLift φ) hφ.2).trans
      (congrArg (fun E => fmul _ _ _ _ (fadj _ _ E)) hE)⟩

end Tower

end SymPlGH.Decision.Compile.Bal.OrdPal
