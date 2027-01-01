module

public import SymPlGH.Paper.Section15PiecesT2_1572DualWordOne
public import SymPlGH.Paper.Section15PiecesT2_1572DualTransparent
public import SymPlGH.Paper.Section15PiecesT2_1572Numbers

/-!
# Lemma 15.75 (T2b): the transport along a string at the lifts of words

For words `U`, `U'` of bundles, cuts `e`, `ẽ` reached along a string of pieces, and maps `h`, `h′` of the calculus at
`e` and `ẽ`:

* `entriesOf`: the entries `n` of a map of left modules, `h = ∑ R_{n_{x′x}} ⊗ E_{x′x}`;
* `StrRelW`: the rule along the string, `R_{X′,T}(h ⊗ 1) = (1_T ⊗_𝒩 h′) R_{X,T}` on `e X^♮ ⊗_𝒩 T`;
* `WordChain`: the cuts of `𝒞` reached letter by letter;
* `strW_cons`, `strW_exists`, `strW_fst_zero`, `strW_snd_zero`, `strW_surj`: the rule along `x :: xs` from the rule
  through `x` and along `xs`; every map at `e` has a transport; the transport is unique and determines the map; and,
  when every piece of the string is onto at its cut, every map at `ẽ` is a transport.

Paper: Lemma 15.75 (T2a), (T2b); the proof, *properties* (v).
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-! ### The entries of a map of left modules -/

/-- **The entries of a map of left modules** of `𝒩 ⊗ X̲` to `𝒩 ⊗ X̲′`: `n_{x′x} = h_{x′x} 1`. -/
def entriesOf {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (h : Matrix (Fin k × X') (Fin k × X) ℂ) : X' → X → (Fin k → ℂ) :=
  fun x' x => sliceBlock h x' x *ᵥ (frobRegAlg R).unit

theorem entriesOf_add {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (h h' : Matrix (Fin k × X') (Fin k × X) ℂ) : entriesOf M xfer roots conj keep positive d lxfer hpc R (h + h') = entriesOf M xfer roots conj keep positive d lxfer hpc R h + entriesOf M xfer roots conj keep positive d lxfer hpc R h' := by
  funext x' x
  simp only [entriesOf, Pi.add_apply]
  rw [← Matrix.add_mulVec]
  congr 1

theorem entriesOf_smul {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (c : ℂ)
    (h : Matrix (Fin k × X') (Fin k × X) ℂ) : entriesOf M xfer roots conj keep positive d lxfer hpc R (c • h) = c • entriesOf M xfer roots conj keep positive d lxfer hpc R h := by
  funext x' x
  simp only [entriesOf, Pi.smul_apply]
  rw [show sliceBlock (c • h) x' x = c • sliceBlock h x' x from rfl, Matrix.smul_mulVec]

theorem entriesOf_zero {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] :
    entriesOf M xfer roots conj keep positive d lxfer hpc R (0 : Matrix (Fin k × X') (Fin k × X) ℂ) = 0 := by
  funext x' x i
  simp [entriesOf, sliceBlock, Matrix.mulVec, dotProduct]

/-- A map of left modules is the right multiplication by its entries. -/
theorem eq_rightMulMat_entriesOf {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (h : Matrix (Fin k × X') (Fin k × X) ℂ)
    (hl : ∀ z, h * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X X ℂ)) = (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X' X' ℂ)) * h) :
    h = rightMulMat (frobRegAlg R) (entriesOf M xfer roots conj keep positive d lxfer hpc R h) :=
  eq_rightMulMat_of_leftLinear (frobRegAlg R) (frobRegAlg_mul_unit R) h hl

theorem besideStr_add {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (N : ℕ)
    (n n' : X' → X → (Fin k → ℂ)) :
    besideStr M xfer roots conj keep positive d lxfer hpc R N (n + n') =
      besideStr M xfer roots conj keep positive d lxfer hpc R N n + besideStr M xfer roots conj keep positive d lxfer hpc R N n' := by
  have := besideStr_sub M xfer roots conj keep positive d lxfer hpc R N (n + n') n'
  rw [add_sub_cancel_right] at this
  rw [this, sub_add_cancel]

theorem besideStr_smul {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (N : ℕ) (c : ℂ)
    (n : X' → X → (Fin k → ℂ)) :
    besideStr M xfer roots conj keep positive d lxfer hpc R N (c • n) =
      c • besideStr M xfer roots conj keep positive d lxfer hpc R N n := by
  unfold besideStr
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, numRightString_smul, Matrix.smul_kronecker]

theorem besideStr_zero {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (N : ℕ) :
    besideStr M xfer roots conj keep positive d lxfer hpc R N (0 : X' → X → (Fin k → ℂ)) = 0 := by
  have := besideStr_sub M xfer roots conj keep positive d lxfer hpc R N (0 : X' → X → (Fin k → ℂ)) 0
  rw [sub_self] at this
  rw [this, sub_self]

/-! ### Two forms of the rule along a string for any lift -/

section Generic

variable {X X' : PassDatum M xfer roots conj keep positive d lxfer hpc R}

/-- The rule for the zero map. -/
theorem datumStrRule_zero_left (xs : List (Cs.X pieceSort)) {n : X'.Y → X.Y → (Fin k → ℂ)} {e : Fin k → ℂ}
    (h0 : DatumStrRule M xfer roots conj keep positive d lxfer hpc R X X' xs 0 n e) :
    besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n *
        datumStringPass M xfer roots conj keep positive d lxfer hpc R X xs *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) = 0 := by
  unfold DatumStrRule at h0
  rw [Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul] at h0
  exact h0.symm

/-- **The rule along `x :: xs`** with the rule through `x` read on a map `h₁` of left modules. -/
theorem datumStrRule_cons_of (x : Cs.X pieceSort) (xs : List (Cs.X pieceSort))
    (g h₁ : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ) (n2 : X'.Y → X.Y → (Fin k → ℂ)) {e e' : Fin k → ℂ}
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (he' : RegAlgCentral (frobRegAlg R) e')
    (hl : ∀ z, h₁ * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) = (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * h₁)
    (h1 : datumPiecePass X' x * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) h₁ *
        datumPiecePass X x * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)))
    (h2 : DatumStrRule M xfer roots conj keep positive d lxfer hpc R X X' xs h₁ n2 e') :
    DatumStrRule M xfer roots conj keep positive d lxfer hpc R X X' (x :: xs) g n2 e := by
  have hr := eq_rightMulMat_entriesOf M xfer roots conj keep positive d lxfer hpc R h₁ hl
  rw [hr] at h1 h2
  exact datumStrRule_cons M xfer roots conj keep positive d lxfer hpc R x xs g _ n2 hcut he' h1 h2
    (datumStringPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R X xs)
    (datumStringPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R X' xs)
    (besideStr_leftLinear M xfer roots conj keep positive d lxfer hpc R xs.length n2)

end Generic

/-! ### The rule along a string at the lifts of words -/

/-- **The rule along a string at the lifts of words**: `R_{U′,T}(h ⊗ 1) = (1_T ⊗_𝒩 h′) R_{U,T}` on
`e U^♮ ⊗_𝒩 T`, `h′` read through its entries. -/
def StrRelW (xs : List (Cs.X pieceSort)) (B B' : List (LiftObj M xfer roots conj keep positive d hpc)) (e : Fin k → ℂ)
    (h h' : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ) : Prop :=
  DatumStrRule M xfer roots conj keep positive d lxfer hpc R (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B)
    (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B') xs h (entriesOf M xfer roots conj keep positive d lxfer hpc R h') e

variable {xs : List (Cs.X pieceSort)} {B B' : List (LiftObj M xfer roots conj keep positive d hpc)}

theorem strRelW_add {e : Fin k → ℂ}
    {h₁ h₁' h₂ h₂' : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ}
    (h1 : StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e h₁ h₁')
    (h2 : StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e h₂ h₂') :
    StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e (h₁ + h₂) (h₁' + h₂') := by
  unfold StrRelW DatumStrRule at *
  rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, h1, h2, entriesOf_add, besideStr_add, Matrix.add_mul,
    Matrix.add_mul]

theorem strRelW_smul {e : Fin k → ℂ} (c : ℂ)
    {h h' : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ}
    (h1 : StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e h h') :
    StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e (c • h) (c • h') := by
  unfold StrRelW DatumStrRule at *
  rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, h1, entriesOf_smul, besideStr_smul, Matrix.smul_mul,
    Matrix.smul_mul]

theorem strRelW_zero (e : Fin k → ℂ) :
    StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e 0 0 := by
  unfold StrRelW DatumStrRule
  rw [entriesOf_zero, besideStr_zero, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
    Matrix.zero_mul]

/-! ### The cuts of `𝒞` reached letter by letter -/

/-- **The cuts of `𝒞` reached letter by letter along a string** (Lemma 15.74 (T1)): from the cut `e` of `𝒞` below the
left end projection of the letter, the cut `e′` below its right end projection with `eG = Ge′`; the last one is `f`. -/
def WordChain (O : OuterOpening (shoreFamily M)) : List (Cs.X pieceSort) → (Fin k → ℂ) → (Fin k → ℂ) → Prop
  | [], e, f => f = e
  | x :: xs, e, f => ∃ e', IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' ∧
      regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) = e' ∧
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
        rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ∧
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e ∧
      regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) = e ∧
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
        (frobRegAlg R).unit e ∧
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
        (frobRegAlg R).unit e' ∧
      WordChain O xs e' f

theorem cutChain_of_wordChain {O : OuterOpening (shoreFamily M)} :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ), WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f →
      CutChain M xfer roots conj keep positive d lxfer hpc R xs e f
  | [], _, _, h => h
  | x :: xs, e, f, ⟨e', h1, h2, h3, _, _, _, _, h⟩ => ⟨e', h1, h2, h3, cutChain_of_wordChain xs e' f h⟩

theorem wordChain_end {O : OuterOpening (shoreFamily M)} :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ), IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R f
  | [], _, _, he, h => h ▸ he
  | x :: xs, e, f, he, ⟨e', h1, _, _, _, _, _, _, h⟩ => wordChain_end xs e' f h1 h

/-! ### The transport along a string, letter by letter -/

section Along

set_option quotPrecheck false in
set_option hygiene false in
local notation "EN" => entriesOf M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CW" => calcW M xfer roots conj keep positive d lxfer hpc hper R B B'

set_option quotPrecheck false in
set_option hygiene false in
local notation "GX" => fun (x : Cs.X pieceSort) => pieceProj M xfer roots conj keep positive d lxfer hpc R x

variable {O : OuterOpening (shoreFamily M)}

/-- **The transport along the empty string** is the map itself. -/
theorem strW_nil (e : Fin k → ℂ)
    (h : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ)
    (hl : ∀ z, h * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B') (wordL M xfer roots conj keep positive d hpc B') ℂ)) * h) :
    StrRelW M xfer roots conj keep positive d lxfer hpc R [] B B' e h h := by
  have hr := eq_rightMulMat_entriesOf M xfer roots conj keep positive d lxfer hpc R h hl
  have h0 := datumStrRule_nil M xfer roots conj keep positive d lxfer hpc R
    (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B)
    (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B') (EN h) e
  unfold StrRelW
  rw [← hr] at h0
  exact h0

/-- **The rule along `x :: xs`** from the rule through `x` (the transport `h₁` at the cut `e′`) and along `xs`. -/
theorem strW_cons (x : Cs.X pieceSort) (xs : List (Cs.X pieceSort)) {e e' : Fin k → ℂ}
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e (GX x) = rightCut M xfer roots conj keep positive d lxfer hpc R e' (GX x))
    {h h₁ h' : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ}
    (hh₁ : h₁ ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e')
    (h1 : OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e h h₁)
    (h2 : StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e' h₁ h') :
    StrRelW M xfer roots conj keep positive d lxfer hpc R (x :: xs) B B' e h h' := by
  have hl₁ := (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he' hh₁).1
  unfold StrRelW at h2 ⊢
  exact datumStrRule_cons_of M xfer roots conj keep positive d lxfer hpc R (X := PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B) (X' := PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B')
    x xs h h₁ (EN h') hcut he'.1 hl₁ h1 h2

/-- A map of the calculus at `f` whose entries vanish below `f` vanishes. -/
theorem eq_zero_of_entries_cut {f : Fin k → ℂ} (hf : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R f)
    {h' : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ}
    (hh' : h' ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' f)
    (hz : ∀ x' x, regAlgProd (frobRegAlg R) (EN h' x' x) f = 0) : h' = 0 := by
  have hlaw := calcW_laws M xfer roots conj keep positive d lxfer hpc hper R hf hh'
  have hr := eq_rightMulMat_entriesOf M xfer roots conj keep positive d lxfer hpc R h' hlaw.1
  have hc := rightMulMat_cut M xfer roots conj keep positive d lxfer hpc R (EN h') hf.1
  have h0 : (fun x' x => regAlgProd (frobRegAlg R) (EN h' x' x) f) = fun _ _ => 0 := by
    funext x' x; exact hz x' x
  rw [h0] at hc
  have hz0 : rightMulMat (frobRegAlg R) (fun (_ : wordL M xfer roots conj keep positive d hpc B')
      (_ : wordL M xfer roots conj keep positive d hpc B) => (0 : Fin k → ℂ)) = 0 := by
    unfold rightMulMat
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun x _ => ?_
    have : rightMulR (frobRegAlg R) (0 : Fin k → ℂ) = 0 := by ext i a; simp [rightMulR]
    rw [this, Matrix.zero_kronecker]
  calc h' = h' * wordLeft M xfer roots conj keep positive d lxfer hpc R B f := by
        rw [hlaw.1 f, hlaw.2.2]
    _ = rightMulMat (frobRegAlg R) (EN h') * (leftMulR (frobRegAlg R) f ⊗ₖ
          (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) := by
        conv_lhs => rw [hr]
        rfl
    _ = 0 := by rw [← hc, hz0]

/-- **The transport of a map at `e` along a string exists** (Lemma 15.75 (T2a), letter by letter), from the transport
through each piece of the string at its cut. -/
theorem strW_exists
    (hone : ∀ (x : Cs.X pieceSort) (e e' : Fin k → ℂ), IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' →
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
        (frobRegAlg R).unit e →
      regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e →
      regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e' →
      leftCut M xfer roots conj keep positive d lxfer hpc R e (GX x) = rightCut M xfer roots conj keep positive d lxfer hpc R e' (GX x) →
      OnePieceWordTransport M xfer roots conj keep positive d lxfer hpc hper R x B B' e) :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ), IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f →
      ∀ h ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e,
        ∃ h' ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' f,
          StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e h h'
  | [], e, f, he, hch, h, hh => by
    have hfe : f = e := hch
    subst hfe
    exact ⟨h, hh, strW_nil M xfer roots conj keep positive d lxfer hpc R f h
      (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hh).1⟩
  | x :: xs, e, f, he, ⟨e', he', hsp, hcut, hC, hle, hA, hA', hch⟩, h, hh => by
    obtain ⟨⟨⟨⟨h0, h0m⟩, ⟨h₁, hh₁⟩⟩, hrel⟩, hp⟩ :=
      tpGraphWFst_surjective M xfer roots conj keep positive d lxfer hpc hper R he he' hcut (hone x e e' he he' hA hle hsp hcut) ⟨h, hh⟩
    have h0e : h0 = h := congrArg Subtype.val hp
    subst h0e
    obtain ⟨h', hh', hrel'⟩ := strW_exists hone xs e' f he' hch h₁ hh₁
    exact ⟨h', hh', strW_cons M xfer roots conj keep positive d lxfer hpc hper R x xs he' hcut hh₁ hrel hrel'⟩

/-- **The transport of zero vanishes** along a string. -/
theorem strW_fst_zero (xs : List (Cs.X pieceSort)) {e f : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hch : WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f)
    {h' : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ}
    (hh' : h' ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' f)
    (h0 : StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e 0 h') : h' = 0 := by
  have hf := wordChain_end M xfer roots conj keep positive d lxfer hpc R xs e f he hch
  exact eq_zero_of_entries_cut M xfer roots conj keep positive d lxfer hpc hper R hf hh'
    (datumStrRule_vanish M xfer roots conj keep positive d lxfer hpc R (B := PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B) (B' := PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B') xs e f (EN h') he
      (cutChain_of_wordChain M xfer roots conj keep positive d lxfer hpc R xs e f hch)
      (datumStrRule_zero_left M xfer roots conj keep positive d lxfer hpc R (X := PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B)
        (X' := PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B') xs h0))

theorem strRelW_sub {e : Fin k → ℂ}
    {h₁ h₁' h₂ h₂' : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ}
    (h1 : StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e h₁ h₁')
    (h2 : StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e h₂ h₂') :
    StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e (h₁ - h₂) (h₁' - h₂') := by
  have := strRelW_add M xfer roots conj keep positive d lxfer hpc R h1 (strRelW_smul M xfer roots conj keep positive d lxfer hpc R (-1) h2)
  simpa [sub_eq_add_neg] using this

/-- **A map whose transport vanishes vanishes** along a string (the faithfulness of tensoring with `eT`, letter by
letter). -/
theorem strW_snd_zero
    (hone : ∀ (x : Cs.X pieceSort) (e e' : Fin k → ℂ), IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' →
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
        (frobRegAlg R).unit e →
      regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e →
      regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e' →
      leftCut M xfer roots conj keep positive d lxfer hpc R e (GX x) = rightCut M xfer roots conj keep positive d lxfer hpc R e' (GX x) →
      OnePieceWordTransport M xfer roots conj keep positive d lxfer hpc hper R x B B' e) :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ), IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f →
      ∀ h ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e,
        StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e h 0 → h = 0
  | [], e, f, he, hch, h, hh, h0 => by
    have hfe : f = e := hch
    subst hfe
    have hn := strW_nil M xfer roots conj keep positive d lxfer hpc R f h
      (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hh).1
    have hs := strRelW_sub M xfer roots conj keep positive d lxfer hpc R hn h0
    rw [sub_self, sub_zero] at hs
    exact strW_fst_zero M xfer roots conj keep positive d lxfer hpc hper R (O := O) [] he rfl hh hs
  | x :: xs, e, f, he, ⟨e', he', hsp, hcut, hC, hle, hA, hA', hch⟩, h, hh, h0 => by
    obtain ⟨⟨⟨⟨h0', h0m⟩, ⟨h₁, hh₁⟩⟩, hrel⟩, hp⟩ :=
      tpGraphWFst_surjective M xfer roots conj keep positive d lxfer hpc hper R he he' hcut (hone x e e' he he' hA hle hsp hcut) ⟨h, hh⟩
    have h0e : h0' = h := congrArg Subtype.val hp
    subst h0e
    obtain ⟨h'', hh'', hrel'⟩ := strW_exists M xfer roots conj keep positive d lxfer hpc hper R (O := O) hone xs e' f he' hch h₁ hh₁
    have hcons := strW_cons M xfer roots conj keep positive d lxfer hpc hper R x xs he' hcut hh₁ hrel hrel'
    have hs := strRelW_sub M xfer roots conj keep positive d lxfer hpc R hcons h0
    rw [sub_self, sub_zero] at hs
    have hz := strW_fst_zero M xfer roots conj keep positive d lxfer hpc hper R (x :: xs) he
      ⟨e', he', hsp, hcut, hC, hle, hA, hA', hch⟩ hh'' hs
    subst hz
    have h₁0 := strW_snd_zero hone xs e' f he' hch h₁ hh₁ hrel'
    subst h₁0
    exact oneRelW_snd_zero M xfer roots conj keep positive d lxfer hpc hper R x he hC hle hh hrel

/-- **Every map at the cut reached is a transport** along the string, when every piece of the string is onto at its cut
(the counting of Lemma 15.75 (T2b)). -/
theorem strW_surj
    (hsurj : ∀ (x : Cs.X pieceSort) (e e' : Fin k → ℂ),
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
        (frobRegAlg R).unit e →
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
        (frobRegAlg R).unit e' →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e →
      regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e →
      regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e' →
      leftCut M xfer roots conj keep positive d lxfer hpc R e (GX x) = rightCut M xfer roots conj keep positive d lxfer hpc R e' (GX x) →
      ∀ h₁ ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e',
        ∃ h ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e,
          OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e h h₁) :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ), IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f →
      ∀ h' ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' f,
        ∃ h ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e,
          StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B' e h h'
  | [], e, f, he, hch, h', hh' => by
    have hfe : f = e := hch
    subst hfe
    exact ⟨h', hh', strW_nil M xfer roots conj keep positive d lxfer hpc R f h'
      (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hh').1⟩
  | x :: xs, e, f, he, ⟨e', he', hsp, hcut, hC, hle, hA, hA', hch⟩, h', hh' => by
    obtain ⟨h₁, hh₁, hrel'⟩ := strW_surj hsurj xs e' f he' hch h' hh'
    obtain ⟨h, hh, hrel⟩ := hsurj x e e' hA hA' hC hle hsp hcut h₁ hh₁
    exact ⟨h, hh, strW_cons M xfer roots conj keep positive d lxfer hpc hper R x xs he' hcut hh₁ hrel hrel'⟩

end Along

end SymPlGH.Paper.Section15Steps
