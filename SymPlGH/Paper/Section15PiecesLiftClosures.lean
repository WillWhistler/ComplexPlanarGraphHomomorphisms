module

public import SymPlGH.Paper.Section15PiecesT2_1572Calc

/-!
# Closures of the maps of the lifts are partial traces

At the calculus of the lifts at a cut (`cutLiftCalc`), the closure of a map `f` of the lifts of a word `U` from the
right, by a cup beside `𝒩` of the form `1_𝒩 ⊗ u` with `u` a co-isometry pairing the word `U` with a word `U'`
(`∑_w u(x, w) ū(y, w) = δ_{x y}`; the doubled cups), is the matrix partial trace of `f` over the coordinates of the
word, a matrix on `𝒩`. Its trace is the trace of `f`. If the closure is a scalar `c` on the cut `e`, then
`tr f = tr(L_e) · c`.

* `wordPtr`: the partial trace over the word, `(a, b) ↦ ∑_x f_{(a, x), (b, x)}`;
* `besideCup u`: the cup `1_𝒩 ⊗ u` from `𝒩` to the lifts of `U ++ U'`; `doubledWordCup`: the pairing of a word
  with itself, `u(x, x') = δ_{x x'}`;
* `wordClosure cup f = cup^* (f ⊗_𝒩 1) cup`: the closure from the right;
* `liftWordProd_one_right`: `f ⊗_𝒩 1 = f ⊗ 1`;
* `wordClosure_eq_wordPtr`: **the closure by a doubled cup is the partial trace**;
* `trace_wordPtr`, `trace_eq_trace_wordClosure`: **the closures are traces**, `tr f = tr (closure f)`;
* `trace_eq_cutTrace_mul`: if the closure is `c (L_e ⊗ 1)`, then `tr f = tr(L_e) · c`.

Paper: Lemma 15.75, the proof of Lemma 15.71 (*the calculus of the lifts*); Theorem 13.32 (the closures are traces).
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
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-! ### The partial trace over a word, and the cups beside `𝒩` -/

section Closures

/-- **The partial trace over the coordinates of a word**: a matrix on `𝒩`, `(a, b) ↦ ∑_x f_{(a, x), (b, x)}`. -/
def wordPtr {U : List LO} (f : Matrix (LL k U) (LL k U) ℂ) : Matrix (LL k []) (LL k []) ℂ :=
  Matrix.of fun p r => ∑ x, f (p.1, x) (r.1, x)

/-- **A cup beside `𝒩`**: `1_𝒩 ⊗ u`, from `𝒩` to the lifts of `U ++ U'`, for a vector `u` of `X̲_U ⊗ X̲_{U'}`. -/
def besideCup {U U' : List LO} (u : WL U → WL U' → ℂ) : Matrix (LL k (U ++ U')) (LL k []) ℂ :=
  Matrix.of fun p r =>
    if ((liftAppend M xfer roots conj keep positive d hpc U U') p).1.1 = r.1 then
      u ((liftAppend M xfer roots conj keep positive d hpc U U') p).1.2
        ((liftAppend M xfer roots conj keep positive d hpc U U') p).2
    else 0

/-- **The doubled cup of a word**: the pairing `u(x, x') = δ_{x x'}` of the coordinates of a word with themselves. -/
def doubledWordCup (U : List LO) : Matrix (LL k (U ++ U)) (LL k []) ℂ :=
  besideCup M xfer roots conj keep positive d hpc (k := k) (U := U) (U' := U) fun x x' => if x = x' then 1 else 0

/-- **The closure of a map of the lifts from the right** by a cup: `cup^* (f ⊗_𝒩 1) cup`. -/
def wordClosure {U U' : List LO} (cup : Matrix (LL k (U ++ U')) (LL k []) ℂ) (f : Matrix (LL k U) (LL k U) ℂ) :
    Matrix (LL k []) (LL k []) ℂ :=
  cupᴴ * liftWordProd M xfer roots conj keep positive d lxfer hpc R f (1 : Matrix (LL k U') (LL k U') ℂ) * cup

/-- **`f ⊗_𝒩 1 = f ⊗ 1`**: the identity carried past a word is the identity. -/
theorem liftWordProd_one_right {U U' : List LO} (f : Matrix (LL k U) (LL k U) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R f (1 : Matrix (LL k U') (LL k U') ℂ) =
      (f ⊗ₖ (1 : Matrix (WL U') (WL U') ℂ)).submatrix (liftAppend M xfer roots conj keep positive d hpc U U')
        (liftAppend M xfer roots conj keep positive d hpc U U') := by
  unfold liftWordProd
  rw [carriedPast_one, Matrix.mul_one]

theorem sum_liftAppend {U U' : List LO} (φ : LL k (U ++ U') → ℂ) :
    ∑ p, φ p = ∑ x : LL k U, ∑ w : WL U', φ ((liftAppend M xfer roots conj keep positive d hpc U U').symm (x, w)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (liftAppend M xfer roots conj keep positive d hpc U U') _ _ fun p => by
    rw [Equiv.symm_apply_apply])

/-- **The Gram of a cup beside `𝒩`** on the word `U`: `G_{y x} = ∑_w u(y, w) ū(x, w)`. -/
def cupGram {U U' : List LO} (u : WL U → WL U' → ℂ) : Matrix (WL U) (WL U) ℂ :=
  Matrix.of fun y x => ∑ w, u y w * star (u x w)

/-- **The closure by any cup beside `𝒩` is a weighted partial trace**: `cup^* (f ⊗_𝒩 1) cup = tr_U (f (1 ⊗ G))`, `G`
the Gram of the cup on the word. -/
theorem wordClosure_eq_wordPtr_weighted {U U' : List LO} (u : WL U → WL U' → ℂ) (f : Matrix (LL k U) (LL k U) ℂ) :
    wordClosure M xfer roots conj keep positive d lxfer hpc R
      (besideCup M xfer roots conj keep positive d hpc (k := k) u) f =
      wordPtr M xfer roots conj keep positive d hpc
        (f * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ cupGram M xfer roots conj keep positive d hpc u)) := by
  ext ⟨a, s⟩ ⟨b, t⟩
  have hs : ∀ s' : strType q [], s' = s := fun s' => Subsingleton.elim _ _
  simp only [wordClosure, liftWordProd_one_right, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    besideCup, wordPtr, Matrix.of_apply]
  rw [sum_liftAppend]
  simp only [Equiv.apply_symm_apply]
  simp_rw [sum_liftAppend (φ := fun p => _ * _)]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have h1 : ∀ x x1 x2, (∑ x3 : Fin k, ∑ x4 : WL U, if x3 = a then star (u x4 x2) * f (x3, x4) (x, x1) else 0) =
      ∑ x4, star (u x4 x2) * f (a, x4) (x, x1) := by
    intro x x1 x2
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [h1]
  rw [Fintype.sum_eq_single b (fun x hx => by simp only [hx, ite_false, Finset.sum_const_zero])]
  simp only [ite_true, Finset.sum_mul]
  simp only [cupGram, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  symm
  calc _ = ∑ x : WL U, ∑ x_2 : WL U, ∑ i : WL U', f (a, x) (b, x_2) * (u x_2 i * star (u x i)) :=
        Finset.sum_congr rfl fun x _ => by
          rw [Fintype.sum_eq_single b fun y hy => Finset.sum_eq_zero fun _ _ => if_neg hy]
          exact Finset.sum_congr rfl fun _ _ => if_pos rfl
    _ = ∑ x_2 : WL U, ∑ i : WL U', ∑ x : WL U, f (a, x) (b, x_2) * (u x_2 i * star (u x i)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring

/-- **The closure by a doubled cup is the partial trace over the word**: for `u` with `∑_w u(x, w) ū(y, w) = δ_{x y}`,
`cup^* (f ⊗_𝒩 1) cup = tr_U f`. -/
theorem wordClosure_eq_wordPtr {U U' : List LO} (u : WL U → WL U' → ℂ)
    (hu : ∀ x y, ∑ w, u x w * star (u y w) = if x = y then 1 else 0) (f : Matrix (LL k U) (LL k U) ℂ) :
    wordClosure M xfer roots conj keep positive d lxfer hpc R
      (besideCup M xfer roots conj keep positive d hpc (k := k) u) f = wordPtr M xfer roots conj keep positive d hpc f := by
  ext ⟨a, s⟩ ⟨b, t⟩
  have hs : ∀ s' : strType q [], s' = s := fun s' => Subsingleton.elim _ _
  simp only [wordClosure, liftWordProd_one_right, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    besideCup, wordPtr, Matrix.of_apply]
  rw [sum_liftAppend]
  simp only [Equiv.apply_symm_apply]
  simp_rw [sum_liftAppend (φ := fun p => _ * _)]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have h1 : ∀ x x1 x2, (∑ x3 : Fin k, ∑ x4 : WL U, if x3 = a then star (u x4 x2) * f (x3, x4) (x, x1) else 0) =
      ∑ x4, star (u x4 x2) * f (a, x4) (x, x1) := by
    intro x x1 x2
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [h1]
  rw [Fintype.sum_eq_single b (fun x hx => by simp only [hx, ite_false, Finset.sum_const_zero])]
  simp only [ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  rw [Finset.sum_comm]
  have h2 : ∀ x4, ∑ x2, star (u x4 x2) * f (a, x4) (b, x1) * u x1 x2 = f (a, x4) (b, x1) * if x1 = x4 then 1 else 0 := by
    intro x4
    rw [← hu x1 x4, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The closure by the doubled cup of a word is the partial trace over the word.** -/
theorem wordClosure_doubledWordCup {U : List LO} (f : Matrix (LL k U) (LL k U) ℂ) :
    wordClosure M xfer roots conj keep positive d lxfer hpc R (doubledWordCup M xfer roots conj keep positive d hpc U) f =
      wordPtr M xfer roots conj keep positive d hpc f :=
  wordClosure_eq_wordPtr M xfer roots conj keep positive d lxfer hpc R _ (fun x y => by
    simp only [apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]) f

/-- The coordinates of the empty word are a point. -/
instance wordL_nil_unique : Unique (WL []) := inferInstanceAs (Unique Unit)

/-- **The trace of the partial trace over a word is the trace.** -/
theorem trace_wordPtr {U : List LO} (f : Matrix (LL k U) (LL k U) ℂ) :
    Matrix.trace (wordPtr M xfer roots conj keep positive d hpc f) = Matrix.trace f := by
  simp only [Matrix.trace, Matrix.diag, wordPtr, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Fintype.sum_unique (fun _ : WL [] => ∑ x, f (a, x) (a, x))

/-- **The closures are traces**: the trace of a map of the lifts of a word is the trace of its closure by a doubled
cup. -/
theorem trace_eq_trace_wordClosure {U U' : List LO} (u : WL U → WL U' → ℂ)
    (hu : ∀ x y, ∑ w, u x w * star (u y w) = if x = y then 1 else 0) (f : Matrix (LL k U) (LL k U) ℂ) :
    Matrix.trace f = Matrix.trace (wordClosure M xfer roots conj keep positive d lxfer hpc R
      (besideCup M xfer roots conj keep positive d hpc (k := k) u) f) := by
  rw [wordClosure_eq_wordPtr M xfer roots conj keep positive d lxfer hpc R u hu, trace_wordPtr]

/-- The identity of the empty word at a cut has the trace `tr L_e`. -/
theorem trace_cutLiftCalc_idm_nil (e : Fin k → ℂ) :
    Matrix.trace ((cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).idm []) =
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).cutTrace := by
  show Matrix.trace (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)) = Matrix.trace (leftMulR (frobRegAlg R) e)
  rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_unique, Nat.cast_one, mul_one]

/-- **The closures are traces, at a cut**: if the closure of `f` by a doubled cup is the scalar `c` on the cut `e`,
`cup^* (f ⊗_𝒩 1) cup = c (L_e ⊗ 1)`, then `tr f = tr(L_e) · c`. -/
theorem trace_eq_cutTrace_mul {U U' : List LO} (e : Fin k → ℂ) (u : WL U → WL U' → ℂ)
    (hu : ∀ x y, ∑ w, u x w * star (u y w) = if x = y then 1 else 0) (f : Matrix (LL k U) (LL k U) ℂ) (c : ℂ)
    (hc : wordClosure M xfer roots conj keep positive d lxfer hpc R (besideCup M xfer roots conj keep positive d hpc (k := k) u) f =
      c • (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).idm []) :
    Matrix.trace f = (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).cutTrace * c := by
  rw [trace_eq_trace_wordClosure M xfer roots conj keep positive d lxfer hpc R u hu, hc, Matrix.trace_smul,
    trace_cutLiftCalc_idm_nil, smul_eq_mul, mul_comm]

/-- **The trace of the closure by any cup beside `𝒩`** is `tr (f (1 ⊗ G))`. -/
theorem trace_wordClosure_weighted {U U' : List LO} (u : WL U → WL U' → ℂ) (f : Matrix (LL k U) (LL k U) ℂ) :
    Matrix.trace (wordClosure M xfer roots conj keep positive d lxfer hpc R
      (besideCup M xfer roots conj keep positive d hpc (k := k) u) f) =
      Matrix.trace (f * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ cupGram M xfer roots conj keep positive d hpc u)) := by
  rw [wordClosure_eq_wordPtr_weighted, trace_wordPtr]

end Closures

end SymPlGH.Paper.Section15Steps
