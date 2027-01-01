module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# States after an expression acting on one interval

See Lemma 17.26.

* **An expression follows another by the matrix `P` on the interval `V` of the word `W V W'`** (`StepAt`): read at
  glued paths, it is the other expression with the middle path and strand list summed against `P`. A composite with an
  expression acting on the interval follows its first factor (`stepAt_comp_block`); steps compose with the composite
  matrix (`stepAt_comp`), start from the identity (`stepAt_refl`), and keep a common first factor
  (`stepAt_comp_left`).
* **The coefficients of the new state are the matrix applied to the old coefficients** on `L U R`, over all exteriors
  (`stateCoefAll_of_stepAt`); so the new reduced operator is `P M P*` (`redOpK_of_stepAt`), with `P` the matrix on the
  label paths and strand lists of the interval (`pathMat`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section Steps

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ] (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K)

/-- **An expression follows another by the matrix `P` on the interval `V` of the word `W V W'`**: read at glued paths,
it is the other expression with the middle path and strand list summed against `P`. -/
def StepAt {u M M₀ : List (Fin n)} (Y : PExpr A inp out u M) (Y₀ : PExpr A inp out u M₀) (W W' V V' : List (Fin n))
    (P : List Λ → List (Fin d) → List Λ → List (Fin d) → K) : Prop :=
  ∀ (qa qb qc : List Λ) (sa sb sc : List (Fin d)), qa.length = W.length + 1 → qb.length = V'.length + 1 →
    qc.length = W'.length + 1 → qa.getLast? = qb.head? → qb.getLast? = qc.head? → sa.length = strandLen s W →
    sb.length = strandLen s V' → sc.length = strandLen s W' → ∀ (pl : List Λ) (xs : List (Fin d)),
    pl.length = u.length + 1 → xs.length = strandLen s u →
    PExpr.lkval s f Y (glueP (glueP qa qb) qc) (sa ++ (sb ++ sc)) pl xs =
      ∑ pb : Fin (V.length + 1) → Λ, ∑ xb : Fin (strandLen s V) → Fin d,
        P qb sb (List.ofFn pb) (List.ofFn xb) *
          PExpr.lkval s f Y₀ (glueP (glueP qa (List.ofFn pb)) qc) (sa ++ (List.ofFn xb ++ sc)) pl xs

variable {s f}

/-- Acting on an interval depends only on the labelled list kernel. -/
theorem blockAt_of_lkval_eq {M M' M₁ M₁' W W' V V' : List (Fin n)} {X : PExpr A inp out M M'}
    {Y : PExpr A inp out M₁ M₁'} {P : List Λ → List (Fin d) → List Λ → List (Fin d) → K}
    (h : PExpr.lkval s f X = PExpr.lkval s f Y) (hY : BlockAt s f Y W W' V V' P) : BlockAt s f X W W' V V' P := by
  intro qa qb qc pa pb pc sa sb sc xa xb xc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rw [h]
  exact hY qa qb qc pa pb pc sa sb sc xa xb xc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16

/-- Block states are invariant under equality of the words and expressions. -/
theorem blockAt_of_eq {M M' W₀ W₀' V₀ V₀' W W' V V' : List (Fin n)} {X : PExpr A inp out M M'}
    {P₀ P : List Λ → List (Fin d) → List Λ → List (Fin d) → K} (hX : BlockAt s f X W₀ W₀' V₀ V₀' P₀) (h₁ : W₀ = W)
    (h₂ : W₀' = W') (h₃ : V₀ = V) (h₄ : V₀' = V') (h₅ : P₀ = P) : BlockAt s f X W W' V V' P := by
  subst h₁ h₂ h₃ h₄ h₅
  exact hX

/-- A step depends only on the labelled list kernels, the input words equal. -/
theorem stepAt_of_lkval_eq {u u' M M₀ M₁ M₁' W W' V V' : List (Fin n)} {Y : PExpr A inp out u M}
    {Y₀ : PExpr A inp out u M₀} {Y' : PExpr A inp out u' M₁} {Y₀' : PExpr A inp out u' M₁'}
    {P : List Λ → List (Fin d) → List Λ → List (Fin d) → K} (hu : u = u') (h : PExpr.lkval s f Y = PExpr.lkval s f Y')
    (h₀ : PExpr.lkval s f Y₀ = PExpr.lkval s f Y₀') (hY : StepAt s f Y' Y₀' W W' V V' P) :
    StepAt s f Y Y₀ W W' V V' P := by
  subst hu
  intro qa qb qc sa sb sc h1 h2 h3 h4 h5 h6 h7 h8 pl xs h9 h10
  rw [h, h₀]
  exact hY qa qb qc sa sb sc h1 h2 h3 h4 h5 h6 h7 h8 pl xs h9 h10

/-- Step states are invariant under equality of the words and expressions. -/
theorem stepAt_of_eq {u M M₀ W₀ W₀' V₀ V₀' W W' V V' : List (Fin n)} {Y : PExpr A inp out u M}
    {Y₀ : PExpr A inp out u M₀} {P₀ P : List Λ → List (Fin d) → List Λ → List (Fin d) → K}
    (hY : StepAt s f Y Y₀ W₀ W₀' V₀ V₀' P₀) (h₁ : W₀ = W) (h₂ : W₀' = W') (h₃ : V₀ = V) (h₄ : V₀' = V')
    (h₅ : P₀ = P) : StepAt s f Y Y₀ W W' V V' P := by
  subst h₁ h₂ h₃ h₄ h₅
  exact hY

/-- **A composite of two matrices of expressions is the matrix of their composite.** -/
theorem compM_lkval {u v w : List (Fin n)} (a : PExpr A inp out u v) (b : PExpr A inp out v w) :
    compM s v (PExpr.lkval s f b) (PExpr.lkval s f a) = PExpr.lkval s f (.comp a b) :=
  rfl

/-- **Steps compose**: after a further expression acting on the interval, the composite follows with the composite
matrix. -/
theorem stepAt_comp {u M₀ M' M'' W W' V V' V'' : List (Fin n)} (hM' : M'.length = W.length + V'.length + W'.length)
    (hsM' : strandLen s M' = strandLen s W + (strandLen s V' + strandLen s W'))
    {Y : PExpr A inp out u M'} {Y₀ : PExpr A inp out u M₀} {X : PExpr A inp out M' M''}
    {P₁ P₂ : List Λ → List (Fin d) → List Λ → List (Fin d) → K} (hY : StepAt s f Y Y₀ W W' V V' P₁)
    (hX : BlockAt s f X W W' V' V'' P₂) (h₂ : EndsPres V' V'' P₂) :
    StepAt s f (.comp Y X) Y₀ W W' V V'' (compM s V' P₂ P₁) := by
  intro qa qb qc sa sb sc hqa hqb hqc hq₁ hq₂ hsa hsb hsc pl xs hpl hxs
  rw [lkval_comp_block hM' hsM' Y X hX h₂ qa qb qc sa sb sc hqa hqb hqc hq₁ hq₂ hsa hsb hsc pl xs]
  have key : ∀ (rb : Fin (V'.length + 1) → Λ) (zb : Fin (strandLen s V') → Fin d),
      P₂ qb sb (List.ofFn rb) (List.ofFn zb) *
          PExpr.lkval s f Y (glueP (glueP qa (List.ofFn rb)) qc) (sa ++ (List.ofFn zb ++ sc)) pl xs =
        ∑ pb : Fin (V.length + 1) → Λ, ∑ xb : Fin (strandLen s V) → Fin d,
          P₂ qb sb (List.ofFn rb) (List.ofFn zb) * (P₁ (List.ofFn rb) (List.ofFn zb) (List.ofFn pb) (List.ofFn xb) *
            PExpr.lkval s f Y₀ (glueP (glueP qa (List.ofFn pb)) qc) (sa ++ (List.ofFn xb ++ sc)) pl xs) := by
    intro rb zb
    by_cases h0 : P₂ qb sb (List.ofFn rb) (List.ofFn zb) = 0
    · simp only [h0, zero_mul, Finset.sum_const_zero]
    · obtain ⟨e1, e2⟩ := h₂ qb sb _ _ hqb List.length_ofFn h0
      rw [hY qa (List.ofFn rb) qc sa (List.ofFn zb) sc hqa List.length_ofFn hqc (hq₁.trans e1) (e2.symm.trans hq₂) hsa
        List.length_ofFn hsc pl xs hpl hxs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun pb _ => ?_
      rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun rb _ => Finset.sum_congr rfl fun zb _ => key rb zb, sum_comm22]
  refine Finset.sum_congr rfl fun pb _ => Finset.sum_congr rfl fun xb _ => ?_
  simp only [compM, Finset.sum_mul, mul_assoc]

/-- **Every expression follows itself** by the identity of the interval. -/
theorem stepAt_refl {u M W W' V : List (Fin n)} (Y : PExpr A inp out u M) :
    StepAt s f Y Y W W' V V (PExpr.lkval s f (PExpr.id (A := A) (inp := inp) (out := out) V)) := by
  intro qa qb qc sa sb sc _ hqb _ _ _ _ hsb _ pl xs _ _
  have key : ∀ (pb : Fin (V.length + 1) → Λ) (xb : Fin (strandLen s V) → Fin d),
      PExpr.lkval s f (PExpr.id (A := A) (inp := inp) (out := out) V) qb sb (List.ofFn pb) (List.ofFn xb) *
          PExpr.lkval s f Y (glueP (glueP qa (List.ofFn pb)) qc) (sa ++ (List.ofFn xb ++ sc)) pl xs =
        if List.ofFn xb = sb then (if List.ofFn pb = qb then
          PExpr.lkval s f Y (glueP (glueP qa (List.ofFn pb)) qc) (sa ++ (List.ofFn xb ++ sc)) pl xs else 0) else 0 := by
    intro pb xb
    show (if qb = List.ofFn pb ∧ sb = List.ofFn xb then (1 : K) else 0) * _ = _
    by_cases hx : List.ofFn xb = sb
    · by_cases hp : List.ofFn pb = qb
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hp.symm, hx.symm⟩), ite_eq_left_of_eq_true _ _ (eq_true hx),
          ite_eq_left_of_eq_true _ _ (eq_true hp), one_mul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hp h.1.symm), ite_eq_left_of_eq_true _ _ (eq_true hx),
          ite_eq_right_of_eq_false _ _ (eq_false hp), zero_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hx h.2.symm), ite_eq_right_of_eq_false _ _ (eq_false hx),
        zero_mul]
  simp only [key]
  rw [Finset.sum_congr rfl fun pb _ => sum_ofFnL_ite sb (strandLen s V) (fun lz =>
      if List.ofFn pb = qb then PExpr.lkval s f Y (glueP (glueP qa (List.ofFn pb)) qc) (sa ++ (lz ++ sc)) pl xs else 0)]
  simp only [hsb, ↓reduceIte]
  rw [sum_ofFnL_ite qb (V.length + 1) (fun lp => PExpr.lkval s f Y (glueP (glueP qa lp) qc) (sa ++ (sb ++ sc)) pl xs),
    ite_eq_left_of_eq_true _ _ (eq_true hqb)]

/-- **A common first factor keeps a step.** -/
theorem stepAt_comp_left {u₀ u M M₀ W W' V V' : List (Fin n)} (a : PExpr A inp out u₀ u) {Y : PExpr A inp out u M}
    {Y₀ : PExpr A inp out u M₀} {P : List Λ → List (Fin d) → List Λ → List (Fin d) → K}
    (hY : StepAt s f Y Y₀ W W' V V' P) : StepAt s f (.comp a Y) (.comp a Y₀) W W' V V' P := by
  intro qa qb qc sa sb sc hqa hqb hqc hq₁ hq₂ hsa hsb hsc pl xs _ _
  rw [lkval_comp_eq s f a Y]
  calc ∑ r : Fin (u.length + 1) → Λ, ∑ zs : Fin (strandLen s u) → Fin d,
        PExpr.lkval s f Y (glueP (glueP qa qb) qc) (sa ++ (sb ++ sc)) (List.ofFn r) (List.ofFn zs) *
          PExpr.lkval s f a (List.ofFn r) (List.ofFn zs) pl xs
      = ∑ r : Fin (u.length + 1) → Λ, ∑ zs : Fin (strandLen s u) → Fin d,
          ∑ pb : Fin (V.length + 1) → Λ, ∑ xb : Fin (strandLen s V) → Fin d,
            P qb sb (List.ofFn pb) (List.ofFn xb) *
              (PExpr.lkval s f Y₀ (glueP (glueP qa (List.ofFn pb)) qc) (sa ++ (List.ofFn xb ++ sc)) (List.ofFn r)
                (List.ofFn zs) * PExpr.lkval s f a (List.ofFn r) (List.ofFn zs) pl xs) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun zs _ => ?_
        rw [hY qa qb qc sa sb sc hqa hqb hqc hq₁ hq₂ hsa hsb hsc (List.ofFn r) (List.ofFn zs) List.length_ofFn
          List.length_ofFn, Finset.sum_mul]
        refine Finset.sum_congr rfl fun pb _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun xb _ => ?_
        rw [mul_assoc]
    _ = _ := by
        rw [sum_comm22]
        refine Finset.sum_congr rfl fun pb _ => Finset.sum_congr rfl fun xb _ => ?_
        rw [lkval_comp_eq s f a Y₀, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]

end Steps

section Coefficients

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **The matrix on label paths and strand lists of two words** of a matrix on their lists. -/
def pathMat (P : List Λ → List (Fin d) → List Λ → List (Fin d) → K) (V V' : List (Fin n)) :
    Matrix (PathIdx Λ s d V') (PathIdx Λ s d V) K :=
  Matrix.of fun o b => P (List.ofFn o.1) (List.ofFn o.2) (List.ofFn b.1) (List.ofFn b.2)

variable {s} {f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K}

/-- **The coefficients of the new state are the matrix applied to the old coefficients** on `L U R`, over all
exteriors. -/
theorem stateCoefAll_of_stepAt {M M₀ lw uw uw' rw : List (Fin n)} {Q : PExpr A inp out [] M}
    {Q₀ : PExpr A inp out [] M₀} {P : List Λ → List (Fin d) → List Λ → List (Fin d) → K}
    (hQ : StepAt s f Q Q₀ lw rw uw uw' P) (hP : EndsPres uw uw' P)
    (i : PathIdx Λ s d lw × PathIdx Λ s d uw' × PathIdx Λ s d rw) :
    stateCoefAll s f Q lw uw' rw i =
      ∑ b : PathIdx Λ s d uw, pathMat s P uw uw' i.2.1 b * stateCoefAll s f Q₀ lw uw rw (i.1, b, i.2.2) := by
  obtain ⟨⟨pl, dl⟩, ⟨po, dout⟩, ⟨pr, dr⟩⟩ := i
  rw [stateCoefAll_apply, Fintype.sum_prod_type]
  have hb : ∀ (pb : Fin (uw.length + 1) → Λ) (xb : Fin (strandLen s uw) → Fin d),
      P (List.ofFn po) (List.ofFn dout) (List.ofFn pb) (List.ofFn xb) ≠ 0 →
        pb 0 = po 0 ∧ pb (Fin.last _) = po (Fin.last _) := by
    intro pb xb h
    obtain ⟨e1, e2⟩ := hP _ _ _ _ List.length_ofFn List.length_ofFn h
    rw [head?_ofFn_succ, head?_ofFn_succ, Option.some.injEq] at e1
    rw [getLast?_ofFn_succ, getLast?_ofFn_succ, Option.some.injEq] at e2
    exact ⟨e1.symm, e2.symm⟩
  by_cases hj : pl (Fin.last _) = po 0 ∧ po (Fin.last _) = pr 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hj), hQ (List.ofFn pl) (List.ofFn po) (List.ofFn pr) (List.ofFn dl)
      (List.ofFn dout) (List.ofFn dr) List.length_ofFn List.length_ofFn List.length_ofFn
      (by rw [getLast?_ofFn_succ, head?_ofFn_succ, hj.1]) (by rw [getLast?_ofFn_succ, head?_ofFn_succ, hj.2])
      List.length_ofFn List.length_ofFn List.length_ofFn [pl 0] [] rfl rfl]
    refine Finset.sum_congr rfl fun pb _ => Finset.sum_congr rfl fun xb _ => ?_
    rw [stateCoefAll_apply]
    by_cases h0 : P (List.ofFn po) (List.ofFn dout) (List.ofFn pb) (List.ofFn xb) = 0
    · simp only [pathMat, Matrix.of_apply, h0, zero_mul]
    · obtain ⟨e1, e2⟩ := hb pb xb h0
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hj.1.trans e1.symm, e2.trans hj.2⟩)]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
    symm
    refine Finset.sum_eq_zero fun pb _ => Finset.sum_eq_zero fun xb _ => ?_
    rw [stateCoefAll_apply]
    by_cases h0 : P (List.ofFn po) (List.ofFn dout) (List.ofFn pb) (List.ofFn xb) = 0
    · simp only [pathMat, Matrix.of_apply, h0, zero_mul]
    · obtain ⟨e1, e2⟩ := hb pb xb h0
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hj ⟨h.1.trans e1, e2.symm.trans h.2⟩), mul_zero]

/-- **The reduced operator after a step is `P M P*`**, over all exteriors. -/
theorem redOpK_of_stepAt (σ : K →+* K) {M M₀ lw uw uw' rw : List (Fin n)} {Q : PExpr A inp out [] M}
    {Q₀ : PExpr A inp out [] M₀} {P : List Λ → List (Fin d) → List Λ → List (Fin d) → K}
    (hQ : StepAt s f Q Q₀ lw rw uw uw' P) (hP : EndsPres uw uw' P) :
    redOpK σ (stateCoefAll s f Q lw uw' rw) =
      pathMat s P uw uw' * redOpK σ (stateCoefAll s f Q₀ lw uw rw) * ((pathMat s P uw uw').map σ)ᵀ := by
  rw [show stateCoefAll s f Q lw uw' rw = fun i => ∑ b, pathMat s P uw uw' i.2.1 b *
      stateCoefAll s f Q₀ lw uw rw (i.1, b, i.2.2) from funext (stateCoefAll_of_stepAt hQ hP)]
  exact redOpK_apply σ _ _

end Coefficients

end SymPlGH.Evaluation.Ordinary.TypedRecord
