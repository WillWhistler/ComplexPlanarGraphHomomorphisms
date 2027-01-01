module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCompare
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompareReading

@[expose] public section

attribute [local simp] Function.swap

/-!
# The labelled comparison as a trace of reduced operators

See Lemma 17.26. An empty interval retains
its label. Lemma 12.8.

* **The coefficients of a state on `L U R`** at label paths and strand lists of the three parts (`stateCoefAt`): the
  labelled list kernel at the glued path, read at the exterior label `x`, when the paths are composable, and `0`
  otherwise; over all exteriors, the exterior is the first label of the path of `L` (`stateCoefAll`).
* **The reduced operator** of coefficients on `A × B × C` over a ring with an involution (`redOpK`):
  `M(b, b') = ∑_{a, c} t(a, b, c) σ(t(a, b', c))`.
* **The four-copy comparison at the exterior label `x` is the trace** `Tr(M_z^x M_w)` of the reduced operator of
  the first copy at `x` and the reduced operator of the second copy over all exteriors (`lkval_cmpE_trace`), when
  the cups of the rotations are the pure cups at the labels of their faces (a condition on the letter half at the
  outer and inner label) and the second copy vanishes off these conditions.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-- **A label path and a strand list of a word.** -/
abbrev PathIdx {n : ℕ} (Λ : Type) (s : Fin n → ℕ) (d : ℕ) (w : List (Fin n)) : Type :=
  (Fin (w.length + 1) → Λ) × (Fin (strandLen s w) → Fin d)

section Coef

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **The coefficients of a state on `L U R` at the exterior label `x`**, at label paths and strand lists of `L`, `U`
and `R`: the labelled list kernel at the glued path when the paths are composable, and `0` otherwise. -/
def stateCoefAt (g : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) {M : List (Fin n)}
    (Q : PExpr A inp out [] M) (lw uw rw : List (Fin n)) (x : Λ)
    (i : PathIdx Λ s d lw × PathIdx Λ s d uw × PathIdx Λ s d rw) : K :=
  if i.1.1 (Fin.last _) = i.2.1.1 0 ∧ i.2.1.1 (Fin.last _) = i.2.2.1 0 then
    PExpr.lkval s g Q (glueP (glueP (List.ofFn i.1.1) (List.ofFn i.2.1.1)) (List.ofFn i.2.2.1))
      (List.ofFn i.1.2 ++ (List.ofFn i.2.1.2 ++ List.ofFn i.2.2.2)) [x] []
  else 0

/-- **The coefficients of a state on `L U R` over all exteriors**: the exterior label is the first label of the path
of `L`. -/
def stateCoefAll (g : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) {M : List (Fin n)}
    (Q : PExpr A inp out [] M) (lw uw rw : List (Fin n))
    (i : PathIdx Λ s d lw × PathIdx Λ s d uw × PathIdx Λ s d rw) : K :=
  stateCoefAt s g Q lw uw rw (i.1.1 0) i

/-- The state coefficient at a label path. -/
theorem stateCoefAt_apply (g : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) {M : List (Fin n)}
    (Q : PExpr A inp out [] M) (lw uw rw : List (Fin n)) (x : Λ) (pl : Fin (lw.length + 1) → Λ)
    (dl : Fin (strandLen s lw) → Fin d) (pu : Fin (uw.length + 1) → Λ) (du : Fin (strandLen s uw) → Fin d)
    (pr : Fin (rw.length + 1) → Λ) (dr : Fin (strandLen s rw) → Fin d) :
    stateCoefAt s g Q lw uw rw x ((pl, dl), (pu, du), (pr, dr)) =
      if pl (Fin.last _) = pu 0 ∧ pu (Fin.last _) = pr 0 then
        PExpr.lkval s g Q (glueP (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr))
          (List.ofFn dl ++ (List.ofFn du ++ List.ofFn dr)) [x] []
      else 0 :=
  rfl

/-- The state coefficient summed over label paths. -/
theorem stateCoefAll_apply (g : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) {M : List (Fin n)}
    (Q : PExpr A inp out [] M) (lw uw rw : List (Fin n)) (pl : Fin (lw.length + 1) → Λ)
    (dl : Fin (strandLen s lw) → Fin d) (pu : Fin (uw.length + 1) → Λ) (du : Fin (strandLen s uw) → Fin d)
    (pr : Fin (rw.length + 1) → Λ) (dr : Fin (strandLen s rw) → Fin d) :
    stateCoefAll s g Q lw uw rw ((pl, dl), (pu, du), (pr, dr)) =
      if pl (Fin.last _) = pu 0 ∧ pu (Fin.last _) = pr 0 then
        PExpr.lkval s g Q (glueP (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr))
          (List.ofFn dl ++ (List.ofFn du ++ List.ofFn dr)) [pl 0] []
      else 0 :=
  rfl

end Coef

section Copies

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) (σ : K →+* K) {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **A copy of an expression among the atoms with their reflections** is read by the kernel of its copy. -/
theorem lkval_embedR_copyAt (f : Bool × A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) (b : Bool)
    {u v : List (Fin n)} (e : PExpr A inp out u v) :
    PExpr.lkval s (kerRL σ f) (PExpr.embedR (PExpr.copyAt b e)) = PExpr.lkval s (fun a => f (b, a)) e := by
  rw [lkval_embedR, lkval_copyAt]
  rfl

end Copies

/-- A nonzero `if` has a true condition and a nonzero value. -/
theorem ite_ne_zero_iff' {K : Type} [Zero K] {c : Prop} [Decidable c] {X : K} (h : (if c then X else 0) ≠ 0) :
    c ∧ X ≠ 0 := by
  by_cases hc : c
  · exact ⟨hc, by rwa [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h⟩
  · exact absurd (ite_eq_right_of_eq_false _ _ (eq_false hc)) h

/-- **The reduced operator** of coefficients on `A × B × C` over a ring with an involution:
`M(b, b') = ∑_{a, c} t(a, b, c) σ(t(a, b', c))`. -/
def redOpK {K : Type} [CommRing K] (σ : K →+* K) {ιA ιB ιC : Type} [Fintype ιA] [Fintype ιC]
    (t : ιA × ιB × ιC → K) : Matrix ιB ιB K :=
  Matrix.of fun b b' => ∑ a, ∑ c, t (a, b, c) * σ (t (a, b', c))

/-- **The reduced operator after an operator on the middle interval** is the operator, the reduced operator and the
conjugate transpose of the operator: `M' = P M P*`; its trace is the squared norm of the new coefficients. -/
theorem redOpK_apply {K : Type} [CommRing K] (σ : K →+* K) {ιA ιB ιC ιO : Type} [Fintype ιA] [Fintype ιB]
    [Fintype ιC] (t : ιA × ιB × ιC → K) (Pm : Matrix ιO ιB K) :
    redOpK σ (fun i : ιA × ιO × ιC => ∑ b, Pm i.2.1 b * t (i.1, b, i.2.2)) =
      Pm * redOpK σ t * (Pm.map σ)ᵀ := by
  ext o o'
  simp only [redOpK, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, map_sum,
    map_mul, Finset.sum_mul, Finset.mul_sum]
  calc ∑ a, ∑ c, ∑ b', ∑ b, Pm o b * t (a, b, c) * (σ (Pm o' b') * σ (t (a, b', c)))
      = ∑ a, ∑ b', ∑ c, ∑ b, Pm o b * t (a, b, c) * (σ (Pm o' b') * σ (t (a, b', c))) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b', ∑ b, ∑ c, Pm o b * t (a, b, c) * (σ (Pm o' b') * σ (t (a, b', c))) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => Finset.sum_comm
    _ = ∑ b', ∑ a, ∑ b, ∑ c, Pm o b * t (a, b, c) * (σ (Pm o' b') * σ (t (a, b', c))) := Finset.sum_comm
    _ = ∑ b', ∑ b, ∑ a, ∑ c, Pm o b * t (a, b, c) * (σ (Pm o' b') * σ (t (a, b', c))) :=
        Finset.sum_congr rfl fun b' _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        ring

section Reorder

variable {K : Type} [CommRing K]

/-- An interleaving of a sixfold sum. -/
theorem sum_interleave3 {α β γ δ ε ζ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    [Fintype ζ] (F : α → β → γ → δ → ε → ζ → K) :
    ∑ a, ∑ b, ∑ c, ∑ x, ∑ y, ∑ z, F a b c x y z = ∑ a, ∑ x, ∑ b, ∑ y, ∑ c, ∑ z, F a b c x y z := by
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ b, ∑ c, ∑ x, ∑ y, ∑ z, F a b c x y z = ∑ b, ∑ x, ∑ c, ∑ y, ∑ z, F a b c x y z :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ x, ∑ b, ∑ c, ∑ y, ∑ z, F a b c x y z := Finset.sum_comm
    _ = ∑ x, ∑ b, ∑ y, ∑ c, ∑ z, F a b c x y z :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- A triple finite sum can be reversed. -/
theorem sum_rev3_comm {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → K) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ b, ∑ a, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, F a b c := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- Three sums over pairs are the sums over the first components, then over the second components. -/
theorem sum_pairs3 {α β γ δ ε ζ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    [Fintype ζ] (F : α × δ → β × ε → γ × ζ → K) :
    ∑ p, ∑ q, ∑ r, F p q r = ∑ a, ∑ b, ∑ c, ∑ x, ∑ y, ∑ z, F (a, x) (b, y) (c, z) := by
  rw [sum_interleave3 (fun a b c x y z => F (a, x) (b, y) (c, z)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]

end Reorder

section LetterwiseAppend

variable {n N : ℕ} (letter : CompiledLetter N → Fin n) (s : Fin n → ℕ) {d : ℕ} {Λ : Type}
  (P : CompiledLetter N → Λ → Λ → List (Fin d) → Prop)

/-- **The conditions letter by letter on a word followed by a word**, at glued label paths, split. -/
theorem letterwiseAt_append : ∀ (l u : List (CompiledLetter N)) (pl pu : List Λ) (cl cu : List (Fin d)),
    pl.length = l.length + 1 → cl.length = strandLen s (l.map letter) → pl.getLast? = pu.head? →
      (LetterwiseAt letter s P (l ++ u) (glueP pl pu) (cl ++ cu) ↔
        LetterwiseAt letter s P l pl cl ∧ LetterwiseAt letter s P u pu cu)
  | [], u, pl, pu, cl, cu, hpl, hcl, hj => by
    obtain ⟨h, rfl⟩ : ∃ h, pl = [h] := match pl, hpl with | [h], _ => ⟨h, rfl⟩
    have hcl' : cl = [] := List.eq_nil_of_length_eq_zero (by rw [hcl]; rfl)
    subst hcl'
    have hg : glueP [h] pu = pu := by
      rw [glueP, List.singleton_append]
      exact List.cons_head?_tail (by rw [← hj]; rfl)
    rw [List.nil_append, List.nil_append, hg]
    exact ⟨fun h' => ⟨rfl, h'⟩, fun h' => h'.2⟩
  | x :: l, u, pl, pu, cl, cu, hpl, hcl, hj => by
    obtain ⟨m, l1, ls, rfl⟩ : ∃ m l1 ls, pl = m :: l1 :: ls := match pl, hpl with
      | m :: l1 :: ls, _ => ⟨m, l1, ls, rfl⟩
    rw [List.map_cons, strandLen_cons] at hcl
    have e : glueP (m :: l1 :: ls) pu = m :: l1 :: (ls ++ pu.tail) := rfl
    rw [List.cons_append, e]
    simp only [LetterwiseAt]
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      show l1 :: (ls ++ pu.tail) = glueP (l1 :: ls) pu from rfl,
      letterwiseAt_append l u (l1 :: ls) pu (cl.drop (s (letter x))) cu (by simpa using hpl)
        (by rw [List.length_drop]; omega) (by rwa [List.getLast?_cons_cons] at hj), and_assoc]

end LetterwiseAppend

section Exteriors

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) (σ : K →+* K) {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **The coefficients at an exterior label are the coefficients over all exteriors whose path of `L` starts at that
label.** -/
theorem stateCoefAt_eq_ite (g : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) {M : List (Fin n)}
    (Q : PExpr A inp out [] M) (lw uw rw : List (Fin n)) (hlen : M.length = lw.length + (uw.length + rw.length))
    (y : Λ) (i : PathIdx Λ s d lw × PathIdx Λ s d uw × PathIdx Λ s d rw) :
    stateCoefAt s g Q lw uw rw y i = if i.1.1 0 = y then stateCoefAll s g Q lw uw rw i else 0 := by
  obtain ⟨⟨pl, dl⟩, ⟨pu, du⟩, ⟨pr, dr⟩⟩ := i
  rw [stateCoefAll_apply, stateCoefAt_apply]
  dsimp only
  by_cases hy : pl 0 = y
  · subst hy
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hy)]
    by_cases hj : pl (Fin.last _) = pu 0 ∧ pu (Fin.last _) = pr 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)]
      by_contra hne
      obtain ⟨hh, -⟩ := lkval_ends s g Q _ _ _ _ (by rw [length_glue3, hlen]; omega) rfl hne
      rw [head?_glue3, List.head?_singleton, Option.some.injEq] at hh
      exact hy hh
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]

/-- **The reduced operator over all exteriors is the sum of the reduced operators at the exterior labels.** -/
theorem redOpK_stateCoefAll (g : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) {M : List (Fin n)}
    (Q : PExpr A inp out [] M) (lw uw rw : List (Fin n)) (hlen : M.length = lw.length + (uw.length + rw.length)) :
    redOpK σ (stateCoefAll s g Q lw uw rw) = ∑ y, redOpK σ (stateCoefAt s g Q lw uw rw y) := by
  ext b b'
  simp only [redOpK, Matrix.of_apply, Matrix.sum_apply]
  symm
  calc ∑ y, ∑ a, ∑ c, stateCoefAt s g Q lw uw rw y (a, b, c) * σ (stateCoefAt s g Q lw uw rw y (a, b', c))
      = ∑ a, ∑ y, ∑ c, stateCoefAt s g Q lw uw rw y (a, b, c) * σ (stateCoefAt s g Q lw uw rw y (a, b', c)) :=
        Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ y, stateCoefAt s g Q lw uw rw y (a, b, c) * σ (stateCoefAt s g Q lw uw rw y (a, b', c)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        have e : ∀ y, stateCoefAt s g Q lw uw rw y (a, b, c) * σ (stateCoefAt s g Q lw uw rw y (a, b', c)) =
            if a.1 0 = y then stateCoefAll s g Q lw uw rw (a, b, c) * σ (stateCoefAll s g Q lw uw rw (a, b', c))
            else 0 := by
          intro y
          rw [stateCoefAt_eq_ite s g Q lw uw rw hlen, stateCoefAt_eq_ite s g Q lw uw rw hlen]
          by_cases h : a.1 0 = y
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h),
              ite_eq_left_of_eq_true _ _ (eq_true h)]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
              ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul]
        simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **The squared norm of a state at the exterior label `x` is the trace of its reduced operator** on `U`. -/
theorem normSq_eq_trace (g : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) {lw uw rw M : List (Fin n)}
    (hM : M = lw ++ (uw ++ rw)) (Q : PExpr A inp out [] M) (x : Λ) :
    ∑ L : Fin (M.length + 1) → Λ, ∑ D : Fin (strandLen s M) → Fin d,
      σ (PExpr.lkval s g Q (List.ofFn L) (List.ofFn D) [x] []) * PExpr.lkval s g Q (List.ofFn L) (List.ofFn D) [x] [] =
      (redOpK σ (stateCoefAt s g Q lw uw rw x)).trace := by
  subst hM
  have hlen : (lw ++ (uw ++ rw)).length + 1 = lw.length + uw.length + rw.length + 1 := by
    simp only [List.length_append]
    omega
  have hsl : strandLen s (lw ++ (uw ++ rw)) = strandLen s lw + (strandLen s uw + strandLen s rw) := by
    rw [strandLen_append, strandLen_append]
  rw [sum_ofFnL_cast hlen (fun Lp => ∑ D : Fin (strandLen s (lw ++ (uw ++ rw))) → Fin d,
      σ (PExpr.lkval s g Q Lp (List.ofFn D) [x] []) * PExpr.lkval s g Q Lp (List.ofFn D) [x] []),
    sum_glueP3 _ _ _ (fun Lp => ∑ D : Fin (strandLen s (lw ++ (uw ++ rw))) → Fin d,
      σ (PExpr.lkval s g Q Lp (List.ofFn D) [x] []) * PExpr.lkval s g Q Lp (List.ofFn D) [x] [])]
  simp only [Matrix.trace, Matrix.diag, redOpK, Matrix.of_apply]
  conv_rhs => rw [Finset.sum_comm]
  rw [sum_pairs3 (fun a b c => stateCoefAt s g Q lw uw rw x (a, b, c) * σ (stateCoefAt s g Q lw uw rw x (a, b, c)))]
  refine Finset.sum_congr rfl fun pl _ => Finset.sum_congr rfl fun pu _ => Finset.sum_congr rfl fun pr _ => ?_
  by_cases hj : pl (Fin.last _) = pu 0 ∧ pu (Fin.last _) = pr 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hj), sum_ofFnL_cast hsl (fun Ds =>
      σ (PExpr.lkval s g Q (glueP (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr)) Ds [x] []) *
        PExpr.lkval s g Q (glueP (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr)) Ds [x] []),
      sum_ofFnL_split3 _ _ _ (fun Ds =>
      σ (PExpr.lkval s g Q (glueP (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr)) Ds [x] []) *
        PExpr.lkval s g Q (glueP (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr)) Ds [x] [])]
    refine Finset.sum_congr rfl fun dl _ => Finset.sum_congr rfl fun du _ => Finset.sum_congr rfl fun dr _ => ?_
    rw [stateCoefAt_apply, ite_eq_left_of_eq_true _ _ (eq_true hj), mul_comm]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
    symm
    refine Finset.sum_eq_zero fun dl _ => Finset.sum_eq_zero fun du _ => Finset.sum_eq_zero fun dr _ => ?_
    rw [stateCoefAt_apply, ite_eq_right_of_eq_false _ _ (eq_false hj), zero_mul]

end Exteriors

namespace Ribbon

section Trace

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (s : Fin T.letters → ℕ) (σ : K →+* K)
  {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (f : CmpAtom T N → List Λ → List Λ → List (Fin sd) → List (Fin sd) → K) (j : Fin sd → Fin sd)
  (P : CompiledLetter N → Λ → Λ → List (Fin sd) → Prop)

open Classical in
/-- **The four-copy comparison at the exterior label `x` is the trace of the reduced operators** `Tr(M_z^x M_w)`:
the reduced operator of the first copy on `U` at the exterior label `x`, and the reduced operator of the second copy
on `U` over all exteriors, when the cups of the rotations are the pure cups at the labels of their faces (a
condition `P` on the letter half at the outer and the inner label, and the involution `j` on the dual half), and the
second copy vanishes off these conditions on the letters of `L U`. -/
theorem lkval_cmpE_trace (hσ : ∀ z, σ (σ z) = z) (hj : Function.Involutive j)
    (hsd : ∀ x, s (ρ.letter (CompiledLetter.dualL x)) = s (ρ.letter x))
    (hcup : ∀ x (l m : Λ) (a c : List (Fin sd)), a.length = s (ρ.letter (CompiledLetter.dualL x)) →
      f (cmpCup x) [l] [l, m, l] (a ++ c) [] = if P x l m c ∧ a.map j = c.reverse then 1 else 0)
    (l u r : List (CompiledLetter N)) (Q : PExpr (BentAtom T N) inpB (outB ρ) [] ((l ++ u ++ r).map ρ.letter))
    (hsupp : ∀ (pl : Fin ((l.map ρ.letter).length + 1) → Λ) (pu : Fin ((u.map ρ.letter).length + 1) → Λ)
      (pr : Fin ((r.map ρ.letter).length + 1) → Λ) (cl : Fin (strandLen s (l.map ρ.letter)) → Fin sd)
      (cu : Fin (strandLen s (u.map ρ.letter)) → Fin sd) (cr : Fin (strandLen s (r.map ρ.letter)) → Fin sd) (y : Λ),
      PExpr.lkval s (fun a => f (true, a)) Q (glueP (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr))
        (List.ofFn cl ++ (List.ofFn cu ++ List.ofFn cr)) [y] [] ≠ 0 →
      LetterwiseAt ρ.letter s P (l ++ u) (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn cl ++ List.ofFn cu))
    (x : Λ) :
    PExpr.lkval s (kerRL σ f) (cmpE ρ l u r Q) [x] [] [x] [] =
      (redOpK σ (stateCoefAt s (fun a => f (false, a)) Q (l.map ρ.letter) (u.map ρ.letter) (r.map ρ.letter) x) *
        redOpK σ (stateCoefAll s (fun a => f (true, a)) Q (l.map ρ.letter) (u.map ρ.letter)
          (r.map ρ.letter))).trace := by
  set cF := stateCoefAt s (fun a => f (false, a)) Q (l.map ρ.letter) (u.map ρ.letter) (r.map ρ.letter) x with hcF
  set cT := stateCoefAll s (fun a => f (true, a)) Q (l.map ρ.letter) (u.map ρ.letter) (r.map ρ.letter) with hcT
  have hR : (redOpK σ cF * redOpK σ cT).trace =
      ∑ l1, ∑ ue, ∑ r1, σ (cF (l1, ue, r1)) * ∑ ud, redOpK σ cT ue ud * cF (l1, ud, r1) := by
    have hMF : ∀ b b', redOpK σ cF b b' = ∑ a, ∑ c, cF (a, b, c) * σ (cF (a, b', c)) := fun _ _ => rfl
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hMF, Finset.mul_sum]
    symm
    calc ∑ l1, ∑ ue, ∑ r1, ∑ ud, σ (cF (l1, ue, r1)) * (redOpK σ cT ue ud * cF (l1, ud, r1))
        = ∑ ue, ∑ l1, ∑ r1, ∑ ud, σ (cF (l1, ue, r1)) * (redOpK σ cT ue ud * cF (l1, ud, r1)) :=
          Finset.sum_comm
      _ = ∑ ue, ∑ l1, ∑ ud, ∑ r1, σ (cF (l1, ue, r1)) * (redOpK σ cT ue ud * cF (l1, ud, r1)) :=
          Finset.sum_congr rfl fun ue _ => Finset.sum_congr rfl fun l1 _ => Finset.sum_comm
      _ = ∑ ue, ∑ ud, ∑ l1, ∑ r1, σ (cF (l1, ue, r1)) * (redOpK σ cT ue ud * cF (l1, ud, r1)) :=
          Finset.sum_congr rfl fun ue _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun ue _ => Finset.sum_congr rfl fun ud _ =>
            Finset.sum_congr rfl fun l1 _ => Finset.sum_congr rfl fun r1 _ => ?_
          ring
  have hA : ∀ l1 ue r1, ∑ ud, redOpK σ cT ue ud * cF (l1, ud, r1) =
      ∑ pr2, ∑ pl2, ∑ pu_d, ∑ er, ∑ el, ∑ du,
        cT ((pl2, el), ue, (pr2, er)) * σ (cT ((pl2, el), (pu_d, du), (pr2, er))) * cF (l1, (pu_d, du), r1) := by
    intro l1 ue r1
    have hMT : ∀ b b', redOpK σ cT b b' = ∑ a, ∑ c, cT (a, b, c) * σ (cT (a, b', c)) := fun _ _ => rfl
    simp only [hMT, Finset.sum_mul]
    rw [sum_rev3_comm (fun ud l2 r2 => cT (l2, ue, r2) * σ (cT (l2, ud, r2)) * cF (l1, ud, r1))]
    exact sum_pairs3 (fun r2 l2 ud => cT (l2, ue, r2) * σ (cT (l2, ud, r2)) * cF (l1, ud, r1))
  rw [hR, sum_pairs3 (fun l1 ue r1 => σ (cF (l1, ue, r1)) * ∑ ud, redOpK σ cT ue ud * cF (l1, ud, r1))]
  rw [cmpE, lkval_four s σ f hσ List.map_append _ _ _ _ _ _ _ x]
  rw [lkval_embedR_copyAt s σ f false Q]
  refine Finset.sum_congr rfl fun pl1 _ => Finset.sum_congr rfl fun pu_e _ => Finset.sum_congr rfl fun pr1 _ =>
    Finset.sum_congr rfl fun dl _ => Finset.sum_congr rfl fun eu _ => Finset.sum_congr rfl fun dr _ => ?_
  rw [hA]
  by_cases hj1 : pl1 (Fin.last _) = pu_e 0 ∧ pu_e (Fin.last _) = pr1 0
  swap
  · have hcF0 : cF ((pl1, dl), (pu_e, eu), (pr1, dr)) = 0 := by
      rw [hcF, stateCoefAt_apply, ite_eq_right_of_eq_false _ _ (eq_false hj1)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hj1), hcF0, map_zero, zero_mul]
  have hcFe : cF ((pl1, dl), (pu_e, eu), (pr1, dr)) = PExpr.lkval s (fun a => f (false, a)) Q
      (glueP (glueP (List.ofFn pl1) (List.ofFn pu_e)) (List.ofFn pr1)) (List.ofFn dl ++ (List.ofFn eu ++ List.ofFn dr))
      [x] [] := by
    rw [hcF, stateCoefAt_apply, ite_eq_left_of_eq_true _ _ (eq_true hj1)]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hj1), hcFe]
  apply congrArg (HMul.hMul _)
  refine Finset.sum_congr rfl fun pr2 _ => Finset.sum_congr rfl fun pl2 _ => Finset.sum_congr rfl fun pu_d _ =>
    Finset.sum_congr rfl fun er _ => Finset.sum_congr rfl fun el _ => Finset.sum_congr rfl fun du _ => ?_
  rw [hcT, hcF, stateCoefAll_apply, stateCoefAll_apply, stateCoefAt_apply]
  by_cases hC : ((pr2 (Fin.last _) = pl2 0 ∧ pl2 (Fin.last _) = pu_d 0) ∧ pr2 0 = pu_e (Fin.last _) ∧
      pu_d (Fin.last _) = pu_e (Fin.last _)) ∧ pu_e 0 = pl2 (Fin.last _)
  · obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, c5⟩ := hC
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨c1, c2⟩, c3, c4⟩), ite_eq_left_of_eq_true _ _ (eq_true c5),
      ite_eq_left_of_eq_true _ _ (eq_true (show pl2 (Fin.last _) = pu_e 0 ∧ pu_e (Fin.last _) = pr2 0 from
        ⟨c5.symm, c3.symm⟩)),
      ite_eq_left_of_eq_true _ _ (eq_true (show pl2 (Fin.last _) = pu_d 0 ∧ pu_d (Fin.last _) = pr2 0 from
        ⟨c2, c4.trans c3.symm⟩)),
      ite_eq_left_of_eq_true _ _ (eq_true (show pl1 (Fin.last _) = pu_d 0 ∧ pu_d (Fin.last _) = pr1 0 from
        ⟨hj1.1.trans (c5.trans c2), c4.trans hj1.2⟩))]
    rw [glueP_assoc (List.ofFn pr2) (List.ofFn pu_d) (ne_nil_ofFn_succ pl2),
      lkval_rotWordEP ρ.letter cmpCup (fun _ => rfl) (fun _ => rfl) s σ f j P hj hsd hcup (l ++ u) _
        (List.ofFn pr2) (glueP (List.ofFn pl2) (List.ofFn pu_d)) (m₀ := pr2 (Fin.last _)) (List.ofFn er)
        (List.ofFn el ++ List.ofFn du) (pu_e (Fin.last _)) List.length_ofFn
        (by rw [length_glueP _ _ List.length_ofFn, List.length_ofFn]; simp only [List.length_map, List.length_append];
            omega)
        (getLast?_ofFn_succ pr2) (by rw [head?_glueP _ (ne_nil_ofFn_succ pl2), head?_ofFn_succ, c1]) List.length_ofFn
        (by rw [List.length_append, List.length_ofFn, List.length_ofFn, List.map_append, strandLen_append]),
      ite_eq_left_of_eq_true _ _ (eq_true (show (List.ofFn pr2).head? = some (pu_e (Fin.last _)) ∧
        (glueP (List.ofFn pl2) (List.ofFn pu_d)).getLast? = some (pu_e (Fin.last _)) from
        ⟨by rw [head?_ofFn_succ, c3],
          by rw [getLast?_glueP (by rw [getLast?_ofFn_succ, head?_ofFn_succ, c2]), getLast?_ofFn_succ, c4]⟩)),
      ← List.append_assoc (List.ofFn eu) (List.ofFn er) (List.ofFn el),
      lkval_rotWordEP ρ.letter cmpCup (fun _ => rfl) (fun _ => rfl) s σ f j P hj hsd hcup l _
        (glueP (List.ofFn pu_e) (List.ofFn pr2)) (List.ofFn pl2) (m₀ := pr2 (Fin.last _))
        (List.ofFn eu ++ List.ofFn er) (List.ofFn el) (pu_e 0)
        (by rw [length_glueP _ _ List.length_ofFn, List.length_ofFn, List.length_append]; omega)
        (by simp only [List.length_ofFn, List.length_map])
        (by rw [getLast?_glueP (by rw [getLast?_ofFn_succ, head?_ofFn_succ, c3]), getLast?_ofFn_succ])
        (by rw [head?_ofFn_succ, c1])
        (by rw [List.length_append, List.length_ofFn, List.length_ofFn, strandLen_append]) List.length_ofFn,
      ite_eq_left_of_eq_true _ _ (eq_true (show (glueP (List.ofFn pu_e) (List.ofFn pr2)).head? = some (pu_e 0) ∧
        (List.ofFn pl2).getLast? = some (pu_e 0) from
        ⟨by rw [head?_glueP _ (ne_nil_ofFn_succ pu_e), head?_ofFn_succ], by rw [getLast?_ofFn_succ, c5]⟩)),
      lkval_castP, lkval_castP, lkval_embedR_copyAt s σ f true Q, c1,
      List.append_assoc (List.ofFn el) (List.ofFn du) (List.ofFn er),
      ← glueP_assoc (List.ofFn pl2) (List.ofFn pr2) (ne_nil_ofFn_succ pu_e)]
    have hd : (if LetterwiseAt ρ.letter s P (l ++ u) (glueP (List.ofFn pl2) (List.ofFn pu_d))
        (List.ofFn el ++ List.ofFn du) then (1 : K) else 0) *
        PExpr.lkval s (fun a => f (true, a)) Q (glueP (glueP (List.ofFn pl2) (List.ofFn pu_d)) (List.ofFn pr2))
          (List.ofFn el ++ (List.ofFn du ++ List.ofFn er)) [pl2 0] [] =
        PExpr.lkval s (fun a => f (true, a)) Q (glueP (glueP (List.ofFn pl2) (List.ofFn pu_d)) (List.ofFn pr2))
          (List.ofFn el ++ (List.ofFn du ++ List.ofFn er)) [pl2 0] [] := by
      by_cases h0 : PExpr.lkval s (fun a => f (true, a)) Q (glueP (glueP (List.ofFn pl2) (List.ofFn pu_d))
          (List.ofFn pr2)) (List.ofFn el ++ (List.ofFn du ++ List.ofFn er)) [pl2 0] [] = 0
      · rw [h0, mul_zero]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hsupp pl2 pu_d pr2 el du er (pl2 0) h0)), one_mul]
    have he : (if LetterwiseAt ρ.letter s P l (List.ofFn pl2) (List.ofFn el) then (1 : K) else 0) *
        PExpr.lkval s (fun a => f (true, a)) Q (glueP (glueP (List.ofFn pl2) (List.ofFn pu_e)) (List.ofFn pr2))
          (List.ofFn el ++ (List.ofFn eu ++ List.ofFn er)) [pl2 0] [] =
        PExpr.lkval s (fun a => f (true, a)) Q (glueP (glueP (List.ofFn pl2) (List.ofFn pu_e)) (List.ofFn pr2))
          (List.ofFn el ++ (List.ofFn eu ++ List.ofFn er)) [pl2 0] [] := by
      by_cases h0 : PExpr.lkval s (fun a => f (true, a)) Q (glueP (glueP (List.ofFn pl2) (List.ofFn pu_e))
          (List.ofFn pr2)) (List.ofFn el ++ (List.ofFn eu ++ List.ofFn er)) [pl2 0] [] = 0
      · rw [h0, mul_zero]
      · have hw := hsupp pl2 pu_e pr2 el eu er (pl2 0) h0
        rw [letterwiseAt_append ρ.letter s P l u (List.ofFn pl2) (List.ofFn pu_e) (List.ofFn el) (List.ofFn eu)
          (by simp only [List.length_ofFn, List.length_map]) List.length_ofFn
          (by rw [getLast?_ofFn_succ, head?_ofFn_succ, c5])] at hw
        rw [ite_eq_left_of_eq_true _ _ (eq_true hw.1), one_mul]
    rw [hd, he]
    ring
  · have hL : (if (pr2 (Fin.last _) = pl2 0 ∧ pl2 (Fin.last _) = pu_d 0) ∧ pr2 0 = pu_e (Fin.last _) ∧
        pu_d (Fin.last _) = pu_e (Fin.last _) then
        σ (PExpr.lkval s (kerRL σ f) (rotWordE ρ.letter cmpCup (fun _ => rfl) (fun _ => rfl) (l ++ u)
            (r := r.map ρ.letter) (castP rfl (by simp) (PExpr.embedR (PExpr.copyAt true Q))))
          (glueP (glueP (List.ofFn pr2) (List.ofFn pl2)) (List.ofFn pu_d))
          (List.ofFn er ++ (List.ofFn el ++ List.ofFn du)) [pu_e (Fin.last _)] []) *
        (if pu_e 0 = pl2 (Fin.last _) then
          PExpr.lkval s (kerRL σ f) (rotWordE ρ.letter cmpCup (fun _ => rfl) (fun _ => rfl) l
              (r := u.map ρ.letter ++ r.map ρ.letter) (castP rfl (by simp) (PExpr.embedR (PExpr.copyAt true Q))))
            (glueP (glueP (List.ofFn pu_e) (List.ofFn pr2)) (List.ofFn pl2))
            (List.ofFn eu ++ (List.ofFn er ++ List.ofFn el)) [pu_e 0] [] *
          PExpr.lkval s (fun a => f (false, a)) Q (glueP (glueP (List.ofFn pl1) (List.ofFn pu_d)) (List.ofFn pr1))
            (List.ofFn dl ++ (List.ofFn du ++ List.ofFn dr)) [x] []
        else 0) else 0) = 0 := by
      by_cases h1 : (pr2 (Fin.last _) = pl2 0 ∧ pl2 (Fin.last _) = pu_d 0) ∧ pr2 0 = pu_e (Fin.last _) ∧
          pu_d (Fin.last _) = pu_e (Fin.last _)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_right_of_eq_false _ _ (eq_false fun h5 => hC ⟨h1, h5⟩), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    rw [hL]
    symm
    by_contra hne
    obtain ⟨⟨he1, he2⟩, hTe⟩ := ite_ne_zero_iff' (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have hσd := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    obtain ⟨⟨hd1, hd2⟩, -⟩ := ite_ne_zero_iff' (fun h => hσd (by rw [h, map_zero]))
    obtain ⟨-, hlast⟩ := lkval_ends s (fun a => f (true, a)) Q _ _ _ _
      (by rw [length_glue3]; simp only [List.length_map, List.length_append]) rfl hTe
    rw [getLast?_glue3 _ _ _ he1 he2, List.getLast?_singleton, Option.some.injEq] at hlast
    exact hC ⟨⟨⟨hlast, hd1⟩, he2.symm, hd2.trans he2.symm⟩, he1.symm⟩

end Trace

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
