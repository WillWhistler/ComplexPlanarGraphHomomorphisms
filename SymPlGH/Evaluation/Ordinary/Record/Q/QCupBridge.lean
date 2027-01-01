module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpLinks

@[expose] public section

attribute [local simp] Function.swap

/-!
# The selection of the second exterior in the comparison of a type Q record

The trace formula sums over the second exterior $y$; at fixed $x$ the template itself selects one $y$. Propagate
over the first $L$, then back over the bent second $L$; the cancellations are on the propagated path supports, and
the second state vanishes off its path, so only this $y$ can meet the end of the first $L$ (Lemma 17.26).

An expression is **determined at an input label path** (`DetAt`) when its labelled evaluation at that input is a
fixed matrix at one output path and zero at the others. Determination passes through compositions, tensor products and
identities (`detAt_comp`, `detAt_tensor`, `detAt_id`), as for propagated labelled tables. A cup of a letter is not
determined: its middle label is free. In a rotation the cap after it forces the label after the first letter of the
rotated state to be the outer label, and when the rotated state is determined at every exterior with an injective
label after its first letter, only one middle label survives (`detAt_rotLetterG`). For a state whose labels follow a
closed walk the rotated labels follow the rotated walk (`rotPath_wiresPath`), so the rotation by a list of letters is
determined at the label after the rotated letters, with the value of the rotation at the local matrices of the global
label whose walk selects the middle labels (`detAt_rotWordG`). Reflections of closed-left states determined at every
exterior are determined (`detAt_flipG_closed`), and reflections and maps of atoms act on values as on labelled
evaluations (`value_flipG`, `value_mapAtomsG`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

/-! ## Determined labelled evaluations -/

section Det

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {A : Type} {inp out : A → List (Fin n)}
  (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)

/-- **An expression is determined at an input label path**: its labelled evaluation at that input is the matrix `M`
at the output path `q₀` and zero at the other output paths. -/
def DetAt {u v : List (Fin n)} (e : PExpr A inp out u v) (p : Path Λ u) (q₀ : Path Λ v)
    (M : Matrix (WordIdx dim v) (WordIdx dim u) K) : Prop :=
  ∀ q j i, lvalB blk e (q, j) (p, i) = if q = q₀ then M j i else 0

/-- The identity expression is determined at every path, with value `1`. -/
theorem detAt_id (w : List (Fin n)) (p : Path Λ w) : DetAt blk (.id w) p p 1 := by
  intro q j i
  show (1 : Matrix (Path Λ w × WordIdx dim w) (Path Λ w × WordIdx dim w) K) (q, j) (p, i) = _
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases hq : q = p <;> simp [hq]

/-- Determined values compose. -/
theorem detAt_comp {u v w : List (Fin n)} {e : PExpr A inp out u v} {f : PExpr A inp out v w} {p : Path Λ u}
    {q₀ : Path Λ v} {r₀ : Path Λ w} {M : Matrix (WordIdx dim v) (WordIdx dim u) K}
    {N' : Matrix (WordIdx dim w) (WordIdx dim v) K} (he : DetAt blk e p q₀ M) (hf : DetAt blk f q₀ r₀ N') :
    DetAt blk (.comp e f) p r₀ (N' * M) := by
  intro r k i
  have ht : ∀ x : Path Λ v × WordIdx dim v, lvalB blk f (r, k) x * lvalB blk e x (p, i) =
      if x.1 = q₀ then (if r = r₀ then N' k x.2 * M x.2 i else 0) else 0 := by
    rintro ⟨q, j⟩
    rw [he q j i]
    by_cases hq : q = q₀
    · subst hq
      rw [hf r k j]
      by_cases hr : r = r₀ <;> simp [hr]
    · simp [hq]
  rw [show lvalB blk (.comp e f) = lvalB blk f * lvalB blk e from rfl, Matrix.mul_apply,
    Finset.sum_congr rfl fun x _ => ht x, Fintype.sum_prod_type, Finset.sum_eq_single q₀
      (fun q _ hq => by simp [hq]) (fun h => absurd (Finset.mem_univ q₀) h)]
  by_cases hr : r = r₀ <;> simp [hr, Matrix.mul_apply]

/-- Determined values tensor. -/
theorem detAt_tensor {u v u' v' : List (Fin n)} {f : PExpr A inp out u v} {g : PExpr A inp out u' v'}
    {p : Path Λ (u ++ u')} {q₁ : Path Λ v} {q₂ : Path Λ v'} {M₁ : Matrix (WordIdx dim v) (WordIdx dim u) K}
    {M₂ : Matrix (WordIdx dim v') (WordIdx dim u') K} (hf : DetAt blk f (pathL u u' p) q₁ M₁)
    (hg : DetAt blk g (pathR u u' p) q₂ M₂) (hm : q₁ (Fin.last _) = q₂ 0) :
    DetAt blk (.tensor f g) p (join v v' q₁ q₂)
      ((M₁ ⊗ₖ M₂).submatrix (appendEquiv dim v v') (appendEquiv dim u u')) := by
  intro q' j i
  simp only [lvalB, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [hf, hg]
  by_cases hq : q' = join v v' q₁ q₂
  · subst hq
    rw [pathL_join, pathR_join v v' q₁ q₂ hm]
    simp
  · have hne : ¬ (pathL v v' q' = q₁ ∧ pathR v v' q' = q₂) := by
      rintro ⟨a, b⟩
      apply hq
      exact path_ext_append v v' (by rw [a, pathL_join]) (by rw [b, pathR_join v v' q₁ q₂ hm])
    simp only [hq, ↓reduceIte]
    by_cases ha : pathL v v' q' = q₁
    · have hb : ¬ pathR v v' q' = q₂ := fun hb => hne ⟨ha, hb⟩
      simp [hb]
    · simp [ha]

/-- A determined expression whose output path does not keep an end label of the input path has the zero matrix. -/
theorem detAt_eq_zero_of_ends {u v : List (Fin n)} {e : PExpr A inp out u v} {p : Path Λ u} {q₀ : Path Λ v}
    {M : Matrix (WordIdx dim v) (WordIdx dim u) K} (h : DetAt blk e p q₀ M)
    (hq : ¬ (q₀ 0 = p 0 ∧ q₀ (Fin.last _) = p (Fin.last _))) : M = 0 := by
  ext j i
  by_contra hji
  exact hq (lvalB_ends_of_ne blk e (q₀, j) (p, i) (by rw [h q₀ j i]; simpa using hji))

/-- An expression determined with the zero matrix is so at every output path. -/
theorem detAt_zero_retarget {u v : List (Fin n)} {e : PExpr A inp out u v} {p : Path Λ u} {q₀ : Path Λ v}
    (h : DetAt blk e p q₀ 0) (q₁ : Path Λ v) : DetAt blk e p q₁ 0 := by
  intro q j i
  rw [h q j i]
  simp

/-- **Tensor products of determined expressions are determined**, at the joined output path: when the two output
paths do not meet, one of the matrices vanishes. -/
theorem detAt_tensor' {u v u' v' : List (Fin n)} {f : PExpr A inp out u v} {g : PExpr A inp out u' v'}
    {p : Path Λ (u ++ u')} {q₁ : Path Λ v} {q₂ : Path Λ v'} {M₁ : Matrix (WordIdx dim v) (WordIdx dim u) K}
    {M₂ : Matrix (WordIdx dim v') (WordIdx dim u') K} (hf : DetAt blk f (pathL u u' p) q₁ M₁)
    (hg : DetAt blk g (pathR u u' p) q₂ M₂) :
    DetAt blk (.tensor f g) p (join v v' q₁ q₂)
      ((M₁ ⊗ₖ M₂).submatrix (appendEquiv dim v v') (appendEquiv dim u u')) := by
  by_cases hm : q₁ (Fin.last _) = q₂ 0
  · exact detAt_tensor blk hf hg hm
  · have h0 : M₁ = 0 ∨ M₂ = 0 := by
      by_contra hc
      obtain ⟨h1, h2⟩ := not_or.mp hc
      obtain ⟨j, i, hji⟩ : ∃ j i, M₁ j i ≠ 0 := by
        by_contra hh
        exact h1 (Matrix.ext fun j i => by_contra fun hji => hh ⟨j, i, hji⟩)
      obtain ⟨j', i', hji'⟩ : ∃ j i, M₂ j i ≠ 0 := by
        by_contra hh
        exact h2 (Matrix.ext fun j i => by_contra fun hji => hh ⟨j, i, hji⟩)
      have e1 := lvalB_ends_of_ne blk f (q₁, j) (pathL u u' p, i) (by rw [hf q₁ j i]; simpa using hji)
      have e2 := lvalB_ends_of_ne blk g (q₂, j') (pathR u u' p, i') (by rw [hg q₂ j' i']; simpa using hji')
      exact hm (e1.2.trans ((pathL_last u u' p).trans e2.1.symm))
    intro q' j i
    simp only [lvalB, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [hf, hg]
    rcases h0 with h0 | h0 <;> simp [h0]

/-- A composition after an expression whose labelled evaluation at an input is a sum of determined pieces. -/
theorem lvalB_comp_sum {ι : Type} [Fintype ι] {u v w : List (Fin n)} {e : PExpr A inp out u v}
    {f : PExpr A inp out v w} {p : Path Λ u} (qf : ι → Path Λ v) (Mf : ι → Matrix (WordIdx dim v) (WordIdx dim u) K)
    (rf : ι → Path Λ w) (Nf : ι → Matrix (WordIdx dim w) (WordIdx dim v) K)
    (he : ∀ q j i, lvalB blk e (q, j) (p, i) = ∑ m, if q = qf m then Mf m j i else 0)
    (hf : ∀ m, DetAt blk f (qf m) (rf m) (Nf m)) :
    ∀ r k i, lvalB blk (.comp e f) (r, k) (p, i) = ∑ m, if r = rf m then (Nf m * Mf m) k i else 0 := by
  intro r k i
  have ht : ∀ x : Path Λ v × WordIdx dim v, lvalB blk f (r, k) x * lvalB blk e x (p, i) =
      ∑ m, if x.1 = qf m then (if r = rf m then Nf m k x.2 * Mf m x.2 i else 0) else 0 := by
    rintro ⟨q, j⟩
    rw [he q j i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hq : q = qf m
    · subst hq
      rw [hf m r k j]
      by_cases hr : r = rf m <;> simp [hr]
    · simp [hq]
  rw [show lvalB blk (.comp e f) = lvalB blk f * lvalB blk e from rfl, Matrix.mul_apply,
    Finset.sum_congr rfl fun x _ => ht x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (qf m) (fun q _ hq => by simp [hq])
    (fun h => absurd (Finset.mem_univ (qf m)) h)]
  by_cases hr : r = rf m <;> simp [hr, Matrix.mul_apply]

/-- A sum of determined pieces of which only one does not vanish is determined. -/
theorem detAt_of_sum {ι : Type} [Fintype ι] [DecidableEq ι] {u v : List (Fin n)} {e : PExpr A inp out u v}
    {p : Path Λ u} (rf : ι → Path Λ v) (Mf : ι → Matrix (WordIdx dim v) (WordIdx dim u) K) (m₀ : ι)
    (h0 : ∀ m, m ≠ m₀ → Mf m = 0) (he : ∀ r k i, lvalB blk e (r, k) (p, i) = ∑ m, if r = rf m then Mf m k i else 0) :
    DetAt blk e p (rf m₀) (Mf m₀) := by
  intro r k i
  rw [he, Finset.sum_eq_single m₀ (fun m _ hm => by rw [h0 m hm]; simp) (fun h => absurd (Finset.mem_univ m₀) h)]

/-- Determined values transport along equal input paths. -/
theorem detAt_congr_in {u v : List (Fin n)} {e : PExpr A inp out u v} {p p' : Path Λ u} {q₀ : Path Λ v}
    {M : Matrix (WordIdx dim v) (WordIdx dim u) K} (h : DetAt blk e p q₀ M) (hp : p = p') : DetAt blk e p' q₀ M := by
  subst hp; exact h

/-- Determined values transport along equal matrices. -/
theorem detAt_congr_mat {u v : List (Fin n)} {e : PExpr A inp out u v} {p : Path Λ u} {q₀ : Path Λ v}
    {M M' : Matrix (WordIdx dim v) (WordIdx dim u) K} (h : DetAt blk e p q₀ M) (hM : M = M') : DetAt blk e p q₀ M' := by
  subst hM; exact h

/-- A tensor product with a zero part has determined value zero. -/
theorem detAt_tensor_zero {u v u' v' : List (Fin n)} {f : PExpr A inp out u v} {g : PExpr A inp out u' v'}
    {p : Path Λ (u ++ u')} {q₁ : Path Λ v} (hf : DetAt blk f (pathL u u' p) q₁ 0) (q : Path Λ (v ++ v')) :
    DetAt blk (.tensor f g) p q 0 := by
  intro q' j i
  simp only [lvalB]
  rw [hf]
  simp

end Det

/-! ## The rotation by a letter selects the middle label of its cup -/

section Rotation

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {A : Type} {inp out : A → List (Fin n)}
  (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
  (M : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
  {X : Type} (lt dl : X → Fin n) (cupA capA : List X → X → A) (hci : ∀ l x, inp (cupA l x) = [])
  (hco : ∀ l x, out (cupA l x) = [dl x, lt x]) (hpi : ∀ l x, inp (capA l x) = [dl x, lt x])
  (hpo : ∀ l x, out (capA l x) = [])

/-- The label path of a cup with outer label `l` and middle label `m`. -/
def cupPath (a b : Fin n) (l m : Λ) : Path Λ [a, b] := ![l, m, l]

/-- **The label path of the rotation**: the outer label and the labels of the rotated state after its first letter. -/
def rotPath (a b : Fin n) (r : List (Fin n)) (l m : Λ) (π : Path Λ (b :: r)) : Path Λ (r ++ [b]) :=
  join [] (r ++ [b]) (atLabel l) (pathR [a, b] (r ++ [b])
    (join [a] ((b :: r) ++ [b]) ![l, m] (join (b :: r) [b] π ![m, l])))

/-- The left part of the cup path is the constant path at `m`. -/
theorem pathL_cupPath_eq (a b : Fin n) (l m : Λ) :
    pathL [] [b] (pathR [a] ([] ++ [b]) (cupPath a b l m)) = atLabel m := by
  funext i
  obtain ⟨i, hi⟩ := i
  have : i = 0 := by simp at hi; omega
  subst this
  rfl

include hci hco hpi hpo in
/-- **The rotation by a letter is determined at its exterior** (Lemma 17.26): when the rotated state is
determined at every exterior with the label after its first letter equal to the outer label exactly at one exterior
`m₀`, the cup has the blocks of its middle labels and the cap is determined vanishing off equal end labels, the
rotation is determined with the value of the rotation at the local matrices of the cup at `m₀`, of the state at `m₀`
and of the cap at the cup path of `m₀`. -/
theorem detAt_rotLetterG (rest : List X) (x : X) {r : List (Fin n)} (E : PExpr A inp out [] (lt x :: r))
    (π : Λ → Path Λ (lt x :: r)) (V : Λ → Matrix (WordIdx dim (lt x :: r)) (WordIdx dim []) K)
    (hE : ∀ m, DetAt blk E (atLabel m) (π m) (V m)) (hπ0 : ∀ m, π m 0 = m) (l m₀ : Λ) (hsel : ∀ m, π m 1 = l ↔ m = m₀)
    (CB : Λ → Matrix (WordIdx dim [dl x, lt x]) (WordIdx dim []) K)
    (hC : ∀ q j i, lvalB blk (castP (hci rest x) (hco rest x) (.atom (cupA rest x))) (q, j) (atLabel l, i) =
      ∑ m, if q = cupPath (dl x) (lt x) l m then CB m j i else 0)
    (CP : Path Λ [dl x, lt x] → Matrix (WordIdx dim []) (WordIdx dim [dl x, lt x]) K)
    (hCap : ∀ p, DetAt blk (castP (hpi rest x) (hpo rest x) (.atom (capA rest x))) p (atLabel (p 0))
      (if p 2 = p 0 then CP p else 0))
    (hvE : PExpr.value dim M E = V m₀)
    (hvC : PExpr.value dim M (castP (hci rest x) (hco rest x) (.atom (cupA rest x))) = CB m₀)
    (hvP : PExpr.value dim M (castP (hpi rest x) (hpo rest x) (.atom (capA rest x))) =
      CP (cupPath (dl x) (lt x) l m₀)) :
    DetAt blk (rotLetterG lt dl cupA capA hci hco hpi hpo rest x E) (atLabel l) (rotPath (dl x) (lt x) r l m₀ (π m₀))
      (PExpr.value dim M (rotLetterG lt dl cupA capA hci hco hpi hpo rest x E)) := by
  classical
  set p2 : Λ → Path Λ ([dl x, lt x] ++ (r ++ [lt x])) := fun m =>
    join [dl x] ((lt x :: r) ++ [lt x]) ![l, m] (join (lt x :: r) [lt x] (π m) ![m, l]) with hp2
  -- the middle part
  have hMid : ∀ m, DetAt blk (.tensor (.id [dl x]) (.tensor E (.id [lt x])) :
      PExpr A inp out ([dl x] ++ ([] ++ [lt x])) ([dl x] ++ ((lt x :: r) ++ [lt x])))
      (cupPath (dl x) (lt x) l m) (p2 m)
      ((((1 : Matrix (WordIdx dim [dl x]) (WordIdx dim [dl x]) K)) ⊗ₖ
        ((V m ⊗ₖ (1 : Matrix (WordIdx dim [lt x]) (WordIdx dim [lt x]) K)).submatrix
          (appendEquiv dim (lt x :: r) [lt x]) (appendEquiv dim [] [lt x]))).submatrix
        (appendEquiv dim [dl x] ((lt x :: r) ++ [lt x])) (appendEquiv dim [dl x] ([] ++ [lt x]))) := by
    intro m
    refine detAt_tensor blk (detAt_congr_in blk (detAt_id blk [dl x] _) ?_)
      (detAt_tensor' blk (detAt_congr_in blk (hE m) (pathL_cupPath_eq (dl x) (lt x) l m).symm)
        (detAt_congr_in blk (detAt_id blk [lt x] _) ?_)) ?_
    · funext i; obtain ⟨i, hi⟩ := i
      rcases i with _ | _ | i <;> first | rfl | (simp at hi)
    · funext i; obtain ⟨i, hi⟩ := i
      rcases i with _ | _ | i <;> first | rfl | (simp at hi)
    · show m = join (lt x :: r) [lt x] (π m) ![m, l] 0
      simp [join, hπ0]
  have f0 : ∀ m, pathL [dl x, lt x] (r ++ [lt x]) (p2 m) 0 = l := fun m => by simp [hp2, pathL, join]
  have f2 : ∀ m, pathL [dl x, lt x] (r ++ [lt x]) (p2 m) 2 = π m 1 := fun m => by
    simp [hp2, pathL, join]
  have f3 : pathL [dl x, lt x] (r ++ [lt x]) (p2 m₀) = cupPath (dl x) (lt x) l m₀ := by
    funext i; obtain ⟨i, hi⟩ := i
    rcases i with _ | _ | _ | i
    · simp [hp2, pathL, join, cupPath]
    · simp [hp2, pathL, join, cupPath]
    · have := (hsel m₀).mpr rfl
      simp [hp2, pathL, join, cupPath, this]
    · simp at hi; omega
  set capM : Λ → Matrix (WordIdx dim (r ++ [lt x])) (WordIdx dim ([dl x, lt x] ++ (r ++ [lt x]))) K := fun m =>
    if π m 1 = l then ((CP (pathL [dl x, lt x] (r ++ [lt x]) (p2 m)) ⊗ₖ
      (1 : Matrix (WordIdx dim (r ++ [lt x])) (WordIdx dim (r ++ [lt x])) K)).submatrix
        (appendEquiv dim [] (r ++ [lt x])) (appendEquiv dim [dl x, lt x] (r ++ [lt x]))) else 0 with hcapM
  have hCapD : ∀ m, DetAt blk (castP rfl (List.nil_append _)
      (.tensor (castP (hpi rest x) (hpo rest x) (.atom (capA rest x))) (.id (r ++ [lt x]))) :
        PExpr A inp out ([dl x, lt x] ++ (r ++ [lt x])) (r ++ [lt x]))
      (p2 m) (rotPath (dl x) (lt x) r l m₀ (π m₀)) (capM m) := by
    intro m
    by_cases hm : π m 1 = l
    · have hmm : m = m₀ := (hsel m).mp hm
      subst hmm
      have h1 := hCap (pathL [dl x, lt x] (r ++ [lt x]) (p2 m))
      rw [f2, f0] at h1
      simp only [hm, ↓reduceIte] at h1
      simp only [hcapM, hm, ↓reduceIte]
      have h2 := detAt_tensor blk (g := .id (r ++ [lt x])) h1 (detAt_id blk (r ++ [lt x]) _) (by
        show l = pathR [dl x, lt x] (r ++ [lt x]) (p2 m) 0
        rw [← pathL_last]
        exact (f2 m).trans hm |>.symm)
      exact h2
    · simp only [hcapM, hm, ↓reduceIte]
      have h1 := hCap (pathL [dl x, lt x] (r ++ [lt x]) (p2 m))
      rw [f2, f0] at h1
      simp only [hm, ↓reduceIte] at h1
      exact detAt_tensor_zero blk h1 _
  have hcol := lvalB_comp_sum blk (fun m => p2 m) _ (fun _ => rotPath (dl x) (lt x) r l m₀ (π m₀)) capM
    (lvalB_comp_sum blk (fun m => cupPath (dl x) (lt x) l m) (fun m => CB m) (fun m => p2 m) _ hC hMid) hCapD
  refine detAt_congr_mat blk (detAt_of_sum blk (fun _ => rotPath (dl x) (lt x) r l m₀ (π m₀)) _ m₀
    (fun m hm => ?_) hcol) ?_
  · have : ¬ π m 1 = l := fun h => hm ((hsel m).mp h)
    simp only [hcapM, this, ↓reduceIte, Matrix.zero_mul]
  · have h0 : π m₀ 1 = l := (hsel m₀).mpr rfl
    show capM m₀ * (_ * CB m₀) = PExpr.value dim M (rotLetterG lt dl cupA capA hci hco hpi hpo rest x E)
    simp only [hcapM, h0, ↓reduceIte, f3]
    rw [← hvC, ← hvP, ← hvE]
    rfl

end Rotation

/-! ## Rotated label paths of a closed walk -/

section Walks

variable {n : ℕ} {Λ : Type} {G : Type} [_root_.Group G] [MulAction G Λ] {D' nC' : ℕ} [NeZero D'] (tagS : Fin D' → G)
  (codeS : Fin nC' → G)

/-- **The rotation of the label path of a closed walk is the label path of the rotated walk**: rotating a state whose
labels follow the walk `v :: vs` from `m` (returning to `m`) moves the exterior to the label after `v` and the walk to
`vs ++ [v]`. -/
theorem rotPath_wiresPath (a b : Fin n) (r : List (Fin n)) (m : Λ) (v : LabVal D' nC') (vs : List (LabVal D' nC'))
    (hlen : vs.length = r.length) (hcl : wiresLabel tagS codeS m (v :: vs) = m) :
    rotPath a b r (wiresLabel tagS codeS m [v]) m (wiresPath tagS codeS m (v :: vs) (w := b :: r)) =
      wiresPath tagS codeS (wiresLabel tagS codeS m [v]) (vs ++ [v]) (w := r ++ [b]) := by
  funext i
  obtain ⟨i, hi⟩ := i
  simp only [List.length_append, List.length_singleton] at hi
  simp only [rotPath, join, pathR, wiresPath, atLabel, List.length_nil, List.length_cons]
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0; rfl
  · have hne : ¬ i ≤ 0 := by omega
    simp only [hne, ↓reduceDIte, Nat.sub_zero]
    have h2 : ¬ 2 + i ≤ 1 := by omega
    simp only [h2, ↓reduceDIte]
    by_cases hr : 2 + i - 1 ≤ r.length + 1
    · simp only [hr, ↓reduceDIte]
      rw [show 2 + i - 1 = i + 1 by omega, List.take_succ_cons, wiresLabel_cons,
        List.take_append_of_le_length (by omega)]
      rfl
    · simp only [hr, ↓reduceDIte]
      have hi' : i = r.length + 1 := by omega
      subst hi'
      rw [List.take_of_length_le (by simp [hlen]), wiresLabel_append,
        show wiresLabel tagS codeS (wiresLabel tagS codeS m [v]) vs = m from hcl]
      simp only [show 0 + 1 + 1 + (r.length + 1) - (0 + 1) - (r.length + 1) = 1 by omega]
      rfl

end Walks

/-! ## The rotation by a list of letters -/

section RotWord

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {A : Type} {inp out : A → List (Fin n)}
  (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)

/-- The labelled evaluation of an expression from the empty word to two letters at an exterior label is the sum over
the middle labels of its entries at the cup paths. -/
theorem lvalB_cup_col {a b : Fin n} (e : PExpr A inp out [] [a, b]) (l : Λ) (q : Path Λ [a, b])
    (j : WordIdx dim [a, b]) (i : WordIdx dim []) :
    lvalB blk e (q, j) (atLabel l, i) =
      ∑ m, if q = cupPath a b l m then lvalB blk e (cupPath a b l m, j) (atLabel l, i) else 0 := by
  by_cases h : lvalB blk e (q, j) (atLabel l, i) = 0
  · rw [h]
    exact (Finset.sum_eq_zero fun m _ => by split_ifs with hq <;> [rw [← hq, h]; rfl]).symm
  · obtain ⟨h0, h2⟩ := lvalB_ends_of_ne blk e _ _ h
    have hq : q = cupPath a b l (q 1) := by
      funext k; obtain ⟨k, hk⟩ := k
      rcases k with _ | _ | _ | k
      · exact h0
      · rfl
      · exact h2
      · simp at hk; omega
    have hinj : ∀ m, q = cupPath a b l m → m = q 1 := fun m hm => by rw [hm]; rfl
    rw [Finset.sum_eq_single (q 1) (fun m _ hm => by
      have : ¬ q = cupPath a b l m := fun h' => hm (hinj m h')
      simp only [this, ↓reduceIte]) (fun h' => absurd (Finset.mem_univ _) h')]
    simp only [← hq, ↓reduceIte]

/-- An expression from two letters to the empty word is determined at every input path, vanishing off equal end
labels. -/
theorem detAt_cap {a b : Fin n} (e : PExpr A inp out [a, b] []) (p : Path Λ [a, b]) :
    DetAt blk e p (atLabel (p 0))
      (if p 2 = p 0 then (fun j i => lvalB blk e (atLabel (p 0), j) (p, i)) else 0) := by
  intro q j i
  have hq : q = atLabel (q 0) := by
    funext k; obtain ⟨k, hk⟩ := k
    have : k = 0 := by simp at hk; omega
    subst this; rfl
  by_cases h : lvalB blk e (q, j) (p, i) = 0
  · rw [h]
    by_cases hq0 : q = atLabel (p 0)
    · subst hq0
      by_cases h2 : p 2 = p 0
      · simp only [h2, ↓reduceIte]; exact h.symm
      · simp [h2]
    · simp [hq0]
  · obtain ⟨h0, hl⟩ := lvalB_ends_of_ne blk e _ _ h
    simp only at h0 hl
    have hq0 : q = atLabel (p 0) := by rw [hq, h0]
    have h2 : p 2 = p 0 := by
      have e1 : q (Fin.last _) = q 0 := rfl
      rw [← h0, ← e1, hl]; rfl
    subst hq0
    simp [h2]

/-- Determined values are preserved by casting along equal words. -/
theorem detAt_castP_wires {G : Type} [_root_.Group G] [MulAction G Λ] {D' nC' : ℕ} [NeZero D'] (tagS : Fin D' → G)
    (codeS : Fin nC' → G) {u v v' : List (Fin n)} (hv : v = v') (e : PExpr A inp out u v) (p : Path Λ u) (y : Λ)
    (ws : List (LabVal D' nC')) (Mx : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (h : DetAt blk e p (wiresPath tagS codeS y ws (w := v)) (PExpr.value dim Mx e)) :
    DetAt blk (castP rfl hv e) p (wiresPath tagS codeS y ws (w := v')) (PExpr.value dim Mx (castP rfl hv e)) := by
  subst hv; exact h

variable {X : Type} (lt dl : X → Fin n) (cupA capA : List X → X → A) (hci : ∀ l x, inp (cupA l x) = [])
  (hco : ∀ l x, out (cupA l x) = [dl x, lt x]) (hpi : ∀ l x, inp (capA l x) = [dl x, lt x])
  (hpo : ∀ l x, out (capA l x) = [])
  {G : Type} [_root_.Group G] [MulAction G Λ] {D' nC' : ℕ} [NeZero D'] (tagS : Fin D' → G) (codeS : Fin nC' → G)

include hci hco hpi hpo in
/-- The rotation by a letter of a state with the zero value has the zero value. -/
theorem value_rotLetterG_zero (M : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) (rest : List X) (x : X)
    {r : List (Fin n)} (E : PExpr A inp out [] (lt x :: r)) (h : PExpr.value dim M E = 0) :
    PExpr.value dim M (rotLetterG lt dl cupA capA hci hco hpi hpo rest x E) = 0 := by
  simp only [rotLetterG, PExpr.value, value_castP, h]
  ext j i
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply]

include hci hco hpi hpo in
/-- **The rotation by a list of letters of a state following a walk is determined** (Lemma 17.26):
when the state is determined at every exterior with the labels of the walk and the value of the state at the local
matrices of a global label, and the local matrices of the cups and caps of the rotation are their blocks at the labels
of the walk from that global label, the rotation is determined at the label after the rotated letters, with the
labels of the rotated walk and the value of the rotation. -/
theorem detAt_rotWordG : ∀ (Lx : List X) {r : List (Fin n)} (E : PExpr A inp out [] (Lx.map lt ++ r))
    (vs : List (LabVal D' nC')) (_hlen : vs.length = (Lx.map lt ++ r).length) (e : Λ ≃ Λ)
    (mat : Λ → ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (_hE : ∀ x, DetAt blk E (atLabel (e x)) (wiresPath tagS codeS (e x) vs) (PExpr.value dim (mat x) E))
    (_hvC : ∀ x i (hi : i < Lx.length),
      PExpr.value dim (mat x) (castP (hci (Lx.drop (i + 1)) Lx[i]) (hco (Lx.drop (i + 1)) Lx[i])
        (.atom (cupA (Lx.drop (i + 1)) Lx[i]))) = fun j k =>
        lvalB blk (castP (hci (Lx.drop (i + 1)) Lx[i]) (hco (Lx.drop (i + 1)) Lx[i])
          (.atom (cupA (Lx.drop (i + 1)) Lx[i])))
          (cupPath (dl Lx[i]) (lt Lx[i]) (wiresLabel tagS codeS (e x) (vs.take (i + 1)))
            (wiresLabel tagS codeS (e x) (vs.take i)), j) (atLabel (wiresLabel tagS codeS (e x) (vs.take (i + 1))), k))
    (_hvP : ∀ x i (hi : i < Lx.length),
      PExpr.value dim (mat x) (castP (hpi (Lx.drop (i + 1)) Lx[i]) (hpo (Lx.drop (i + 1)) Lx[i])
        (.atom (capA (Lx.drop (i + 1)) Lx[i]))) = fun j k =>
        lvalB blk (castP (hpi (Lx.drop (i + 1)) Lx[i]) (hpo (Lx.drop (i + 1)) Lx[i])
          (.atom (capA (Lx.drop (i + 1)) Lx[i])))
          (atLabel (wiresLabel tagS codeS (e x) (vs.take (i + 1))), j)
          (cupPath (dl Lx[i]) (lt Lx[i]) (wiresLabel tagS codeS (e x) (vs.take (i + 1)))
            (wiresLabel tagS codeS (e x) (vs.take i)), k))
    (x : Λ),
    DetAt blk (rotWordG lt dl cupA capA hci hco hpi hpo Lx E)
      (atLabel (wiresLabel tagS codeS (e x) (vs.take Lx.length)))
      (wiresPath tagS codeS (wiresLabel tagS codeS (e x) (vs.take Lx.length))
        (vs.drop Lx.length ++ vs.take Lx.length))
      (PExpr.value dim (mat x) (rotWordG lt dl cupA capA hci hco hpi hpo Lx E))
  | [], r, E, vs, _, e, mat, hE, _, _, x => by
    simp only [List.length_nil, List.take_zero, List.drop_zero, List.append_nil, wiresLabel_nil]
    exact detAt_castP_wires blk tagS codeS _ E _ _ vs (mat x) (hE x)
  | x0 :: Lx', r, E, vs, hlen, e, mat, hE, hvC, hvP, x => by
    obtain _ | ⟨v0, vs'⟩ := vs
    · simp at hlen
    have hlen' : vs'.length = (Lx'.map lt ++ r).length := by simpa using hlen
    let st : Λ ≃ Λ := MulAction.toPerm (labStep tagS codeS v0)
    have hst : ∀ m, wiresLabel tagS codeS m [v0] = st m := fun m => rfl
    -- the rotation by the first letter at every global label
    have hY : ∀ x : Λ, DetAt blk (rotLetterG lt dl cupA capA hci hco hpi hpo Lx' x0 (r := Lx'.map lt ++ r)
        (castP rfl (by simp) E)) (atLabel (st (e x))) (wiresPath tagS codeS (st (e x)) (vs' ++ [v0]))
        (PExpr.value dim (mat x) (rotLetterG lt dl cupA capA hci hco hpi hpo Lx' x0 (r := Lx'.map lt ++ r)
          (castP rfl (by simp) E))) := by
      intro x
      have h := detAt_rotLetterG blk (mat x) lt dl cupA capA hci hco hpi hpo Lx' x0 (castP rfl (by simp) E)
        (fun m => wiresPath tagS codeS m (v0 :: vs')) (fun m => PExpr.value dim (mat (e.symm m)) E)
        (fun m => by have h1 := hE (e.symm m); rw [Equiv.apply_symm_apply] at h1; exact h1)
        (fun m => rfl) (st (e x)) (e x) (fun m => by
          show wiresLabel tagS codeS m [v0] = st (e x) ↔ m = e x
          rw [hst]; exact st.injective.eq_iff)
        _ (lvalB_cup_col blk _ (st (e x))) _ (detAt_cap blk _)
        (by simp only [Equiv.symm_apply_apply]; rfl) (hvC x 0 (by simp)) (hvP x 0 (by simp))
      by_cases hcl0 : wiresLabel tagS codeS (e x) (v0 :: vs') = e x
      · have hp := rotPath_wiresPath tagS codeS (dl x0) (lt x0) (Lx'.map lt ++ r) (e x) v0 vs' hlen' hcl0
        exact fun q j i => (h q j i).trans (by rw [show rotPath (dl x0) (lt x0) ((List.map lt Lx').append r)
          (st (e x)) (e x) (wiresPath tagS codeS (e x) (v0 :: vs')) = _ from hp]; rfl)
      · have hV : PExpr.value dim (mat x) E = 0 := by
          refine detAt_eq_zero_of_ends blk (hE x) fun ⟨_, h2⟩ => hcl0 ?_
          have h3 : wiresLabel tagS codeS (e x) ((v0 :: vs').take ((x0 :: Lx').map lt ++ r).length) = e x := h2
          rwa [List.take_of_length_le (by simp [hlen'])] at h3
        have hR := value_rotLetterG_zero lt dl cupA capA hci hco hpi hpo (mat x) Lx' x0 (r := Lx'.map lt ++ r)
          (castP rfl (by simp) E)
          (by rw [value_castP, hV]; simp)
        rw [hR] at h ⊢
        exact detAt_zero_retarget blk h _
    have hk : Lx'.length ≤ vs'.length := by rw [hlen']; simp
    have hlen₁ : (vs' ++ [v0]).length = (Lx'.map lt ++ (r ++ [lt x0])).length := by
      simp only [List.length_append, List.length_map, List.length_singleton] at hlen' ⊢; omega
    have hw : (Lx'.map lt ++ r) ++ [lt x0] = Lx'.map lt ++ (r ++ [lt x0]) := List.append_assoc _ _ _
    have IH := detAt_rotWordG Lx' (castP rfl hw (rotLetterG lt dl cupA capA hci hco hpi hpo Lx' x0
      (r := Lx'.map lt ++ r) (castP rfl (by simp) E))) (vs' ++ [v0]) hlen₁ (e.trans st) mat
      (fun x => detAt_castP_wires blk tagS codeS hw _ _ _ _ (mat x) (hY x))
      (fun x i hi => by
        have h := hvC x (i + 1) (by simp; omega)
        rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
        exact h)
      (fun x i hi => by
        have h := hvP x (i + 1) (by simp; omega)
        rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
        exact h) x
    have hw' : (r ++ [lt x0]) ++ Lx'.map lt = r ++ (x0 :: Lx').map lt := by simp
    have h := detAt_castP_wires blk tagS codeS hw' _ _ _ _ (mat x) IH
    have e1 : wiresLabel tagS codeS ((e.trans st) x) ((vs' ++ [v0]).take Lx'.length) =
        wiresLabel tagS codeS (e x) ((v0 :: vs').take (x0 :: Lx').length) := by
      rw [List.take_append_of_le_length hk]; rfl
    have e2 : (vs' ++ [v0]).drop Lx'.length ++ (vs' ++ [v0]).take Lx'.length =
        (v0 :: vs').drop (x0 :: Lx').length ++ (v0 :: vs').take (x0 :: Lx').length := by
      rw [List.take_append_of_le_length hk, List.drop_append_of_le_length hk]
      simp
    rw [e1, e2] at h
    exact h

end RotWord

/-! ## Reflections and maps of atoms at the local matrices -/

section Flip

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {A : Type} {inp out : A → List (Fin n)}
  (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
  (σ : K →+* K) (sw : A → A) (hi : ∀ a, inp (sw a) = out a) (ho : ∀ a, out (sw a) = inp a)

/-- **The reflection along an exchange of the atoms has the conjugate transposed value**, when every exchanged atom,
transported to the reversed words, has the conjugate transposed local matrix. -/
theorem value_flipG (Mx : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (hsw : ∀ a, PExpr.value dim Mx (castP (hi a) (ho a) (.atom (sw a))) = (Mx a)ᵀ.map σ) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      PExpr.value dim Mx (PExpr.flipG sw hi ho e) = (PExpr.value dim Mx e)ᵀ.map σ
  | _, _, .atom a => hsw a
  | _, _, .id _ => by
    show (1 : Matrix _ _ K) = (1 : Matrix _ _ K)ᵀ.map σ
    rw [Matrix.transpose_one, Matrix.map_one σ σ.map_zero σ.map_one]
  | _, _, .comp e₁ e₂ => by
    show PExpr.value dim Mx (PExpr.flipG sw hi ho e₁) * PExpr.value dim Mx (PExpr.flipG sw hi ho e₂) =
      (PExpr.value dim Mx e₂ * PExpr.value dim Mx e₁)ᵀ.map σ
    rw [value_flipG Mx hsw e₁, value_flipG Mx hsw e₂, Matrix.transpose_mul, Matrix.map_mul]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') e₁ e₂ => by
    show (PExpr.value dim Mx (PExpr.flipG sw hi ho e₁) ⊗ₖ (1 : Matrix (WordIdx dim u') (WordIdx dim u') K)).submatrix
        (appendEquiv dim u u') (appendEquiv dim v u') *
      ((1 : Matrix (WordIdx dim v) (WordIdx dim v) K) ⊗ₖ PExpr.value dim Mx (PExpr.flipG sw hi ho e₂)).submatrix
        (appendEquiv dim v u') (appendEquiv dim v v') =
      ((PExpr.value dim Mx e₁ ⊗ₖ PExpr.value dim Mx e₂).submatrix
        (appendEquiv dim v v') (appendEquiv dim u u'))ᵀ.map σ
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      value_flipG Mx hsw e₁, value_flipG Mx hsw e₂]
    ext y x
    simp [Matrix.kroneckerMap_apply, map_mul]

/-- **The reflection of a closed-left state determined at every exterior** is determined at the label path of every
exterior, with the conjugate transposed matrix. -/
theorem detAt_flipG_closed (hsw : ∀ a, lvalB blk (castP (hi a) (ho a) (.atom (sw a))) = (lvalB blk (.atom a))ᵀ.map σ)
    {w : List (Fin n)} (Z : PExpr A inp out [] w) (πZ : Λ → Path Λ w)
    (VZ : Λ → Matrix (WordIdx dim w) (WordIdx dim []) K) (hZ : ∀ y, DetAt blk Z (atLabel y) (πZ y) (VZ y))
    (h0 : ∀ y, πZ y 0 = y) (y₀ : Λ) :
    DetAt blk (PExpr.flipG sw hi ho Z) (πZ y₀) (atLabel y₀) ((VZ y₀)ᵀ.map σ) := by
  intro q j i
  rw [lvalB_flipG blk σ sw hi ho hsw Z]
  simp only [Matrix.map_apply, Matrix.transpose_apply]
  have hq : q = atLabel (q 0) := by
    funext k; obtain ⟨k, hk⟩ := k
    have : k = 0 := by simp at hk; omega
    subst this; rfl
  rw [hq, hZ (q 0)]
  by_cases hy : q 0 = y₀
  · rw [hy]; simp
  · have h1 : ¬ πZ y₀ = πZ (q 0) := fun h => hy (by rw [← h0 (q 0), ← h, h0])
    have h2 : ¬ atLabel (q 0) = (atLabel y₀ : Path Λ ([] : List (Fin n))) := fun h => hy (congrFun h 0)
    simp [h1, h2]

/-- **An expression with its atoms changed along a map that keeps their words** has the value of the expression,
when every changed atom, transported to the words of the atom, has the local matrix of the atom. -/
theorem value_mapAtomsG {B : Type} {inpB outB : B → List (Fin n)} (MB : ∀ b, Matrix (WordIdx dim (outB b))
    (WordIdx dim (inpB b)) K) (MA : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) (f : A → B)
    (hi' : ∀ a, inpB (f a) = inp a) (ho' : ∀ a, outB (f a) = out a)
    (hat : ∀ a, PExpr.value dim MB (castP (hi' a) (ho' a) (.atom (f a))) = MA a) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      PExpr.value dim MB (PExpr.mapAtomsG f hi' ho' e) = PExpr.value dim MA e
  | _, _, .atom a => hat a
  | _, _, .id _ => rfl
  | _, _, .comp e₁ e₂ => by
    show PExpr.value dim MB (PExpr.mapAtomsG f hi' ho' e₂) * PExpr.value dim MB (PExpr.mapAtomsG f hi' ho' e₁) =
      PExpr.value dim MA e₂ * PExpr.value dim MA e₁
    rw [value_mapAtomsG MB MA f hi' ho' hat e₁, value_mapAtomsG MB MA f hi' ho' hat e₂]
  | _, _, .tensor e₁ e₂ => by
    show (PExpr.value dim MB (PExpr.mapAtomsG f hi' ho' e₁) ⊗ₖ
      PExpr.value dim MB (PExpr.mapAtomsG f hi' ho' e₂)).submatrix _ _ =
        (PExpr.value dim MA e₁ ⊗ₖ PExpr.value dim MA e₂).submatrix _ _
    rw [value_mapAtomsG MB MA f hi' ho' hat e₁, value_mapAtomsG MB MA f hi' ho' hat e₂]

end Flip

end SymPlGH.Evaluation.Ordinary.TypedRecord
