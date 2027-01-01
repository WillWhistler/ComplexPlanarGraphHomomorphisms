module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairDefs

/-!
# The old letters of a pair crossing an old word (Sections 15 and 13)

Section 15 (lifts at independent slots), Section 13.

For a family `F` of COPY codes on two sorts, codes `G` with mixed crossings `M`, the old word of sorts `s` and a word
`r` after it, in the coordinates of the family of both:

* `FrameChain.MatCrossFwd2Old`, `FrameChain.mat_crossFwd2_old`: the two old letters of a pair in front of the old word
  crossing it read, beside the identity of `r`, as the pair passing the slots of the tuple (`pairPass`): at each slot
  the letter of sort `true` crosses first, then that of sort `false`;
* `FrameChain.CrossFwdRelFront`, `FrameChain.crossFwd_relFront`: for maps `rel t` from the pairs to the new codes with
  `P_t rel t = rel t` and `RelMix` (the image of the pair passing an old code is the pair passing the code), the image
  of the pair in front of the old word crossing it is the pair crossing it followed by the image;
* `FrameChain.pairCross`, `FrameChain.pairCross_apply`: the crossing of the two letters of a pair with one old letter,
  read as the cabled passage `successiveCablePassage (F.cross false b) (F.cross true b)`;
* `FrameChain.consKron`: a matrix of the later letters beside the identity of an old first letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

namespace FrameChain

/-- **The identity of a word is idempotent**, entrywise. -/
theorem sum_wordProj_mul_wordProj {ρ : Type} [Fintype ρ] [DecidableEq ρ] (Φ : FrobCodeFamily ρ) (w : List ρ)
    (p q : Φ.word w) : ∑ p₁, Φ.wordProj w p p₁ * Φ.wordProj w p₁ q = Φ.wordProj w p q := by
  rw [← Matrix.mul_apply, Φ.mul_wordProj (Φ.isDiagram_wordProj w)]

section OldCross

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G)

/-! ### The statements -/

/-- (A1) The two old letters of a pair crossing an old word, beside the rest of the word. -/
def MatCrossFwd2Old : Prop :=
  ∀ {N : ℕ} (s : Fin N → Bool) (r : List (Bool ⊕ τ)) (x' x : F.Tup s) (a' a : F.X false) (b' b : F.X true)
    (y' y : (F.toFrob.sum G M).word r),
    mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) (oldWord τ s) r)
        ((wordAppend _ (oldWord τ s) (Sum.inl false :: Sum.inl true :: r)).symm ((tupWord F G M s).symm x',
          (wordHeadEquiv _ _ _).symm (oldPoint F G M false a',
            (wordHeadEquiv _ _ r).symm (oldPoint F G M true b', y'))))
        ((wordHeadEquiv _ _ _).symm (oldPoint F G M false a, (wordHeadEquiv _ _ _).symm (oldPoint F G M true b,
          (wordAppend _ (oldWord τ s) r).symm ((tupWord F G M s).symm x, y)))) =
      pairPass F s (x', (a', b')) ((a, b), x) * (F.toFrob.sum G M).wordProj r y' y

/-- (A2) The image of the pair crossing an old word is the pair crossing it (from `RelMix`, for the images on the
codes). -/
def CrossFwdRelFront : Prop :=
  ∀ (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ), (∀ t, (G.code t).P * rel t = rel t) →
    RelMix F G M rel → ∀ (t : τ) {N : ℕ} (s : Fin N → Bool) (r : List (Bool ⊕ τ)),
      mat ((F.toFrob.sum G M).crossFwd (Sum.inr t) (oldWord τ s) r) * relFront F G M rel t (oldWord τ s ++ r) =
        midRel F G M rel t (oldWord τ s) r *
          mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) (oldWord τ s) r)

/-! ### The crossing of a pair with one old letter -/

/-- **The two old letters of a pair crossing one old letter `b`** in front of a word: the letter of sort `true`
crosses first, then that of sort `false` (Section 13). -/
def pairCross (b : Bool) (w : List (Bool ⊕ τ)) :
    Matrix ((F.toFrob.sum G M).word (Sum.inl b :: Sum.inl false :: Sum.inl true :: w))
      ((F.toFrob.sum G M).word (Sum.inl false :: Sum.inl true :: Sum.inl b :: w)) ℂ :=
  mat ((F.toFrob.sum G M).onFirstTwo (Sum.inl true :: w) ((F.toFrob.sum G M).sym (Sum.inl false) (Sum.inl b))) *
    mat ((F.toFrob.sum G M).onRest (Sum.inl false)
      ((F.toFrob.sum G M).onFirstTwo w ((F.toFrob.sum G M).sym (Sum.inl true) (Sum.inl b))))

/-- **The crossing of a pair with an old letter is the cabled passage of the two crossings**:
`∑_c F.cross false b (e, α) (a, c) · F.cross true b (c, δ) (b', x)`, beside the identity of the later letters. -/
theorem pairCross_apply (b : Bool) (w : List (Bool ⊕ τ)) (e : F.X b) (α : F.X false) (δ : F.X true)
    (p : (F.toFrob.sum G M).word w) (a : F.X false) (b' : F.X true) (x : F.X b) (q : (F.toFrob.sum G M).word w) :
    pairCross F G M b w (cpt F G M b (Sum.inl false :: Sum.inl true :: w) e
        (cpt F G M false (Sum.inl true :: w) α (cpt F G M true w δ p)))
        (cpt F G M false (Sum.inl true :: Sum.inl b :: w) a (cpt F G M true (Sum.inl b :: w) b' (cpt F G M b w x q))) =
      successiveCablePassage (F.cross false b) (F.cross true b) (e, (α, δ)) ((a, b'), x) *
        (F.toFrob.sum G M).wordProj w p q := by
  rw [pairCross, Matrix.mul_apply, sum_cpt]
  simp_rw [sum_cpt]
  simp_rw [mat_onFirstTwo_sym, mat_onRest, mat_onFirstTwo_sym, wordProj_cpt]
  rw [Finset.sum_eq_single a (fun α₁ _ h => Finset.sum_eq_zero fun ε₁ _ => Finset.sum_eq_zero fun δ₁ _ =>
    Finset.sum_eq_zero fun p₁ _ => by simp [h]) (fun h => absurd (Finset.mem_univ a) h)]
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ε₁ _ => ?_
  rw [Finset.sum_eq_single δ (fun δ₁ _ h => Finset.sum_eq_zero fun p₁ _ => by simp [Ne.symm h])
    (fun h => absurd (Finset.mem_univ δ) h)]
  simp only [ite_true, one_mul]
  rw [← sum_wordProj_mul_wordProj (F.toFrob.sum G M) w p q, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p₁ _ => by ring

/-- A diagram from a word with the two old letters of a pair in front absorbs the identity of the later letters. -/
theorem sum_mat_wordProj_old2 {w w' : List (Bool ⊕ τ)}
    (f : (⟨Sum.inl false :: Sum.inl true :: w⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨w'⟩)
    (z : (F.toFrob.sum G M).word w') (a : F.X false) (b : F.X true) (q : (F.toFrob.sum G M).word w) :
    ∑ p, mat f z (cpt F G M false (Sum.inl true :: w) a (cpt F G M true w b p)) * (F.toFrob.sum G M).wordProj w p q =
      mat f z (cpt F G M false (Sum.inl true :: w) a (cpt F G M true w b q)) := by
  have e : mat f * (F.toFrob.sum G M).wordProj (Sum.inl false :: Sum.inl true :: w) = mat f :=
    (F.toFrob.sum G M).mul_wordProj (mat_isDiagram f)
  conv_rhs => rw [← e]
  rw [Matrix.mul_apply, sum_cpt]
  simp_rw [sum_cpt, wordProj_cpt]
  rw [Finset.sum_eq_single a (fun a' _ ha => Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun p _ => by
    simp [ha]) (fun h => absurd (Finset.mem_univ a) h)]
  rw [Finset.sum_eq_single b (fun b' _ hb => Finset.sum_eq_zero fun p _ => by simp [hb])
    (fun h => absurd (Finset.mem_univ b) h)]
  simp only [ite_true, one_mul]

/-- The two old letters of a pair crossing a word with an old first letter: the crossing with the first letter, then
the crossing of the later letters beside it. -/
theorem mat_crossFwd2_cons (b : Bool) (u r : List (Bool ⊕ τ)) :
    mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) (Sum.inl b :: u) r) =
      mat ((F.toFrob.sum G M).onRest (Sum.inl b)
        ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) u r)) * pairCross F G M b (u ++ r) := by
  show mat ((F.toFrob.sum G M).onRest (Sum.inl false)
      ((F.toFrob.sum G M).onFirstTwo (u ++ r) ((F.toFrob.sum G M).sym (Sum.inl true) (Sum.inl b))) ≫
      (F.toFrob.sum G M).onFirstTwo (Sum.inl true :: (u ++ r)) ((F.toFrob.sum G M).sym (Sum.inl false) (Sum.inl b)) ≫
      (F.toFrob.sum G M).onRest (Sum.inl b) ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) u r)) = _
  rw [mat_comp, mat_comp, Matrix.mul_assoc, pairCross]

/-- **One step of the crossing of a pair with an old word**: the cabled passage at the first old letter, then the
crossing of the later letters. -/
theorem mat_crossFwd2_cons_apply (b : Bool) (u r : List (Bool ⊕ τ)) (x₀ : F.X b)
    (R' : (F.toFrob.sum G M).word (u ++ Sum.inl false :: Sum.inl true :: r)) (a : F.X false) (b' : F.X true)
    (y₀ : F.X b) (Rc : (F.toFrob.sum G M).word (u ++ r)) :
    mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) (Sum.inl b :: u) r)
        (cpt F G M b (u ++ Sum.inl false :: Sum.inl true :: r) x₀ R')
        (cpt F G M false (Sum.inl true :: Sum.inl b :: (u ++ r)) a
          (cpt F G M true (Sum.inl b :: (u ++ r)) b' (cpt F G M b (u ++ r) y₀ Rc))) =
      ∑ α, ∑ δ, successiveCablePassage (F.cross false b) (F.cross true b) (x₀, (α, δ)) ((a, b'), y₀) *
        mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) u r) R'
          ((wordHeadEquiv _ (Sum.inl false) (Sum.inl true :: (u ++ r))).symm (oldPoint F G M false α,
            (wordHeadEquiv _ (Sum.inl true) (u ++ r)).symm (oldPoint F G M true δ, Rc))) := by
  rw [mat_crossFwd2_cons, Matrix.mul_apply, sum_cpt]
  simp_rw [sum_cpt]
  simp_rw [mat_onRest, pairCross_apply]
  rw [Finset.sum_eq_single x₀ (fun ε _ hε => Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun δ _ =>
    Finset.sum_eq_zero fun p _ => by simp [Ne.symm hε]) (fun h => absurd (Finset.mem_univ x₀) h)]
  simp only [ite_true, one_mul]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun δ _ => ?_
  calc ∑ p, mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) u r) R'
          (cpt F G M false (Sum.inl true :: (u ++ r)) α (cpt F G M true (u ++ r) δ p)) *
        (successiveCablePassage (F.cross false b) (F.cross true b) (x₀, (α, δ)) ((a, b'), y₀) *
          (F.toFrob.sum G M).wordProj (u ++ r) p Rc)
      = successiveCablePassage (F.cross false b) (F.cross true b) (x₀, (α, δ)) ((a, b'), y₀) *
          ∑ p, mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) u r) R'
            (cpt F G M false (Sum.inl true :: (u ++ r)) α (cpt F G M true (u ++ r) δ p)) *
            (F.toFrob.sum G M).wordProj (u ++ r) p Rc := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
    _ = successiveCablePassage (F.cross false b) (F.cross true b) (x₀, (α, δ)) ((a, b'), y₀) *
          mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) u r) R'
            (cpt F G M false (Sum.inl true :: (u ++ r)) α (cpt F G M true (u ++ r) δ Rc)) := by
        rw [sum_mat_wordProj_old2]
    _ = _ := rfl

/-- **(A1) The two old letters of a pair crossing an old word read as the pair passing the slots of the tuple**
(Lemma 15.17: the crossings of the bundles with the old codes are the old passages; Section 13): the entry is
`pairPass F s (x', (a', b')) ((a, b), x)` beside the identity of the rest `r` of the word. By induction on the number of
slots: at the first slot the cabled passage of `pairCross_apply`, then the later slots. -/
theorem mat_crossFwd2_old : MatCrossFwd2Old F G M := by
  intro N
  induction N with
  | zero =>
    intro s r x' x a' a b' b y' y
    show (F.toFrob.sum G M).wordProj (Sum.inl false :: Sum.inl true :: r)
        (cpt F G M false (Sum.inl true :: r) a' (cpt F G M true r b' y'))
        (cpt F G M false (Sum.inl true :: r) a (cpt F G M true r b y)) =
      (if (a', b') = (a, b) then 1 else 0) * (F.toFrob.sum G M).wordProj r y' y
    rw [wordProj_cpt, wordProj_cpt]
    by_cases h1 : a' = a <;> by_cases h2 : b' = b <;> simp [h1, h2]
  | succ N ih =>
    intro s r x' x a' a b' b y' y
    refine (mat_crossFwd2_cons_apply F G M (s 0) (oldWord τ fun i => s i.succ) r (x' 0)
      ((wordAppend _ (oldWord τ fun i => s i.succ) (Sum.inl false :: Sum.inl true :: r)).symm
        ((tupWord F G M fun i => s i.succ).symm (Fin.tail x'),
          (wordHeadEquiv _ _ _).symm (oldPoint F G M false a',
            (wordHeadEquiv _ _ r).symm (oldPoint F G M true b', y'))))
      a b (x 0)
      ((wordAppend _ (oldWord τ fun i => s i.succ) r).symm
        ((tupWord F G M fun i => s i.succ).symm (Fin.tail x), y))).trans ?_
    have ih' := fun (α : F.X false) (δ : F.X true) =>
      ih (fun i => s i.succ) r (Fin.tail x') (Fin.tail x) a' α b' δ y' y
    simp only [ih', pairPass, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun δ _ => by ring

/-! ### Matrices beside an old first letter -/

/-- **A matrix of the later letters beside the identity of an old first letter.** -/
def consKron (b : Bool) {w w' : List (Bool ⊕ τ)}
    (X : Matrix ((F.toFrob.sum G M).word w') ((F.toFrob.sum G M).word w) ℂ) :
    Matrix ((F.toFrob.sum G M).word (Sum.inl b :: w')) ((F.toFrob.sum G M).word (Sum.inl b :: w)) ℂ :=
  Matrix.of fun m m' => (if ((cptEquiv F G M b w').symm m).1 = ((cptEquiv F G M b w).symm m').1 then 1 else 0) *
    X ((cptEquiv F G M b w').symm m).2 ((cptEquiv F G M b w).symm m').2

/-- Entrywise formula for a matrix with one old letter added in front. -/
theorem consKron_apply (b : Bool) {w w' : List (Bool ⊕ τ)}
    (X : Matrix ((F.toFrob.sum G M).word w') ((F.toFrob.sum G M).word w) ℂ) (x x' : F.X b)
    (p : (F.toFrob.sum G M).word w') (q : (F.toFrob.sum G M).word w) :
    consKron F G M b X (cpt F G M b w' x p) (cpt F G M b w x' q) = (if x = x' then 1 else 0) * X p q :=
  rfl

/-- Adding one old letter in front is multiplicative. -/
theorem consKron_mul (b : Bool) {u v w : List (Bool ⊕ τ)}
    (X : Matrix ((F.toFrob.sum G M).word u) ((F.toFrob.sum G M).word v) ℂ)
    (Y : Matrix ((F.toFrob.sum G M).word v) ((F.toFrob.sum G M).word w) ℂ) :
    consKron F G M b X * consKron F G M b Y = consKron F G M b (X * Y) := by
  ext m m'
  obtain ⟨x, p, rfl⟩ : ∃ (x : F.X b) (p : (F.toFrob.sum G M).word u), m = cpt F G M b u x p :=
    ⟨_, _, ((cptEquiv F G M b u).apply_symm_apply m).symm⟩
  obtain ⟨x', q, rfl⟩ : ∃ (x' : F.X b) (q : (F.toFrob.sum G M).word w), m' = cpt F G M b w x' q :=
    ⟨_, _, ((cptEquiv F G M b w).apply_symm_apply m').symm⟩
  rw [Matrix.mul_apply, sum_cpt, consKron_apply, Matrix.mul_apply]
  simp only [consKron_apply]
  rw [Finset.sum_eq_single x (fun y _ hy => Finset.sum_eq_zero fun n _ => by simp [Ne.symm hy])
    (fun h => absurd (Finset.mem_univ x) h)]
  by_cases hx : x = x'
  · subst hx
    simp only [ite_true, one_mul]
  · simp [hx]

/-- **A diagram of the later letters beside an old first letter** is its matrix beside the identity of the letter. -/
theorem mat_onRest_eq_consKron (b : Bool) {w w' : List (Bool ⊕ τ)}
    (f : (⟨w⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨w'⟩) :
    mat ((F.toFrob.sum G M).onRest (Sum.inl b) f) = consKron F G M b (mat f) := by
  ext m m'
  obtain ⟨x, p, rfl⟩ : ∃ (x : F.X b) (p : (F.toFrob.sum G M).word w'), m = cpt F G M b w' x p :=
    ⟨_, _, ((cptEquiv F G M b w').apply_symm_apply m).symm⟩
  obtain ⟨x', q, rfl⟩ : ∃ (x' : F.X b) (q : (F.toFrob.sum G M).word w), m' = cpt F G M b w x' q :=
    ⟨_, _, ((cptEquiv F G M b w).apply_symm_apply m').symm⟩
  rw [mat_onRest, consKron_apply]

/-- The identity of a word with an old first letter, entrywise. -/
theorem one_cpt (b : Bool) (u : List (Bool ⊕ τ)) (x x' : F.X b) (p q : (F.toFrob.sum G M).word u) :
    (1 : Matrix ((F.toFrob.sum G M).word (Sum.inl b :: u)) ((F.toFrob.sum G M).word (Sum.inl b :: u)) ℂ)
        (cpt F G M b u x p) (cpt F G M b u x' q) =
      (if x = x' then 1 else 0) * (1 : Matrix ((F.toFrob.sum G M).word u) ((F.toFrob.sum G M).word u) ℂ) p q := by
  by_cases hx : x = x'
  · subst hx
    by_cases hp : p = q
    · subst hp
      simp only [Matrix.one_apply_eq, ite_true, one_mul]
    · rw [Matrix.one_apply_ne (fun h => hp ((cpt_inj F G M b).1 h).2), Matrix.one_apply_ne hp, mul_zero]
  · rw [Matrix.one_apply_ne (fun h => hx ((cpt_inj F G M b).1 h).1)]
    simp [hx]

/-- **The image of the pair after a first part of a word with an old first letter** is the image after the later
part, beside the identity of the letter. -/
theorem midRel_cons (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ) (t : τ) (b : Bool)
    (u r : List (Bool ⊕ τ)) :
    midRel F G M rel t (Sum.inl b :: u) r = consKron F G M b (midRel F G M rel t u r) := by
  ext m m'
  obtain ⟨x, n, rfl⟩ : ∃ (x : F.X b) (n : (F.toFrob.sum G M).word (u ++ Sum.inr t :: r)),
      m = cpt F G M b (u ++ Sum.inr t :: r) x n :=
    ⟨_, _, ((cptEquiv F G M b _).apply_symm_apply m).symm⟩
  obtain ⟨x', n', rfl⟩ : ∃ (x' : F.X b) (n' : (F.toFrob.sum G M).word (u ++ Sum.inl false :: Sum.inl true :: r)),
      m' = cpt F G M b (u ++ Sum.inl false :: Sum.inl true :: r) x' n' :=
    ⟨_, _, ((cptEquiv F G M b _).apply_symm_apply m').symm⟩
  rw [consKron_apply]
  show (1 : Matrix ((F.toFrob.sum G M).word (Sum.inl b :: u)) ((F.toFrob.sum G M).word (Sum.inl b :: u)) ℂ)
      (cpt F G M b u x (wordAppend _ u (Sum.inr t :: r) n).1)
      (cpt F G M b u x' (wordAppend _ u (Sum.inl false :: Sum.inl true :: r) n').1) *
      relFront F G M rel t r (wordAppend _ u (Sum.inr t :: r) n).2
        (wordAppend _ u (Sum.inl false :: Sum.inl true :: r) n').2 =
    (if x = x' then 1 else 0) * ((1 : Matrix ((F.toFrob.sum G M).word u) ((F.toFrob.sum G M).word u) ℂ)
      (wordAppend _ u (Sum.inr t :: r) n).1 (wordAppend _ u (Sum.inl false :: Sum.inl true :: r) n').1 *
      relFront F G M rel t r (wordAppend _ u (Sum.inr t :: r) n).2
        (wordAppend _ u (Sum.inl false :: Sum.inl true :: r) n').2)
  rw [one_cpt, mul_assoc]

/-! ### The image of the pair crossing an old letter -/

/-- The points of an old code as the points of its code of Section 13. -/
def oldCodePt (b : Bool) : F.X b ≃ (F.toFrob.code b).H := Equiv.refl _

/-- The pair passing an old code, entrywise: the cabled passage of the two crossings. -/
theorem codePassPair_adj_apply (b : Bool) (x : F.X b) (p q : F.X false × F.X true) (x' : F.X b) :
    (codePassPair F b)ᴴ (oldCodePt F b x, p) (q, oldCodePt F b x') =
      successiveCablePassage (F.cross false b) (F.cross true b) (x, p) (q, x') := by
  show star (star (successiveCablePassage (F.cross false b) (F.cross true b) (x, p) (q, x'))) = _
  exact star_star _

/-- The crossing of a new code with an old letter, entrywise: `(M.mix b t)ᴴ (P_t ⊗ 1)` beside the identity. -/
theorem mat_onFirstTwo_symNew (t : τ) (b : Bool) (w : List (Bool ⊕ τ)) (x : F.X b) (h h' : (G.code t).H)
    (x' : F.X b) (p q : (F.toFrob.sum G M).word w) :
    mat ((F.toFrob.sum G M).onFirstTwo w ((F.toFrob.sum G M).sym (Sum.inr t) (Sum.inl b)))
        (cpt F G M b (Sum.inr t :: w) x ((wordHeadEquiv _ (Sum.inr t) w).symm (newCodePt F G M t h, p)))
        ((wordHeadEquiv _ (Sum.inr t) (Sum.inl b :: w)).symm (newCodePt F G M t h', cpt F G M b w x' q)) =
      ((M.mix b t)ᴴ * ((G.code t).P ⊗ₖ (1 : Matrix (F.toFrob.code b).H (F.toFrob.code b).H ℂ)))
          (oldCodePt F b x, h) (h', oldCodePt F b x') * (F.toFrob.sum G M).wordProj w p q :=
  rfl

/-- Entrywise formula for the relation of a pair placed in front of a word. -/
theorem relFront_apply (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ) (t : τ) (w : List (Bool ⊕ τ))
    (h : (G.code t).H) (p : (F.toFrob.sum G M).word w) (a : F.X false) (b : F.X true)
    (q : (F.toFrob.sum G M).word w) :
    relFront F G M rel t w ((wordHeadEquiv _ (Sum.inr t) w).symm (newCodePt F G M t h, p))
        (cpt F G M false (Sum.inl true :: w) a (cpt F G M true w b q)) =
      rel t h (a, b) * (F.toFrob.sum G M).wordProj w p q :=
  rfl

/-- Entrywise formula for the word projection of a word headed by a new code. -/
theorem wordProj_new_apply (t : τ) (w : List (Bool ⊕ τ)) (h h' : (G.code t).H) (p q : (F.toFrob.sum G M).word w) :
    (F.toFrob.sum G M).wordProj (Sum.inr t :: w) ((wordHeadEquiv _ (Sum.inr t) w).symm (newCodePt F G M t h, p))
        ((wordHeadEquiv _ (Sum.inr t) w).symm (newCodePt F G M t h', q)) =
      (G.code t).P h h' * (F.toFrob.sum G M).wordProj w p q :=
  rfl

/-- A sum over the points of a word headed by a new code `t` splits as a sum over the code of `t` and the points of
the tail. -/
theorem sum_newPt (t : τ) (w : List (Bool ⊕ τ)) (f : (F.toFrob.sum G M).word (Sum.inr t :: w) → ℂ) :
    ∑ m, f m = ∑ h : (G.code t).H, ∑ p, f ((wordHeadEquiv _ (Sum.inr t) w).symm (newCodePt F G M t h, p)) := by
  rw [sum_word_cons]
  rfl

/-- **The image of the pair passing an old code, entrywise** (from `RelMix` and `P_t rel t = rel t`):
`∑_{h'} ((M.mix b t)ᴴ (P_t ⊗ 1)) (x, h) (h', x') · rel t h' (a, b')` is the pair passing the old letter followed by
the image, `∑_p rel t h p · successiveCablePassage (F.cross false b) (F.cross true b) (x, p) ((a, b'), x')`. -/
theorem mix_rel_entry (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)
    (hP : ∀ t, (G.code t).P * rel t = rel t) (hmix : RelMix F G M rel) (t : τ) (b : Bool) (x : F.X b)
    (h : (G.code t).H) (a : F.X false) (b' : F.X true) (x' : F.X b) :
    ∑ h', ((M.mix b t)ᴴ * ((G.code t).P ⊗ₖ (1 : Matrix (F.toFrob.code b).H (F.toFrob.code b).H ℂ)))
        (oldCodePt F b x, h) (h', oldCodePt F b x') * rel t h' (a, b') =
      ∑ α, ∑ δ, rel t h (α, δ) *
        successiveCablePassage (F.cross false b) (F.cross true b) (x, (α, δ)) ((a, b'), x') := by
  have e : (M.mix b t)ᴴ * ((G.code t).P ⊗ₖ (1 : Matrix (F.toFrob.code b).H (F.toFrob.code b).H ℂ)) *
      (rel t ⊗ₖ (1 : Matrix (F.toFrob.code b).H (F.toFrob.code b).H ℂ)) =
      ((1 : Matrix (F.toFrob.code b).H (F.toFrob.code b).H ℂ) ⊗ₖ rel t) * (codePassPair F b)ᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hP t]
    exact hmix b t
  have e' := congrFun (congrFun e (oldCodePt F b x, h)) ((a, b'), oldCodePt F b x')
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at e'
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    codePassPair_adj_apply] at e'
  rw [e', Fintype.sum_prod_type]

/-- **The image of the pair crossing one old letter** (Lemma 15.17, the old naturality of the mixed crossings): the
new code made from the pair by `rel t` crossing the old letter `b` is the pair crossing it (`pairCross`) followed by
the image beside the letter. -/
theorem crossNew_relFront_step (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)
    (hP : ∀ t, (G.code t).P * rel t = rel t) (hmix : RelMix F G M rel) (t : τ) (b : Bool)
    (w : List (Bool ⊕ τ)) :
    mat ((F.toFrob.sum G M).onFirstTwo w ((F.toFrob.sum G M).sym (Sum.inr t) (Sum.inl b))) *
        relFront F G M rel t (Sum.inl b :: w) =
      consKron F G M b (relFront F G M rel t w) * pairCross F G M b w := by
  ext m m'
  obtain ⟨x, h, p, rfl⟩ : ∃ (x : F.X b) (h : (G.code t).H) (p : (F.toFrob.sum G M).word w),
      m = cpt F G M b (Sum.inr t :: w) x ((wordHeadEquiv _ (Sum.inr t) w).symm (newCodePt F G M t h, p)) :=
    ⟨m.1, m.2.1, m.2.2, rfl⟩
  obtain ⟨a, b', x', q, rfl⟩ : ∃ (a : F.X false) (b' : F.X true) (x' : F.X b) (q : (F.toFrob.sum G M).word w),
      m' = cpt F G M false (Sum.inl true :: Sum.inl b :: w) a
        (cpt F G M true (Sum.inl b :: w) b' (cpt F G M b w x' q)) :=
    ⟨m'.1, m'.2.1, m'.2.2.1, m'.2.2.2, rfl⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_newPt]
  simp_rw [sum_cpt]
  simp_rw [mat_onFirstTwo_symNew, relFront_apply, wordProj_cpt, consKron_apply, relFront_apply, pairCross_apply]
  calc _ = (∑ h', ((M.mix b t)ᴴ * ((G.code t).P ⊗ₖ (1 : Matrix (F.toFrob.code b).H (F.toFrob.code b).H ℂ)))
          (oldCodePt F b x, h) (h', oldCodePt F b x') * rel t h' (a, b')) * (F.toFrob.sum G M).wordProj w p q := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [Finset.sum_eq_single x' (fun x'' _ hx => Finset.sum_eq_zero fun p' _ => by simp [hx])
          (fun h => absurd (Finset.mem_univ x') h)]
        simp only [ite_true, one_mul]
        rw [← sum_wordProj_mul_wordProj (F.toFrob.sum G M) w p q, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p' _ => by ring
    _ = (∑ α, ∑ δ, rel t h (α, δ) *
          successiveCablePassage (F.cross false b) (F.cross true b) (x, (α, δ)) ((a, b'), x')) *
          (F.toFrob.sum G M).wordProj w p q := by
        rw [mix_rel_entry F G M rel hP hmix t b x h a b' x']
    _ = _ := by
        rw [Finset.sum_eq_single x (fun ε _ hε => Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun δ _ =>
          Finset.sum_eq_zero fun p' _ => by simp [Ne.symm hε]) (fun h => absurd (Finset.mem_univ x) h)]
        simp only [ite_true, one_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [← sum_wordProj_mul_wordProj (F.toFrob.sum G M) w p q, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p' _ => by ring

/-! ### The image of the pair crossing an old word -/

/-- The projection onto the new code absorbs the image of the pair. -/
theorem wordProj_new_mul_relFront (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)
    (hP : ∀ t, (G.code t).P * rel t = rel t) (t : τ) (w : List (Bool ⊕ τ)) :
    (F.toFrob.sum G M).wordProj (Sum.inr t :: w) * relFront F G M rel t w = relFront F G M rel t w := by
  ext m m'
  obtain ⟨h, p, rfl⟩ : ∃ (h : (G.code t).H) (p : (F.toFrob.sum G M).word w),
      m = (wordHeadEquiv _ (Sum.inr t) w).symm (newCodePt F G M t h, p) := ⟨m.1, m.2, rfl⟩
  obtain ⟨a, b, q, rfl⟩ : ∃ (a : F.X false) (b : F.X true) (q : (F.toFrob.sum G M).word w),
      m' = cpt F G M false (Sum.inl true :: w) a (cpt F G M true w b q) := ⟨m'.1, m'.2.1, m'.2.2, rfl⟩
  rw [Matrix.mul_apply, sum_newPt]
  simp only [wordProj_new_apply, relFront_apply]
  have e := congrFun (congrFun (hP t) h) (a, b)
  rw [Matrix.mul_apply] at e
  rw [← e, ← sum_wordProj_mul_wordProj (F.toFrob.sum G M) w p q, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p' _ => by ring

/-- The image of the pair absorbs the identity of its old letters and of the later letters. -/
theorem relFront_mul_wordProj (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ) (t : τ)
    (w : List (Bool ⊕ τ)) :
    relFront F G M rel t w * (F.toFrob.sum G M).wordProj (Sum.inl false :: Sum.inl true :: w) =
      relFront F G M rel t w := by
  ext m m'
  obtain ⟨h, p, rfl⟩ : ∃ (h : (G.code t).H) (p : (F.toFrob.sum G M).word w),
      m = (wordHeadEquiv _ (Sum.inr t) w).symm (newCodePt F G M t h, p) := ⟨m.1, m.2, rfl⟩
  obtain ⟨a, b, q, rfl⟩ : ∃ (a : F.X false) (b : F.X true) (q : (F.toFrob.sum G M).word w),
      m' = cpt F G M false (Sum.inl true :: w) a (cpt F G M true w b q) := ⟨m'.1, m'.2.1, m'.2.2, rfl⟩
  rw [Matrix.mul_apply, sum_cpt]
  simp_rw [sum_cpt, relFront_apply, wordProj_cpt]
  rw [Finset.sum_eq_single a (fun α _ hα => Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun p' _ => by
    simp [hα]) (fun h => absurd (Finset.mem_univ a) h),
    Finset.sum_eq_single b (fun δ _ hδ => Finset.sum_eq_zero fun p' _ => by simp [hδ])
      (fun h => absurd (Finset.mem_univ b) h)]
  simp only [ite_true, one_mul]
  rw [← sum_wordProj_mul_wordProj (F.toFrob.sum G M) w p q, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p' _ => by ring

/-- (A2) for the empty old word: both sides are the image of the pair. -/
theorem crossFwd_relFront_nil (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)
    (hP : ∀ t, (G.code t).P * rel t = rel t) (t : τ) (r : List (Bool ⊕ τ)) :
    mat ((F.toFrob.sum G M).crossFwd (Sum.inr t) [] r) * relFront F G M rel t ([] ++ r) =
      midRel F G M rel t [] r * mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) [] r) := by
  rw [midRel, wordKron_one_left]
  show (F.toFrob.sum G M).wordProj (Sum.inr t :: r) * relFront F G M rel t r =
    relFront F G M rel t r * (F.toFrob.sum G M).wordProj (Sum.inl false :: Sum.inl true :: r)
  rw [wordProj_new_mul_relFront F G M rel hP, relFront_mul_wordProj]

/-- (A2) for an old word with a first letter, from (A2) for the later letters. -/
theorem crossFwd_relFront_cons (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)
    (hP : ∀ t, (G.code t).P * rel t = rel t) (hmix : RelMix F G M rel) (t : τ) (b : Bool) (u r : List (Bool ⊕ τ))
    (ih : mat ((F.toFrob.sum G M).crossFwd (Sum.inr t) u r) * relFront F G M rel t (u ++ r) =
      midRel F G M rel t u r * mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) u r)) :
    mat ((F.toFrob.sum G M).crossFwd (Sum.inr t) (Sum.inl b :: u) r) *
        relFront F G M rel t ((Sum.inl b :: u) ++ r) =
      midRel F G M rel t (Sum.inl b :: u) r *
        mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) (Sum.inl b :: u) r) := by
  have s1 : mat ((F.toFrob.sum G M).crossFwd (Sum.inr t) (Sum.inl b :: u) r) *
      relFront F G M rel t ((Sum.inl b :: u) ++ r) =
      mat ((F.toFrob.sum G M).onRest (Sum.inl b) ((F.toFrob.sum G M).crossFwd (Sum.inr t) u r)) *
        (mat ((F.toFrob.sum G M).onFirstTwo (u ++ r) ((F.toFrob.sum G M).sym (Sum.inr t) (Sum.inl b))) *
          relFront F G M rel t (Sum.inl b :: (u ++ r))) :=
    Matrix.mul_assoc (mat ((F.toFrob.sum G M).onRest (Sum.inl b) ((F.toFrob.sum G M).crossFwd (Sum.inr t) u r)))
      (mat ((F.toFrob.sum G M).onFirstTwo (u ++ r) ((F.toFrob.sum G M).sym (Sum.inr t) (Sum.inl b))))
      (relFront F G M rel t (Sum.inl b :: (u ++ r)))
  have e1 : mat ((F.toFrob.sum G M).crossFwd (Sum.inr t) (Sum.inl b :: u) r) *
      relFront F G M rel t ((Sum.inl b :: u) ++ r) =
      consKron F G M b (mat ((F.toFrob.sum G M).crossFwd (Sum.inr t) u r) * relFront F G M rel t (u ++ r)) *
        pairCross F G M b (u ++ r) := by
    rw [s1, crossNew_relFront_step F G M rel hP hmix t b (u ++ r), mat_onRest_eq_consKron, ← Matrix.mul_assoc,
      consKron_mul]
  have s2 : midRel F G M rel t (Sum.inl b :: u) r *
      mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) (Sum.inl b :: u) r) =
      consKron F G M b (midRel F G M rel t u r) *
        (mat ((F.toFrob.sum G M).onRest (Sum.inl b)
          ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) u r)) * pairCross F G M b (u ++ r)) := by
    rewrite [midRel_cons, mat_crossFwd2_cons]
    rfl
  have e2 : midRel F G M rel t (Sum.inl b :: u) r *
      mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) (Sum.inl b :: u) r) =
      consKron F G M b (midRel F G M rel t u r *
        mat ((F.toFrob.sum G M).crossFwd2 (Sum.inl false) (Sum.inl true) u r)) * pairCross F G M b (u ++ r) := by
    rw [s2, mat_onRest_eq_consKron, ← Matrix.mul_assoc, consKron_mul]
  rw [e1, e2, ih]

/-- **(A2) The image of the pair crossing an old word is the pair crossing it followed by the image** (Lemma 15.17:
the crossings with the old codes are the old passages and the mixed crossings are natural for the image of the pair;
Section 13). By induction on the number of slots, one old letter at a time (`crossNew_relFront_step`). -/
theorem crossFwd_relFront : CrossFwdRelFront F G M := by
  intro rel hP hmix t N
  induction N with
  | zero =>
    intro s r
    exact crossFwd_relFront_nil F G M rel hP t r
  | succ N ih =>
    intro s r
    exact crossFwd_relFront_cons F G M rel hP hmix t (s 0) (oldWord τ fun i => s i.succ) r
      (ih (fun i => s i.succ) r)

end OldCross

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
