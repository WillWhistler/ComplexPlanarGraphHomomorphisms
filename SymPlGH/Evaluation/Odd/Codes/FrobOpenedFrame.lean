module

public import SymPlGH.Evaluation.Odd.Codes.FrobCoordinates

/-!
# The regular frame of the codes (Section 13)

Lemma 13.19 (the full frame `A` has `n_s` slots of each sort and multiplies slotwise, using the symmetries to
interleave the factors; in coordinates it is the function algebra on all tuples `u`, with orthonormal point
indicators, a special dagger Frobenius algebra; it splits by the equality patterns, the regular part `K = OA`
consists of bijective lists `u_s : [n_s] → X_s`, and the pattern projections are in the span).

In the code diagrams of a family of Frobenius codes with coordinates `C`, on any word:

* the entries of a point of the word, each with its sort (`entry`); a point is regular when its entries are distinct
  (`Regular`);
* the equality test of two letters (`eqTest`): the product of the code followed by its adjoint at two letters of one
  sort (`pairTest`), zero at two sorts; it reads as the indicator of the points with equal entries (`read_eqTest`);
* the test of the first letter against the later ones (`firstDistinct`) and the regular projection (`injProj`), by
  inclusion and exclusion of the letter equalities, the crossings carrying the first letter past the later ones; they
  read as the indicators of the points whose first entry differs from the later ones and of the regular points
  (`read_firstDistinct`, `read_injProj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

/-! ### The entries of a point of a word -/

section Entries

variable {σ : Type} (X : σ → Type)

/-- **The entries of a point of a word**, each with its sort. -/
def entry : ∀ w : List σ, wordOf X w → Fin w.length → Σ s, X s
  | [], _ => Fin.elim0
  | c :: w, u => Fin.cons (⟨c, u.1⟩ : Σ s, X s) (entry w u.2)

/-- The sort of an entry is the letter at its place. -/
theorem entry_fst : ∀ (w : List σ) (u : wordOf X w) (p : Fin w.length), (entry X w u p).1 = w.get p
  | [], _, p => p.elim0
  | c :: w, u, p => Fin.cases (motive := fun p => (entry X (c :: w) u p).1 = (c :: w).get p) rfl
      (fun i => entry_fst w u.2 i) p

/-- **A regular point of a word**: its entries are distinct. -/
def Regular (w : List σ) (u : wordOf X w) : Prop := Function.Injective (entry X w u)

/-- The exchange of the first two entries of a point. -/
def swapFirst (c d : σ) (w : List σ) : wordOf X (c :: d :: w) ≃ wordOf X (d :: c :: w) where
  toFun u := (u.2.1, u.1, u.2.2)
  invFun u := (u.2.1, u.1, u.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The inverse of swapping the first two letters is the reverse swap. -/
theorem swapFirst_symm (c d : σ) (w : List σ) : (swapFirst X c d w).symm = swapFirst X d c w := rfl

variable [DecidableEq σ] [∀ s, DecidableEq (X s)]

instance (w : List σ) : DecidablePred (Regular X w) := fun u => Fintype.decidableInjectiveFintype (entry X w u)

end Entries

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)

/-! ### Diagonal indicators and literal exchanges in coordinates -/

section Indicators

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The diagonal indicator of a set of coordinates. -/
abbrev dInd (p : I → Prop) [DecidablePred p] : Matrix I I ℂ := diagonal fun i => if p i then 1 else 0

/-- Diagonal indicator matrices multiply as the conjunction of predicates. -/
theorem dInd_mul_dInd (p q : I → Prop) [DecidablePred p] [DecidablePred q] :
    dInd p * dInd q = dInd fun i => p i ∧ q i := by
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hp : p i <;> by_cases hq : q i <;> simp [hp, hq]

/-- One minus an indicator is the indicator of the negation. -/
theorem one_sub_dInd (p : I → Prop) [DecidablePred p] : 1 - dInd p = dInd fun i => ¬ p i := by
  ext i j
  by_cases h : i = j
  · subst h
    by_cases hp : p i <;> simp [hp]
  · simp [h, Matrix.one_apply_ne h]

/-- Reindexing a diagonal indicator along an equivalence is the indicator of the pulled-back
    predicate. -/
theorem submatrix_dInd {J : Type} [Fintype J] [DecidableEq J] (p : I → Prop) [DecidablePred p] (e : J ≃ I) :
    (dInd p).submatrix e e = dInd fun j => p (e j) :=
  submatrix_diagonal_equiv _ e

/-- Diagonal indicators of equivalent predicates are equal. -/
theorem dInd_congr {p q : I → Prop} {hp : DecidablePred p} {hq : DecidablePred q} (h : ∀ i, p i ↔ q i) :
    @dInd I _ p hp = @dInd I _ q hq := by
  have e : (fun i => if p i then (1 : ℂ) else 0) = fun i => if q i then 1 else 0 := by
    funext i
    by_cases hp : p i
    · simp [hp, (h i).mp hp]
    · have hq : ¬ q i := fun hq => hp ((h i).mpr hq)
      simp [hp, hq]
  exact congrArg diagonal e

/-- The indicator of the true predicate is one. -/
theorem dInd_true : dInd (fun _ : I => True) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Matrix.one_apply_ne h]

/-- The indicator of the false predicate is zero. -/
theorem dInd_false : dInd (fun _ : I => False) = 0 := by
  ext i j
  simp [diagonal_apply]

/-- Conjugating a diagonal indicator by a bijection moves the indicator. -/
theorem ofEquiv_symm_mul_dInd_mul {J : Type} [Fintype J] [DecidableEq J] (p : J → Prop) [DecidablePred p]
    (e : I ≃ J) : ofEquiv e.symm * dInd p * ofEquiv e = dInd fun i => p (e i) := by
  rw [SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul, SymPlGH.OrderedCoordinateMatrix.mul_ofEquiv, Equiv.symm_symm]
  ext i j
  simp only [submatrix_apply, id, diagonal_apply]
  by_cases h : i = j
  · subst h
    simp
  · have : e i ≠ e j := fun h' => h (e.injective h')
    simp [h, this]

/-- Reindexing a permutation by bijections is a permutation. -/
theorem submatrix_ofEquiv {J K L : Type} [DecidableEq J] [DecidableEq K] (e : I ≃ J) (f : K ≃ J) (g : L ≃ I) :
    (ofEquiv e).submatrix f g = ofEquiv (g.trans (e.trans f.symm)) := by
  ext k l
  simp only [submatrix_apply, ofEquiv_apply, Equiv.trans_apply]
  by_cases h : f k = e (g l)
  · have h' : k = f.symm (e (g l)) := by rw [← h, Equiv.symm_apply_apply]
    simp [h']
  · have h' : k ≠ f.symm (e (g l)) := fun h' => h (by rw [h', Equiv.apply_symm_apply])
    simp only [h, h', ↓reduceIte]

end Indicators

section WordKron

variable {X : σ → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- The word Kronecker product of an indicator with the identity is the indicator on the first
    part. -/
theorem wordKron_dInd_one {v w : List σ} (p : wordOf X v → Prop) [DecidablePred p] :
    wordKron (dInd p) (1 : Matrix (wordOf X w) (wordOf X w) ℂ) = dInd fun u => p (wordAppend X v w u).1 := by
  ext u u'
  simp only [wordKron, submatrix_apply, kroneckerMap_apply, diagonal_apply, Matrix.one_apply]
  by_cases h : u = u'
  · subst h
    simp
  · have h' : wordAppend X v w u ≠ wordAppend X v w u' := fun e => h ((wordAppend X v w).injective e)
    simp only [h, ↓reduceIte]
    by_cases h1 : (wordAppend X v w u).1 = (wordAppend X v w u').1
    · have h2 : (wordAppend X v w u).2 ≠ (wordAppend X v w u').2 := fun e => h' (Prod.ext h1 e)
      simp [h2]
    · simp [h1]

/-- The word Kronecker product of the identity with an indicator is the indicator on the second
    part. -/
theorem wordKron_one_dInd {v w : List σ} (p : wordOf X w → Prop) [DecidablePred p] :
    wordKron (1 : Matrix (wordOf X v) (wordOf X v) ℂ) (dInd p) = dInd fun u => p (wordAppend X v w u).2 := by
  ext u u'
  simp only [wordKron, submatrix_apply, kroneckerMap_apply, diagonal_apply, Matrix.one_apply]
  by_cases h : u = u'
  · subst h
    simp
  · have h' : wordAppend X v w u ≠ wordAppend X v w u' := fun e => h ((wordAppend X v w).injective e)
    simp only [h, ↓reduceIte]
    by_cases h1 : (wordAppend X v w u).1 = (wordAppend X v w u').1
    · have h2 : (wordAppend X v w u).2 ≠ (wordAppend X v w u').2 := fun e => h' (Prod.ext h1 e)
      simp [h2]
    · simp [h1]

/-- The word Kronecker product of a permutation matrix with the identity is a permutation matrix. -/
theorem wordKron_ofEquiv_one {v v' w : List σ} (e : wordOf X v ≃ wordOf X v') :
    wordKron (ofEquiv e) (1 : Matrix (wordOf X w) (wordOf X w) ℂ) =
      ofEquiv ((wordAppend X v w).trans ((e.prodCongr (Equiv.refl _)).trans (wordAppend X v' w).symm)) := by
  rw [wordKron, ← SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl, SymPlGH.OrderedCoordinateMatrix.ofEquiv_prod,
    submatrix_ofEquiv]

/-- The word Kronecker product of the identity with a permutation matrix is a permutation matrix. -/
theorem wordKron_one_ofEquiv {v w w' : List σ} (e : wordOf X w ≃ wordOf X w') :
    wordKron (1 : Matrix (wordOf X v) (wordOf X v) ℂ) (ofEquiv e) =
      ofEquiv ((wordAppend X v w).trans (((Equiv.refl _).prodCongr e).trans (wordAppend X v w').symm)) := by
  rw [wordKron, ← SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl, SymPlGH.OrderedCoordinateMatrix.ofEquiv_prod,
    submatrix_ofEquiv]

end WordKron

/-- The product of COPY followed by its adjoint is the indicator of the equal pairs. -/
theorem copyProduct_conjTranspose_mul (Y : Type) [Fintype Y] [DecidableEq Y] :
    (copyProduct Y)ᴴ * copyProduct Y = dInd fun p : Y × Y => p.1 = p.2 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, copyProduct, diagonal_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single a (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
  by_cases hab : b = a <;> by_cases hca : c = a <;> by_cases hda : d = a <;> subst_vars <;> simp_all [eq_comm]

/-! ### The equality tests of the letters -/

section Tests

variable (F)

/-- **The equality test of two letters of one sort**: the product of the code followed by its adjoint. -/
def pairTest (s : σ) : (⟨[s, s]⟩ : F.Diag) ⟶ ⟨[s, s]⟩ :=
  F.mul s ≫ (Diag.monoidalDagger F).adjoint (F.mul s)

/-- **The equality test of two letters**: the test of one sort, zero at two sorts. -/
def eqTest (c d : σ) : (⟨[c, d]⟩ : F.Diag) ⟶ ⟨[c, d]⟩ :=
  if h : c = d then h ▸ F.pairTest c else 0

/-- A map of the first two letters of a word beside the identity of the later letters. -/
def onFirstTwo {a b a' b' : σ} (w : List σ) (f : (⟨[a, b]⟩ : F.Diag) ⟶ ⟨[a', b']⟩) :
    (⟨a :: b :: w⟩ : F.Diag) ⟶ ⟨a' :: b' :: w⟩ :=
  f ⊗ₘ 𝟙 (⟨w⟩ : F.Diag)

/-- A map of the later letters of a word beside the identity of its first letter. -/
def onRest (c : σ) {w w' : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) : (⟨c :: w⟩ : F.Diag) ⟶ ⟨c :: w'⟩ :=
  𝟙 (F.letter c) ⊗ₘ f

/-- **The test of the first letter of a word against the later ones** (inclusion and exclusion of the letter
equalities): the test of the first two letters, and the crossing of the first two letters carrying the test of the
first entry past the second. -/
def firstDistinct (c : σ) : ∀ w : List σ, (⟨c :: w⟩ : F.Diag) ⟶ ⟨c :: w⟩
  | [] => 𝟙 _
  | d :: w => F.onFirstTwo w (𝟙 _ - F.eqTest c d) ≫ F.onFirstTwo w (F.sym c d) ≫ F.onRest d (firstDistinct c w) ≫
      F.onFirstTwo w (F.sym d c)

/-- **The regular projection of a word**: the test of each letter against the later ones. -/
def injProj : ∀ w : List σ, (⟨w⟩ : F.Diag) ⟶ ⟨w⟩
  | [] => 𝟙 _
  | c :: w => F.firstDistinct c w ≫ F.onRest c (injProj w)

/-- **The equality test of the first letter of a word with a later letter**: the test of the first two letters, or
the crossing of the first two letters carrying the test past the second, conjugated back. -/
def slotTest (c : σ) : ∀ w : List σ, Fin w.length → ((⟨c :: w⟩ : F.Diag) ⟶ ⟨c :: w⟩)
  | [], q => q.elim0
  | d :: w, ⟨0, _⟩ => F.onFirstTwo w (F.eqTest c d)
  | d :: w, ⟨q + 1, h⟩ => F.onFirstTwo w (F.sym c d) ≫ F.onRest d (slotTest c w ⟨q, Nat.lt_of_succ_lt_succ h⟩) ≫
      F.onFirstTwo w (F.sym d c)

/-- **The equality test of two letters of a word**, the first before the second (zero otherwise). -/
def eqAt : ∀ w : List σ, Fin w.length → Fin w.length → ((⟨w⟩ : F.Diag) ⟶ ⟨w⟩)
  | c :: w, ⟨0, _⟩, ⟨q + 1, h⟩ => F.slotTest c w ⟨q, Nat.lt_of_succ_lt_succ h⟩
  | c :: w, ⟨p + 1, hp⟩, ⟨q + 1, hq⟩ =>
      F.onRest c (eqAt w ⟨p, Nat.lt_of_succ_lt_succ hp⟩ ⟨q, Nat.lt_of_succ_lt_succ hq⟩)
  | _, _, _ => 0

end Tests

/-- Diagonal indicator matrices are self-adjoint. -/
theorem dInd_conjTranspose {I : Type} [Fintype I] [DecidableEq I] (p : I → Prop) [DecidablePred p] :
    (dInd p)ᴴ = dInd p := by
  rw [diagonal_conjTranspose]
  congr 1
  funext i
  by_cases h : p i <;> simp [h]

namespace Coords

/-- The reading of a two-letter diagram on the front of a word is the word Kronecker product of its
    reading with the identity. -/
theorem read_onFirstTwo {a b a' b' : σ} (w : List σ) (f : (⟨[a, b]⟩ : F.Diag) ⟶ ⟨[a', b']⟩) :
    C.read (a :: b :: w) (a' :: b' :: w) (F.onFirstTwo w f) = wordKron (C.read [a, b] [a', b'] f) 1 := by
  show C.read ([a, b] ++ w) ([a', b'] ++ w) (f ⊗ₘ 𝟙 (⟨w⟩ : F.Diag)) = _
  rw [C.read_kron, C.read_id]
  rfl

/-- The reading of a diagram acting on the rest after a letter is the word Kronecker product with
    the identity. -/
theorem read_onRest (c : σ) {w w' : List σ} (f : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) :
    C.read (c :: w) (c :: w') (F.onRest c f) =
      wordKron (1 : Matrix (wordOf C.X [c]) (wordOf C.X [c]) ℂ) (C.read w w' f) := by
  show C.read ([c] ++ w) ([c] ++ w') (𝟙 (F.letter c) ⊗ₘ f) = _
  rw [C.read_kron, C.read_id]
  rfl

/-- **The crossing of the first two letters reads as the exchange of the first two entries.** -/
theorem read_sym_first (c d : σ) (w : List σ) :
    C.read (c :: d :: w) (d :: c :: w) (F.onFirstTwo w (F.sym c d)) = ofEquiv (swapFirst C.X c d w) := by
  rw [read_onFirstTwo, C.read_sym, ← literal_eq_ofEquiv, submatrix_ofEquiv, wordKron_ofEquiv_one]
  exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

/-- **The equality test of one sort reads as the indicator of the equal pairs.** -/
theorem read_pairTest (s : σ) :
    C.read [s, s] [s, s] (F.pairTest s) = dInd fun u : wordOf C.X [s, s] => u.1 = u.2.1 := by
  rw [pairTest, C.read_comp, C.read_adjoint, C.read_mul, conjTranspose_submatrix, submatrix_mul_equiv,
    copyProduct_conjTranspose_mul, submatrix_dInd]
  rfl

/-- **The equality test of two letters reads as the indicator of the equal entries.** -/
theorem read_eqTest (c d : σ) :
    C.read [c, d] [c, d] (F.eqTest c d) =
      dInd fun u : wordOf C.X [c, d] => (⟨c, u.1⟩ : Σ s, C.X s) = ⟨d, u.2.1⟩ := by
  unfold eqTest
  split_ifs with h
  · subst h
    refine (C.read_pairTest c).trans (dInd_congr fun u => ?_)
    simp
  · rw [map_zero, ← dInd_false]
    exact dInd_congr fun u => ⟨False.elim, fun e => h (Sigma.mk.inj e).1⟩

/-- The first entry of a point differs from the later ones. -/
def FirstDistinct (c : σ) (w : List σ) (u : wordOf C.X (c :: w)) : Prop :=
  ∀ i, entry C.X w u.2 i ≠ ⟨c, u.1⟩

instance (c : σ) (w : List σ) : DecidablePred (C.FirstDistinct c w) := fun _ => Fintype.decidableForallFintype

/-- **The test of the first letter reads as the indicator of the points whose first entry differs from the
others.** -/
theorem read_firstDistinct (c : σ) : ∀ w : List σ,
    C.read (c :: w) (c :: w) (F.firstDistinct c w) = dInd (C.FirstDistinct c w)
  | [] => by
      rw [firstDistinct, C.read_id, ← dInd_true]
      exact dInd_congr fun u => ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | d :: w => by
      show C.read (c :: d :: w) (c :: d :: w) (_ ≫ _ ≫ _ ≫ _) = _
      rw [C.read_comp, C.read_comp, C.read_comp, read_sym_first, read_sym_first, read_onRest, read_onFirstTwo,
        map_sub, C.read_id, read_eqTest, one_sub_dInd, read_firstDistinct c w, wordKron_dInd_one, wordKron_one_dInd,
        ← swapFirst_symm C.X c d w, ofEquiv_symm_mul_dInd_mul, dInd_mul_dInd]
      refine dInd_congr fun u => ?_
      obtain ⟨a, b, r⟩ := u
      show (∀ i, entry C.X w r i ≠ ⟨c, a⟩) ∧ ¬ (⟨c, a⟩ : Σ s, C.X s) = ⟨d, b⟩ ↔
        ∀ i : Fin (w.length + 1), entry C.X (d :: w) (b, r) i ≠ ⟨c, a⟩
      constructor
      · rintro ⟨h1, h2⟩ i
        cases i using Fin.cases with
        | zero => exact fun e => h2 e.symm
        | succ j => exact h1 j
      · intro h
        exact ⟨fun j => h j.succ, fun e => h 0 e.symm⟩

/-- **The regular projection reads as the indicator of the regular points.** -/
theorem read_injProj : ∀ w : List σ, C.read w w (F.injProj w) = dInd (Regular C.X w)
  | [] => by
      rw [injProj, C.read_id, ← dInd_true]
      exact dInd_congr fun u => ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | c :: w => by
      show C.read (c :: w) (c :: w) (_ ≫ _) = _
      rw [C.read_comp, read_onRest, read_injProj w, wordKron_one_dInd, read_firstDistinct, dInd_mul_dInd]
      refine dInd_congr fun u => ?_
      obtain ⟨a, r⟩ := u
      show Regular C.X w r ∧ C.FirstDistinct c w (a, r) ↔
        Function.Injective (Fin.cons (⟨c, a⟩ : Σ s, C.X s) (entry C.X w r))
      rw [Fin.cons_injective_iff]
      exact ⟨fun h => ⟨fun ⟨i, hi⟩ => h.2 i hi, h.1⟩, fun h => ⟨h.2, fun i hi => h.1 ⟨i, hi⟩⟩⟩

/-- **The test of the first letter with a later letter reads as the indicator of their equal entries.** -/
theorem read_slotTest (c : σ) : ∀ (w : List σ) (q : Fin w.length),
    C.read (c :: w) (c :: w) (F.slotTest c w q) = dInd fun u => (⟨c, u.1⟩ : Σ s, C.X s) = entry C.X w u.2 q
  | [], q => q.elim0
  | d :: w, ⟨0, _⟩ => by
      rw [slotTest, read_onFirstTwo, read_eqTest, wordKron_dInd_one]
      exact dInd_congr fun _ => Iff.rfl
  | d :: w, ⟨q + 1, h⟩ => by
      rw [slotTest, C.read_comp, C.read_comp, read_sym_first, read_sym_first, read_onRest, read_slotTest c w,
        wordKron_one_dInd, ← swapFirst_symm C.X c d w, ofEquiv_symm_mul_dInd_mul]
      exact dInd_congr fun _ => Iff.rfl

end Coords

/-! ### The regular projection as a product of complementary equality tests -/

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
