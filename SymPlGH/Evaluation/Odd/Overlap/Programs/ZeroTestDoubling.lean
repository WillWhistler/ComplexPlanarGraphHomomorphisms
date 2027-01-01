module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.KoszulLists
public import SymPlGH.Evaluation.Odd.Overlap.Collection

/-!
# The zero test of Lemma 15.23 as one overlap of doubled products

See Section 15.

The doubled site of a site `End(S)` is its algebra space `H = End(S)` read as a spin space: basis
`E_{ab}` (index `a * n + b` … through `finProdFinEquiv`), parity `p(a) + p(b)`
(`doubledAlphabet`). The doubled spinors are the graded densities of the spinors, read as vectors
of their block words, and the unit `1 = ∑_a E_{aa}` of each site (`doubledSpinors`). The doubled
pair (`doubledRaw`) has the blocks of `a` with their densities on one side, and on the other the
blocks of `b` with their densities and the unit at every site that `b` misses.

**Theorem** (`sum_conj_mul_blockPartialOverlap`). For homogeneous spinors,
`∑_w |G(w)|² = N_B · ⟨doubled bra, doubled ket⟩`, with `G = blockPartialOverlap` (the graded
partial overlap `(b^* ⊗ I) a`) and `N_B` the number of index tuples on the sites of `b`. The
right side is `Tr(P (Q ⊗ I))` read in the coordinates of matrix units of the word algebra.

The proof is a sign computation on lists of positions (`Koszul`): at the matrix unit
`⊗ E_{s_i s'_i}` the doubled ket is `(-1)^T a(s) conj a(s')` and the doubled bra is
`(-1)^T b'(s) conj b'(s') ∏_{i ∉ B} [s_i = s'_i]`, with one exponent `T` depending only on the set
of all positions (`productValue_doubled`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Doubling

open Koszul
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators
open Classical

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The doubled site alphabet: the algebra space `End(S_t)` of each site as a spin space, with
basis `E_{ab}` and parity `p(a) + p(b)`. -/
@[reducible] def doubledAlphabet (S : SiteAlphabet) : SiteAlphabet where
  types := S.types
  spin t := S.spin t * S.spin t
  parity t m := S.parity t (m / S.spin t) + S.parity t (m % S.spin t)

/-- The row indices of a list of doubled basis indices. -/
def rowsL (types : List (Fin S.types)) (letters : List ℕ) : List ℕ :=
  List.zipWith (fun t m => m / S.spin t) types letters

/-- The column indices of a list of doubled basis indices. -/
def colsL (types : List (Fin S.types)) (letters : List ℕ) : List ℕ :=
  List.zipWith (fun t m => m % S.spin t) types letters

/-- A list of basis indices of a list of site types: one index per site, below its spin
dimension. -/
def ValidLetters (types : List (Fin S.types)) (letters : List ℕ) : Prop :=
  List.Forall₂ (fun t a => a < S.spin t) types letters

/-- The spinors are homogeneous: two nonzero coordinates have the same total parity. -/
def Homogeneous (spinors : SpinorList L S) : Prop :=
  ∀ k ℓ ℓ', ValidLetters (spinors.sites k) ℓ → ValidLetters (spinors.sites k) ℓ' →
    spinors.coeff k ℓ ≠ 0 → spinors.coeff k ℓ' ≠ 0 →
    (letterParities S (spinors.sites k) ℓ).sum = (letterParities S (spinors.sites k) ℓ').sum

/-- The block words of the doubled spinors. -/
def doubledSites (spinors : SpinorList L S) : Fin (spinors.size + S.types) → List (Fin S.types) :=
  Fin.addCases spinors.sites fun t => [t]

/-- The coordinates of the doubled spinors before the graded sign: `ψ(r) conj ψ(c)` for a
density, `[r = c]` for a unit. -/
def doubledCore (spinors : SpinorList L S) (conj : L.K →+* L.K) :
    Fin (spinors.size + S.types) → List ℕ → List ℕ → L.K :=
  Fin.addCases (fun k r c => spinors.coeff k r * conj (spinors.coeff k c))
    fun _ r c => if r = c then 1 else 0

/-- **The doubled spinors**: the graded densities of the spinors and the units of the sites. -/
def doubledSpinors (spinors : SpinorList L S) (conj : L.K →+* L.K) :
    SpinorList L (doubledAlphabet S) where
  size := spinors.size + S.types
  sites := doubledSites spinors
  coeff k ℓ := doubledCore spinors conj k (rowsL (doubledSites spinors k) ℓ)
      (colsL (doubledSites spinors k) ℓ) *
    signOf L (densityExponent (letterParities S (doubledSites spinors k)
        (rowsL (doubledSites spinors k) ℓ))
      (letterParities S (doubledSites spinors k) (colsL (doubledSites spinors k) ℓ)))

/-- The positions of a word not covered by a block list, increasing. -/
def uncovered (word : List (Fin S.types)) (covered : List ℕ) : List (Fin word.length) :=
  (List.finRange word.length).filter fun i => i.val ∉ covered

/-- **The doubled pair**: the blocks of `a` with their densities; the blocks of `b` with their
densities and the unit at every site that `b` misses. -/
def doubledRaw (spinors : SpinorList L S) (raw : RawProductPair S spinors.size) :
    RawProductPair (doubledAlphabet S) (spinors.size + S.types) :=
  (raw.1, (raw.2.1.map fun β => (Fin.castAdd S.types β.1, β.2),
    raw.2.2.map (fun β => (Fin.castAdd S.types β.1, β.2)) ++
      (uncovered raw.1 (positions raw.2.2)).map fun i =>
        (Fin.natAdd spinors.size raw.1[i], [i.val])))

/-! ### Assignments of the doubled word -/

/-- An assignment of the doubled word is a pair of assignments (rows, columns). -/
def splitEquiv (word : List (Fin S.types)) :
    @Assignment (doubledAlphabet S) word ≃ Assignment word × Assignment word where
  toFun y := (fun i => (finProdFinEquiv.symm (y i)).1, fun i => (finProdFinEquiv.symm (y i)).2)
  invFun p := fun i => finProdFinEquiv (p.1 i, p.2 i)
  left_inv y := funext fun i => finProdFinEquiv.apply_symm_apply (y i)
  right_inv p := by
    ext i <;> simp

section Letters

variable {word : List (Fin S.types)} (s s' : Assignment word)

/-- The doubled spin at `i` is `s' i + spin · s i`. -/
theorem split_val (i : Fin word.length) :
    (((splitEquiv word).symm (s, s')) i).val = (s' i).val + S.spin word[i] * (s i).val := rfl

/-- The quotient of the doubled spin by the spin is the first spin. -/
theorem split_div (i : Fin word.length) :
    (((splitEquiv word).symm (s, s')) i).val / S.spin word[i] = (s i).val := by
  have pos : 0 < S.spin word[i] := Fin.pos (s i)
  rw [split_val, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (s' i).isLt, zero_add]

/-- The remainder of the doubled spin modulo the spin is the second spin. -/
theorem split_mod (i : Fin word.length) :
    (((splitEquiv word).symm (s, s')) i).val % S.spin word[i] = (s' i).val := by
  rw [split_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (s' i).isLt]

/-- The quotient of a doubled letter by the spin is the letter of the first assignment. -/
theorem letterAt_split_div (p : ℕ) (h : p < word.length) :
    letterAt (S := doubledAlphabet S) ((splitEquiv word).symm (s, s')) p / S.spin word[p] =
      letterAt s p := by
  unfold letterAt
  split_ifs with h'
  · exact split_div s s' ⟨p, h'⟩
  · exact absurd h h'

/-- The remainder of a doubled letter modulo the spin is the letter of the second assignment. -/
theorem letterAt_split_mod (p : ℕ) (h : p < word.length) :
    letterAt (S := doubledAlphabet S) ((splitEquiv word).symm (s, s')) p % S.spin word[p] =
      letterAt s' p := by
  unfold letterAt
  split_ifs with h'
  · exact split_mod s s' ⟨p, h'⟩
  · exact absurd h h'

/-- The parity of a doubled letter is the sum of the two parities. -/
theorem parityAt_split (p : ℕ) :
    parityAt (S := doubledAlphabet S) ((splitEquiv word).symm (s, s')) p =
      parityAt s p + parityAt s' p := by
  unfold parityAt
  by_cases h : p < word.length
  · have h' : p < List.length (α := Fin (doubledAlphabet S).types) word := h
    simp only [h', ↓reduceDIte]
    change S.parity word[p] (_ / S.spin word[p]) + S.parity word[p] (_ % S.spin word[p]) = _
    exact congrArg₂ (· + ·) (congrArg (S.parity word[p]) (split_div s s' ⟨p, h⟩))
      (congrArg (S.parity word[p]) (split_mod s s' ⟨p, h⟩))
  · have h' : ¬ p < List.length (α := Fin (doubledAlphabet S).types) word := h
    simp only [h', ↓reduceDIte, add_zero]

/-- A list of positions fitting a list of site types. -/
def Fits (word : List (Fin S.types)) (ps : List ℕ) (types : List (Fin S.types)) : Prop :=
  ps.map (fun p => word[p]?) = types.map some

/-- The row letters of a doubled assignment are the letters of the first assignment. -/
theorem rowsL_split : ∀ (ps : List ℕ) (types : List (Fin S.types)), Fits word ps types →
    rowsL types (ps.map (letterAt (S := doubledAlphabet S) ((splitEquiv word).symm (s, s')))) =
      ps.map (letterAt s)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Fits] at h
  | _ :: _, [], h => by simp [Fits] at h
  | p :: ps, t :: types, h => by
    simp only [Fits, List.map_cons, List.cons.injEq] at h
    obtain ⟨hp, hps⟩ := h
    obtain ⟨lt, rfl⟩ : ∃ lt : p < word.length, word[p] = t := by
      rw [List.getElem?_eq_some_iff] at hp
      exact ⟨hp.1, hp.2⟩
    simp only [List.map_cons, rowsL, List.zipWith_cons_cons, List.cons.injEq]
    exact ⟨letterAt_split_div s s' p lt, rowsL_split ps types hps⟩

/-- The column letters of a doubled assignment are the letters of the second assignment. -/
theorem colsL_split : ∀ (ps : List ℕ) (types : List (Fin S.types)), Fits word ps types →
    colsL types (ps.map (letterAt (S := doubledAlphabet S) ((splitEquiv word).symm (s, s')))) =
      ps.map (letterAt s')
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Fits] at h
  | _ :: _, [], h => by simp [Fits] at h
  | p :: ps, t :: types, h => by
    simp only [Fits, List.map_cons, List.cons.injEq] at h
    obtain ⟨hp, hps⟩ := h
    obtain ⟨lt, rfl⟩ : ∃ lt : p < word.length, word[p] = t := by
      rw [List.getElem?_eq_some_iff] at hp
      exact ⟨hp.1, hp.2⟩
    simp only [List.map_cons, colsL, List.zipWith_cons_cons, List.cons.injEq]
    exact ⟨letterAt_split_mod s s' p lt, colsL_split ps types hps⟩

/-- The letter parities of fitting positions are the parities of the assignment there. -/
theorem letterParities_fits (x : Assignment word) : ∀ (ps : List ℕ) (types : List (Fin S.types)),
    Fits word ps types → letterParities S types (ps.map (letterAt x)) = ps.map (parityAt x)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Fits] at h
  | _ :: _, [], h => by simp [Fits] at h
  | p :: ps, t :: types, h => by
    simp only [Fits, List.map_cons, List.cons.injEq] at h
    obtain ⟨hp, hps⟩ := h
    obtain ⟨lt, rfl⟩ : ∃ lt : p < word.length, word[p] = t := by
      rw [List.getElem?_eq_some_iff] at hp
      exact ⟨hp.1, hp.2⟩
    simp only [List.map_cons, letterParities, List.zipWith_cons_cons, List.cons.injEq]
    refine ⟨?_, letterParities_fits x ps types hps⟩
    simp [parityAt, letterAt, lt]

/-- The letters at fitting positions are valid. -/
theorem validLetters_fits (x : Assignment word) : ∀ (ps : List ℕ) (types : List (Fin S.types)),
    Fits word ps types → ValidLetters types (ps.map (letterAt x))
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => by simp [Fits] at h
  | _ :: _, [], h => by simp [Fits] at h
  | p :: ps, t :: types, h => by
    simp only [Fits, List.map_cons, List.cons.injEq] at h
    obtain ⟨hp, hps⟩ := h
    obtain ⟨lt, rfl⟩ : ∃ lt : p < word.length, word[p] = t := by
      rw [List.getElem?_eq_some_iff] at hp
      exact ⟨hp.1, hp.2⟩
    refine List.Forall₂.cons ?_ (validLetters_fits x ps types hps)
    simp [letterAt, lt]

end Letters

/-- Zipping two maps of the same list is a map of the list. -/
theorem zipWith_map_self (f : ZMod 2 → ZMod 2 → ZMod 2) (q q' : ℕ → ZMod 2) :
    ∀ l : List ℕ, List.zipWith f (l.map q) (l.map q') = l.map fun y => f (q y) (q' y)
  | [] => rfl
  | y :: l => by simp [zipWith_map_self f q q' l]

/-- The density exponent of mapped lists is the tau exponent. -/
theorem densityExponent_map (q q' : ℕ → ZMod 2) :
    ∀ l : List ℕ, densityExponent (l.map q) (l.map q') = tauR q q' l
  | [] => rfl
  | p :: l => by
    simp only [List.map_cons, densityExponent, tauR, densityExponent_map q q' l,
      zipWith_map_self]
    rfl

/-! ### Signs -/

/-- The sign map is additive to multiplicative. -/
theorem signOf_add (a b : ZMod 2) : signOf L (a + b) = signOf L a * signOf L b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have key : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  unfold signOf
  rcases key a with rfl | rfl <;> rcases key b with rfl | rfl <;>
    simp only [add_zero, zero_add, h11, h10, ite_true, ite_false, mul_one, mul_neg, neg_neg]

/-- A sign squares to one. -/
theorem signOf_mul_self (a : ZMod 2) : signOf L a * signOf L a = 1 := by
  unfold signOf; split_ifs <;> simp

/-- Signs are fixed by the conjugation. -/
theorem conj_signOf (conj : L.K →+* L.K) (a : ZMod 2) : conj (signOf L a) = signOf L a := by
  unfold signOf; split_ifs <;> simp

/-- A product of signs is the sign of the sum. -/
theorem prod_signOf {α : Type} (f : α → ZMod 2) :
    ∀ l : List α, (l.map fun β => signOf L (f β)).prod = signOf L (l.map f).sum
  | [] => by simp [signOf]
  | β :: l => by simp [prod_signOf f l, signOf_add]

private theorem two_eq_zero : ∀ x : ZMod 2, x + x = 0 := by decide

/-- For blocks with equal row and column parities the exponent `τ` is additive. -/
theorem tauR_positions (q q' : ℕ → ZMod 2) {m : ℕ} :
    ∀ bl : List (Block m), (∀ β ∈ bl, (β.2.map q).sum = (β.2.map q').sum) →
      tauR q q' (positions bl) = (bl.map fun β => tauR q q' β.2).sum ∧
        ((positions bl).map fun y => q y + q' y).sum = 0
  | [], _ => ⟨rfl, rfl⟩
  | β :: bl, h => by
    have ih := tauR_positions q q' bl fun γ hγ => h γ (List.mem_cons_of_mem _ hγ)
    have hβ := h β List.mem_cons_self
    have bal : (β.2.map fun y => q y + q' y).sum = 0 := by
      rw [List.sum_map_add, hβ, two_eq_zero]
    have pos : positions (β :: bl) = β.2 ++ positions bl := by simp [positions]
    rw [pos, tauR_append, ih.1, ih.2, List.map_append, List.sum_append, bal, ih.2]
    simp

/-! ### The doubled product state -/

/-- Each doubled coordinate core is zero or has equal row and column parities. -/
def CoreBalanced (spinors : SpinorList L S) (conj : L.K →+* L.K) : Prop :=
  ∀ k r c, ValidLetters (doubledSites spinors k) r → ValidLetters (doubledSites spinors k) c →
    doubledCore spinors conj k r c ≠ 0 →
    (letterParities S (doubledSites spinors k) r).sum =
      (letterParities S (doubledSites spinors k) c).sum

/-- The doubled cores of homogeneous spinors are balanced. -/
theorem core_balanced (spinors : SpinorList L S) (conj : L.K →+* L.K)
    (homog : Homogeneous spinors) : CoreBalanced spinors conj := by
  intro k r c hr hc h
  induction k using Fin.addCases with
  | left k =>
    simp only [doubledCore, Fin.addCases_left] at h
    simp only [doubledSites, Fin.addCases_left] at hr hc ⊢
    have h1 : spinors.coeff k r ≠ 0 := left_ne_zero_of_mul h
    have h2 : conj (spinors.coeff k c) ≠ 0 := right_ne_zero_of_mul h
    exact homog k r c hr hc h1 fun z => h2 (by rw [z, map_zero])
  | right t =>
    simp only [doubledCore, Fin.addCases_right] at h
    split_ifs at h with e
    · rw [e]
    · exact absurd rfl h

/-- **The doubled product state at a matrix unit**: for doubled blocks fitting the word, at the
matrix unit of the rows `s` and the columns `s'`, the value is `(-1)^T (-1)^{kz(s) + kz(s')}`
times the product of the cores, `T` the symmetric exponent of the positions. -/
theorem productValue_doubled (spinors : SpinorList L S) (conj : L.K →+* L.K)
    (bal : CoreBalanced spinors conj) {word : List (Fin S.types)}
    (bl : List (Block (spinors.size + S.types)))
    (fits : ∀ β ∈ bl, Fits word β.2 (doubledSites spinors β.1)) (s s' : Assignment word) :
    productValue (doubledSpinors spinors conj) bl ((splitEquiv word).symm (s, s')) =
      signOf L (TR (parityAt s) (parityAt s') (positions bl)) *
        signOf L (kz (parityAt s) (positions bl) + kz (parityAt s') (positions bl)) *
          (bl.map fun β => doubledCore spinors conj β.1 (β.2.map (letterAt s))
            (β.2.map (letterAt s'))).prod := by
  set q := parityAt s
  set q' := parityAt s'
  have hpar : parityAt (S := doubledAlphabet S) ((splitEquiv word).symm (s, s')) = q + q' := by
    funext p; exact parityAt_split s s' p
  have hcoeff : ∀ β ∈ bl,
      (doubledSpinors spinors conj).coeff β.1
          (β.2.map (letterAt (S := doubledAlphabet S) ((splitEquiv word).symm (s, s')))) =
        doubledCore spinors conj β.1 (β.2.map (letterAt s)) (β.2.map (letterAt s')) *
          signOf L (tauR q q' β.2) := by
    intro β hβ
    change doubledCore spinors conj β.1 (rowsL _ _) (colsL _ _) * signOf L _ = _
    rw [rowsL_split s s' β.2 _ (fits β hβ), colsL_split s s' β.2 _ (fits β hβ),
      letterParities_fits s β.2 _ (fits β hβ), letterParities_fits s' β.2 _ (fits β hβ),
      densityExponent_map]
  unfold productValue
  rw [koszulExponent_eq_kz (S := doubledAlphabet S) (word := word), hpar, kz_add]
  erw [List.map_congr_left hcoeff]
  rw [List.prod_map_mul, prod_signOf]
  by_cases live : ∀ β ∈ bl,
      doubledCore spinors conj β.1 (β.2.map (letterAt s)) (β.2.map (letterAt s')) ≠ 0
  · have balanced : ∀ β ∈ bl, (β.2.map q).sum = (β.2.map q').sum := by
      intro β hβ
      have := bal β.1 _ _ (validLetters_fits s β.2 _ (fits β hβ))
        (validLetters_fits s' β.2 _ (fits β hβ)) (live β hβ)
      rwa [letterParities_fits s β.2 _ (fits β hβ), letterParities_fits s' β.2 _ (fits β hβ)]
        at this
    rw [← (tauR_positions q q' bl balanced).1, ← XR_add_tauR, signOf_add, signOf_add, signOf_add,
      signOf_add]
    have key : ∀ a b c P d : L.K, a * b * c * (P * d) = c * d * (a * b) * P := by intros; ring
    exact key _ _ _ _ _
  · obtain ⟨β, hβ, zero⟩ : ∃ β ∈ bl, doubledCore spinors conj β.1 (β.2.map (letterAt s))
        (β.2.map (letterAt s')) = 0 := by
      by_contra hc
      exact live fun β hβ h => hc ⟨β, hβ, h⟩
    have : (bl.map fun β => doubledCore spinors conj β.1 (β.2.map (letterAt s))
        (β.2.map (letterAt s'))).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨β, hβ, zero⟩)
    rw [this]
    simp

/-! ### Positions, sums over lists and the cross exponent -/

/-- A sum over a duplicate-free list of naturals below `N` is a sum over `Fin N` restricted to the
    list. -/
theorem sum_list_eq_sum_fin {M : Type} [AddCommMonoid M] {N : ℕ} (l : List ℕ) (nd : l.Nodup)
    (lt : ∀ p ∈ l, p < N) (f : ℕ → M) :
    (l.map f).sum = ∑ j : Fin N, if j.val ∈ l then f j else 0 := by
  rw [← List.sum_toFinset f nd, Fin.sum_univ_eq_sum_range (fun j => if j ∈ l then f j else 0),
    ← Finset.sum_filter]
  congr 1
  ext p
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨lt p h, h⟩, fun h => h.2⟩

/-- The values of `finRange n` are `range n`. -/
theorem map_val_finRange (n : ℕ) : (List.finRange n).map (fun i => i.val) = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

/-- The uncovered positions of a word are the positions not in the covered list. -/
theorem uncovered_val (word : List (Fin S.types)) (covered : List ℕ) :
    (uncovered word covered).map (fun i => i.val) =
      (List.range word.length).filter fun p => p ∉ covered := by
  unfold uncovered
  rw [← map_val_finRange, List.filter_map]
  rfl

/-- The positions of the unit blocks of the uncovered sites are the uncovered positions. -/
theorem positions_units {m : ℕ} (word : List (Fin S.types)) (covered : List ℕ)
    (label : Fin word.length → Fin m) :
    positions ((uncovered word covered).map fun i => (label i, [i.val])) =
      (List.range word.length).filter fun p => p ∉ covered := by
  rw [← uncovered_val]
  unfold positions
  induction (uncovered word covered) with
  | nil => rfl
  | cons i l ih => simp [ih]

/-- The cross exponent against the complement is the cross exponent of the assignment. -/
theorem crossR_eq_crossExponent {word : List (Fin S.types)} (x : Assignment word) (pb : List ℕ)
    (nd : pb.Nodup) (lt : ∀ p ∈ pb, p < word.length) :
    crossR (parityAt x) pb ((List.range word.length).filter fun p => p ∉ pb) =
      crossExponent x pb := by
  unfold crossR crossExponent
  rw [sum_list_eq_sum_fin pb nd lt]
  have inner : ∀ j : ℕ, (((List.range word.length).filter fun p => p ∉ pb).map
      fun y => if y < j then parityAt x j * parityAt x y else 0).sum =
      ∑ i : Fin word.length, if i.val ∉ pb then
        (if i.val < j then parityAt x j * parityAt x i else 0) else 0 := by
    intro j
    rw [sum_list_eq_sum_fin _ ((List.nodup_range).filter _)
      (fun p hp => List.mem_range.mp (List.mem_filter.mp hp).1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : i.val ∈ (List.range word.length).filter (fun p => p ∉ pb) ↔ i.val ∉ pb := by
      simp [List.mem_filter, i.isLt]
    by_cases h : i.val ∈ pb <;> simp_all
  simp only [inner]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val ∈ pb
  · simp only [hj, ↓reduceIte, true_and]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val ∈ pb <;> by_cases hij : i < j <;>
      simp [hi, hij, mul_comm]
  · simp [hj]

/-- The product of the doubled unit cores at the uncovered positions is the indicator that the two
    assignments agree off the covered positions. -/
theorem prod_units_eq {word : List (Fin S.types)} (spinors : SpinorList L S) (conj : L.K →+* L.K)
    (pb : List ℕ) (s s' : Assignment word) :
    (((uncovered word pb).map fun i =>
        ((Fin.natAdd spinors.size word[i], [i.val]) : Block (spinors.size + S.types))).map
      fun β => doubledCore spinors conj β.1 (β.2.map (letterAt s)) (β.2.map (letterAt s'))).prod =
      if AgreeOff pb s s' then 1 else 0 := by
  have each : ∀ i : Fin word.length, doubledCore spinors conj (Fin.natAdd spinors.size word[i])
      ([i.val].map (letterAt s)) ([i.val].map (letterAt s')) = if s i = s' i then 1 else 0 := by
    intro i
    simp only [doubledCore, Fin.addCases_right, List.map_cons, List.map_nil, List.cons.injEq,
      and_true, letterAt, i.isLt, ↓reduceDIte, Fin.eta]
    by_cases h : s i = s' i
    · simp [h]
    · simp [h, Fin.val_eq_val]
  rw [List.map_map]
  have hlist : ∀ l : List (Fin word.length), (l.map fun i => if s i = s' i then (1 : L.K) else 0).prod =
      if ∀ i ∈ l, s i = s' i then 1 else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, ih, List.mem_cons, forall_eq_or_imp]
      by_cases h : s i = s' i <;> simp [h]
  rw [show ((fun β : Block (spinors.size + S.types) =>
        doubledCore spinors conj β.1 (β.2.map (letterAt s)) (β.2.map (letterAt s'))) ∘
      fun i : Fin word.length => ((Fin.natAdd spinors.size word[i], [i.val]) :
        Block (spinors.size + S.types))) = fun i => if s i = s' i then 1 else 0 from
      funext each, hlist]
  congr 1
  apply propext
  unfold AgreeOff uncovered
  constructor
  · intro h i hi
    exact h i (List.mem_filter.mpr ⟨List.mem_finRange i, by simpa using hi⟩)
  · intro h i hi
    exact h i (by simpa using (List.mem_filter.mp hi).2)

/-! ### Counting the classes off the sites of `b` -/

/-- Summing the products of two agreement indicators gives the spin count of the agreed positions. -/
theorem sum_agree {word : List (Fin S.types)} (pb : List ℕ) (x x' : Assignment word) :
    (∑ w : Assignment word, (if AgreeOff pb x w then (1 : L.K) else 0) *
        (if AgreeOff pb x' w then 1 else 0)) =
      if AgreeOff pb x x' then
        ∏ i ∈ Finset.univ.filter (fun i : Fin word.length => i.val ∈ pb), (S.spin word[i] : L.K)
      else 0 := by
  by_cases agree : AgreeOff pb x x'
  · simp only [agree, ↓reduceIte]
    have same : ∀ w, AgreeOff pb x' w ↔ AgreeOff pb x w := by
      intro w
      constructor
      · intro h i hi; rw [agree i hi, h i hi]
      · intro h i hi; rw [← agree i hi, h i hi]
    have term : ∀ w : Assignment word, (if AgreeOff pb x w then (1 : L.K) else 0) *
        (if AgreeOff pb x' w then 1 else 0) = if AgreeOff pb x w then 1 else 0 := by
      intro w
      by_cases h : AgreeOff pb x w <;> simp [h, same w]
    simp only [term]
    rw [Finset.sum_boole]
    let e : {w : Assignment word // AgreeOff pb x w} ≃
        ((i : {i : Fin word.length // i.val ∈ pb}) → Fin (S.spin word[i.val])) :=
      { toFun := fun w i => w.1 i
        invFun := fun f => ⟨fun i => if h : i.val ∈ pb then f ⟨i, h⟩ else x i,
          fun i hi => by simp [hi]⟩
        left_inv := fun w => by
          apply Subtype.ext
          funext i
          by_cases h : i.val ∈ pb
          · simp [h]
          · simp [h, w.2 i h]
        right_inv := fun f => by
          funext i
          simp [i.2] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi, Nat.cast_prod]
    simp only [Fintype.card_fin]
    exact (Finset.prod_subtype (Finset.univ.filter fun i : Fin word.length => i.val ∈ pb)
      (fun i => by simp) (fun i => (S.spin word[i] : L.K))).symm
  · simp only [agree, ↓reduceIte]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases h1 : AgreeOff pb x w
    · by_cases h2 : AgreeOff pb x' w
      · exact absurd (fun i hi => (h1 i hi).trans (h2 i hi).symm) agree
      · simp [h2]
    · simp [h1]

/-! ### The theorem -/

/-- The rows-columns form of a product state: `(-1)^{kz}` and the product of coordinates. -/
theorem productValue_eq (spinors : SpinorList L S) {word : List (Fin S.types)}
    (bl : List (Block spinors.size)) (x : Assignment word) :
    productValue spinors bl x = signOf L (kz (parityAt x) (positions bl)) *
      (bl.map fun β => spinors.coeff β.1 (β.2.map (letterAt x))).prod := by
  rw [productValue, koszulExponent_eq_kz]

/-- Widening the block labels does not change the positions. -/
theorem positions_castAdd {m : ℕ} (n : ℕ) (bl : List (Block m)) :
    positions (bl.map fun β => ((Fin.castAdd n β.1, β.2) : Block (m + n))) = positions bl := by
  unfold positions
  induction bl with
  | nil => rfl
  | cons β bl ih => simp [ih]

/-- The positions of a covering block list are a permutation of the positions of the word. -/
theorem positions_perm_range (spinors : SpinorList L S) {word : List (Fin S.types)}
    {bl : List (Block spinors.size)} (cover : BlocksCover spinors word bl) :
    (positions bl).Perm (List.range word.length) := by
  rw [List.perm_ext_iff_of_nodup cover.1.1 List.nodup_range]
  intro p
  rw [cover.2 p, List.mem_range]

/-- The positions of fitting blocks are below the length of the word. -/
theorem blocks_fit_lt (spinors : SpinorList L S) {word : List (Fin S.types)}
    {bl : List (Block spinors.size)} (fit : BlocksFit spinors word bl) :
    ∀ p ∈ positions bl, p < word.length := by
  intro p hp
  obtain ⟨β, hβ, hpβ⟩ := List.mem_flatMap.mp hp
  have := fit.2 β hβ
  have hmem : word[p]? ∈ (spinors.sites β.1).map some := by
    rw [← this]; exact List.mem_map.mpr ⟨p, hpβ, rfl⟩
  obtain ⟨t, _, ht⟩ := List.mem_map.mp hmem
  exact (List.getElem?_eq_some_iff.mp ht.symm).1

/-- **(Lemma 15.23) as an overlap.** For homogeneous spinors and a conjugation of order two,
`∑_w conj G(w) G(w) = N_B · ⟨doubled bra, doubled ket⟩`, `G = blockPartialOverlap` and `N_B` the
number of index tuples on the sites of `b`. -/
theorem sum_conj_mul_blockPartialOverlap (spinors : SpinorList L S) (conj : L.K →+* L.K)
    (involutive : ∀ z, conj (conj z) = z) (homog : Homogeneous spinors)
    (raw : RawProductPair S spinors.size) (valid : ZeroTestValid spinors raw) :
    ∑ w : Assignment raw.1, conj (blockPartialOverlap spinors conj raw w) *
        blockPartialOverlap spinors conj raw w =
      (∏ i ∈ Finset.univ.filter (fun i : Fin raw.1.length => i.val ∈ positions raw.2.2),
          (S.spin raw.1[i] : L.K)) *
        overlapValue (doubledSpinors spinors conj) conj (doubledRaw spinors raw) := by
  obtain ⟨word, ket, bra⟩ := raw
  obtain ⟨cover, fit⟩ := valid
  simp only at cover fit ⊢
  set pb := positions bra
  set NB := ∏ i ∈ Finset.univ.filter (fun i : Fin word.length => i.val ∈ pb),
    (S.spin word[i] : L.K)
  let A : Assignment word → L.K := productValue spinors ket
  let B : Assignment word → L.K := fun x => signOf L (crossExponent x pb) * productValue spinors bra x
  have bal := core_balanced spinors conj homog
  -- the doubled ket
  have ketFits : ∀ β ∈ ket.map (fun β => ((Fin.castAdd S.types β.1, β.2) :
      Block (spinors.size + S.types))), Fits word β.2 (doubledSites spinors β.1) := by
    intro β hβ
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hβ
    simpa [Fits, doubledSites] using cover.1.2 γ hγ
  have braFits : ∀ β ∈ bra.map (fun β => ((Fin.castAdd S.types β.1, β.2) :
      Block (spinors.size + S.types))) ++ (uncovered word pb).map (fun i =>
        ((Fin.natAdd spinors.size word[i], [i.val]) : Block (spinors.size + S.types))),
      Fits word β.2 (doubledSites spinors β.1) := by
    intro β hβ
    rcases List.mem_append.mp hβ with hβ | hβ
    · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hβ
      simpa [Fits, doubledSites] using fit.2 γ hγ
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hβ
      simp [Fits, doubledSites]
  have ketCore : ∀ s s' : Assignment word,
      ((ket.map fun β => ((Fin.castAdd S.types β.1, β.2) : Block (spinors.size + S.types))).map
        fun β => doubledCore spinors conj β.1 (β.2.map (letterAt s)) (β.2.map (letterAt s'))).prod =
      (ket.map fun β => spinors.coeff β.1 (β.2.map (letterAt s))).prod *
        conj (ket.map fun β => spinors.coeff β.1 (β.2.map (letterAt s'))).prod := by
    intro s s'
    rw [List.map_map, map_list_prod, List.map_map, ← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun β _ => ?_
    simp [doubledCore]
  have braCore : ∀ s s' : Assignment word,
      ((bra.map fun β => ((Fin.castAdd S.types β.1, β.2) : Block (spinors.size + S.types))).map
        fun β => doubledCore spinors conj β.1 (β.2.map (letterAt s)) (β.2.map (letterAt s'))).prod =
      (bra.map fun β => spinors.coeff β.1 (β.2.map (letterAt s))).prod *
        conj (bra.map fun β => spinors.coeff β.1 (β.2.map (letterAt s'))).prod := by
    intro s s'
    rw [List.map_map, map_list_prod, List.map_map, ← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun β _ => ?_
    simp [doubledCore]
  set T : Assignment word → Assignment word → ZMod 2 :=
    fun s s' => TR (parityAt s) (parityAt s') (List.range word.length)
  have pbLt := blocks_fit_lt spinors fit
  have braPos : positions (bra.map (fun β => ((Fin.castAdd S.types β.1, β.2) :
      Block (spinors.size + S.types))) ++ (uncovered word pb).map (fun i =>
        ((Fin.natAdd spinors.size word[i], [i.val]) : Block (spinors.size + S.types)))) =
      pb ++ (List.range word.length).filter fun p => p ∉ pb := by
    rw [show ∀ l₁ l₂ : List (Block (spinors.size + S.types)),
      positions (l₁ ++ l₂) = positions l₁ ++ positions l₂ from fun l₁ l₂ => by
        simp [positions], positions_castAdd, positions_units]
  have braPerm : (pb ++ (List.range word.length).filter fun p => p ∉ pb).Perm
      (List.range word.length) := by
    have nd : (pb ++ (List.range word.length).filter fun p => p ∉ pb).Nodup := by
      rw [List.nodup_append]
      refine ⟨fit.1, (List.nodup_range).filter _, ?_⟩
      intro a ha b hb hab
      subst hab
      exact (by simpa using (List.mem_filter.mp hb).2 : a ∉ pb) ha
    rw [List.perm_ext_iff_of_nodup nd List.nodup_range]
    intro p
    simp only [List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact pbLt p h
      · exact h.1
    · intro h
      by_cases hp : p ∈ pb
      · exact Or.inl hp
      · exact Or.inr ⟨h, hp⟩
  have sortedComp : ((List.range word.length).filter fun p => p ∉ pb).Pairwise (· < ·) :=
    List.pairwise_lt_range.sublist List.filter_sublist
  have ketValue : ∀ s s' : Assignment word,
      productValue (doubledSpinors spinors conj) (doubledRaw spinors (word, ket, bra)).2.1
        ((splitEquiv word).symm (s, s')) = signOf L (T s s') * A s * conj (A s') := by
    intro s s'
    change productValue (doubledSpinors spinors conj) (ket.map fun β =>
      ((Fin.castAdd S.types β.1, β.2) : Block (spinors.size + S.types))) _ = _
    refine (productValue_doubled spinors conj bal _ ketFits s s').trans ?_
    rw [ketCore, positions_castAdd,
      TR_perm _ _ (positions_perm_range spinors cover)]
    simp only [A, productValue_eq, map_mul, conj_signOf, signOf_add]
    ring
  have braValue : ∀ s s' : Assignment word,
      productValue (doubledSpinors spinors conj) (doubledRaw spinors (word, ket, bra)).2.2
        ((splitEquiv word).symm (s, s')) =
        signOf L (T s s') * B s * conj (B s') * (if AgreeOff pb s s' then 1 else 0) := by
    intro s s'
    change productValue (doubledSpinors spinors conj) (bra.map (fun β =>
      ((Fin.castAdd S.types β.1, β.2) : Block (spinors.size + S.types))) ++
        (uncovered word pb).map (fun i =>
          ((Fin.natAdd spinors.size word[i], [i.val]) : Block (spinors.size + S.types)))) _ = _
    refine (productValue_doubled spinors conj bal _ braFits s s').trans ?_
    rw [braPos, TR_perm _ _ braPerm,
      List.map_append, List.prod_append, braCore, prod_units_eq,
      kz_append, kz_append, kz_eq_zero_of_sorted _ sortedComp,
      kz_eq_zero_of_sorted _ sortedComp, crossR_eq_crossExponent s pb fit.1 pbLt,
      crossR_eq_crossExponent s' pb fit.1 pbLt]
    simp only [B, productValue_eq, map_mul, conj_signOf, signOf_add, add_zero]
    ring
  -- the right side as a double sum over rows and columns
  have rhs : overlapValue (doubledSpinors spinors conj) conj (doubledRaw spinors (word, ket, bra)) =
      ∑ s : Assignment word, ∑ s' : Assignment word,
        (if AgreeOff pb s s' then 1 else 0) * (conj (B s) * B s' * A s * conj (A s')) := by
    unfold overlapValue
    refine Eq.trans ((splitEquiv word).symm.sum_comp _).symm ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    erw [ketValue, braValue]
    have hsq := signOf_mul_self (L := L) (T s s')
    by_cases h : AgreeOff pb s s'
    · simp only [h, ↓reduceIte, map_mul, conj_signOf, involutive, mul_one, one_mul]
      linear_combination (conj (B s) * B s' * A s * conj (A s')) * hsq
    · simp [h]
  -- the left side
  have G : ∀ w, blockPartialOverlap spinors conj (word, ket, bra) w =
      ∑ x : Assignment word, (if AgreeOff pb x w then 1 else 0) * (conj (B x) * A x) := by
    intro w
    unfold blockPartialOverlap
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp [B, A, pb]
  have lhs : ∑ w : Assignment word, conj (blockPartialOverlap spinors conj (word, ket, bra) w) *
      blockPartialOverlap spinors conj (word, ket, bra) w =
      ∑ x : Assignment word, ∑ x' : Assignment word,
        (if AgreeOff pb x x' then NB else 0) * (B x * conj (A x) * (conj (B x') * A x')) := by
    simp only [G, map_sum, map_mul, apply_ite conj, map_one, map_zero, involutive,
      Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← sum_agree (L := L) pb x x', Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [lhs, rhs, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  have symm : AgreeOff pb x x' ↔ AgreeOff pb x' x :=
    ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  by_cases h : AgreeOff pb x x'
  · simp only [h, symm.mp h, ↓reduceIte]
    ring
  · simp only [h, (not_congr symm).mp h, ↓reduceIte]
    ring

end Doubling

end SymPlGH.Evaluation.Odd.Overlap
