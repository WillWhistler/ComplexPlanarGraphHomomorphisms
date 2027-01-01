module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SiteSystems
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.WordUnits

/-!
# The site identifications

See Section 15.

Every site is identified with the ordered product of its slots (`siteSplitStatement`): one slot for
each factor (the spin space of the matrix-unit system of an unlabelled factor, spin one for a
labelled factor), padding up to a common width, and a last slot, the labelled slot, carrying the
common range of the `e_{00}` on which the labelled factors and the odd generators of the queer
factors act.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)
open Algebra.Super (IsHom)
open scoped BigOperators

/-! ## The graded embedding is linear and local in the operator -/

section Embed

variable {S' : SiteAlphabet}

/-- The matrix unit `E_{bc}` with natural-number indices. -/
def natUnit (b c : ℕ) : ℕ → ℕ → ℂ := fun a a' => if a = b ∧ a' = c then 1 else 0

/-- The graded embedding at a slot is linear in its coefficient function. -/
theorem embedH_comb {ι : Type} (s : Finset ι) (k : ι → ℂ) (g : ι → ℕ → ℕ → ℂ) (e : ZMod 2) :
    ∀ (w : List (Fin S'.types)) (j : ℕ), j < w.length →
      embedH w j e (fun a b => ∑ i ∈ s, k i * g i a b) = ∑ i ∈ s, k i • embedH w j e (g i)
  | [], _, h => absurd h (by simp)
  | t :: w, 0, _ => by
    ext a b
    change (∑ i ∈ s, k i * g i a.1.val b.1.val) * (if a.2 = b.2 then 1 else 0) =
      (∑ i ∈ s, k i • embedH (t :: w) 0 e (g i)) a b
    rw [Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = k i * (g i a.1.val b.1.val * (if a.2 = b.2 then 1 else 0))
    ring
  | t :: w, j + 1, h => by
    ext a b
    change (if a.1 = b.1 then Algebra.Super.sgn (e * S'.parity t a.1.val) else 0) *
      embedH w j e (fun a b => ∑ i ∈ s, k i * g i a b) a.2 b.2 =
      (∑ i ∈ s, k i • embedH (t :: w) (j + 1) e (g i)) a b
    rw [embedH_comb s k g e w j (by simpa using h), Matrix.sum_apply, Matrix.sum_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = k i * ((if a.1 = b.1 then Algebra.Super.sgn (e * S'.parity t a.1.val) else 0) *
      embedH w j e (g i) a.2 b.2)
    rw [Matrix.smul_apply, smul_eq_mul]
    ring

/-- The graded embedding at a slot depends only on the coefficients below the spin of that slot. -/
theorem embedH_local (e : ZMod 2) : ∀ (w : List (Fin S'.types)) (j : ℕ) (hj : j < w.length)
    {x x' : ℕ → ℕ → ℂ}, (∀ a b, a < S'.spin w[j] → b < S'.spin w[j] → x a b = x' a b) →
      embedH w j e x = embedH w j e x'
  | [], _, h, _, _, _ => absurd h (by simp)
  | t :: w, 0, _, x, x', hx => by
    ext a b
    change x a.1.val b.1.val * _ = x' a.1.val b.1.val * _
    rw [hx _ _ a.1.isLt b.1.isLt]
  | t :: w, j + 1, h, x, x', hx => by
    ext a b
    change _ * embedH w j e x a.2 b.2 = _ * embedH w j e x' a.2 b.2
    rw [embedH_local e w j (by simpa using h) hx]

/-- **The graded embedding of a slot operator as a combination of embedded matrix units.** -/
theorem slotEmbed_eq (w : List (Fin S'.types)) (j : ℕ) (hj : j < w.length) (Y : ℕ → ℕ → ℂ) :
    slotEmbed w j w[j] Y = ∑ p ∈ Finset.range (S'.spin w[j]) ×ˢ Finset.range (S'.spin w[j]),
      Y p.1 p.2 • embedH w j (S'.parity w[j] p.1 + S'.parity w[j] p.2) (natUnit p.1 p.2) := by
  set f := w[j]
  have expand : ∀ (P : ZMod 2), embedH w j P
      (fun a b => if S'.parity f a + S'.parity f b = P then Y a b else 0) =
      ∑ p ∈ Finset.range (S'.spin f) ×ˢ Finset.range (S'.spin f),
        (if S'.parity f p.1 + S'.parity f p.2 = P then Y p.1 p.2 else 0) •
          embedH w j P (natUnit p.1 p.2) := by
    intro P
    rw [← embedH_comb]
    · refine embedH_local P w j hj fun a b ha hb => ?_
      rw [Finset.sum_eq_single (a, b)]
      · simp [natUnit]
      · intro p _ hp
        have : ¬ (a = p.1 ∧ b = p.2) := fun e => hp (Prod.ext e.1.symm e.2.symm)
        simp [natUnit, this]
      · intro h
        exact absurd (Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩) h
    · exact hj
  unfold slotEmbed
  rw [expand 0, expand 1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases Algebra.Super.zmod2_cases (S'.parity f p.1 + S'.parity f p.2) with h | h
  · rw [h]; simp
  · rw [h]; simp

end Embed

/-! ## The basis of the labelled slot -/

section Basis

variable {N : Type} [Fintype N] [DecidableEq N]

/-- A homogeneous orthonormal basis with algebraic entries of the range of `P`, indexed by the
natural numbers below `K`, the even vectors first. -/
structure RBasis (par : N → ZMod 2) (P : Matrix N N ℂ) where
  K : ℕ
  k0 : ℕ
  rN : ℕ → N → ℂ
  zero : ∀ k, K ≤ k → rN k = 0
  orth : ∀ k k' : Fin K, star (rN k) ⬝ᵥ rN k' = if k = k' then 1 else 0
  sum : P = ∑ k : Fin K, vecMulVec (rN k) (star (rN k))
  hom : ∀ k a, rN k a ≠ 0 → par a = if k < k0 then 0 else 1
  alg : ∀ k a, IsAlgebraic ℚ (rN k a)

/-- An even self-adjoint idempotent with algebraic entries has a homogeneous orthonormal basis of
    its range. -/
theorem exists_rBasis (par : N → ZMod 2) {P : Matrix N N ℂ} (idem : P * P = P) (herm : Pᴴ = P)
    (hev : ∀ y x, P y x ≠ 0 → par y = par x) (alg : ∀ y x, IsAlgebraic ℚ (P y x)) :
    Nonempty (RBasis par P) := by
  obtain ⟨k0, k1, b, orth, hom, balg, hsum⟩ := exists_homBasisG idem herm hev alg
  let rN : ℕ → N → ℂ := fun k => if h : k < k0 + k1 then b (finSumFinEquiv.symm ⟨k, h⟩) else 0
  have hrN : ∀ k : Fin (k0 + k1), rN k = b (finSumFinEquiv.symm k) := by
    intro k; simp [rN, k.isLt]
  refine ⟨⟨k0 + k1, k0, rN, fun k hk => by simp [rN, Nat.not_lt.mpr hk], fun k k' => ?_, ?_,
    fun k a h => ?_, fun k a => ?_⟩⟩
  · rw [hrN, hrN, orth]
    simp only [Equiv.apply_eq_iff_eq]
  · rw [hsum]
    exact (Fintype.sum_equiv finSumFinEquiv.symm _ _ fun k => by rw [hrN]).symm
  · by_cases hk : k < k0 + k1
    · have h' : b (finSumFinEquiv.symm ⟨k, hk⟩) a ≠ 0 := by simpa [rN, hk] using h
      rw [hom _ a h', elim_finSumFinEquiv_symm]
    · exact absurd (by simp [rN, hk]) h
  · by_cases hk : k < k0 + k1
    · simpa [rN, hk] using balg (finSumFinEquiv.symm ⟨k, hk⟩) a
    · simpa [rN, hk] using isAlgebraic_zero

/-- The product `P0` of a list of valid systems is an even algebraic orthogonal projection. -/
theorem P0_facts (par : N → ZMod 2) (ss : List (SlotSys N)) (hv : ∀ s ∈ ss, s.Valid par)
    (hsc : ss.Pairwise SysSC) :
    P0 ss * P0 ss = P0 ss ∧ (P0 ss)ᴴ = P0 ss ∧ (∀ y x, P0 ss y x ≠ 0 → par y = par x) ∧
      ∀ y x, IsAlgebraic ℚ (P0 ss y x) := by
  obtain ⟨hh, hi⟩ := P0_herm_idem par ss hv hsc
  refine ⟨hi, hh, fun y x h => ?_, prodE_alg par ss _ hv⟩
  have := prodE_hom par ss (List.replicate ss.length 0) hv y x h
  rw [totE_replicate] at this
  have h2 := zmod2_add_self (par x)
  linear_combination this - h2

/-- Matrix coefficients of a homogeneous operator between homogeneous vectors. -/
theorem coeff_parity {par : N → ZMod 2} {rN : ℕ → N → ℂ} {pr : ℕ → ZMod 2}
    (hr : ∀ k a, rN k a ≠ 0 → par a = pr k) {X : Matrix N N ℂ} {p : ZMod 2} (hX : IsHom par p X)
    {k k' : ℕ} (h : star (rN k) ⬝ᵥ (X *ᵥ rN k') ≠ 0) : pr k + pr k' = p := by
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ha1 : rN k a ≠ 0 := fun e => left_ne_zero_of_mul ha (by simp [e])
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ha)
  rw [← hr k a ha1, ← hr k' b (right_ne_zero_of_mul hb)]
  exact hX a b (left_ne_zero_of_mul hb)

/-- With algebraic vectors and an algebraic matrix, the coefficients `⟨r k, X r k'⟩` are algebraic. -/
theorem coeff_alg {rN : ℕ → N → ℂ} (hr : ∀ k a, IsAlgebraic ℚ (rN k a)) {X : Matrix N N ℂ}
    (hX : ∀ a b, IsAlgebraic ℚ (X a b)) (k k' : ℕ) :
    IsAlgebraic ℚ (star (rN k) ⬝ᵥ (X *ᵥ rN k')) :=
  alg_sumT _ _ fun a _ => (Algebra.Super.GoodField.isAlgebraic_star (hr k a)).mul
    (alg_sumT _ _ fun b _ => (hX a b).mul (hr k' b))

/-- **The identification of a site**, for any word equal to the slot word. -/
theorem exists_siteW (par : N → ZMod 2) {S' : SiteAlphabet} (w u : List (Fin S'.types))
    (f : Fin S'.types) (hw : u ++ [f] = w) (ss : List (SlotSys N)) (hrel : SlotRel u ss)
    (hv : ∀ s ∈ ss, s.Valid par) (hsc : ss.Pairwise SysSC) (rN : ℕ → N → ℂ)
    (hro : ∀ k k' : Fin (S'.spin f), star (rN k) ⬝ᵥ rN k' = if k = k' then 1 else 0)
    (hrs : P0 ss = ∑ k : Fin (S'.spin f), vecMulVec (rN k) (star (rN k)))
    (hr : ∀ (k : Fin (S'.spin f)) a, rN k a ≠ 0 → par a = S'.parity f k)
    (halg : ∀ k a, IsAlgebraic ℚ (rN k a)) :
    ∃ W : Matrix N (SpinIdx S' w) ℂ, (Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧
      (∀ a y, W a y ≠ 0 → par a = tot y) ∧ (∀ a y, IsAlgebraic ℚ (W a y)) ∧
      (∀ (X : Matrix N N ℂ) (p : ZMod 2), (∀ s ∈ ss, SCWith X p s) →
        Wᴴ * X * W = embedH w u.length p (fun k k' => star (rN k) ⬝ᵥ (X *ᵥ rN k'))) ∧
      ∀ j, j < u.length → ∀ s, ss[j]? = some s → ∀ b c, b < s.d → c < s.d →
        Wᴴ * s.e b c * W = embedH w j (s.q b + s.q c) (natUnit b c) := by
  subst hw
  exact ⟨wordW f u ss rN, wordW_unitary par hrel hv hsc hro hrs,
    fun a y h => wordW_even par hrel hv hr a y h, wordW_alg par hv halg,
    fun X p hX => cnj_wordW_act par hrel hv hsc hro hrs hX,
    fun j hj s hs b c hb hc => cnj_wordW_sys par hrel hv hsc hro hrs hj hs hb hc⟩

end Basis

/-! ## Conjugation and the graded embedding of homogeneous operators -/

section Cnj

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Conjugation by a coisometry is multiplicative. -/
theorem cnjBy_mul {W : Matrix m n ℂ} (hW : W * Wᴴ = 1) (X Y : Matrix m m ℂ) :
    cnjBy W (X * Y) = cnjBy W X * cnjBy W Y := by
  unfold cnjBy
  rw [show Wᴴ * X * W * (Wᴴ * Y * W) = Wᴴ * X * (W * Wᴴ) * Y * W by simp only [Matrix.mul_assoc],
    hW, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- Conjugation is additive. -/
theorem cnjBy_add (W : Matrix m n ℂ) (X Y : Matrix m m ℂ) :
    cnjBy W (X + Y) = cnjBy W X + cnjBy W Y := by
  unfold cnjBy; rw [Matrix.mul_add, Matrix.add_mul]

/-- Conjugation is homogeneous. -/
theorem cnjBy_smul (W : Matrix m n ℂ) (z : ℂ) (X : Matrix m m ℂ) :
    cnjBy W (z • X) = z • cnjBy W X := by
  unfold cnjBy; rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Compression by `W` commutes with negation. -/
theorem cnjBy_neg (W : Matrix m n ℂ) (X : Matrix m m ℂ) : cnjBy W (-X) = -cnjBy W X := by
  unfold cnjBy; rw [Matrix.mul_neg, Matrix.neg_mul]

/-- Compression by `W` commutes with finite sums. -/
theorem cnjBy_sum {ι : Type} (s : Finset ι) (W : Matrix m n ℂ) (X : ι → Matrix m m ℂ) :
    cnjBy W (∑ i ∈ s, X i) = ∑ i ∈ s, cnjBy W (X i) := by
  unfold cnjBy; rw [Matrix.mul_sum, Matrix.sum_mul]

/-- Conjugation by an isometry fixes the identity. -/
theorem cnjBy_one {W : Matrix m n ℂ} (hW : Wᴴ * W = 1) : cnjBy W 1 = 1 := by
  unfold cnjBy; rw [Matrix.mul_one, hW]

/-- Conjugation commutes with adjoints. -/
theorem cnjBy_conjTranspose (W : Matrix m n ℂ) (X : Matrix m m ℂ) :
    (cnjBy W X)ᴴ = cnjBy W Xᴴ := by
  unfold cnjBy
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

end Cnj

section Embed2

variable {S' : SiteAlphabet}

/-- The graded embedding of zero is zero. -/
theorem embedH_zero (w : List (Fin S'.types)) (j : ℕ) (hj : j < w.length) (e : ZMod 2) :
    embedH w j e (fun _ _ => 0) = 0 := by
  have := embedH_comb (∅ : Finset Unit) (fun _ => 0) (fun _ _ _ => 0) e w j hj
  simpa using this

/-- The graded embedding of a slot operator of parity `p`. -/
theorem slotEmbed_hom (w : List (Fin S'.types)) (j : ℕ) (hj : j < w.length) (f : Fin S'.types)
    {y : ℕ → ℕ → ℂ} {p : ZMod 2} (hy : ∀ a b, y a b ≠ 0 → S'.parity f a + S'.parity f b = p) :
    slotEmbed w j f y = embedH w j p y := by
  unfold slotEmbed
  have hpart : ∀ P : ZMod 2, (fun a b => if S'.parity f a + S'.parity f b = P then y a b else 0) =
      if p = P then y else fun _ _ => 0 := by
    intro P
    funext a b
    by_cases h : y a b = 0
    · split_ifs <;> simp [h]
    · rw [hy a b h]
      split_ifs <;> rfl
  rw [hpart, hpart]
  rcases Algebra.Super.zmod2_cases p with rfl | rfl
  · simp [embedH_zero w j hj]
  · simp [embedH_zero w j hj]

/-- The graded embedding of the sum of an even and an odd slot operator. -/
theorem slotEmbed_split (w : List (Fin S'.types)) (j : ℕ) (f : Fin S'.types)
    {y0 y1 : ℕ → ℕ → ℂ} (h0 : ∀ a b, y0 a b ≠ 0 → S'.parity f a + S'.parity f b = 0)
    (h1 : ∀ a b, y1 a b ≠ 0 → S'.parity f a + S'.parity f b = 1) :
    slotEmbed w j f (fun a b => y0 a b + y1 a b) = embedH w j 0 y0 + embedH w j 1 y1 := by
  unfold slotEmbed
  have e0 : (fun a b => if S'.parity f a + S'.parity f b = 0 then y0 a b + y1 a b else 0) = y0 := by
    funext a b
    split_ifs with h
    · have : y1 a b = 0 := by
        by_contra hn; have := h1 a b hn; rw [h] at this; exact absurd this (by decide)
      rw [this, add_zero]
    · by_contra hn; exact h (h0 a b (Ne.symm hn))
  have e1 : (fun a b => if S'.parity f a + S'.parity f b = 1 then y0 a b + y1 a b else 0) = y1 := by
    funext a b
    split_ifs with h
    · have : y0 a b = 0 := by
        by_contra hn; have := h0 a b hn; rw [h] at this; exact absurd this (by decide)
      rw [this, zero_add]
    · by_contra hn; exact h (h1 a b (Ne.symm hn))
  rw [e0, e1]

end Embed2

/-! ## The slot alphabet and the identifications -/

section Construction

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} (F : ∀ t, SiteFactorization C t)
  (fs : ∀ t i, FactorSystem ((F t).factor i)) (U : ℕ)
  (RB : ∀ t, RBasis (sitePar S t) (P0 (siteList (F t) (fs t) U)))

/-- The spin of slot `j` of site `t`: the system size for `j < U`, the labelled slot for `j = U`. -/
def spinTJ (t : Fin S.types) (j : Fin (U + 1)) : ℕ :=
  if j.val < U then (slotSys (F t) (fs t) j).d else (RB t).K

/-- The parities of slot `j` of site `t`. -/
def parTJ (t : Fin S.types) (j : Fin (U + 1)) (a : ℕ) : ZMod 2 :=
  if j.val < U then (slotSys (F t) (fs t) j).q a + (slotSys (F t) (fs t) j).q 0
  else if a < (RB t).k0 then 0 else 1

/-- The slot alphabet: one slot type for each site and slot position. -/
def splitAlphabet : SiteAlphabet :=
  ⟨S.types * (U + 1),
    fun x => spinTJ F fs U RB (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2,
    fun x a => parTJ F fs U RB (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 a⟩

/-- The slot type of slot `j` of site `t`. -/
def splitFactor (t : Fin S.types) (j : Fin (U + 1)) : Fin (splitAlphabet F fs U RB).types :=
  finProdFinEquiv (t, j)

/-- The spin of a split factor is the given factor spin. -/
theorem spin_splitFactor (t : Fin S.types) (j : Fin (U + 1)) :
    (splitAlphabet F fs U RB).spin (splitFactor F fs U RB t j) = spinTJ F fs U RB t j := by
  simp [splitAlphabet, splitFactor]

/-- The parity of a split factor is the given factor parity. -/
theorem parity_splitFactor (t : Fin S.types) (j : Fin (U + 1)) (a : ℕ) :
    (splitAlphabet F fs U RB).parity (splitFactor F fs U RB t j) a = parTJ F fs U RB t j a := by
  simp [splitAlphabet, splitFactor]

/-- The system slots of the word of a site. -/
def splitU (t : Fin S.types) : List (Fin (splitAlphabet F fs U RB).types) :=
  List.ofFn fun j : Fin U => splitFactor F fs U RB t j.castSucc

/-- The split word of a site type followed by its last factor is the list of all its factors. -/
theorem split_word (t : Fin S.types) :
    splitU F fs U RB t ++ [splitFactor F fs U RB t (Fin.last U)] =
      List.ofFn (splitFactor F fs U RB t) := by
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

/-- The split word of every site type has `U` letters. -/
theorem splitU_length (t : Fin S.types) : (splitU F fs U RB t).length = U := by
  simp [splitU]

/-- The split word of a site type is related to the list of its slot systems. -/
theorem slotRel_split (t : Fin S.types) :
    SlotRel (splitU F fs U RB t) (siteList (F t) (fs t) U) := by
  rw [SlotRel, List.forall₂_iff_get]
  refine ⟨by simp [splitU, siteList], fun i h1 h2 => ?_⟩
  have hi : i < U := by simpa [splitU] using h1
  simp only [splitU, siteList, List.get_eq_getElem, List.getElem_ofFn]
  refine ⟨?_, fun a => ?_⟩
  · rw [spin_splitFactor]; simp [spinTJ, hi]
  · rw [parity_splitFactor]; simp [parTJ, hi]

/-- The last split factor has spin `K` of the rest basis. -/
theorem spin_last (t : Fin S.types) :
    (splitAlphabet F fs U RB).spin (splitFactor F fs U RB t (Fin.last U)) = (RB t).K := by
  rw [spin_splitFactor]; simp [spinTJ]

/-- The last split factor is even below `k0` and odd from `k0` on. -/
theorem parity_last (t : Fin S.types) (k : ℕ) :
    (splitAlphabet F fs U RB).parity (splitFactor F fs U RB t (Fin.last U)) k =
      if k < (RB t).k0 then 0 else 1 := by
  rw [parity_splitFactor]; simp [parTJ]

/-- At an unlabelled factor, the slot system is the system of that factor. -/
theorem slotSys_unlab {t : Fin S.types} {i : Fin (F t).m} (hu : Unlab (F t) i) :
    slotSys (F t) (fs t) i.val = (fs t i).sys := by
  unfold slotSys
  split_ifs with h
  · rfl
  · exact absurd ⟨i.isLt, hu⟩ h

/-- The split factor at an unlabelled slot has the dimension of its slot system. -/
theorem spin_slot {t : Fin S.types} {i : Fin (F t).m} (hu : Unlab (F t) i) (hi : i.val < U) :
    (splitAlphabet F fs U RB).spin (splitFactor F fs U RB t ⟨i.val, by omega⟩) = (fs t i).sys.d := by
  rw [spin_splitFactor]; simp [spinTJ, hi, slotSys_unlab F fs hu]

/-- The parity of the split factor at an unlabelled slot is the shifted parity of its slot system. -/
theorem parity_slot {t : Fin S.types} {i : Fin (F t).m} (hu : Unlab (F t) i) (hi : i.val < U)
    (a : ℕ) : (splitAlphabet F fs U RB).parity (splitFactor F fs U RB t ⟨i.val, by omega⟩) a =
      (fs t i).sys.q a + (fs t i).sys.q 0 := by
  rw [parity_splitFactor]; simp [parTJ, hi, slotSys_unlab F fs hu]

/-- The coefficients of an operator on the labelled slot. -/
def coefR (t : Fin S.types) (X : SiteMat S t) : ℕ → ℕ → ℂ :=
  fun k k' => star ((RB t).rN k) ⬝ᵥ (X *ᵥ (RB t).rN k')

/-- A nonzero rest coefficient of a homogeneous operator of parity `p` joins indices whose parities
    add to `p`. -/
theorem coefR_parity (t : Fin S.types) {X : SiteMat S t} {p : ZMod 2} (hX : IsHom (sitePar S t) p X)
    (k k' : ℕ) (h : coefR F fs U RB t X k k' ≠ 0) :
    (splitAlphabet F fs U RB).parity (splitFactor F fs U RB t (Fin.last U)) k +
      (splitAlphabet F fs U RB).parity (splitFactor F fs U RB t (Fin.last U)) k' = p := by
  refine coeff_parity (pr := (splitAlphabet F fs U RB).parity
    (splitFactor F fs U RB t (Fin.last U))) (fun k a h => ?_) hX h
  rw [(RB t).hom k a h, parity_last]

include fs RB in
/-- **The site identifications.** -/
theorem siteSplit_of (hU : ∀ t, (F t).m ≤ U) : Nonempty (SiteSplit C F) := by
  classical
  set S' := splitAlphabet F fs U RB with hS'
  set fac := splitFactor F fs U RB with hfac
  have hK := spin_last F fs U RB
  have hW := fun t => exists_siteW (sitePar S t) (List.ofFn (fac t)) (splitU F fs U RB t)
    (fac t (Fin.last U)) (split_word F fs U RB t) (siteList (F t) (fs t) U)
    (slotRel_split F fs U RB t) (siteList_valid (F t) (fs t) U) (siteList_pairwise (F t) (fs t) U)
    (RB t).rN (by rw [hK]; exact (RB t).orth) (by rw [hK]; exact (RB t).sum)
    (fun k a h => by rw [(RB t).hom k a h, parity_last]) (RB t).alg
  choose W hunit heven halg hact hsys using hW
  have hlen := splitU_length F fs U RB
  have hiU : ∀ t (i : Fin (F t).m), i.val < U := fun t i => lt_of_lt_of_le i.isLt (hU t)
  let slot : (t : Fin S.types) → Fin (F t).m → Fin (U + 1) := fun t i => ⟨i.val, by have := hiU t i; omega⟩
  let odd : (t : Fin S.types) → Fin (F t).m → ℕ → ℕ → ℂ := fun t i =>
    if (fs t i).queer then coefR F fs U RB t (fs t i).odd else fun _ _ => 0
  have hwlen : ∀ t, (List.ofFn (fac t)).length = U + 1 := fun t => by simp
  -- operators supercommuting with the systems act on the labelled slot
  have hRslot : ∀ t (X : SiteMat S t) (p : ZMod 2), IsHom (sitePar S t) p X →
      (∀ s ∈ siteList (F t) (fs t) U, SCWith X p s) →
      cnjBy (W t) X = slotEmbed (List.ofFn (fac t)) (Fin.last U) (fac t (Fin.last U))
        (coefR F fs U RB t X) := by
    intro t X p hp hX
    rw [slotEmbed_hom _ _ (by rw [hwlen]; simp) _ (coefR_parity F fs U RB t hp)]
    have := hact t X p hX
    rw [hlen] at this
    exact this
  -- the matrix units of an unlabelled factor act on its slot
  have hkey : ∀ t (i : Fin (F t).m), Unlab (F t) i → ∀ Y : ℕ → ℕ → ℂ,
      cnjBy (W t) (sysCombo (fs t i).sys Y) =
        slotEmbed (List.ofFn (fac t)) (slot t i) (fac t (slot t i)) Y := by
    intro t i hu Y
    have hj : (slot t i : ℕ) < (List.ofFn (fac t)).length := by
      rw [hwlen]; exact Nat.lt_succ_of_lt (hiU t i)
    have hwj : (List.ofFn (fac t))[(slot t i : ℕ)]'hj = fac t (slot t i) := by
      rw [List.getElem_ofFn]
    have e := slotEmbed_eq (List.ofFn (fac t)) (slot t i) hj Y
    rw [hwj] at e
    rw [e, spin_slot F fs U RB hu (hiU t i), Finset.sum_product, sysCombo, cnjBy_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [cnjBy_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [cnjBy_smul]
    have hs : (siteList (F t) (fs t) U)[i.val]? = some (fs t i).sys := by
      rw [siteList_getElem? (F t) (fs t) (hiU t i), slotSys_unlab F fs hu]
    have := hsys t i.val (by rw [hlen]; exact hiU t i) _ hs b c (Finset.mem_range.mp hb)
      (Finset.mem_range.mp hc)
    change cnjBy (W t) ((fs t i).sys.e b c) = _ at this
    rw [this, parity_slot F fs U RB hu (hiU t i), parity_slot F fs U RB hu (hiU t i)]
    congr 2
    have := zmod2_add_self ((fs t i).sys.q 0)
    linear_combination -this
  -- the odd generators
  have hodd : ∀ t (i : Fin (F t).m), (fs t i).queer = true →
      cnjBy (W t) (fs t i).odd =
        slotEmbed (List.ofFn (fac t)) (Fin.last U) (fac t (Fin.last U)) (odd t i) := by
    intro t i hq
    have : odd t i = coefR F fs U RB t (fs t i).odd := by simp [odd, hq]
    rw [this]
    exact hRslot t _ 1 ((fs t i).odd_hom hq) (scWith_odd (F t) (fs t) U hq)
  have hWW : ∀ t, W t * (W t)ᴴ = 1 := fun t => (hunit t).2
  refine ⟨⟨S', U + 1, fac, fun t j t' j' h => ?_, W, hunit, fun t a y h => heven t a y h, halg,
    Fin.last U, slot, fun t i => (fs t i).queer, odd, fun t i _ => ?_, fun t i i' _ _ h => ?_,
    fun t j hj hno => ?_, fun t i hu hq => ?_, fun t i hu hq a _ => ?_, fun t i hu hq => ?_,
    fun t i a b h => ?_, fun t i a b => ?_, fun t i hu hq => ?_,
    fun t i i' hne hu hu' hq hq' => ?_, fun t i hl x hx => ?_⟩⟩
  · -- factor_injective
    have := finProdFinEquiv.injective h
    exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
  · -- slot_ne
    intro e
    have := congrArg Fin.val e
    simp only [slot, Fin.val_last] at this
    exact absurd this (Nat.ne_of_lt (hiU t i))
  · -- slot_inj
    have := congrArg Fin.val h
    exact Fin.ext this
  · -- pad
    have hjU : j.val < U := by
      have := Fin.val_lt_last hj
      simpa using this
    change S'.spin (fac t j) = 1
    rw [spin_splitFactor]
    simp only [spinTJ, hjU, ite_true]
    unfold slotSys
    split_ifs with h
    · exact absurd (Fin.ext rfl) (hno ⟨j.val, h.1⟩ h.2)
    · rfl
  · -- matrix_slot
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ Set.range (sysCombo (fs t i).sys) := by
        rw [← (fs t i).span_matrix (by simpa using hq)]; exact hx
      obtain ⟨Y, rfl⟩ := hx'
      exact ⟨Y, (hkey t i hu Y).symm⟩
    · rintro ⟨Y, rfl⟩
      refine ⟨sysCombo (fs t i).sys Y, ?_, hkey t i hu Y⟩
      have : sysCombo (fs t i).sys Y ∈ Set.range (sysCombo (fs t i).sys) := ⟨Y, rfl⟩
      rw [← (fs t i).span_matrix (by simpa using hq)] at this
      exact this
  · -- queer_even
    rw [parity_slot F fs U RB hu (hiU t i), (fs t i).even hq, (fs t i).even hq, add_zero]
  · -- queer_slot
    have hset := (fs t i).span_queer hq
    have key2 : ∀ Y Z : ℕ → ℕ → ℂ,
        cnjBy (W t) (sysCombo (fs t i).sys Y + sysCombo (fs t i).sys Z * (fs t i).odd) =
          slotEmbed (List.ofFn (fac t)) (slot t i) (fac t (slot t i)) Y +
            slotEmbed (List.ofFn (fac t)) (slot t i) (fac t (slot t i)) Z *
              slotEmbed (List.ofFn (fac t)) (Fin.last U) (fac t (Fin.last U)) (odd t i) := by
      intro Y Z
      rw [cnjBy_add, cnjBy_mul (hWW t), hkey t i hu, hkey t i hu, hodd t i hq]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hset] at hx
      obtain ⟨Y, Z, rfl⟩ := hx
      exact ⟨Y, Z, key2 Y Z⟩
    · rintro ⟨Y, Z, rfl⟩
      refine ⟨sysCombo (fs t i).sys Y + sysCombo (fs t i).sys Z * (fs t i).odd, ?_, key2 Y Z⟩
      rw [hset]
      exact ⟨Y, Z, rfl⟩
  · -- odd_odd
    simp only [odd] at h
    split_ifs at h with hq
    · exact coefR_parity F fs U RB t ((fs t i).odd_hom hq) a b h
    · exact absurd rfl h
  · -- odd_algebraic
    simp only [odd]
    split_ifs
    · exact coeff_alg (RB t).alg (fs t i).odd_alg a b
    · exact isAlgebraic_zero
  · -- odd_unitary
    rw [← hodd t i hq]
    refine ⟨?_, ?_⟩
    · rw [← cnjBy_mul (hWW t), (fs t i).odd_sq hq, cnjBy_one (hunit t).1]
    · rw [cnjBy_conjTranspose, (fs t i).odd_herm hq]
  · -- odd_anticomm
    rw [← hodd t i hq, ← hodd t i' hq', ← cnjBy_mul (hWW t), ← cnjBy_mul (hWW t), ← cnjBy_neg]
    congr 1
    have hsc := (F t).supercommute i i' hne _ ((fs t i).odd_mem hq) _ ((fs t i').odd_mem hq')
    rw [Algebra.Super.supercommutes_hom_iff ((fs t i).odd_hom hq) ((fs t i').odd_hom hq')] at hsc
    rw [hsc, mul_one, Algebra.Super.sgn_one, neg_one_smul]
  · -- labelled_slot
    have h0 := Algebra.Super.evenPart_mem hx
    have h1 := Algebra.Super.oddPart_mem hx
    have p0 := Algebra.Super.isHom_evenPart (par := sitePar S t) x
    have p1 := Algebra.Super.isHom_oddPart (par := sitePar S t) x
    refine ⟨fun a b => coefR F fs U RB t (Algebra.Super.evenPart (sitePar S t) x) a b +
      coefR F fs U RB t (Algebra.Super.oddPart (sitePar S t) x) a b, ?_⟩
    rw [slotEmbed_split _ _ _ (coefR_parity F fs U RB t p0) (coefR_parity F fs U RB t p1)]
    conv_lhs => rw [← Algebra.Super.evenPart_add_oddPart (par := sitePar S t) x]
    rw [cnjBy_add, hRslot t _ 0 p0 (scWith_labelled (F t) (fs t) U hl h0 p0),
      hRslot t _ 1 p1 (scWith_labelled (F t) (fs t) U hl h1 p1),
      slotEmbed_hom _ _ (by rw [hwlen]; simp) _ (coefR_parity F fs U RB t p0),
      slotEmbed_hom _ _ (by rw [hwlen]; simp) _ (coefR_parity F fs U RB t p1)]

end Construction

/-- **(for Lemma 15.21), the site identifications**, proved. -/
theorem siteSplitStatement : SiteSplitStatement := by
  intro L S conj C _ F
  classical
  let fs : ∀ t i, FactorSystem ((F t).factor i) := fun t => Classical.choice (site_factor_systems (F t))
  let U := ∑ t, (F t).m
  have hU : ∀ t, (F t).m ≤ U := fun t =>
    Finset.single_le_sum (f := fun t => (F t).m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  have RB : ∀ t, RBasis (sitePar S t) (P0 (siteList (F t) (fs t) U)) := fun t =>
    Classical.choice (by
      obtain ⟨h1, h2, h3, h4⟩ := P0_facts (sitePar S t) (siteList (F t) (fs t) U)
        (siteList_valid (F t) (fs t) U) (siteList_pairwise (F t) (fs t) U)
      exact exists_rBasis (sitePar S t) h1 h2 h3 h4)
  exact siteSplit_of F fs U RB hU

end Structure

end SymPlGH.Evaluation.Odd.Overlap
