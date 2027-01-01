module

public import SymPlGH.Evaluation.Odd.Record.KernelQ
public import SymPlGH.Evaluation.Odd.Record.KernelAlgebra
public import SymPlGH.Evaluation.Odd.Overlap.Programs.PlacedValue

/-!
# The overlap of the kernel test

See Section 15.

For two pairs `(U, (T, C))` and `(U′, (T′, C′))` on words of one length whose cap lists `C`, `C′` cover the same
positions, and a window off these positions, the overlap of the kernel test (`kernelRaw`) lives on the word
`U U′ U_C U′_C` (`U_C` the sites of `U` at the covered positions). Its kets are `T` on the first copy, `C′` on the
fourth, `C` on the third and `T′` on the second; its bras are `C` on the covered positions of the first copy, `T′`
with its covered sites on the fourth copy, its window on the first copy and its other sites on the second copy,
twisted at its window, then `T` with its covered sites on the third copy, its window on the second copy and its other
sites on the first copy, and `C′` on the covered positions of the second copy.

The rank `kRank` orders the positions of this word by the position of the original word they copy, the four copies of
one position side by side; every placement keeps the order of the sites of its blocks in this rank.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace KernelLists

open SymPlGH.Evaluation.Odd.Overlap Koszul KernelSign Twist Tests
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

/-! ### Signs in `ℂ` -/

/-- The complex sign of a sum in `ZMod 2` is the product of the signs. -/
alias sgnC_add := SymPlGH.Evaluation.Odd.Record.sgn_add

/-- A complex sign is real. -/
alias sgnC_star := SymPlGH.Evaluation.Odd.Record.star_sgn_eq_sgn

/-- A complex sign squares to `1`. -/
alias sgnC_mul_self := SymPlGH.Evaluation.Odd.Record.sgn_mul_self

/-- The sign of `0` is `1`. -/
theorem sgnC_zero : sgn ℂ 0 = 1 := by simp [sgn]

/-- The product of the signs of a list of parities is the sign of their sum. -/
theorem prod_sgnC {α : Type} (f : α → ZMod 2) :
    ∀ l : List α, (l.map fun β => sgn ℂ (f β)).prod = sgn ℂ (l.map f).sum
  | [] => by simp [sgn]
  | β :: l => by simp only [List.map_cons, List.prod_cons, List.sum_cons, prod_sgnC f l, sgnC_add]

/-! ### The word and the placements -/

variable {S : SiteAlphabet}

/-- The position in the second copy. -/
def kR2 (n p : ℕ) : ℕ := n + p

/-- The position in the third copy (the covered positions of the first word). -/
def kR3 (c : ℕ → Fin 3) (n p : ℕ) : ℕ := 2 * n + rankK c n p

/-- The position in the fourth copy (the covered positions of the second word). -/
def kR4 (c : ℕ → Fin 3) (n p : ℕ) : ℕ := 2 * n + (idxK c n 0).length + rankK c n p

/-- The placement of the tree of the first word among the bras: covered sites on the third copy, the window on the
second copy, the other sites on the first copy. -/
def kBraA (c : ℕ → Fin 3) (n p : ℕ) : ℕ := if c p = 0 then kR3 c n p else if c p = 1 then kR2 n p else p

/-- The placement of the tree of the second word among the bras: covered sites on the fourth copy, the window on the
first copy, the other sites on the second copy. -/
def kBraB (c : ℕ → Fin 3) (n p : ℕ) : ℕ := if c p = 0 then kR4 c n p else if c p = 1 then p else kR2 n p

/-- The word of the kernel test. -/
def kernelWord (c : ℕ → Fin 3) (u u' : List (Fin S.types)) : List (Fin S.types) :=
  u ++ u' ++ selW c u.length 0 u ++ selW c u.length 0 u'

variable {L' : ExactFieldPresentation} (sp : SpinorList L' S)

/-- **The overlap of the kernel test** (Theorem 15.22), for a class function `c` of the positions (`0` the covered
positions, `1` the window). -/
def kernelRaw (c : ℕ → Fin 3) (raw raw' : RawProductPair S sp.size) : RawProductPair S (twistSpinors sp).size :=
  (kernelWord c raw.1 raw'.1,
    (raw.2.1.map (placeBlock sp (fun _ => false) id) ++
        raw'.2.2.map (placeBlock sp (fun _ => false) (kR4 c raw.1.length)) ++
        raw.2.2.map (placeBlock sp (fun _ => false) (kR3 c raw.1.length)) ++
        raw'.2.1.map (placeBlock sp (fun _ => false) (kR2 raw.1.length)),
      raw.2.2.map (placeBlock sp (fun _ => false) id) ++
        raw'.2.1.map (placeBlock sp (fun p => decide (c p = 1)) (kBraB c raw.1.length)) ++
        raw.2.1.map (placeBlock sp (fun _ => false) (kBraA c raw.1.length)) ++
        raw'.2.2.map (placeBlock sp (fun _ => false) (kR2 raw.1.length))))

/-- The complex coordinates of the twisted spinors, from complex coordinates of the spinors. -/
def twistCoeffC (cf : Fin sp.size → List ℕ → ℂ) (i : Fin (twistSpinors sp).size) (ℓ : List ℕ) : ℂ :=
  sgn ℂ (twistExp (sp.sites ((tEnum sp).symm i).1) ((tEnum sp).symm i).2 ℓ) * cf ((tEnum sp).symm i).1 ℓ

/-- The coefficient of a twisted spinor is the twist sign of its letters times the coefficient of the spinor. -/
theorem twistCoeffC_tIdx (cf : Fin sp.size → List ℕ → ℂ) (k : Fin sp.size) (T : Fin (sp.sites k).length → Bool)
    (ℓ : List ℕ) : twistCoeffC sp cf (tIdx sp k T) ℓ = sgn ℂ (twistExp (sp.sites k) T ℓ) * cf k ℓ := by
  unfold twistCoeffC tIdx
  rw [Equiv.symm_apply_apply]

/-- **The overlap of two product states with complex block coordinates.** -/
def overlapValueC {m : ℕ} (cf : Fin m → List ℕ → ℂ) (raw : RawProductPair S m) : ℂ :=
  ∑ x : Overlap.Assignment raw.1, star (productValueC cf raw.2.2 x) * productValueC cf raw.2.1 x

/-- The overlap value of a pair is the sum over valid letter lists of the conjugated bra product value times the ket
product value. -/
theorem overlapValueC_eq_L {m : ℕ} (cf : Fin m → List ℕ → ℂ) (raw : RawProductPair S m) :
    overlapValueC cf raw = ∑ y ∈ Factor.validLists raw.1, star (pvLC cf raw.1 raw.2.2 y) * pvLC cf raw.1 raw.2.1 y := by
  unfold overlapValueC
  simp only [productValueC_eq_L]
  exact sum_assignment_eq raw.1 fun y => star (pvLC cf raw.1 raw.2.2 y) * pvLC cf raw.1 raw.2.1 y

/-- **The overlap over `L′` read in `ℂ`** by an embedding compatible with the conjugation. -/
theorem map_overlapValue (sp' : SpinorList L' S) (conj : L'.K →+* L'.K) (j : L'.K →+* ℂ)
    (hconj : ∀ z, j (conj z) = star (j z)) (raw : RawProductPair S sp'.size) :
    j (overlapValue sp' conj raw) = overlapValueC (fun k l => j (sp'.coeff k l)) raw := by
  unfold overlapValue overlapValueC
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, hconj, map_productValue, map_productValue]

/-! ### Letters of the word of the kernel test -/

section Letters

variable {c : ℕ → Fin 3} {n : ℕ}

/-- The class-`k` selection of `y` at the rank of a position `p` of class `k` is the letter of `y` at `p`. -/
theorem getD_selL_rankK {k : Fin 3} (y : List ℕ) {p : ℕ} (hp : p < n) (hk : c p = k) :
    (selL c n k y).getD (rankK c n p) 0 = y.getD p 0 := by
  subst hk
  rw [List.getD_eq_getElem _ _ (by rw [length_selL]; exact rankK_lt hp), getElem_selL]
  simp only [getElem_rankK hp]

/-- The parity of a letter read through a placement keeping the site. -/
theorem parL_transfer {W u : List (Fin S.types)} {Z z : List ℕ} {f : ℕ → ℕ} {p : ℕ}
    (hW : W[f p]? = u[p]?) (hZ : Z.getD (f p) 0 = z.getD p 0) : parL W Z (f p) = parL u z p := by
  unfold parL
  by_cases hp : p < u.length
  · have hfp : f p < W.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem hp] at hW
      exact absurd hW (by simp)
    have e : W[f p] = u[p] := by
      rw [List.getElem?_eq_getElem hfp, List.getElem?_eq_getElem hp] at hW
      exact Option.some.inj hW
    simp only [hp, hfp, ↓reduceDIte, e, hZ]
  · have hfp : ¬ f p < W.length := by
      intro h
      rw [List.getElem?_eq_getElem h, List.getElem?_eq_none (by omega)] at hW
      exact absurd hW (by simp)
    simp only [hp, hfp, ↓reduceDIte]

variable {u u' : List (Fin S.types)} {x₁ x₂ x₃ x₄ : List ℕ}

/-- The kernel word of two words of length `n` has length `2 n + 2 M`, with `M` the number of class-`0` positions. -/
theorem length_kernelWord (hu : u.length = n) (hu' : u'.length = n) :
    (kernelWord c u u').length = 2 * n + 2 * (idxK c n 0).length := by
  unfold kernelWord
  simp only [List.length_append, hu, hu', length_selW 0 hu, length_selW 0 hu']
  ring

/-- The kernel word reads the first word on its first copy. -/
theorem kernelWord_getElem?₁ (hu : u.length = n) (hu' : u'.length = n) {p : ℕ} (hp : p < n) :
    (kernelWord c u u')[p]? = u[p]? := by
  unfold kernelWord
  rw [List.getElem?_append_left (by simp [hu, hu', length_selW 0 hu]; omega),
    List.getElem?_append_left (by simp [hu, hu']; omega), List.getElem?_append_left (by rw [hu]; exact hp)]

/-- The kernel word reads the second word on its second copy. -/
theorem kernelWord_getElem?₂ (hu : u.length = n) (hu' : u'.length = n) {p : ℕ} (hp : p < n) :
    (kernelWord c u u')[kR2 n p]? = u'[p]? := by
  unfold kernelWord kR2
  rw [List.getElem?_append_left (by simp [hu, hu', length_selW 0 hu]; omega),
    List.getElem?_append_left (by simp [hu, hu']; omega), List.getElem?_append_right (by rw [hu]; omega), hu,
    show n + p - n = p by omega]

/-- The kernel word reads the first word at the third-copy positions of the class-`0` positions. -/
theorem kernelWord_getElem?₃ (hu : u.length = n) (hu' : u'.length = n) {p : ℕ} (hp : p < n) (hc : c p = 0) :
    (kernelWord c u u')[kR3 c n p]? = u[p]? := by
  unfold kernelWord kR3
  have hr := rankK_lt (cls := c) hp
  rw [hc] at hr
  rw [List.getElem?_append_left (by simp [hu, hu', length_selW 0 hu]; omega),
    List.getElem?_append_right (by simp [hu, hu']; omega),
    show 2 * n + rankK c n p - (u ++ u').length = rankK c n p by simp [hu, hu']; omega, hu, ← hc]
  exact getElem?_selW_rankK hu hp

/-- The kernel word reads the second word at the fourth-copy positions of the class-`0` positions. -/
theorem kernelWord_getElem?₄ (hu : u.length = n) (hu' : u'.length = n) {p : ℕ} (hp : p < n) (hc : c p = 0) :
    (kernelWord c u u')[kR4 c n p]? = u'[p]? := by
  unfold kernelWord kR4
  rw [List.getElem?_append_right (by simp [hu, hu', length_selW 0 hu]; omega),
    show 2 * n + (idxK c n 0).length + rankK c n p - (u ++ u' ++ selW c u.length 0 u).length = rankK c n p by
      simp [hu, hu', length_selW 0 hu]; omega, hu, ← hc]
  exact getElem?_selW_rankK hu' hp

/-- The kernel letters `x₁ ++ x₂ ++ x₃ ++ x₄` read `x₁` on the first copy. -/
theorem getD_kernelLetters₁ (h₁ : x₁.length = n) (h₂ : x₂.length = n) {p : ℕ} (hp : p < n) :
    (x₁ ++ x₂ ++ x₃ ++ x₄).getD p 0 = x₁.getD p 0 := by
  rw [List.getD_append _ _ _ _ (by simp [h₁, h₂]; omega), List.getD_append _ _ _ _ (by simp [h₁, h₂]; omega),
    List.getD_append _ _ _ _ (by omega)]

/-- The kernel letters read `x₂` on the second copy. -/
theorem getD_kernelLetters₂ (h₁ : x₁.length = n) (h₂ : x₂.length = n) {p : ℕ} (hp : p < n) :
    (x₁ ++ x₂ ++ x₃ ++ x₄).getD (kR2 n p) 0 = x₂.getD p 0 := by
  unfold kR2
  rw [List.getD_append _ _ _ _ (by simp [h₁, h₂]; omega), List.getD_append _ _ _ _ (by simp [h₁, h₂]; omega),
    List.getD_append_right _ _ _ _ (by omega), h₁, show n + p - n = p by omega]

/-- The kernel letters read `x₃`, at the rank, on the third copy. -/
theorem getD_kernelLetters₃ (h₁ : x₁.length = n) (h₂ : x₂.length = n) {p : ℕ}
    (hp : rankK c n p < x₃.length) :
    (x₁ ++ x₂ ++ x₃ ++ x₄).getD (kR3 c n p) 0 = x₃.getD (rankK c n p) 0 := by
  unfold kR3
  rw [List.getD_append _ _ _ _ (by simp [h₁, h₂]; omega), List.getD_append_right _ _ _ _ (by simp [h₁, h₂]; omega),
    show 2 * n + rankK c n p - (x₁ ++ x₂).length = rankK c n p by simp [h₁, h₂]; omega]

/-- The kernel letters read `x₄`, at the rank, on the fourth copy. -/
theorem getD_kernelLetters₄ (h₁ : x₁.length = n) (h₂ : x₂.length = n) (h₃ : x₃.length = (idxK c n 0).length)
    {p : ℕ} :
    (x₁ ++ x₂ ++ x₃ ++ x₄).getD (kR4 c n p) 0 = x₄.getD (rankK c n p) 0 := by
  unfold kR4
  rw [List.getD_append_right _ _ _ _ (by simp [h₁, h₂, h₃]; omega),
    show 2 * n + (idxK c n 0).length + rankK c n p - (x₁ ++ x₂ ++ x₃).length = rankK c n p by
      simp [h₁, h₂, h₃]; omega]

end Letters

/-! ### The rank of the positions of the kernel test -/

section Rank

variable (c : ℕ → Fin 3) (n : ℕ)

/-- **The rank of a position of the word of the kernel test**: four times the position of the original word it
copies, plus `0` on the first copy, `1` on the fourth, `2` on the third and `3` on the second. -/
def kRank (i : ℕ) : ℕ :=
  if i < n then 4 * i
  else if i < 2 * n then 4 * (i - n) + 3
  else if i < 2 * n + (idxK c n 0).length then 4 * (idxK c n 0).getD (i - 2 * n) 0 + 2
  else 4 * (idxK c n 0).getD (i - 2 * n - (idxK c n 0).length) 0 + 1

variable {c n}

/-- The rank of a first-copy position `p` in the kernel order is `4 p`. -/
theorem kRank_id {p : ℕ} (hp : p < n) : kRank c n p = 4 * p := by
  unfold kRank
  simp [hp]

/-- The rank of the second-copy position of `p` in the kernel order is `4 p + 3`. -/
theorem kRank_R2 {p : ℕ} (hp : p < n) : kRank c n (kR2 n p) = 4 * p + 3 := by
  unfold kRank kR2
  split_ifs <;> omega

/-- The position of its class at the rank of `p` is `p`. -/
theorem getD_idxK_rankK {p : ℕ} (hp : p < n) : (idxK c n (c p)).getD (rankK c n p) 0 = p := by
  rw [List.getD_eq_getElem _ _ (rankK_lt hp), getElem_rankK hp]

/-- The rank of the third-copy position of a class-`0` position `p` is `4 p + 2`. -/
theorem kRank_R3 {p : ℕ} (hp : p < n) (hc : c p = 0) : kRank c n (kR3 c n p) = 4 * p + 2 := by
  have hr := rankK_lt (cls := c) hp
  have hg := getD_idxK_rankK (c := c) hp
  rw [hc] at hr hg
  unfold kRank kR3
  split_ifs with h1 h2 h3
  · omega
  · omega
  · rw [show 2 * n + rankK c n p - 2 * n = rankK c n p by omega, hg]
  · omega

/-- The rank of the fourth-copy position of a class-`0` position `p` is `4 p + 1`. -/
theorem kRank_R4 {p : ℕ} (hp : p < n) (hc : c p = 0) : kRank c n (kR4 c n p) = 4 * p + 1 := by
  have hg := getD_idxK_rankK (c := c) hp
  rw [hc] at hg
  unfold kRank kR4
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  · rw [show 2 * n + (idxK c n 0).length + rankK c n p - 2 * n - (idxK c n 0).length = rankK c n p by omega, hg]

/-- The kernel order is injective on the positions of the kernel word. -/
theorem kRank_injective {i j : ℕ} (hi : i < 2 * n + 2 * (idxK c n 0).length)
    (hj : j < 2 * n + 2 * (idxK c n 0).length) (h : kRank c n i = kRank c n j) : i = j := by
  have inj : ∀ a b : ℕ, a < (idxK c n 0).length → b < (idxK c n 0).length →
      (idxK c n 0).getD a 0 = (idxK c n 0).getD b 0 → a = b := by
    intro a b ha hb hab
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hab
    exact (nodup_idxK 0).getElem_inj_iff.mp hab
  unfold kRank at h
  split_ifs at h <;> first
    | omega
    | (have := inj (i - 2 * n) (j - 2 * n) (by omega) (by omega) (by omega); omega)
    | (have := inj (i - 2 * n - (idxK c n 0).length) (j - 2 * n - (idxK c n 0).length) (by omega) (by omega)
        (by omega); omega)

end Rank

end KernelLists

end SymPlGH.Evaluation.Odd.Record
