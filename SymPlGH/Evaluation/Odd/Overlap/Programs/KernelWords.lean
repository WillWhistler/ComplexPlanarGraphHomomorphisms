module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.CapIdentities

/-!
# The word of the kernel test and its regions

See Section 15.

The kernel test word `A⁴ J⁴ C⁴` of two words `w, w′` of equal length with the same site at `j`
(`kernWord w w′ j`): the copies `0, 1` of `A` and `C` read `w`, the copies `2, 3` read `w′`
(`kernWord_get_gen`). A placement `(c_A, c_J, c_C)` reads the letters `x_{c_A} e_{c_J} X_{c_C}` of the
test word (`pull_placeK`). Two placements with different copies in every region cross exactly at the
pairs of positions whose regions are inverted, or equal with inverted copies (`placeK_cond`), so the
crossing pairs of two placed covering lists are a bilinear form in the region parities
(`cross_regions`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Tests

open Twist Koszul
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

section Word

variable (w w' : List (Fin S.types)) {j : ℕ} (hj : j < w.length) (hl : w'.length = w.length)
include hj hl

/-- In the kernel word, the `c`-th copy of the prefix before `j` reads the left word for `c < 2`
    and the right word otherwise. -/
theorem kernWord_get_A (c : ℕ) (hc : c < 4) (p : ℕ) (hp : p < j) :
    (kernWord w w' j)[c * j + p]? = if c < 2 then w[p]? else w'[p]? := by
  have l1 : (w.take j).length = j := by simp; omega
  have l1' : (w'.take j).length = j := by simp; omega
  unfold kernWord
  interval_cases c <;>
    simp (disch := (simp only [List.length_append, l1, l1']; omega)) only
      [List.getElem?_append_left, List.getElem?_append_right] <;>
    simp only [List.getElem?_take, List.length_append, l1, l1'] <;>
    simp [hp, show 2 * j + p - (j + j) = p by omega, show 3 * j + p - (j + j + j) = p by omega]

/-- In the kernel word, each copy of the middle position reads letter `j` of the left word. -/
theorem kernWord_get_J (c : ℕ) (hc : c < 4) :
    (kernWord w w' j)[4 * j + c]? = w[j]? := by
  have l1 : (w.take j).length = j := by simp; omega
  have l1' : (w'.take j).length = j := by simp; omega
  have l2 : ((w.drop j).take 1).length = 1 := by simp; omega
  unfold kernWord
  interval_cases c <;>
    simp (disch := (simp only [List.length_append, l1, l1', l2]; omega)) only
      [List.getElem?_append_left, List.getElem?_append_right] <;>
    simp only [List.getElem?_take, List.getElem?_drop, List.length_append, l1, l1', l2] <;>
    simp [show 4 * j - (j + j + j + j) = 0 by omega, show 4 * j + 1 - (j + j + j + j + 1) = 0 by omega,
      show 4 * j + 2 - (j + j + j + j + 1 + 1) = 0 by omega,
      show 4 * j + 3 - (j + j + j + j + 1 + 1 + 1) = 0 by omega]

/-- In the kernel word, the `c`-th copy of the suffix after `j` reads the left word for `c < 2` and
    the right word otherwise. -/
theorem kernWord_get_C (c : ℕ) (hc : c < 4) (p : ℕ) (hp1 : j < p) (hp2 : p < w.length) :
    (kernWord w w' j)[4 * j + 4 + c * (w.length - j - 1) + (p - j - 1)]? =
      if c < 2 then w[p]? else w'[p]? := by
  have l1 : (w.take j).length = j := by simp; omega
  have l1' : (w'.take j).length = j := by simp; omega
  have l2 : ((w.drop j).take 1).length = 1 := by simp; omega
  have l3 : (w.drop (j + 1)).length = w.length - j - 1 := by simp; omega
  have l3' : (w'.drop (j + 1)).length = w.length - j - 1 := by simp; omega
  unfold kernWord
  interval_cases c <;>
    simp (disch := (simp only [List.length_append, l1, l1', l2, l3, l3']; omega)) only
      [List.getElem?_append_left, List.getElem?_append_right] <;>
    simp only [List.getElem?_drop, List.length_append, l1, l1', l2, l3, l3'] <;>
    simp <;> congr 1 <;> omega

/-- **The kernel test word at a placed position.** -/
theorem kernWord_get_gen (cA cJ cC : ℕ) (hA : cA < 4) (hJ : cJ < 4) (hC : cC < 4) (p : ℕ) (hp : p < w.length) :
    (kernWord w w' j)[placeK j w.length cA cJ cC p]? =
      if p < j then (if cA < 2 then w[p]? else w'[p]?)
      else if p = j then w[p]?
      else (if cC < 2 then w[p]? else w'[p]?) := by
  unfold placeK
  by_cases h1 : p < j
  · simp only [h1, ↓reduceIte]
    exact kernWord_get_A w w' hj hl cA hA p h1
  · by_cases h2 : p = j
    · subst h2
      simp only [h1, ↓reduceIte]
      exact kernWord_get_J w w' hj hl cJ hJ
    · simp only [h1, h2, ↓reduceIte]
      exact kernWord_get_C w w' hj hl cC hC p (by omega) hp

end Word

/-! ### The letters of the kernel test word -/

/-- The letters of the kernel test word, region by region and copy by copy. -/
def kernLetters (x₀ x₁ x₂ x₃ : List ℕ) (e₀ e₁ e₂ e₃ : ℕ) (X₀ X₁ X₂ X₃ : List ℕ) : List ℕ :=
  x₀ ++ x₁ ++ x₂ ++ x₃ ++ [e₀] ++ [e₁] ++ [e₂] ++ [e₃] ++ X₀ ++ X₁ ++ X₂ ++ X₃

section Letters

/-- Reading past a prefix of length `m` reads the rest at the shifted position. -/
theorem getD_app_right (x rest : List ℕ) {m n : ℕ} (hx : x.length = m) (h : m ≤ n) :
    (x ++ rest).getD n 0 = rest.getD (n - m) 0 := by
  subst hx
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- Reading inside the prefix reads the prefix. -/
theorem getD_app_left (x rest : List ℕ) {n : ℕ} (h : n < x.length) :
    (x ++ rest).getD n 0 = x.getD n 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- The member of four with a given index (the last for indices from `3` on). -/
def pick {α : Type} (a₀ a₁ a₂ a₃ : α) : ℕ → α
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂
  | _ => a₃

variable {j k : ℕ} {x₀ x₁ x₂ x₃ : List ℕ} (e₀ e₁ e₂ e₃ : ℕ) {X₀ X₁ X₂ X₃ : List ℕ}

/-- The kernel letters are the concatenation of the four prefixes, the four middle letters, and the
    four suffixes. -/
theorem kernLetters_eq :
    kernLetters x₀ x₁ x₂ x₃ e₀ e₁ e₂ e₃ X₀ X₁ X₂ X₃ =
      x₀ ++ (x₁ ++ (x₂ ++ (x₃ ++ ([e₀, e₁, e₂, e₃] ++ (X₀ ++ (X₁ ++ (X₂ ++ X₃))))))) := by
  simp [kernLetters]

/-- The kernel letters in the `c`-th prefix block are the letters of the `c`-th prefix. -/
theorem kernLetters_A (h₀ : x₀.length = j) (h₁ : x₁.length = j) (h₂ : x₂.length = j) (h₃ : x₃.length = j)
    (c : ℕ) (hc : c < 4) (p : ℕ) (hp : p < j) :
    (kernLetters x₀ x₁ x₂ x₃ e₀ e₁ e₂ e₃ X₀ X₁ X₂ X₃).getD (c * j + p) 0 = (pick x₀ x₁ x₂ x₃ c).getD p 0 := by
  rw [kernLetters_eq]
  interval_cases c
  · rw [getD_app_left _ _ (by omega)]; simp [pick]
  · rw [getD_app_right _ _ h₀ (by omega), getD_app_left _ _ (by omega)]; simp only [pick]; congr 1; omega
  · rw [getD_app_right _ _ h₀ (by omega), getD_app_right _ _ h₁ (by omega), getD_app_left _ _ (by omega)]
    simp only [pick]; congr 1; omega
  · rw [getD_app_right _ _ h₀ (by omega), getD_app_right _ _ h₁ (by omega), getD_app_right _ _ h₂ (by omega)]
    simp only [pick]
    rw [getD_app_left x₃ _ (by omega)]; congr 1; omega

/-- The kernel letters at the middle positions are the four middle letters. -/
theorem kernLetters_J (h₀ : x₀.length = j) (h₁ : x₁.length = j) (h₂ : x₂.length = j) (h₃ : x₃.length = j)
    (c : ℕ) (hc : c < 4) :
    (kernLetters x₀ x₁ x₂ x₃ e₀ e₁ e₂ e₃ X₀ X₁ X₂ X₃).getD (4 * j + c) 0 = pick e₀ e₁ e₂ e₃ c := by
  rw [kernLetters_eq, getD_app_right _ _ h₀ (by omega), getD_app_right _ _ h₁ (by omega),
    getD_app_right _ _ h₂ (by omega), getD_app_right _ _ h₃ (by omega),
    getD_app_left _ _ (by simp; omega), show 4 * j + c - j - j - j - j = c by omega]
  interval_cases c <;> rfl

/-- The kernel letters in the `c`-th suffix block are the letters of the `c`-th suffix. -/
theorem kernLetters_C (h₀ : x₀.length = j) (h₁ : x₁.length = j) (h₂ : x₂.length = j) (h₃ : x₃.length = j)
    (H₀ : X₀.length = k) (H₁ : X₁.length = k) (H₂ : X₂.length = k)
    (c : ℕ) (hc : c < 4) (i : ℕ) (hi : i < k) :
    (kernLetters x₀ x₁ x₂ x₃ e₀ e₁ e₂ e₃ X₀ X₁ X₂ X₃).getD (4 * j + 4 + c * k + i) 0 =
      (pick X₀ X₁ X₂ X₃ c).getD i 0 := by
  rw [kernLetters_eq, getD_app_right _ _ h₀ (by omega), getD_app_right _ _ h₁ (by omega),
    getD_app_right _ _ h₂ (by omega), getD_app_right _ _ h₃ (by omega),
    getD_app_right _ _ (show [e₀, e₁, e₂, e₃].length = 4 from rfl) (by omega),
    show 4 * j + 4 + c * k + i - j - j - j - j - 4 = c * k + i by omega]
  interval_cases c
  · rw [getD_app_left _ _ (by omega)]; simp [pick]
  · rw [getD_app_right _ _ H₀ (by omega), getD_app_left _ _ (by omega)]; simp only [pick]; congr 1; omega
  · rw [getD_app_right _ _ H₀ (by omega), getD_app_right _ _ H₁ (by omega), getD_app_left _ _ (by omega)]
    simp only [pick]; congr 1; omega
  · rw [getD_app_right _ _ H₀ (by omega), getD_app_right _ _ H₁ (by omega), getD_app_right _ _ H₂ (by omega)]
    simp only [pick]; congr 1; omega

end Letters

/-- A property of all four options holds for the picked one. -/
theorem pick_prop {α : Type} (P : α → Prop) {a₀ a₁ a₂ a₃ : α} (h₀ : P a₀) (h₁ : P a₁) (h₂ : P a₂) (h₃ : P a₃)
    (c : ℕ) : P (pick a₀ a₁ a₂ a₃ c) := by
  match c with
  | 0 => exact h₀
  | 1 => exact h₁
  | 2 => exact h₂
  | _ + 3 => exact h₃

/-- Two lists of equal length that agree at every position are equal. -/
theorem ext_getD {l l' : List ℕ} (h : l.length = l'.length) (h2 : ∀ p < l.length, l.getD p 0 = l'.getD p 0) :
    l = l' := by
  apply List.ext_getElem h
  intro p h1 h2'
  have := h2 p h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2'] at this

/-- **The letters read by a placement** of the kernel test word. -/
theorem pull_placeK {n j : ℕ} (hj : j < n) {x₀ x₁ x₂ x₃ : List ℕ} (e₀ e₁ e₂ e₃ : ℕ) {X₀ X₁ X₂ X₃ : List ℕ}
    (h₀ : x₀.length = j) (h₁ : x₁.length = j) (h₂ : x₂.length = j) (h₃ : x₃.length = j)
    (H₀ : X₀.length = n - j - 1) (H₁ : X₁.length = n - j - 1) (H₂ : X₂.length = n - j - 1)
    (H₃ : X₃.length = n - j - 1) (cA cJ cC : ℕ) (hA : cA < 4) (hJ : cJ < 4) (hC : cC < 4) :
    pull n (placeK j n cA cJ cC) (kernLetters x₀ x₁ x₂ x₃ e₀ e₁ e₂ e₃ X₀ X₁ X₂ X₃) =
      pick x₀ x₁ x₂ x₃ cA ++ pick e₀ e₁ e₂ e₃ cJ :: pick X₀ X₁ X₂ X₃ cC := by
  have lx : (pick x₀ x₁ x₂ x₃ cA).length = j := pick_prop (fun l : List ℕ => l.length = j) h₀ h₁ h₂ h₃ cA
  have lX : (pick X₀ X₁ X₂ X₃ cC).length = n - j - 1 :=
    pick_prop (fun l : List ℕ => l.length = n - j - 1) H₀ H₁ H₂ H₃ cC
  apply ext_getD (by simp [pull, lx, lX]; omega)
  intro p hp
  have hpn : p < n := by simpa [pull] using hp
  rw [getD_pull _ _ _ hpn]
  unfold placeK
  by_cases h1 : p < j
  · simp only [h1, ↓reduceIte]
    rw [kernLetters_A e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ cA hA p h1, getD_app_left _ _ (by omega)]
  · by_cases h2 : p = j
    · subst h2
      simp only [h1, ↓reduceIte]
      rw [kernLetters_J e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ cJ hJ, getD_app_right _ _ lx le_rfl, Nat.sub_self]
      rfl
    · simp only [h1, h2, ↓reduceIte]
      rw [kernLetters_C e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ H₀ H₁ H₂ cC hC (p - j - 1) (by omega),
        getD_app_right _ _ lx (by omega), show p - j = (p - j - 1) + 1 by omega, List.getD_cons_succ]
      congr 1

/-! ### Regions and crossings -/

/-- The region of a position: `0` before `j`, `1` at `j`, `2` after. -/
def regionOf (j p : ℕ) : ℕ := if p < j then 0 else if p = j then 1 else 2

/-- The parity of the letters of a region. -/
def rpar (j : ℕ) (w : List (Fin S.types)) (s : List ℕ) (R : ℕ) : ZMod 2 :=
  ∑ p ∈ Finset.range w.length, if regionOf j p = R then parL w s p else 0

/-- The crossing table of two placements with copies `c₁, c₂` in the regions: the regions are
inverted, or equal with inverted copies. -/
def kap (c₁ c₂ : ℕ → ℕ) (R R' : ℕ) : ZMod 2 :=
  if R' < R then 1 else if R = R' ∧ c₂ R < c₁ R then 1 else 0

/-- Comparing `b m + p'` with `a m + p` for distinct blocks reduces to comparing `b` with `a`. -/
theorem lin_cmp {a b m p p' : ℕ} (hp : p < m) (hp' : p' < m) (hab : a ≠ b) :
    b * m + p' < a * m + p ↔ b < a := by
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · have e1 : (a + 1) * m ≤ b * m := Nat.mul_le_mul_right m h
    have e2 : (a + 1) * m = a * m + m := by ring
    constructor <;> intro <;> omega
  · have e1 : (b + 1) * m ≤ a * m := Nat.mul_le_mul_right m h
    have e2 : (b + 1) * m = b * m + m := by ring
    constructor <;> intro <;> omega

/-- **The crossing condition of two placements** with different copies in every region. -/
theorem placeK_cond {j n : ℕ} (hj : j < n) {a₁ b₁ d₁ a₂ b₂ d₂ : ℕ} (ha₁ : a₁ < 4) (ha₂ : a₂ < 4)
    (hb₁ : b₁ < 4) (hb₂ : b₂ < 4) (hd₁ : d₁ < 4) (hd₂ : d₂ < 4)
    (dA : a₁ ≠ a₂) (dC : d₁ ≠ d₂)
    {p p' : ℕ} (hp : p < n) (hp' : p' < n) :
    (if placeK j n a₂ b₂ d₂ p' < placeK j n a₁ b₁ d₁ p then (1 : ZMod 2) else 0) =
      kap (pick a₁ b₁ d₁ d₁) (pick a₂ b₂ d₂ d₂) (regionOf j p) (regionOf j p') := by
  have m1 := Nat.mul_le_mul_right j (show a₁ ≤ 3 by omega)
  have m2 := Nat.mul_le_mul_right j (show a₂ ≤ 3 by omega)
  have m3 := Nat.mul_le_mul_right (n - j - 1) (show d₁ ≤ 3 by omega)
  have m4 := Nat.mul_le_mul_right (n - j - 1) (show d₂ ≤ 3 by omega)
  have rA : ∀ u, u < j → regionOf j u = 0 := fun u h => by unfold regionOf; simp [h]
  have rJ : regionOf j j = 1 := by unfold regionOf; simp
  have rC : ∀ u, j < u → regionOf j u = 2 := fun u h => by
    unfold regionOf; simp [show ¬ u < j by omega, show u ≠ j by omega]
  have pA : ∀ c J C u, u < j → placeK j n c J C u = c * j + u := fun c J C u h => by unfold placeK; simp [h]
  have pJ : ∀ c J C, placeK j n c J C j = 4 * j + J := fun c J C => by unfold placeK; simp
  have pC : ∀ c J C u, j < u → placeK j n c J C u = 4 * j + 4 + C * (n - j - 1) + (u - j - 1) :=
    fun c J C u h => by unfold placeK; simp [show ¬ u < j by omega, show u ≠ j by omega]
  have kl : ∀ R R' : ℕ, R' < R → kap (pick a₁ b₁ d₁ d₁) (pick a₂ b₂ d₂ d₂) R R' = 1 := fun R R' h => by
    simp [kap, h]
  have kg : ∀ R R' : ℕ, R < R' → kap (pick a₁ b₁ d₁ d₁) (pick a₂ b₂ d₂ d₂) R R' = 0 := fun R R' h => by
    simp [kap, show ¬ R' < R by omega, show R ≠ R' by omega]
  have ke : ∀ R : ℕ, kap (pick a₁ b₁ d₁ d₁) (pick a₂ b₂ d₂ d₂) R R =
      if pick a₂ b₂ d₂ d₂ R < pick a₁ b₁ d₁ d₁ R then 1 else 0 := fun R => by simp [kap]
  rcases lt_trichotomy p j with h1 | h1 | h1 <;> rcases lt_trichotomy p' j with h2 | h2 | h2
  · rw [rA p h1, rA p' h2, pA _ _ _ p h1, pA _ _ _ p' h2, ke]
    simp only [lin_cmp h1 h2 dA, pick]
  · rw [rA p h1, h2, rJ, pA _ _ _ p h1, pJ, kg 0 1 (by norm_num)]
    exact ite_eq_right (by omega)
  · rw [rA p h1, rC p' h2, pA _ _ _ p h1, pC _ _ _ p' h2, kg 0 2 (by norm_num)]
    exact ite_eq_right (by omega)
  · rw [h1, rJ, rA p' h2, pJ, pA _ _ _ p' h2, kl 1 0 (by norm_num)]
    exact ite_eq_left (by omega)
  · rw [h1, h2, rJ, pJ, pJ, ke]
    simp only [pick, Nat.add_lt_add_iff_left]
  · rw [h1, rJ, rC p' h2, pJ, pC _ _ _ p' h2, kg 1 2 (by norm_num)]
    exact ite_eq_right (by omega)
  · rw [rC p h1, rA p' h2, pC _ _ _ p h1, pA _ _ _ p' h2, kl 2 0 (by norm_num)]
    exact ite_eq_left (by omega)
  · rw [rC p h1, h2, rJ, pC _ _ _ p h1, pJ, kl 2 1 (by norm_num)]
    exact ite_eq_left (by omega)
  · rw [rC p h1, rC p' h2, pC _ _ _ p h1, pC _ _ _ p' h2, ke]
    have hl := lin_cmp (a := d₁) (b := d₂) (m := n - j - 1) (p := p - j - 1) (p' := p' - j - 1)
      (by omega) (by omega) dC
    simp only [pick, show ∀ u v : ℕ, 4 * j + 4 + u + v = (u + v) + (4 * j + 4) from fun u v => by ring,
      Nat.add_lt_add_iff_right, hl]

/-- The list sum over `range n` equals the finset sum. -/
theorem range_list_sum {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- There are three regions. -/
theorem regionOf_lt (j p : ℕ) : regionOf j p < 3 := by unfold regionOf; split_ifs <;> omega

/-- **The crossing pairs of two placed covering lists** as a bilinear form in the region parities. -/
theorem cross_regions (spinors : SpinorList L S) {w₁ w₂ W : List (Fin S.types)}
    {bl₁ bl₂ : List (Block spinors.size)} (c₁ : BlocksCover spinors w₁ bl₁) (c₂ : BlocksCover spinors w₂ bl₂)
    (hn : w₂.length = w₁.length) {f₁ f₂ : ℕ → ℕ}
    (hW₁ : ∀ p, p < w₁.length → W[f₁ p]? = w₁[p]?) (hW₂ : ∀ p, p < w₂.length → W[f₂ p]? = w₂[p]?)
    (y : List ℕ) (j : ℕ) (κ : ℕ → ℕ → ZMod 2)
    (hcond : ∀ p p', p < w₁.length → p' < w₁.length →
      (if f₂ p' < f₁ p then (1 : ZMod 2) else 0) = κ (regionOf j p) (regionOf j p')) :
    crossR (parL W y) ((positions bl₁).map f₁) ((positions bl₂).map f₂) =
      ∑ R ∈ Finset.range 3, ∑ R' ∈ Finset.range 3,
        κ R R' * rpar j w₁ (pull w₁.length f₁ y) R * rpar j w₂ (pull w₂.length f₂ y) R' := by
  classical
  set n := w₁.length
  have h₂ : (positions bl₂).Perm (List.range n) := by
    have := Doubling.positions_perm_range spinors c₂; rwa [hn] at this
  rw [crossR_placed _ _ _ (Doubling.positions_perm_range spinors c₁) h₂, range_list_sum]
  simp_rw [range_list_sum]
  set a : ℕ → ZMod 2 := fun p => parL w₁ (pull n f₁ y) p
  set b : ℕ → ZMod 2 := fun p => parL w₂ (pull w₂.length f₂ y) p
  have term : ∀ p ∈ Finset.range n, ∀ p' ∈ Finset.range n,
      (if f₂ p' < f₁ p then parL W y (f₁ p) * parL W y (f₂ p') else 0) =
        ∑ R ∈ Finset.range 3, ∑ R' ∈ Finset.range 3,
          κ R R' * (if regionOf j p = R then a p else 0) * (if regionOf j p' = R' then b p' else 0) := by
    intro p hp p' hp'
    have hp1 := Finset.mem_range.mp hp
    have hp2 := Finset.mem_range.mp hp'
    rw [Finset.sum_eq_single (regionOf j p) (fun R _ hR => Finset.sum_eq_zero fun R' _ => by simp [Ne.symm hR])
      (fun h => absurd (Finset.mem_range.mpr (regionOf_lt j p)) h),
      Finset.sum_eq_single (regionOf j p') (fun R' _ hR' => by simp [Ne.symm hR'])
      (fun h => absurd (Finset.mem_range.mpr (regionOf_lt j p')) h)]
    simp only [↓reduceIte, a, b]
    rw [← hcond p p' hp1 hp2, parL_placed hW₁ y hp1, parL_placed hW₂ y (by omega)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun p' hp' => term p hp p' hp']
  unfold rpar
  simp only [hn]
  conv_lhs => enter [2, p]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, R, 2, p]; rw [Finset.sum_comm]
  conv_lhs => enter [2, R]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun R' _ => ?_
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p' _ => ?_
  simp only [a, b, hn]
  ring

/-! ### Region parities of the letters `x e X` -/

/-- The region parity depends only on the letters in that region. -/
theorem rpar_congr (j : ℕ) (w : List (Fin S.types)) {s s' : List ℕ} (R : ℕ)
    (h : ∀ p, p < w.length → regionOf j p = R → s.getD p 0 = s'.getD p 0) : rpar j w s R = rpar j w s' R := by
  unfold rpar
  refine Finset.sum_congr rfl fun p hp => ?_
  split_ifs with hR
  · unfold parL
    split_ifs with hpw
    · rw [h p hpw hR]
    · rfl
  · rfl

/-- The parity of the letters before `j`. -/
def parA (j : ℕ) (w : List (Fin S.types)) (x : List ℕ) : ZMod 2 := rpar j w (x ++ [0]) 0

/-- The parity of the letter at `j`. -/
def parJ (j : ℕ) (w : List (Fin S.types)) (e : ℕ) : ZMod 2 := rpar j w (List.replicate j 0 ++ [e]) 1

/-- The parity of the letters after `j`. -/
def parC (j : ℕ) (w : List (Fin S.types)) (X : List ℕ) : ZMod 2 := rpar j w (List.replicate (j + 1) 0 ++ X) 2

/-- The region parity of `x ++ e :: X` in the first region, for `x` of length `j`, is the parity
    `parA` of `x`. -/
theorem rpar_A {j : ℕ} (w : List (Fin S.types)) {x : List ℕ} (hx : x.length = j) (e : ℕ) (X : List ℕ) :
    rpar j w (x ++ e :: X) 0 = parA j w x := by
  refine rpar_congr j w 0 fun p _ hR => ?_
  have hp : p < j := by unfold regionOf at hR; split_ifs at hR; all_goals omega
  rw [getD_app_left _ _ (by omega), getD_app_left _ _ (by omega)]

/-- The region parity of `x ++ e :: X` in the middle region, for `x` of length `j`, is the parity
    `parJ` of the middle letter `e`. -/
theorem rpar_J {j : ℕ} (w : List (Fin S.types)) {x : List ℕ} (hx : x.length = j) (e : ℕ) (X : List ℕ) :
    rpar j w (x ++ e :: X) 1 = parJ j w e := by
  refine rpar_congr j w 1 fun p _ hR => ?_
  have hp : p = j := by unfold regionOf at hR; split_ifs at hR; all_goals omega
  subst hp
  rw [getD_app_right _ _ hx le_rfl, getD_app_right _ _ (List.length_replicate ..) le_rfl, Nat.sub_self]
  rfl

/-- The parity of the last region of the kernel word. -/
theorem rpar_C {j : ℕ} (w : List (Fin S.types)) {x : List ℕ} (hx : x.length = j) (e : ℕ) (X : List ℕ) :
    rpar j w (x ++ e :: X) 2 = parC j w X := by
  refine rpar_congr j w 2 fun p _ hR => ?_
  have hp : j < p := by unfold regionOf at hR; split_ifs at hR; all_goals omega
  rw [getD_app_right _ _ hx (by omega), getD_app_right _ _ (List.length_replicate ..) (by omega),
    show p - j = (p - (j + 1)) + 1 by omega, List.getD_cons_succ]

/-- The parity of the middle letter depends only on the letter at `j`. -/
theorem parJ_congr {j : ℕ} {w w' : List (Fin S.types)} (hl : w'.length = w.length) (hjw : w'[j]? = w[j]?)
    (e : ℕ) : parJ j w' e = parJ j w e := by
  unfold parJ rpar
  rw [hl]
  refine Finset.sum_congr rfl fun p hp => ?_
  split_ifs with hR
  · have hpj : p = j := by unfold regionOf at hR; split_ifs at hR; all_goals omega
    subst hpj
    have hpw := Finset.mem_range.mp hp
    unfold parL
    simp only [show p < w'.length by omega, hpw, ↓reduceDIte]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hpw] at hjw
    rw [Option.some.inj hjw]
  · rfl

/-- The total parity is the sum of the three region parities. -/
theorem parSum_true_eq (j : ℕ) (w : List (Fin S.types)) (s : List ℕ) :
    parSum w s (fun _ => True) = rpar j w s 0 + rpar j w s 1 + rpar j w s 2 := by
  unfold parSum rpar
  rw [range_list_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold regionOf
  by_cases h1 : p < j
  · simp [h1]
  · by_cases h2 : p = j <;> simp [h1, h2]

/-- A twist over a covering block list, as a sum over the positions. -/
theorem twist_sum (spinors : SpinorList L S) {w : List (Fin S.types)} {bl : List (Block spinors.size)}
    (cover : BlocksCover spinors w bl) (τ : ℕ → Bool) (s : List ℕ) :
    ((positions bl).map fun p => if τ p then parL w s p else 0).sum =
      ∑ p ∈ Finset.range w.length, if τ p then parL w s p else 0 := by
  rw [(List.Perm.map _ (Doubling.positions_perm_range spinors cover)).sum_eq, range_list_sum]

/-- The parities up to `j` are those of the first region and the middle letter. -/
theorem twist_le (j : ℕ) (w : List (Fin S.types)) (s : List ℕ) :
    (∑ p ∈ Finset.range w.length, if decide (p ≤ j) then parL w s p else 0) = rpar j w s 0 + rpar j w s 1 := by
  unfold rpar
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold regionOf
  by_cases h1 : p < j
  · simp [h1, show p ≤ j by omega]
  · by_cases h2 : p = j
    · simp [h2]
    · simp [h1, h2, show ¬ p ≤ j by omega]

/-- The parities before `j` are those of the first region. -/
theorem twist_lt (j : ℕ) (w : List (Fin S.types)) (s : List ℕ) :
    (∑ p ∈ Finset.range w.length, if decide (p < j) then parL w s p else 0) = rpar j w s 0 := by
  unfold rpar
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold regionOf
  by_cases h1 : p < j
  · simp [h1]
  · by_cases h2 : p = j <;> simp [h1, h2]

/-- The parity at `j` is that of the middle letter. -/
theorem twist_eq (j : ℕ) (w : List (Fin S.types)) (s : List ℕ) :
    (∑ p ∈ Finset.range w.length, if decide (p = j) then parL w s p else 0) = rpar j w s 1 := by
  unfold rpar
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold regionOf
  by_cases h1 : p < j
  · simp [h1, show p ≠ j by omega]
  · by_cases h2 : p = j <;> simp [h1, h2]

/-- The crossing form of two placements in the region parities. -/
theorem kap_sum (c₁ c₂ : ℕ → ℕ) (u v : ℕ → ZMod 2) :
    ∑ R ∈ Finset.range 3, ∑ R' ∈ Finset.range 3, kap c₁ c₂ R R' * u R * v R' =
      u 1 * v 0 + u 2 * v 0 + u 2 * v 1 + (if c₂ 0 < c₁ 0 then 1 else 0) * u 0 * v 0 +
        (if c₂ 1 < c₁ 1 then 1 else 0) * u 1 * v 1 + (if c₂ 2 < c₁ 2 then 1 else 0) * u 2 * v 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, kap]
  norm_num
  ring

end Tests

end SymPlGH.Evaluation.Odd.Overlap
