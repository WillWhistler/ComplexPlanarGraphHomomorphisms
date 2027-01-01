module

public import SymPlGH.Evaluation.Odd.Record.KernelKoszul
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestPrograms
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.Relabel

/-!
# Letter lists split by three classes of positions

Theorem 15.22 (the kernel test of two partial overlaps as one overlap) and Lemma 15.23.

The positions of a word are split into three classes (the positions of the earlier caps, the window of the next cap,
the other positions). A valid list of letters of the word is the same as one valid list of letters for each class
(`sum_three`): `selL k y` reads the letters of class `k` in increasing order of position, `mrgL a` puts the letters of
`a k` back at the positions of class `k`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace KernelLists

open SymPlGH.Evaluation.Odd.Overlap
open scoped BigOperators

variable {S : SiteAlphabet} (cls : ℕ → Fin 3) (n : ℕ)

/-- The positions below `n` of class `k`, in increasing order. -/
def idxK (k : Fin 3) : List ℕ := (List.range n).filter fun p => cls p = k

/-- The letters of a list at the positions of class `k`. -/
def selL (k : Fin 3) (y : List ℕ) : List ℕ := (idxK cls n k).map fun p => y.getD p 0

/-- The sites of a word at the positions of class `k`. -/
def selW (k : Fin 3) (u : List (Fin S.types)) : List (Fin S.types) := (idxK cls n k).filterMap fun p => u[p]?

/-- The rank of a position among the positions of its class. -/
def rankK (p : ℕ) : ℕ := (idxK cls n (cls p)).idxOf p

/-- The letter list with the letters of class `k` taken in order from `a k`. -/
def mrgL (a : Fin 3 → List ℕ) : List ℕ := (List.range n).map fun p => (a (cls p)).getD (rankK cls n p) 0

variable {cls n}

/-- A position lies in the class-`k` positions exactly when it is below `n` and of class `k`. -/
theorem mem_idxK {k : Fin 3} {p : ℕ} : p ∈ idxK cls n k ↔ p < n ∧ cls p = k := by
  simp [idxK]

/-- The class-`k` positions have no duplicates. -/
theorem nodup_idxK (k : Fin 3) : (idxK cls n k).Nodup := (List.nodup_range).filter _

/-- Each class-`k` position is below `n` and of class `k`. -/
theorem getElem_idxK {k : Fin 3} {i : ℕ} (hi : i < (idxK cls n k).length) :
    (idxK cls n k)[i] < n ∧ cls (idxK cls n k)[i] = k :=
  mem_idxK.mp (List.getElem_mem hi)

/-- The index of the `i`-th class-`k` position in the list of class-`k` positions is `i`. -/
theorem idxOf_getElem_idxK {k : Fin 3} {i : ℕ} (hi : i < (idxK cls n k).length) :
    (idxK cls n k).idxOf (idxK cls n k)[i] = i :=
  (nodup_idxK k).idxOf_getElem i hi

/-- The rank of a position below `n` is less than the number of positions of its class. -/
theorem rankK_lt {p : ℕ} (hp : p < n) : rankK cls n p < (idxK cls n (cls p)).length :=
  List.idxOf_lt_length_of_mem (mem_idxK.mpr ⟨hp, rfl⟩)

/-- The position of rank `rankK p` in the class of `p` is `p`. -/
theorem getElem_rankK {p : ℕ} (hp : p < n) : (idxK cls n (cls p))[rankK cls n p]'(rankK_lt hp) = p :=
  List.getElem_idxOf _

/-- The rank of the `i`-th class-`k` position is `i`. -/
theorem rankK_getElem {k : Fin 3} {i : ℕ} (hi : i < (idxK cls n k).length) : rankK cls n (idxK cls n k)[i] = i := by
  unfold rankK
  rw [(getElem_idxK hi).2]
  exact idxOf_getElem_idxK hi

/-- The letters selected at class `k` are as many as the class-`k` positions. -/
theorem length_selL (k : Fin 3) (y : List ℕ) : (selL cls n k y).length = (idxK cls n k).length := by
  simp [selL]

/-- The `i`-th selected letter at class `k` is the letter at the `i`-th class-`k` position. -/
theorem getElem_selL {k : Fin 3} {y : List ℕ} {i : ℕ} (hi : i < (selL cls n k y).length) :
    (selL cls n k y)[i] = y.getD ((idxK cls n k)[i]'(by rwa [length_selL] at hi)) 0 := by
  simp [selL]

/-- For a word of length `n`, the selected sites at class `k` are as many as the class-`k` positions. -/
theorem length_selW (k : Fin 3) {u : List (Fin S.types)} (hu : u.length = n) :
    (selW cls n k u).length = (idxK cls n k).length := by
  unfold selW
  exact length_filterMap_getElem? _ fun p hp => hu ▸ (mem_idxK.mp hp).1

/-- The `i`-th selected site at class `k` is the site at the `i`-th class-`k` position. -/
theorem getElem?_selW (k : Fin 3) {u : List (Fin S.types)} (hu : u.length = n) (i : ℕ) :
    (selW cls n k u)[i]? = (idxK cls n k)[i]?.bind fun p => u[p]? := by
  unfold selW
  exact filterMap_getElem? _ (fun p hp => hu ▸ (mem_idxK.mp hp).1) i

/-- The `i`-th selected site at class `k` is the site of the word at the `i`-th class-`k` position. -/
theorem getElem_selW {k : Fin 3} {u : List (Fin S.types)} (hu : u.length = n) {i : ℕ}
    (hi : i < (selW cls n k u).length) :
    (selW cls n k u)[i] = u[(idxK cls n k)[i]'(by rwa [length_selW k hu] at hi)]'(by
      rw [hu]; exact (getElem_idxK _).1) := by
  have h := getElem?_selW (cls := cls) k hu i
  have hi' : i < (idxK cls n k).length := by rwa [length_selW k hu] at hi
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.bind_some,
    List.getElem?_eq_getElem (by rw [hu]; exact (getElem_idxK hi').1)] at h
  exact Option.some.inj h

/-- The merged letter list has length `n`. -/
theorem length_mrgL (a : Fin 3 → List ℕ) : (mrgL cls n a).length = n := by simp [mrgL]

/-- The merged list at a position `p < n` is the entry of the list of its class at its rank. -/
theorem getD_mrgL (a : Fin 3 → List ℕ) {p : ℕ} (hp : p < n) :
    (mrgL cls n a).getD p 0 = (a (cls p)).getD (rankK cls n p) 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [length_mrgL]; exact hp)]
  simp [mrgL]

/-- Selecting class `k` from a merge returns the class-`k` list, when it has the right length. -/
theorem selL_mrgL (a : Fin 3 → List ℕ) (k : Fin 3) (ha : (a k).length = (idxK cls n k).length) :
    selL cls n k (mrgL cls n a) = a k := by
  apply List.ext_getElem
  · rw [length_selL, ha]
  · intro i h1 h2
    rw [getElem_selL, getD_mrgL a (getElem_idxK _).1]
    have hi : i < (idxK cls n k).length := by rwa [length_selL] at h1
    rw [(getElem_idxK hi).2, rankK_getElem hi, List.getD_eq_getElem _ _ h2]

/-- Merging the class selections of a list of length `n` recovers the list. -/
theorem mrgL_selL {y : List ℕ} (hy : y.length = n) : mrgL cls n (fun k => selL cls n k y) = y := by
  apply List.ext_getElem
  · rw [length_mrgL, hy]
  · intro p h1 h2
    have hp : p < n := by rwa [length_mrgL] at h1
    have e := getD_mrgL (cls := cls) (fun k => selL cls n k y) hp
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (by rw [length_selL]; exact rankK_lt hp)] at e
    rw [e, getElem_selL]
    simp only [getElem_rankK hp]
    rw [List.getD_eq_getElem _ _ h2]

/-- The class-`k` selection of a valid letter list is a valid letter list of the selected word. -/
theorem selL_mem {u : List (Fin S.types)} (hu : u.length = n) {y : List ℕ} (hy : y ∈ Factor.validLists u)
    (k : Fin 3) : selL cls n k y ∈ Factor.validLists (selW cls n k u) := by
  have hm := (Factor.mem_validLists u y).mp hy
  rw [Factor.mem_validLists]
  refine ⟨by rw [length_selL, length_selW k hu], fun i hi ht => ?_⟩
  have hi' : i < (idxK cls n k).length := by rwa [length_selL] at hi
  have hp := (getElem_idxK hi').1
  rw [getElem_selL, getElem_selW hu, List.getD_eq_getElem _ _ (by rw [hm.1, hu]; exact hp)]
  exact hm.2 _ (by rw [hm.1, hu]; exact hp) (by rw [hu]; exact hp)

/-- The selected site of the class of `p` at the rank of `p` is the site of the word at `p`. -/
theorem getElem?_selW_rankK {u : List (Fin S.types)} (hu : u.length = n) {p : ℕ} (hp : p < n) :
    (selW cls n (cls p) u)[rankK cls n p]? = u[p]? := by
  rw [getElem?_selW _ hu, List.getElem?_eq_getElem (rankK_lt hp), Option.bind_some, getElem_rankK hp]

/-- The merge of valid letter lists of the three selected words is a valid letter list of the word. -/
theorem mrgL_mem {u : List (Fin S.types)} (hu : u.length = n) {a : Fin 3 → List ℕ}
    (ha : ∀ k, a k ∈ Factor.validLists (selW cls n k u)) : mrgL cls n a ∈ Factor.validLists u := by
  rw [Factor.mem_validLists]
  refine ⟨by rw [length_mrgL, hu], fun p hp ht => ?_⟩
  have hp' : p < n := by rwa [length_mrgL] at hp
  have hk := (Factor.mem_validLists _ _).mp (ha (cls p))
  have hr' : rankK cls n p < (selW cls n (cls p) u).length := by rw [length_selW _ hu]; exact rankK_lt hp'
  have hr : rankK cls n p < (a (cls p)).length := by rw [hk.1]; exact hr'
  have e := getD_mrgL (cls := cls) a hp'
  rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hr] at e
  have hw : (selW cls n (cls p) u)[rankK cls n p] = u[p] := by
    have h := getElem?_selW_rankK (cls := cls) hu hp'
    rw [List.getElem?_eq_getElem hr', List.getElem?_eq_getElem ht] at h
    exact Option.some.inj h
  rw [e, ← hw]
  exact hk.2 _ hr hr'

/-- **A sum over the valid letter lists of a word is a sum over valid letter lists of its three classes.** -/
theorem sum_three {M : Type} [AddCommMonoid M] {u : List (Fin S.types)} (hu : u.length = n) (F : List ℕ → M) :
    ∑ y ∈ Factor.validLists u, F y =
      ∑ a₀ ∈ Factor.validLists (selW cls n 0 u), ∑ a₁ ∈ Factor.validLists (selW cls n 1 u),
        ∑ a₂ ∈ Factor.validLists (selW cls n 2 u), F (mrgL cls n ![a₀, a₁, a₂]) := by
  classical
  have hprod : (∑ a₀ ∈ Factor.validLists (selW cls n 0 u), ∑ a₁ ∈ Factor.validLists (selW cls n 1 u),
        ∑ a₂ ∈ Factor.validLists (selW cls n 2 u), F (mrgL cls n ![a₀, a₁, a₂])) =
      ∑ p ∈ Factor.validLists (selW cls n 0 u) ×ˢ (Factor.validLists (selW cls n 1 u) ×ˢ
        Factor.validLists (selW cls n 2 u)), F (mrgL cls n ![p.1, p.2.1, p.2.2]) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    rw [Finset.sum_product]
  rw [hprod]
  have hsel : ∀ y : List ℕ, (![selL cls n 0 y, selL cls n 1 y, selL cls n 2 y] : Fin 3 → List ℕ) =
      fun k => selL cls n k y := by
    intro y
    funext k
    fin_cases k <;> rfl
  refine Finset.sum_bij' (fun y _ => (selL cls n 0 y, selL cls n 1 y, selL cls n 2 y))
    (fun p _ => mrgL cls n ![p.1, p.2.1, p.2.2]) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_product]
    exact ⟨selL_mem hu hy 0, selL_mem hu hy 1, selL_mem hu hy 2⟩
  · intro p hp
    simp only [Finset.mem_product] at hp
    exact mrgL_mem hu fun k => by fin_cases k <;> simp [hp.1, hp.2.1, hp.2.2]
  · intro y hy
    have hm := (Factor.mem_validLists u y).mp hy
    show mrgL cls n ![selL cls n 0 y, selL cls n 1 y, selL cls n 2 y] = y
    rw [hsel]
    exact mrgL_selL (by rw [hm.1, hu])
  · intro p hp
    simp only [Finset.mem_product] at hp
    have h0 := ((Factor.mem_validLists _ _).mp hp.1).1
    have h1 := ((Factor.mem_validLists _ _).mp hp.2.1).1
    have h2 := ((Factor.mem_validLists _ _).mp hp.2.2).1
    rw [length_selW _ hu] at h0 h1 h2
    have hl : ∀ k : Fin 3, (![p.1, p.2.1, p.2.2] k).length = (idxK cls n k).length := by
      intro k
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    show (selL cls n 0 (mrgL cls n ![p.1, p.2.1, p.2.2]), selL cls n 1 (mrgL cls n ![p.1, p.2.1, p.2.2]),
      selL cls n 2 (mrgL cls n ![p.1, p.2.1, p.2.2])) = p
    rw [selL_mrgL _ 0 (hl 0), selL_mrgL _ 1 (hl 1), selL_mrgL _ 2 (hl 2)]
    rfl
  · intro y hy
    have hm := (Factor.mem_validLists u y).mp hy
    show F y = F (mrgL cls n ![selL cls n 0 y, selL cls n 1 y, selL cls n 2 y])
    rw [hsel, mrgL_selL (by rw [hm.1, hu])]

/-! ### The partial overlaps and the kernel on letter lists -/

section Forms

open Koszul KernelSign

variable {m : ℕ}

/-- **The coordinate of a product state with complex block coordinates at a list of letters of the word.** -/
def pvLC (cf : Fin m → List ℕ → ℂ) (u : List (Fin S.types)) (bl : List (Block m)) (y : List ℕ) : ℂ :=
  sgn ℂ (kz (parL u y) (positions bl)) * (bl.map fun β => cf β.1 (β.2.map fun p => y.getD p 0)).prod

/-- The parity of an assignment is the parity of its letter list. -/
theorem parityAt_eq_parL {u : List (Fin S.types)} (x : Overlap.Assignment u) :
    parityAt x = parL u (lettersOf x) := by
  funext p
  unfold parityAt parL
  by_cases h : p < u.length
  · simp only [h, ↓reduceDIte]
    rw [getD_lettersOf]
    simp [letterAt, h]
  · simp [h]

/-- The product value of an assignment is the list form of the product value at its letters. -/
theorem productValueC_eq_L (cf : Fin m → List ℕ → ℂ) {u : List (Fin S.types)} (bl : List (Block m))
    (x : Overlap.Assignment u) : productValueC cf bl x = pvLC cf u bl (lettersOf x) := by
  unfold productValueC pvLC
  rw [koszulExponent_eq_kz, parityAt_eq_parL]
  congr 1
  congr 1
  refine List.map_congr_left fun β _ => ?_
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [getD_lettersOf]

/-- **The cross exponent of a list of letters**: the low form of the parities on the covered positions against those
on the other positions. -/
def crossL (u : List (Fin S.types)) (cov : List ℕ) (y : List ℕ) : ZMod 2 :=
  lowForm u.length (fun p => if p ∈ cov then parL u y p else 0) (fun p => if p ∈ cov then 0 else parL u y p)

/-- A double sum over `Fin n` is the double sum over `Finset.range n`. -/
theorem sum_fin_fin {M : Type} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → M) :
    ∑ i : Fin n, ∑ j : Fin n, F i j = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin n, F i j)]
  exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (F i) n

/-- The cross exponent of an assignment is the list form at its letters. -/
theorem crossExponent_eq_L {u : List (Fin S.types)} (x : Overlap.Assignment u) (cov : List ℕ) :
    crossExponent x cov = crossL u cov (lettersOf x) := by
  classical
  unfold crossExponent crossL lowForm
  rw [parityAt_eq_parL]
  trans ∑ i : Fin u.length, ∑ j : Fin u.length,
    (fun a b : ℕ => if a ∉ cov ∧ b ∈ cov ∧ a < b then parL u (lettersOf x) a * parL u (lettersOf x) b else 0)
      i.val j.val
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (i.val ∉ cov ∧ j.val ∈ cov ∧ i < j)
    · have h' : i.val ∉ cov ∧ j.val ∈ cov ∧ i.val < j.val := ⟨h.1, h.2.1, h.2.2⟩
      simp only [h, h']
    · have h' : ¬ (i.val ∉ cov ∧ j.val ∈ cov ∧ i.val < j.val) := fun h' => h ⟨h'.1, h'.2.1, h'.2.2⟩
      simp only [h, h']
  rw [sum_fin_fin u.length (fun a b : ℕ => if a ∉ cov ∧ b ∈ cov ∧ a < b then
    parL u (lettersOf x) a * parL u (lettersOf x) b else 0), Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hij : i < j <;> by_cases hj : j ∈ cov <;> by_cases hi : i ∈ cov <;> simp [hij, hj, hi, mul_comm]

/-- The summand of a partial overlap at a list of letters. -/
def gL (cf : Fin m → List ℕ → ℂ) (raw : RawProductPair S m) (z : List ℕ) : ℂ :=
  star (sgn ℂ (crossL raw.1 (positions raw.2.2) z) * pvLC cf raw.1 raw.2.2 z) * pvLC cf raw.1 raw.2.1 z

/-- Two letter lists agree at the positions below `n` off the list `D`. -/
def AgreeOffL (n : ℕ) (D : List ℕ) (z l : List ℕ) : Prop := ∀ p < n, p ∉ D → z.getD p 0 = l.getD p 0

/-- Two assignments agree off `D` exactly when their letter lists agree off `D`. -/
theorem agreeOff_iff_L {u : List (Fin S.types)} (D : List ℕ) (x w : Overlap.Assignment u) :
    AgreeOff D x w ↔ AgreeOffL u.length D (lettersOf x) (lettersOf w) := by
  unfold AgreeOff AgreeOffL
  constructor
  · intro h p hp hD
    rw [getD_lettersOf, getD_lettersOf]
    simp only [letterAt, hp, ↓reduceDIte]
    rw [h ⟨p, hp⟩ hD]
  · intro h i hD
    have := h i.val i.isLt hD
    rw [getD_lettersOf, getD_lettersOf] at this
    simp only [letterAt, i.isLt, ↓reduceDIte] at this
    exact Fin.ext this

/-- **The partial overlap of Lemma 15.23 on letter lists.** -/
def bpoL (cf : Fin m → List ℕ → ℂ) (raw : RawProductPair S m) (l : List ℕ) : ℂ := by
  classical
  exact ∑ z ∈ Factor.validLists raw.1,
    if AgreeOffL raw.1.length (positions raw.2.2) z l then gL cf raw z else 0

/-- The block partial overlap at an assignment is its list form at the letters. -/
theorem blockPartialOverlapC_eq_L (cf : Fin m → List ℕ → ℂ) (raw : RawProductPair S m)
    (w : Overlap.Assignment raw.1) : blockPartialOverlapC cf raw w = bpoL cf raw (lettersOf w) := by
  classical
  unfold blockPartialOverlapC bpoL
  simp only [agreeOff_iff_L, productValueC_eq_L, crossExponent_eq_L]
  exact sum_assignment_eq raw.1 fun z =>
    if AgreeOffL raw.1.length (positions raw.2.2) z (lettersOf w) then gL cf raw z else 0

/-- **The pairing of two partial overlaps along the window, on letter lists.** -/
def kpL (cf : Fin m → List ℕ → ℂ) (raw raw' : RawProductPair S m) (Y : List ℕ) (l l' : List ℕ) : ℂ := by
  classical
  exact ∑ z ∈ Factor.validLists raw.1, ∑ z' ∈ Factor.validLists raw'.1,
    if AgreeOffL raw.1.length Y z l ∧ AgreeOffL raw'.1.length Y z' l' ∧ ∀ p ∈ Y, z.getD p 0 = z'.getD p 0 then
      bpoL cf raw z * star (bpoL cf raw' z') else 0

/-- The kernel pair at two assignments is its list form at their letters. -/
theorem kernelPairC_eq_L (cf : Fin m → List ℕ → ℂ) (raw raw' : RawProductPair S m) (Y : List ℕ)
    (w : Overlap.Assignment raw.1) (w' : Overlap.Assignment raw'.1) :
    kernelPairC cf raw raw' Y w w' = kpL cf raw raw' Y (lettersOf w) (lettersOf w') := by
  classical
  unfold kernelPairC kpL
  simp only [agreeOff_iff_L, blockPartialOverlapC_eq_L, ← getD_lettersOf]
  rw [sum_assignment_eq raw.1 fun z => ∑ x' : Overlap.Assignment raw'.1,
    if AgreeOffL raw.1.length Y z (lettersOf w) ∧ AgreeOffL raw'.1.length Y (lettersOf x') (lettersOf w') ∧
      ∀ p ∈ Y, z.getD p 0 = (lettersOf x').getD p 0 then bpoL cf raw z * star (bpoL cf raw' (lettersOf x')) else 0]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact sum_assignment_eq raw'.1 fun z' =>
    if AgreeOffL raw.1.length Y z (lettersOf w) ∧ AgreeOffL raw'.1.length Y z' (lettersOf w') ∧
      ∀ p ∈ Y, z.getD p 0 = z'.getD p 0 then bpoL cf raw z * star (bpoL cf raw' z') else 0

/-- The fibre kernel is the sum over valid letter lists of the squared norms of the list form of the kernel pair. -/
theorem fibreKernelC_eq_L (cf : Fin m → List ℕ → ℂ) (raw raw' : RawProductPair S m) (Y : List ℕ) :
    fibreKernelC cf raw raw' Y = ∑ l ∈ Factor.validLists raw.1, ∑ l' ∈ Factor.validLists raw'.1,
      kpL cf raw raw' Y l l' * star (kpL cf raw raw' Y l l') := by
  unfold fibreKernelC
  simp only [kernelPairC_eq_L]
  rw [sum_assignment_eq raw.1 fun l => ∑ w' : Overlap.Assignment raw'.1,
    kpL cf raw raw' Y l (lettersOf w') * star (kpL cf raw raw' Y l (lettersOf w'))]
  exact Finset.sum_congr rfl fun l _ => sum_assignment_eq raw'.1 fun l' =>
    kpL cf raw raw' Y l l' * star (kpL cf raw raw' Y l l')

end Forms

end KernelLists

end SymPlGH.Evaluation.Odd.Record
