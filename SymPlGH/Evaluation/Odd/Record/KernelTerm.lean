module

public import SymPlGH.Evaluation.Odd.Record.KernelValid

/-!
# The terms of the overlap of the kernel test

See Section 15.

At a list of letters of the word of the kernel test, cut into the letters `x₁`, `x₂` of the two words and `x₃`, `x₄`
of their covered positions, the term of the overlap of `kernelRaw` is a constant sign times the product of four
summands of partial overlaps: the first pair at `x₁`, the second at the letters `x₄` covered, the window of `x₁` and
the other letters of `x₂`, the first at the letters `x₃` covered, the window of `x₂` and the other letters of `x₁`, and
the second pair at `x₂` (`kernel_term`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace KernelSign

open SymPlGH.Evaluation.Odd.Overlap Koszul
open scoped BigOperators

section Forms

variable (n : ℕ)

/-- The lower form below `n` depends only on the values of its arguments below `n`. -/
theorem lowForm_congr {a a' b b' : ℕ → ZMod 2} (ha : ∀ x < n, a x = a' x) (hb : ∀ x < n, b x = b' x) :
    lowForm n a b = lowForm n a' b' := by
  unfold lowForm
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [ha x (Finset.mem_range.mp hx), hb y (Finset.mem_range.mp hy)]

/-- **The low form of a function against a function supported on one side of it**, the mirror of
`lowForm_of_sides`. -/
theorem lowForm_of_sides' {t u : ℕ → ZMod 2} (hi : ℕ → Prop) [DecidablePred hi]
    (hside : ∀ x < n, ∀ y < n, t x ≠ 0 → u y ≠ 0 → (y < x ↔ ¬ hi y)) :
    lowForm n t u = tot n t * tot n (fun y => if hi y then 0 else u y) := by
  unfold lowForm tot
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hx' := Finset.mem_range.mp hx
  have hy' := Finset.mem_range.mp hy
  by_cases ht : t x = 0
  · simp [ht]
  by_cases hu : u y = 0
  · simp [hu]
  have := hside x hx' y hy' ht hu
  by_cases h : y < x
  · simp [h, this.mp h]
  · have hh : hi y := by
      by_contra hc
      exact h (this.mpr hc)
    simp [h, hh]

end Forms

section Rank

variable (q : ℕ → ZMod 2) (rk : ℕ → ℕ)

/-- The cross term is additive in concatenation of its first list. -/
theorem crossRk_append_left (l₁ l₂ l₃ : List ℕ) :
    crossRk q rk (l₁ ++ l₂) l₃ = crossRk q rk l₁ l₃ + crossRk q rk l₂ l₃ := by
  simp [crossRk, List.map_append, List.sum_append]

/-- The Koszul exponent in rank order of a concatenation of four lists is the sum of the four exponents and the six
pairwise cross terms. -/
theorem kzR_append4 (l₁ l₂ l₃ l₄ : List ℕ) :
    kzR (fun a b => rk a < rk b) q (l₁ ++ l₂ ++ l₃ ++ l₄) =
      kzR (fun a b => rk a < rk b) q l₁ + kzR (fun a b => rk a < rk b) q l₂ +
        kzR (fun a b => rk a < rk b) q l₃ + kzR (fun a b => rk a < rk b) q l₄ +
        (crossRk q rk l₁ l₂ + crossRk q rk l₁ l₃ + crossRk q rk l₁ l₄ + crossRk q rk l₂ l₃ +
          crossRk q rk l₂ l₄ + crossRk q rk l₃ l₄) := by
  rw [kzR_append, kzR_append, kzR_append, crossRk_append_left, crossRk_append_left, crossRk_append_left]
  ring

end Rank

end KernelSign

namespace KernelLists

open SymPlGH.Evaluation.Odd.Overlap Koszul KernelSign Twist Tests Doubling
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L' : ExactFieldPresentation} {S : SiteAlphabet}

/-! ### Parities of states -/

/-- The parities of the letters of a block whose sites are read at positions `ps` of the word sum to the sum of the
parities of the word at those positions. -/
theorem letterParities_block (w : List (Fin S.types)) (ℓ : List ℕ) :
    ∀ (ps : List ℕ) (ts : List (Fin S.types)), ps.map (fun p => w[p]?) = ts.map some →
      (letterParities S ts (ps.map fun p => ℓ.getD p 0)).sum = (ps.map (parL w ℓ)).sum
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, t :: ts, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hp, hps⟩ := h
    obtain ⟨lt, rfl⟩ : ∃ lt : p < w.length, w[p] = t := by
      rw [List.getElem?_eq_some_iff] at hp; exact ⟨hp.1, hp.2⟩
    have ih := letterParities_block w ℓ ps ts hps
    simp only [letterParities, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp [parL, lt]

/-- The letters of a valid letter list at the positions of a block form valid letters for the sites of the block. -/
theorem validLetters_block (w : List (Fin S.types)) {ℓ : List ℕ} (hℓ : ℓ ∈ Factor.validLists w) :
    ∀ (ps : List ℕ) (ts : List (Fin S.types)), ps.map (fun p => w[p]?) = ts.map some →
      ValidLetters ts (ps.map fun p => ℓ.getD p 0)
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, t :: ts, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hp, hps⟩ := h
    obtain ⟨lt, rfl⟩ : ∃ lt : p < w.length, w[p] = t := by
      rw [List.getElem?_eq_some_iff] at hp; exact ⟨hp.1, hp.2⟩
    have hm := (Factor.mem_validLists w ℓ).mp hℓ
    refine List.Forall₂.cons ?_ (validLetters_block w hℓ ps ts hps)
    show ℓ.getD p 0 < S.spin w[p]
    rw [List.getD_eq_getElem _ _ (by rw [hm.1]; exact lt)]
    exact hm.2 p (by rw [hm.1]; exact lt) lt

variable (sp : SpinorList L' S)

/-- The coordinates of a block list at a list of letters, without the Koszul sign. -/
def prodR (cf : Fin sp.size → List ℕ → ℂ) (bl : List (Block sp.size)) (z : List ℕ) : ℂ :=
  (bl.map fun β => cf β.1 (β.2.map fun p => z.getD p 0)).prod

/-- **The total parity of a state at a list of letters where its coordinate does not vanish** is the sum of the
degrees of its blocks. -/
theorem state_parity (cf : Fin sp.size → List ℕ → ℂ) (deg : Fin sp.size → ZMod 2)
    (hom : ∀ k ℓ, ValidLetters (sp.sites k) ℓ → cf k ℓ ≠ 0 → (letterParities S (sp.sites k) ℓ).sum = deg k)
    {u : List (Fin S.types)} {bl : List (Block sp.size)} (fit : BlocksFit sp u bl) {z : List ℕ}
    (hz : z ∈ Factor.validLists u) (hne : prodR sp cf bl z ≠ 0) :
    ((positions bl).map (parL u z)).sum = (bl.map fun β => deg β.1).sum := by
  rw [sum_positions]
  congr 1
  refine List.map_congr_left fun β hβ => ?_
  have hc : cf β.1 (β.2.map fun p => z.getD p 0) ≠ 0 := by
    intro h0
    apply hne
    unfold prodR
    exact List.prod_eq_zero (List.mem_map.mpr ⟨β, hβ, h0⟩)
  rw [← letterParities_block u z β.2 (sp.sites β.1) (fit.2 β hβ)]
  exact hom β.1 _ (validLetters_block u hz β.2 _ (fit.2 β hβ)) hc

/-- The coordinates of a block list placed without twist are those of the block list at the letters read through
the placement. -/
theorem placed_prod_untw (cf : Fin sp.size → List ℕ → ℂ) (f : ℕ → ℕ) {u : List (Fin S.types)}
    {bl : List (Block sp.size)} (fit : BlocksFit sp u bl) {Z z : List ℕ}
    (hZ : ∀ p ∈ positions bl, Z.getD (f p) 0 = z.getD p 0) :
    ((bl.map (placeBlock sp (fun _ => false) f)).map fun β =>
      twistCoeffC sp cf β.1 (β.2.map fun p => Z.getD p 0)).prod =
      prodR sp cf bl z := by
  rw [placed_prod sp cf _ f fit hZ]
  simp only [Bool.false_eq_true, ↓reduceIte, List.map_const', List.sum_replicate, smul_zero, sgnC_zero, one_mul,
    prodR]

/-- `placed_prod` with the coordinates of the block list written as `prodR`. -/
theorem placed_prod_tw (cf : Fin sp.size → List ℕ → ℂ) (τ : ℕ → Bool) (f : ℕ → ℕ) {u : List (Fin S.types)}
    {bl : List (Block sp.size)} (fit : BlocksFit sp u bl) {Z z : List ℕ}
    (hZ : ∀ p ∈ positions bl, Z.getD (f p) 0 = z.getD p 0) :
    ((bl.map (placeBlock sp τ f)).map fun β => twistCoeffC sp cf β.1 (β.2.map fun p => Z.getD p 0)).prod =
      sgn ℂ ((positions bl).map fun p => if τ p then parL u z p else 0).sum * prodR sp cf bl z :=
  placed_prod sp cf τ f fit hZ

/-- The list form of the product value is the Koszul sign of the block positions times the product of the block
readings. -/
theorem pvLC_prodR (cf : Fin sp.size → List ℕ → ℂ) (u : List (Fin S.types)) (bl : List (Block sp.size))
    (y : List ℕ) : pvLC cf u bl y = sgn ℂ (kz (parL u y) (positions bl)) * prodR sp cf bl y := rfl

/-! ### Parts of the letters by class -/

/-- The part of a parity function on the positions of one class. -/
def clsPart (c : ℕ → Fin 3) (k : Fin 3) (f : ℕ → ZMod 2) : ℕ → ZMod 2 := fun x => if c x = k then f x else 0

/-- The class-`k` part of `f` agrees with `f` at a position of class `k`. -/
theorem clsPart_pos {c : ℕ → Fin 3} {k : Fin 3} {f : ℕ → ZMod 2} {x : ℕ} (hc : c x = k) : clsPart c k f x = f x := by
  simp [clsPart, hc]

/-- The class-`k` part of `f` vanishes at a position of another class. -/
theorem clsPart_neg {c : ℕ → Fin 3} {k : Fin 3} {f : ℕ → ZMod 2} {x : ℕ} (hc : c x ≠ k) : clsPart c k f x = 0 := by
  simp [clsPart, hc]

/-- Every element of `Fin 3` is exactly one of `0`, `1`, `2`. -/
theorem fin3_cases' (k : Fin 3) :
    (k = 0 ∧ k ≠ 1 ∧ k ≠ 2) ∨ (k = 1 ∧ k ≠ 0 ∧ k ≠ 2) ∨ (k = 2 ∧ k ≠ 0 ∧ k ≠ 1) := by
  revert k
  decide

/-- A function is the sum of its three class parts. -/
theorem clsPart_split (c : ℕ → Fin 3) (f : ℕ → ZMod 2) (x : ℕ) :
    f x = clsPart c 0 f x + (clsPart c 2 f x + clsPart c 1 f x) := by
  unfold clsPart
  generalize c x = k
  fin_cases k <;> simp

/-- The copy index of the tree of the second word among the bras. -/
def cpB (c : ℕ → Fin 3) (x : ℕ) : ℕ := if c x = 0 then 1 else if c x = 1 then 0 else 3

/-- The copy index of the tree of the first word among the bras. -/
def cpA (c : ℕ → Fin 3) (x : ℕ) : ℕ := if c x = 0 then 2 else if c x = 1 then 3 else 0

section Copies

variable {c : ℕ → Fin 3} {n p : ℕ}

/-- The bra copy index of the second tree is `1` at a covered position. -/
theorem cpB_of_zero (hc : c p = 0) : cpB c p = 1 := by
  unfold cpB
  rw [ite_eq_left hc]

/-- The bra copy index of the second tree is `0` at a window position. -/
theorem cpB_of_one (hc : c p = 1) : cpB c p = 0 := by
  have h0 : c p ≠ 0 := by rw [hc]; decide
  unfold cpB
  rw [ite_eq_right h0, ite_eq_left hc]

/-- The bra copy index of the second tree is `3` at a position of class `2`. -/
theorem cpB_of_two (hc : c p = 2) : cpB c p = 3 := by
  have h0 : c p ≠ 0 := by rw [hc]; decide
  have h1 : c p ≠ 1 := by rw [hc]; decide
  unfold cpB
  rw [ite_eq_right h0, ite_eq_right h1]

/-- The bra copy index of the first tree is `2` at a covered position. -/
theorem cpA_of_zero (hc : c p = 0) : cpA c p = 2 := by
  unfold cpA
  rw [ite_eq_left hc]

/-- The bra copy index of the first tree is `3` at a window position. -/
theorem cpA_of_one (hc : c p = 1) : cpA c p = 3 := by
  have h0 : c p ≠ 0 := by rw [hc]; decide
  unfold cpA
  rw [ite_eq_right h0, ite_eq_left hc]

/-- The bra copy index of the first tree is `0` at a position of class `2`. -/
theorem cpA_of_two (hc : c p = 2) : cpA c p = 0 := by
  have h0 : c p ≠ 0 := by rw [hc]; decide
  have h1 : c p ≠ 1 := by rw [hc]; decide
  unfold cpA
  rw [ite_eq_right h0, ite_eq_right h1]

/-- The bra copy index of the second tree is below `4`. -/
theorem cpB_lt (x : ℕ) : cpB c x < 4 := by
  unfold cpB
  split_ifs <;> omega

/-- The bra copy index of the first tree is below `4`. -/
theorem cpA_lt (x : ℕ) : cpA c x < 4 := by
  unfold cpA
  split_ifs <;> omega

/-- The rank of the bra position of the second tree at `p < n` is `4 p` plus its copy index. -/
theorem kRank_braB (hp : p < n) : kRank c n (kBraB c n p) = 4 * p + cpB c p := by
  rcases fin3_cases (c p) with hc | hc | hc
  · rw [kBraB_of_zero hc, kRank_R4 hp hc, cpB_of_zero hc]
  · rw [kBraB_of_one hc, kRank_id hp, cpB_of_one hc]
    rfl
  · rw [kBraB_of_two hc, kRank_R2 hp, cpB_of_two hc]

/-- The rank of the bra position of the first tree at `p < n` is `4 p` plus its copy index. -/
theorem kRank_braA (hp : p < n) : kRank c n (kBraA c n p) = 4 * p + cpA c p := by
  rcases fin3_cases (c p) with hc | hc | hc
  · rw [kBraA_of_zero hc, kRank_R3 hp hc, cpA_of_zero hc]
  · rw [kBraA_of_one hc, kRank_R2 hp, cpA_of_one hc]
  · rw [kBraA_of_two hc, kRank_id hp, cpA_of_two hc]
    rfl

end Copies

/-! ### Placed lists in the rank of the kernel test -/

/-- **A list placed in a rank**: its positions are distinct and below `n`, the rank of the image of a position `x` is
`4 x` plus a copy index below `4`, the parity function of the placed state read on the positions below `n` is `a`, and
the parities of the word at the images are `q'`. -/
structure Placed (q : ℕ → ZMod 2) (rk : ℕ → ℕ) (n : ℕ) (l : List ℕ) (f cp : ℕ → ℕ) (a q' : ℕ → ZMod 2) : Prop where
  nd : l.Nodup
  lt : ∀ x ∈ l, x < n
  rank : ∀ x ∈ l, rk (f x) = 4 * x + cp x
  cp_lt : ∀ x ∈ l, cp x < 4
  part : ∀ x < n, (if x ∈ l then q (f x) else 0) = a x
  par : ∀ x ∈ l, q (f x) = q' x

namespace Placed

variable {q : ℕ → ZMod 2} {rk : ℕ → ℕ} {n : ℕ} {l l₂ : List ℕ} {f cp f₂ cp₂ : ℕ → ℕ} {a q' a₂ q₂ : ℕ → ZMod 2}

/-- The Koszul exponent in rank order of a placed list is the Koszul exponent of its parities. -/
theorem kzR_eq (P : Placed q rk n l f cp a q') : kzR (fun a b => rk a < rk b) q (l.map f) = kz q' l :=
  kzR_placed q rk f cp q' P.rank P.cp_lt P.par

/-- The cross term of two placed lists is the lower form of their parity functions plus the diagonal term `d`. -/
theorem cross_eq (P : Placed q rk n l f cp a q') (P₂ : Placed q rk n l₂ f₂ cp₂ a₂ q₂) {d : ZMod 2}
    (hd : (∑ x ∈ Finset.range n, if x ∈ l ∧ x ∈ l₂ ∧ cp₂ x < cp x then q (f x) * q (f₂ x) else 0) = d) :
    crossRk q rk (l.map f) (l₂.map f₂) = lowForm n a a₂ + d := by
  rw [crossRk_placed q rk n f f₂ cp cp₂ P.nd P₂.nd P.lt P₂.lt P.rank P₂.rank P.cp_lt P₂.cp_lt, hd,
    lowForm_congr n P.part P₂.part]

/-- The cross term of two placed lists whose common positions are never in the wrong copy order is the lower form of
their parity functions. -/
theorem cross_eq_zero (P : Placed q rk n l f cp a q') (P₂ : Placed q rk n l₂ f₂ cp₂ a₂ q₂)
    (h : ∀ x ∈ l, x ∈ l₂ → ¬ cp₂ x < cp x) : crossRk q rk (l.map f) (l₂.map f₂) = lowForm n a a₂ := by
  rw [P.cross_eq P₂ (d := 0) (Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr fun hc =>
    absurd hc.2.2 (h x hc.1 hc.2.1)), add_zero]

/-- The total parity of the letters of a placed list is the total of its parity function. -/
theorem sum_eq_tot (P : Placed q rk n l f cp a q') : (l.map q').sum = tot n a := by
  rw [list_sum_eq_sum_range n P.nd P.lt]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← P.part x (Finset.mem_range.mp hx)]
  by_cases hm : x ∈ l
  · rw [ite_eq_left hm, ite_eq_left hm, P.par x hm]
  · rw [ite_eq_right hm, ite_eq_right hm]

end Placed

/-- The degree of a block list: the sum of the degrees of the spinors of its blocks. -/
def blDeg {m : ℕ} (deg : Fin m → ZMod 2) (bl : List (Block m)) : ZMod 2 := (bl.map fun β => deg β.1).sum

/-- **The constant of the kernel test** from the degrees of the caps and of the trees of the two words. -/
def kernelConst (dCa dCb dTa dTb : ZMod 2) : ZMod 2 :=
  (dCa + dCb) * (dTa + dCa + dTb + dCb) + (dTa + dCa) * (dTb + dCb)

/-! ### The letters of the kernel test -/

variable {sp} {raw raw' : RawProductPair S sp.size} {Y : List ℕ}

namespace KernelHyp

set_option quotPrecheck false in
local notation "N" => raw.1.length
set_option quotPrecheck false in
local notation "C" => kcls (positions raw.2.2) Y
set_option quotPrecheck false in
local notation "M" => (idxK (kcls (positions raw.2.2) Y) raw.1.length 0).length
set_option quotPrecheck false in
local notation "W" => kernelWord (kcls (positions raw.2.2) Y) raw.1 raw'.1

variable {x₁ x₂ x₃ x₄ : List ℕ}

set_option quotPrecheck false in
local notation "ZL" => x₁ ++ x₂ ++ x₃ ++ x₄
set_option quotPrecheck false in
local notation "XB" => mrgL (kcls (positions raw.2.2) Y) raw.1.length
  ![x₄, selL (kcls (positions raw.2.2) Y) raw.1.length 1 x₁, selL (kcls (positions raw.2.2) Y) raw.1.length 2 x₂]
set_option quotPrecheck false in
local notation "XT" => mrgL (kcls (positions raw.2.2) Y) raw.1.length
  ![x₃, selL (kcls (positions raw.2.2) Y) raw.1.length 1 x₂, selL (kcls (positions raw.2.2) Y) raw.1.length 2 x₁]

/-- The bottom merged letters at a covered position are the letter of `x₄` at its rank. -/
theorem getD_xB_zero {p : ℕ} (hp : p < N) (hc : C p = 0) : (XB).getD p 0 = x₄.getD (rankK C N p) 0 := by
  rw [getD_mrgL _ hp, hc]
  rfl

/-- The bottom merged letters at a window position are the letter of `x₁` there. -/
theorem getD_xB_one {p : ℕ} (hp : p < N) (hc : C p = 1) : (XB).getD p 0 = x₁.getD p 0 := by
  rw [getD_mrgL _ hp, hc]
  exact getD_selL_rankK x₁ hp hc

/-- The bottom merged letters at a position of class `2` are the letter of `x₂` there. -/
theorem getD_xB_two {p : ℕ} (hp : p < N) (hc : C p = 2) : (XB).getD p 0 = x₂.getD p 0 := by
  rw [getD_mrgL _ hp, hc]
  exact getD_selL_rankK x₂ hp hc

/-- The top merged letters at a covered position are the letter of `x₃` at its rank. -/
theorem getD_xT_zero {p : ℕ} (hp : p < N) (hc : C p = 0) : (XT).getD p 0 = x₃.getD (rankK C N p) 0 := by
  rw [getD_mrgL _ hp, hc]
  rfl

/-- The top merged letters at a window position are the letter of `x₂` there. -/
theorem getD_xT_one {p : ℕ} (hp : p < N) (hc : C p = 1) : (XT).getD p 0 = x₂.getD p 0 := by
  rw [getD_mrgL _ hp, hc]
  exact getD_selL_rankK x₂ hp hc

/-- The top merged letters at a position of class `2` are the letter of `x₁` there. -/
theorem getD_xT_two {p : ℕ} (hp : p < N) (hc : C p = 2) : (XT).getD p 0 = x₁.getD p 0 := by
  rw [getD_mrgL _ hp, hc]
  exact getD_selL_rankK x₁ hp hc

/-- At a position of class `2`, the parity of the bottom merged letters in the second word is that of `x₂`. -/
theorem pB_two {p : ℕ} (hp : p < N) (hc : C p = 2) : parL raw'.1 XB p = parL raw'.1 x₂ p :=
  parL_transfer (f := id) rfl (getD_xB_two hp hc)

/-- At a position of class `2`, the parity of the top merged letters in the first word is that of `x₁`. -/
theorem pT_two {p : ℕ} (hp : p < N) (hc : C p = 2) : parL raw.1 XT p = parL raw.1 x₁ p :=
  parL_transfer (f := id) rfl (getD_xT_two hp hc)

/-- The letters at the placements of the eight states. -/
theorem z_R3 (h₁ : x₁.length = N) (h₂ : x₂.length = N) (h₃ : x₃.length = M) {p : ℕ} (hp : p < N)
    (hc : C p = 0) : (ZL).getD (kR3 C N p) 0 = (XT).getD p 0 := by
  rw [getD_kernelLetters₃ h₁ h₂ (by rw [h₃]; exact rankK_lt_M hp hc), getD_xT_zero hp hc]

/-- The kernel letters at the fourth-copy position of a covered position are the bottom merged letters there. -/
theorem z_R4 (h₁ : x₁.length = N) (h₂ : x₂.length = N) (h₃ : x₃.length = M) {p : ℕ} (hp : p < N)
    (hc : C p = 0) : (ZL).getD (kR4 C N p) 0 = (XB).getD p 0 := by
  rw [getD_kernelLetters₄ h₁ h₂ h₃, getD_xB_zero hp hc]

/-- The kernel letters at the bra position of the second tree are the bottom merged letters. -/
theorem z_braB (h₁ : x₁.length = N) (h₂ : x₂.length = N) (h₃ : x₃.length = M) {p : ℕ} (hp : p < N) :
    (ZL).getD (kBraB C N p) 0 = (XB).getD p 0 := by
  rcases fin3_cases (C p) with hc | hc | hc
  · rw [kBraB_of_zero hc]; exact z_R4 h₁ h₂ h₃ hp hc
  · rw [kBraB_of_one hc, getD_kernelLetters₁ h₁ h₂ hp, getD_xB_one hp hc]
  · rw [kBraB_of_two hc, getD_kernelLetters₂ h₁ h₂ hp, getD_xB_two hp hc]

/-- The kernel letters at the bra position of the first tree are the top merged letters. -/
theorem z_braA (h₁ : x₁.length = N) (h₂ : x₂.length = N) (h₃ : x₃.length = M) {p : ℕ} (hp : p < N) :
    (ZL).getD (kBraA C N p) 0 = (XT).getD p 0 := by
  rcases fin3_cases (C p) with hc | hc | hc
  · rw [kBraA_of_zero hc]; exact z_R3 h₁ h₂ h₃ hp hc
  · rw [kBraA_of_one hc, getD_kernelLetters₂ h₁ h₂ hp, getD_xT_one hp hc]
  · rw [kBraA_of_two hc, getD_kernelLetters₁ h₁ h₂ hp, getD_xT_two hp hc]

variable (h : KernelHyp sp raw raw' Y)
include h

/-- At a window position, the parity of the bottom merged letters in the second word is the parity of `x₁` in the
first word. -/
theorem pB_one {p : ℕ} (hp : p < N) (hc : C p = 1) : parL raw'.1 XB p = parL raw.1 x₁ p :=
  parL_transfer (f := id) (h.win_type hc) (getD_xB_one hp hc)

/-- At a window position, the parity of the top merged letters in the first word is the parity of `x₂` in the second
word. -/
theorem pT_one {p : ℕ} (hp : p < N) (hc : C p = 1) : parL raw.1 XT p = parL raw'.1 x₂ p :=
  parL_transfer (f := id) (h.win_type hc).symm (getD_xT_one hp hc)

/-! #### The parities of the word at the placements -/

/-- The parity of the kernel word at a position `p < N` of the first copy is the parity of `x₁`. -/
theorem q_id (h₁ : x₁.length = N) (h₂ : x₂.length = N) {p : ℕ} (hp : p < N) :
    parL W ZL p = parL raw.1 x₁ p :=
  parL_transfer (f := id) (h.ty_id hp) (getD_kernelLetters₁ h₁ h₂ hp)

/-- The parity of the kernel word at the second-copy position of `p` is the parity of `x₂` in the second word. -/
theorem q_R2 (h₁ : x₁.length = N) (h₂ : x₂.length = N) {p : ℕ} (hp : p < N) :
    parL W ZL (kR2 N p) = parL raw'.1 x₂ p :=
  parL_transfer (h.ty_R2 hp) (getD_kernelLetters₂ h₁ h₂ hp)

/-- The parity of the kernel word at the third-copy position of a covered `p` is the parity of the top merged letters.
-/
theorem q_R3 (h₁ : x₁.length = N) (h₂ : x₂.length = N) (h₃ : x₃.length = M) {p : ℕ} (hp : p < N)
    (hc : C p = 0) : parL W ZL (kR3 C N p) = parL raw.1 XT p :=
  parL_transfer (h.ty_R3 hp hc) (z_R3 h₁ h₂ h₃ hp hc)

/-- The parity of the kernel word at the fourth-copy position of a covered `p` is the parity of the bottom merged
letters. -/
theorem q_R4 (h₁ : x₁.length = N) (h₂ : x₂.length = N) (h₃ : x₃.length = M) {p : ℕ} (hp : p < N)
    (hc : C p = 0) : parL W ZL (kR4 C N p) = parL raw'.1 XB p :=
  parL_transfer (h.ty_R4 hp hc) (z_R4 h₁ h₂ h₃ hp hc)

/-- The parity of the kernel word at the bra position of the second tree is the parity of the bottom merged letters.
-/
theorem q_braB (h₁ : x₁.length = N) (h₂ : x₂.length = N) (h₃ : x₃.length = M) {p : ℕ} (hp : p < N) :
    parL W ZL (kBraB C N p) = parL raw'.1 XB p :=
  parL_transfer (h.ty_braB hp) (z_braB h₁ h₂ h₃ hp)

/-- The parity of the kernel word at the bra position of the first tree is the parity of the top merged letters. -/
theorem q_braA (h₁ : x₁.length = N) (h₂ : x₂.length = N) (h₃ : x₃.length = M) {p : ℕ} (hp : p < N) :
    parL W ZL (kBraA C N p) = parL raw.1 XT p :=
  parL_transfer (h.ty_braA hp) (z_braA h₁ h₂ h₃ hp)

/-! #### The parity functions of the eight placed states by class -/

/-- The parity of the bottom merged letters splits by class into its covered part, the class-`2` part of `x₂` and the
window part of `x₁`. -/
theorem atom_b {p : ℕ} (hp : p < N) :
    parL raw'.1 XB p =
      (clsPart C 0 (parL raw'.1 XB) + (clsPart C 2 (parL raw'.1 x₂) + clsPart C 1 (parL raw.1 x₁))) p := by
  simp only [Pi.add_apply]
  rcases fin3_cases' (C p) with ⟨hc, h1, h2⟩ | ⟨hc, h0, h2⟩ | ⟨hc, h0, h1⟩
  · rw [clsPart_pos hc, clsPart_neg h2, clsPart_neg h1, add_zero, add_zero]
  · rw [clsPart_neg h0, clsPart_neg h2, clsPart_pos hc, zero_add, zero_add, h.pB_one hp hc]
  · rw [clsPart_neg h0, clsPart_pos hc, clsPart_neg h1, zero_add, add_zero, pB_two hp hc]

/-- The parity of the top merged letters splits by class into its covered part, the class-`2` part of `x₁` and the
window part of `x₂`. -/
theorem atomT {p : ℕ} (hp : p < N) :
    parL raw.1 XT p =
      (clsPart C 0 (parL raw.1 XT) + (clsPart C 2 (parL raw.1 x₁) + clsPart C 1 (parL raw'.1 x₂))) p := by
  simp only [Pi.add_apply]
  rcases fin3_cases' (C p) with ⟨hc, h1, h2⟩ | ⟨hc, h0, h2⟩ | ⟨hc, h0, h1⟩
  · rw [clsPart_pos hc, clsPart_neg h2, clsPart_neg h1, add_zero, add_zero]
  · rw [clsPart_neg h0, clsPart_neg h2, clsPart_pos hc, zero_add, zero_add, h.pT_one hp hc]
  · rw [clsPart_neg h0, clsPart_pos hc, clsPart_neg h1, zero_add, add_zero, pT_two hp hc]

/-! #### The eight placed states -/

/-- The tree blocks of the first pair are placed in the first copy, with the parities of `x₁`. -/
theorem part_ta (h₁ : x₁.length = N) (h₂ : x₂.length = N) :
    Placed (parL W ZL) (kRank C N) N (positions raw.2.1) id (fun _ => 0)
    (clsPart C 0 (parL raw.1 x₁) + (clsPart C 2 (parL raw.1 x₁) + clsPart C 1 (parL raw.1 x₁))) (parL raw.1 x₁) where
  nd := h.coverT.1.1
  lt := fun x hx => h.posTa_iff.mp hx
  rank := fun x hx => kRank_id (h.posTa_iff.mp hx)
  cp_lt := fun _ _ => by omega
  part := fun x hx => by
    rw [ite_eq_left (h.posTa_iff.mpr hx), Pi.add_apply, Pi.add_apply, ← clsPart_split]
    exact h.q_id h₁ h₂ hx
  par := fun x hx => h.q_id h₁ h₂ (h.posTa_iff.mp hx)

/-- The cap blocks of the second pair are placed in the fourth copy, with the covered parities of the bottom merged
letters. -/
theorem part_cb (h₁ : x₁.length = N) (h₂ : x₂.length = N) (h₃ : x₃.length = M) :
    Placed (parL W ZL) (kRank C N) N (positions raw'.2.2) (kR4 C N) (fun _ => 1)
    (clsPart C 0 (parL raw'.1 XB)) (parL raw'.1 XB) where
  nd := h.fitC'.1
  lt := fun x hx => (h.posCb_iff.mp hx).1
  rank := fun x hx => kRank_R4 (h.posCb_iff.mp hx).1 (h.posCb_iff.mp hx).2
  cp_lt := fun _ _ => by omega
  part := fun x hx => by
    by_cases hm : x ∈ positions raw'.2.2
    · rw [ite_eq_left hm, clsPart_pos (h.posCb_iff.mp hm).2]
      exact h.q_R4 h₁ h₂ h₃ hx (h.posCb_iff.mp hm).2
    · have hn : C x ≠ 0 := fun hc => hm (h.posCb_iff.mpr ⟨hx, hc⟩)
      rw [ite_eq_right hm, clsPart_neg hn]
  par := fun x hx => h.q_R4 h₁ h₂ h₃ (h.posCb_iff.mp hx).1 (h.posCb_iff.mp hx).2

/-- The cap blocks of the first pair are placed in the third copy, with the covered parities of the top merged
letters. -/
theorem part_ca (h₁ : x₁.length = N) (h₂ : x₂.length = N) (h₃ : x₃.length = M) :
    Placed (parL W ZL) (kRank C N) N (positions raw.2.2) (kR3 C N) (fun _ => 2)
    (clsPart C 0 (parL raw.1 XT)) (parL raw.1 XT) where
  nd := h.fitC.1
  lt := fun x hx => (h.posCa_iff.mp hx).1
  rank := fun x hx => kRank_R3 (h.posCa_iff.mp hx).1 (h.posCa_iff.mp hx).2
  cp_lt := fun _ _ => by omega
  part := fun x hx => by
    by_cases hm : x ∈ positions raw.2.2
    · rw [ite_eq_left hm, clsPart_pos (h.posCa_iff.mp hm).2]
      exact h.q_R3 h₁ h₂ h₃ hx (h.posCa_iff.mp hm).2
    · have hn : C x ≠ 0 := fun hc => hm (h.posCa_iff.mpr ⟨hx, hc⟩)
      rw [ite_eq_right hm, clsPart_neg hn]
  par := fun x hx => h.q_R3 h₁ h₂ h₃ (h.posCa_iff.mp hx).1 (h.posCa_iff.mp hx).2

/-- The tree blocks of the second pair are placed in the second copy, with the parities of `x₂`. -/
theorem part_tb (h₁ : x₁.length = N) (h₂ : x₂.length = N) :
    Placed (parL W ZL) (kRank C N) N (positions raw'.2.1) (kR2 N) (fun _ => 3)
    (clsPart C 0 (parL raw'.1 x₂) + (clsPart C 2 (parL raw'.1 x₂) + clsPart C 1 (parL raw'.1 x₂)))
    (parL raw'.1 x₂) where
  nd := h.coverT'.1.1
  lt := fun x hx => h.posTb_iff.mp hx
  rank := fun x hx => kRank_R2 (h.posTb_iff.mp hx)
  cp_lt := fun _ _ => by omega
  part := fun x hx => by
    rw [ite_eq_left (h.posTb_iff.mpr hx), Pi.add_apply, Pi.add_apply, ← clsPart_split]
    exact h.q_R2 h₁ h₂ hx
  par := fun x hx => h.q_R2 h₁ h₂ (h.posTb_iff.mp hx)

/-- Among the bras, the cap blocks of the first pair are placed in the first copy, with the covered parities of `x₁`.
-/
theorem part_ca' (h₁ : x₁.length = N) (h₂ : x₂.length = N) :
    Placed (parL W ZL) (kRank C N) N (positions raw.2.2) id (fun _ => 0)
    (clsPart C 0 (parL raw.1 x₁)) (parL raw.1 x₁) where
  nd := h.fitC.1
  lt := fun x hx => (h.posCa_iff.mp hx).1
  rank := fun x hx => kRank_id (h.posCa_iff.mp hx).1
  cp_lt := fun _ _ => by omega
  part := fun x hx => by
    by_cases hm : x ∈ positions raw.2.2
    · rw [ite_eq_left hm, clsPart_pos (h.posCa_iff.mp hm).2]
      exact h.q_id h₁ h₂ hx
    · have hn : C x ≠ 0 := fun hc => hm (h.posCa_iff.mpr ⟨hx, hc⟩)
      rw [ite_eq_right hm, clsPart_neg hn]
  par := fun x hx => h.q_id h₁ h₂ (h.posCa_iff.mp hx).1

/-- Among the bras, the tree blocks of the second pair are placed at the bra positions of the second tree, with the
parities of the bottom merged letters. -/
theorem part_tb' (h₁ : x₁.length = N) (h₂ : x₂.length = N) (h₃ : x₃.length = M) :
    Placed (parL W ZL) (kRank C N) N (positions raw'.2.1) (kBraB C N) (cpB C)
    (clsPart C 0 (parL raw'.1 XB) + (clsPart C 2 (parL raw'.1 x₂) + clsPart C 1 (parL raw.1 x₁)))
    (parL raw'.1 XB) where
  nd := h.coverT'.1.1
  lt := fun x hx => h.posTb_iff.mp hx
  rank := fun x hx => kRank_braB (h.posTb_iff.mp hx)
  cp_lt := fun x _ => cpB_lt x
  part := fun x hx => by
    rw [ite_eq_left (h.posTb_iff.mpr hx), h.q_braB h₁ h₂ h₃ hx]
    exact h.atom_b hx
  par := fun x hx => h.q_braB h₁ h₂ h₃ (h.posTb_iff.mp hx)

/-- Among the bras, the tree blocks of the first pair are placed at the bra positions of the first tree, with the
parities of the top merged letters. -/
theorem part_ta' (h₁ : x₁.length = N) (h₂ : x₂.length = N) (h₃ : x₃.length = M) :
    Placed (parL W ZL) (kRank C N) N (positions raw.2.1) (kBraA C N) (cpA C)
    (clsPart C 0 (parL raw.1 XT) + (clsPart C 2 (parL raw.1 x₁) + clsPart C 1 (parL raw'.1 x₂)))
    (parL raw.1 XT) where
  nd := h.coverT.1.1
  lt := fun x hx => h.posTa_iff.mp hx
  rank := fun x hx => kRank_braA (h.posTa_iff.mp hx)
  cp_lt := fun x _ => cpA_lt x
  part := fun x hx => by
    rw [ite_eq_left (h.posTa_iff.mpr hx), h.q_braA h₁ h₂ h₃ hx]
    exact h.atomT hx
  par := fun x hx => h.q_braA h₁ h₂ h₃ (h.posTa_iff.mp hx)

/-- Among the bras, the cap blocks of the second pair are placed in the second copy, with the covered parities of
`x₂`. -/
theorem part_cb' (h₁ : x₁.length = N) (h₂ : x₂.length = N) :
    Placed (parL W ZL) (kRank C N) N (positions raw'.2.2) (kR2 N) (fun _ => 3)
    (clsPart C 0 (parL raw'.1 x₂)) (parL raw'.1 x₂) where
  nd := h.fitC'.1
  lt := fun x hx => (h.posCb_iff.mp hx).1
  rank := fun x hx => kRank_R2 (h.posCb_iff.mp hx).1
  cp_lt := fun _ _ => by omega
  part := fun x hx => by
    by_cases hm : x ∈ positions raw'.2.2
    · rw [ite_eq_left hm, clsPart_pos (h.posCb_iff.mp hm).2]
      exact h.q_R2 h₁ h₂ hx
    · have hn : C x ≠ 0 := fun hc => hm (h.posCb_iff.mpr ⟨hx, hc⟩)
      rw [ite_eq_right hm, clsPart_neg hn]
  par := fun x hx => h.q_R2 h₁ h₂ (h.posCb_iff.mp hx).1

/-! #### The twist, the diagonal term and the cross exponents of the partial overlaps -/

/-- The twist of the tree blocks of the second pair at the window positions is the total window parity of `x₁`. -/
theorem twist_eq :
    ((positions raw'.2.1).map fun p => if decide (C p = 1) = true then parL raw'.1 XB p else 0).sum =
      tot N (clsPart C 1 (parL raw.1 x₁)) := by
  rw [list_sum_eq_sum_range N h.coverT'.1.1 fun x hx => h.posTb_iff.mp hx]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.mp hx
  rw [ite_eq_left (h.posTb_iff.mpr hx')]
  rcases fin3_cases' (C x) with ⟨-, h1, -⟩ | ⟨hc, -, -⟩ | ⟨-, -, h1⟩
  · rw [clsPart_neg h1]
    simp [h1]
  · rw [clsPart_pos hc, h.pB_one hx' hc]
    simp [hc]
  · rw [clsPart_neg h1]
    simp [h1]

/-- The diagonal term between the two bra trees is the dot form of the class-`2` parities of `x₂` and `x₁`. -/
theorem diag_eq (h₁ : x₁.length = N) (h₂ : x₂.length = N) (h₃ : x₃.length = M) :
    (∑ x ∈ Finset.range N, if x ∈ positions raw'.2.1 ∧ x ∈ positions raw.2.1 ∧ cpA C x < cpB C x then
      parL W ZL (kBraB C N x) * parL W ZL (kBraA C N x) else 0) =
      dot N (clsPart C 2 (parL raw'.1 x₂)) (clsPart C 2 (parL raw.1 x₁)) := by
  unfold dot
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.mp hx
  rcases fin3_cases' (C x) with ⟨hc, -, h2⟩ | ⟨hc, -, h2⟩ | ⟨hc, -, -⟩
  · have hn : ¬ cpA C x < cpB C x := by rw [cpA_of_zero hc, cpB_of_zero hc]; omega
    rw [clsPart_neg h2, zero_mul]
    exact ite_eq_right_iff.mpr fun hh => absurd hh.2.2 hn
  · have hn : ¬ cpA C x < cpB C x := by rw [cpA_of_one hc, cpB_of_one hc]; omega
    rw [clsPart_neg h2, zero_mul]
    exact ite_eq_right_iff.mpr fun hh => absurd hh.2.2 hn
  · have hcond : x ∈ positions raw'.2.1 ∧ x ∈ positions raw.2.1 ∧ cpA C x < cpB C x :=
      ⟨h.posTb_iff.mpr hx', h.posTa_iff.mpr hx', by rw [cpA_of_two hc, cpB_of_two hc]; omega⟩
    rw [ite_eq_left hcond, clsPart_pos hc, clsPart_pos hc, h.q_braB h₁ h₂ h₃ hx', h.q_braA h₁ h₂ h₃ hx',
      pB_two hx' hc, pT_two hx' hc]

omit h in
/-- The cross exponent of a partial overlap whose caps cover the positions of class `0`. -/
theorem crossL_cls {u : List (Fin S.types)} (hu : u.length = N) {cov : List ℕ} (hcov : ∀ x, x ∈ cov ↔ C x = 0)
    (z : List ℕ) {b : ℕ → ZMod 2} (hb : ∀ x < N, (clsPart C 2 (parL u z) + clsPart C 1 (parL u z)) x = b x) :
    crossL u cov z = lowForm N (clsPart C 0 (parL u z)) b := by
  unfold crossL
  rw [hu]
  refine lowForm_congr N (fun x _ => ?_) (fun x hx => ?_)
  · rcases fin3_cases' (C x) with ⟨h0, -, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩
    · rw [ite_eq_left ((hcov x).mpr h0), clsPart_pos h0]
    · have hm : x ∉ cov := fun hm => h0 ((hcov x).mp hm)
      rw [ite_eq_right hm, clsPart_neg h0]
    · have hm : x ∉ cov := fun hm => h0 ((hcov x).mp hm)
      rw [ite_eq_right hm, clsPart_neg h0]
  · rw [← hb x hx, Pi.add_apply]
    rcases fin3_cases' (C x) with ⟨h0, h1, h2⟩ | ⟨h1, h0, h2⟩ | ⟨h2, h0, h1⟩
    · rw [ite_eq_left ((hcov x).mpr h0), clsPart_neg h2, clsPart_neg h1, add_zero]
    · have hm : x ∉ cov := fun hm => h0 ((hcov x).mp hm)
      rw [ite_eq_right hm, clsPart_neg h2, clsPart_pos h1, zero_add]
    · have hm : x ∉ cov := fun hm => h0 ((hcov x).mp hm)
      rw [ite_eq_right hm, clsPart_pos h2, clsPart_neg h1, add_zero]

/-- The two words have the same sites at the window positions. -/
theorem selW_one : selW C N 1 raw'.1 = selW C N 1 raw.1 := by
  unfold selW
  refine List.filterMap_congr rfl fun p hp => ?_
  have hp' := mem_idxK.mp hp
  exact h.win_type hp'.2

/-- The bottom merged letters form a valid letter list of the second word. -/
theorem xB_mem (hx₁ : x₁ ∈ Factor.validLists raw.1) (hx₂ : x₂ ∈ Factor.validLists raw'.1)
    (hx₄ : x₄ ∈ Factor.validLists (selW C N 0 raw'.1)) : XB ∈ Factor.validLists raw'.1 :=
  mrgL_mem h.len fun k => by
    fin_cases k
    · exact hx₄
    · show selL C N 1 x₁ ∈ Factor.validLists (selW C N 1 raw'.1)
      rw [h.selW_one]
      exact selL_mem rfl hx₁ 1
    · exact selL_mem h.len hx₂ 2

/-- The top merged letters form a valid letter list of the first word. -/
theorem xT_mem (hx₁ : x₁ ∈ Factor.validLists raw.1) (hx₂ : x₂ ∈ Factor.validLists raw'.1)
    (hx₃ : x₃ ∈ Factor.validLists (selW C N 0 raw.1)) : XT ∈ Factor.validLists raw.1 :=
  mrgL_mem rfl fun k => by
    fin_cases k
    · exact hx₃
    · show selL C N 1 x₂ ∈ Factor.validLists (selW C N 1 raw.1)
      rw [← h.selW_one]
      exact selL_mem h.len hx₂ 1
    · exact selL_mem rfl hx₁ 2

/-! #### The exponent of the overlap of the kernel test -/

/-- **The Koszul exponent of the kernel test** (Theorem 15.22): on the support, the exponents of the
bras and the kets of
the overlap and the bit of the twist add up to the exponents of the four partial overlaps and the constant of the
degrees. -/
theorem kernel_exponent (cf : Fin sp.size → List ℕ → ℂ) (deg : Fin sp.size → ZMod 2)
    (hom : ∀ k ℓ, ValidLetters (sp.sites k) ℓ → cf k ℓ ≠ 0 → (letterParities S (sp.sites k) ℓ).sum = deg k)
    (hx₁ : x₁ ∈ Factor.validLists raw.1) (hx₂ : x₂ ∈ Factor.validLists raw'.1)
    (hx₃ : x₃ ∈ Factor.validLists (selW C N 0 raw.1)) (hx₄ : x₄ ∈ Factor.validLists (selW C N 0 raw'.1))
    (n₁ : prodR sp cf raw.2.1 x₁ ≠ 0) (n₂ : prodR sp cf raw.2.2 x₁ ≠ 0)
    (n₃ : prodR sp cf raw'.2.2 XB ≠ 0) (n₅ : prodR sp cf raw.2.2 XT ≠ 0) (n₆ : prodR sp cf raw.2.1 XT ≠ 0)
    (n₇ : prodR sp cf raw'.2.1 x₂ ≠ 0) (n₈ : prodR sp cf raw'.2.2 x₂ ≠ 0) :
    kz (parL W ZL) (positions (kernelRaw sp C raw raw').2.2) + tot N (clsPart C 1 (parL raw.1 x₁)) +
        kz (parL W ZL) (positions (kernelRaw sp C raw raw').2.1) =
      kernelConst (blDeg deg raw.2.2) (blDeg deg raw'.2.2) (blDeg deg raw.2.1) (blDeg deg raw'.2.1) +
        (crossL raw.1 (positions raw.2.2) x₁ + kz (parL raw.1 x₁) (positions raw.2.2) +
          kz (parL raw.1 x₁) (positions raw.2.1)) +
        (crossL raw'.1 (positions raw'.2.2) XB + kz (parL raw'.1 XB) (positions raw'.2.2) +
          kz (parL raw'.1 XB) (positions raw'.2.1)) +
        (crossL raw.1 (positions raw.2.2) XT + kz (parL raw.1 XT) (positions raw.2.2) +
          kz (parL raw.1 XT) (positions raw.2.1)) +
        (crossL raw'.1 (positions raw'.2.2) x₂ + kz (parL raw'.1 x₂) (positions raw'.2.2) +
          kz (parL raw'.1 x₂) (positions raw'.2.1)) := by
  have h₁ : x₁.length = N := ((Factor.mem_validLists _ _).mp hx₁).1
  have h₂ : x₂.length = N := ((Factor.mem_validLists _ _).mp hx₂).1.trans h.len
  have h₃ : x₃.length = M := ((Factor.mem_validLists _ _).mp hx₃).1.trans (length_selW 0 rfl)
  have hXB := h.xB_mem hx₁ hx₂ hx₄
  have hXT := h.xT_mem hx₁ hx₂ hx₃
  have PTa := h.part_ta (x₃ := x₃) (x₄ := x₄) h₁ h₂
  have PCb := h.part_cb (x₃ := x₃) (x₄ := x₄) h₁ h₂ h₃
  have PCa := h.part_ca (x₃ := x₃) (x₄ := x₄) h₁ h₂ h₃
  have PTb := h.part_tb (x₃ := x₃) (x₄ := x₄) h₁ h₂
  have PCa' := h.part_ca' (x₃ := x₃) (x₄ := x₄) h₁ h₂
  have PTb' := h.part_tb' (x₃ := x₃) (x₄ := x₄) h₁ h₂ h₃
  have PTa' := h.part_ta' (x₃ := x₃) (x₄ := x₄) h₁ h₂ h₃
  have PCb' := h.part_cb' (x₃ := x₃) (x₄ := x₄) h₁ h₂
  -- the two lists of the overlap in the rank of the kernel test
  have hk := h.kets_cover
  have hb := h.bras_cover
  have hperm : (positions (kernelRaw sp C raw raw').2.1).Perm (positions (kernelRaw sp C raw raw').2.2) :=
    (List.perm_ext_iff_of_nodup hk.1.1 hb.1.1).mpr fun x => by rw [hk.2, hb.2]
  have e1 := kz_add_kz_eq_rank (parL W ZL) (kRank C N) hperm fun x hx y hy hxy =>
    kRank_injective (((hk.2 x).mp hx).trans_eq h.length_word) (((hk.2 y).mp hy).trans_eq h.length_word) hxy
  conv at e1 =>
    rhs
    rw [positions_kets, positions_bras, kzR_append4, kzR_append4, PTa.kzR_eq, PCb.kzR_eq, PCa.kzR_eq, PTb.kzR_eq,
      PCa'.kzR_eq, PTb'.kzR_eq, PTa'.kzR_eq, PCb'.kzR_eq,
      PTa.cross_eq_zero PCb (fun _ _ _ => by simp), PTa.cross_eq_zero PCa (fun _ _ _ => by simp),
      PTa.cross_eq_zero PTb (fun _ _ _ => by simp), PCb.cross_eq_zero PCa (fun _ _ _ => by simp),
      PCb.cross_eq_zero PTb (fun _ _ _ => by simp), PCa.cross_eq_zero PTb (fun _ _ _ => by simp),
      PCa'.cross_eq_zero PTb' (fun _ _ _ => by simp), PCa'.cross_eq_zero PTa' (fun _ _ _ => by simp),
      PCa'.cross_eq_zero PCb' (fun _ _ _ => by simp), PTb'.cross_eq PTa' (h.diag_eq h₁ h₂ h₃),
      PTb'.cross_eq_zero PCb' (fun x _ hx => by simp [cpB_of_zero ((h.posCb_iff.mp hx).2)]),
      PTa'.cross_eq_zero PCb' (fun x _ hx => by simp [cpA_of_zero ((h.posCb_iff.mp hx).2)])]
  -- the cross exponents of the four partial overlaps
  have c1 := crossL_cls (raw := raw) (Y := Y) rfl (fun x => kcls_eq_zero.symm) x₁
    (b := clsPart C 2 (parL raw.1 x₁) + clsPart C 1 (parL raw.1 x₁)) fun _ _ => rfl
  have c2 := crossL_cls (raw := raw) (Y := Y) h.len (fun x => (h.cov' x).trans kcls_eq_zero.symm) XB
    (b := clsPart C 2 (parL raw'.1 x₂) + clsPart C 1 (parL raw.1 x₁)) fun x hx => by
      simp only [Pi.add_apply]
      rcases fin3_cases' (C x) with ⟨-, h1, h2⟩ | ⟨h1, -, h2⟩ | ⟨h2, -, h1⟩
      · simp only [clsPart_neg h1, clsPart_neg h2]
      · simp only [clsPart_neg h2, clsPart_pos h1, h.pB_one hx h1]
      · simp only [clsPart_pos h2, clsPart_neg h1, pB_two hx h2]
  have c3 := crossL_cls (raw := raw) (Y := Y) rfl (fun x => kcls_eq_zero.symm) XT
    (b := clsPart C 2 (parL raw.1 x₁) + clsPart C 1 (parL raw'.1 x₂)) fun x hx => by
      simp only [Pi.add_apply]
      rcases fin3_cases' (C x) with ⟨-, h1, h2⟩ | ⟨h1, -, h2⟩ | ⟨h2, -, h1⟩
      · simp only [clsPart_neg h1, clsPart_neg h2]
      · simp only [clsPart_neg h2, clsPart_pos h1, h.pT_one hx h1]
      · simp only [clsPart_pos h2, clsPart_neg h1, pT_two hx h2]
  have c4 := crossL_cls (raw := raw) (Y := Y) h.len (fun x => (h.cov' x).trans kcls_eq_zero.symm) x₂
    (b := clsPart C 2 (parL raw'.1 x₂) + clsPart C 1 (parL raw'.1 x₂)) fun _ _ => rfl
  -- the degrees of the eight states
  have htac : tot N (clsPart C 0 (parL raw.1 x₁)) = blDeg deg raw.2.2 :=
    PCa'.sum_eq_tot.symm.trans (state_parity sp cf deg hom h.fitC hx₁ n₂)
  have htg : tot N (clsPart C 0 (parL raw.1 XT)) = blDeg deg raw.2.2 :=
    PCa.sum_eq_tot.symm.trans (state_parity sp cf deg hom h.fitC hXT n₅)
  have htdc : tot N (clsPart C 0 (parL raw'.1 x₂)) = blDeg deg raw'.2.2 :=
    PCb'.sum_eq_tot.symm.trans (state_parity sp cf deg hom h.fitC' hx₂ n₈)
  have htb : tot N (clsPart C 0 (parL raw'.1 XB)) = blDeg deg raw'.2.2 :=
    PCb.sum_eq_tot.symm.trans (state_parity sp cf deg hom h.fitC' hXB n₃)
  have hTa : tot N (clsPart C 0 (parL raw.1 x₁)) + tot N (clsPart C 2 (parL raw.1 x₁)) +
      tot N (clsPart C 1 (parL raw.1 x₁)) = blDeg deg raw.2.1 := by
    have := PTa.sum_eq_tot.symm.trans (state_parity sp cf deg hom h.coverT.1 hx₁ n₁)
    rw [tot_add, tot_add] at this
    rw [add_assoc]
    exact this
  have hTa' : tot N (clsPart C 0 (parL raw.1 XT)) + tot N (clsPart C 2 (parL raw.1 x₁)) +
      tot N (clsPart C 1 (parL raw'.1 x₂)) = blDeg deg raw.2.1 := by
    have := PTa'.sum_eq_tot.symm.trans (state_parity sp cf deg hom h.coverT.1 hXT n₆)
    rw [tot_add, tot_add] at this
    rw [add_assoc]
    exact this
  have hTb : tot N (clsPart C 0 (parL raw'.1 x₂)) + tot N (clsPart C 2 (parL raw'.1 x₂)) +
      tot N (clsPart C 1 (parL raw'.1 x₂)) = blDeg deg raw'.2.1 := by
    have := PTb.sum_eq_tot.symm.trans (state_parity sp cf deg hom h.coverT'.1 hx₂ n₇)
    rw [tot_add, tot_add] at this
    rw [add_assoc]
    exact this
  -- the caps and the free letters lie on different positions
  have hd1 : dot N (clsPart C 2 (parL raw'.1 x₂) + clsPart C 1 (parL raw'.1 x₂)) (clsPart C 0 (parL raw'.1 x₂)) = 0 :=
    dot_eq_zero_of_disjoint N fun x => by
      rcases fin3_cases' (C x) with ⟨-, h1, h2⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩
      · left; simp only [Pi.add_apply, clsPart_neg h1, clsPart_neg h2, add_zero]
      · right; exact clsPart_neg h0
      · right; exact clsPart_neg h0
  have hd2 : dot N (clsPart C 2 (parL raw.1 x₁) + clsPart C 1 (parL raw.1 x₁)) (clsPart C 0 (parL raw'.1 XB)) = 0 :=
    dot_eq_zero_of_disjoint N fun x => by
      rcases fin3_cases' (C x) with ⟨-, h1, h2⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩
      · left; simp only [Pi.add_apply, clsPart_neg h1, clsPart_neg h2, add_zero]
      · right; exact clsPart_neg h0
      · right; exact clsPart_neg h0
  have hd3 : dot N (clsPart C 2 (parL raw.1 x₁) + clsPart C 2 (parL raw'.1 x₂)) (clsPart C 0 (parL raw.1 XT)) = 0 :=
    dot_eq_zero_of_disjoint N fun x => by
      rcases fin3_cases' (C x) with ⟨-, -, h2⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩
      · left; simp only [Pi.add_apply, clsPart_neg h2, add_zero]
      · right; exact clsPart_neg h0
      · right; exact clsPart_neg h0
  -- the free letters lie on one side of the window or on the other
  have hc1 := lowForm_of_sides N (t := clsPart C 2 (parL raw.1 x₁) + clsPart C 2 (parL raw'.1 x₂))
      (u := clsPart C 1 (parL raw'.1 x₂)) (fun x => ∃ y ∈ Y, y < x) fun x hx y _ hne hne' => by
    have hx2 : C x = 2 := by
      by_contra hc
      exact hne (by simp only [Pi.add_apply, clsPart_neg hc, add_zero])
    have hy1 : C y = 1 := by
      by_contra hc
      exact hne' (clsPart_neg hc)
    have hyY : y ∈ Y := h.cls_one_iff.mp hy1
    have hfree := kcls_eq_two.mp hx2
    exact ⟨fun hlt => ⟨y, hyY, hlt⟩, fun ⟨y', hy', hlt'⟩ => (h.contig x hx hfree.1 hfree.2 y hyY y' hy').mpr hlt'⟩
  have hc2 := lowForm_of_sides' N (t := clsPart C 1 (parL raw.1 x₁))
      (u := clsPart C 2 (parL raw.1 x₁) + clsPart C 2 (parL raw'.1 x₂)) (fun x => ∃ y ∈ Y, y < x)
      fun x _ y hy hne hne' => by
    have hx1 : C x = 1 := by
      by_contra hc
      exact hne (clsPart_neg hc)
    have hy2 : C y = 2 := by
      by_contra hc
      exact hne' (by simp only [Pi.add_apply, clsPart_neg hc, add_zero])
    have hxY : x ∈ Y := h.cls_one_iff.mp hx1
    have hfree := kcls_eq_two.mp hy2
    have hxy : x ≠ y := fun e => by
      rw [e, hy2] at hx1
      exact absurd hx1 (by decide)
    constructor
    · rintro hlt ⟨y', hy', hlt'⟩
      have := (h.contig y hy hfree.1 hfree.2 x hxY y' hy').mpr hlt'
      omega
    · intro hns
      by_contra hle
      exact hns ⟨x, hxY, by omega⟩
  have hK := kernel_sign_const N (clsPart C 0 (parL raw.1 x₁)) (clsPart C 2 (parL raw.1 x₁))
    (clsPart C 1 (parL raw.1 x₁)) (clsPart C 0 (parL raw'.1 x₂)) (clsPart C 2 (parL raw'.1 x₂))
    (clsPart C 1 (parL raw'.1 x₂)) (clsPart C 0 (parL raw'.1 XB)) (clsPart C 0 (parL raw.1 XT))
    (fun x => ∃ y ∈ Y, y < x) (blDeg deg raw.2.2) (blDeg deg raw'.2.2) (blDeg deg raw.2.1) (blDeg deg raw'.2.1)
    htac htg htdc htb hTa hTa' hTb hd1 hd2 hd3 hc1 hc2
  unfold kernelConst
  linear_combination (norm := (ring_nf; reduce_mod_char)) e1 + hK + c1 + c2 + c3 + c4

/-! #### The terms of the overlap of the kernel test -/

/-- The product value of the kets of the kernel test at `x₁ ++ x₂ ++ x₃ ++ x₄` is the Koszul sign of their positions
times the readings of the trees and caps of the two pairs at `x₁`, the bottom and top merged letters, and `x₂`. -/
theorem pv_kets (cf : Fin sp.size → List ℕ → ℂ) (h₁ : x₁.length = N) (h₂ : x₂.length = N) (h₃ : x₃.length = M) :
    pvLC (twistCoeffC sp cf) W (kernelRaw sp C raw raw').2.1 ZL =
      sgn ℂ (kz (parL W ZL) (positions (kernelRaw sp C raw raw').2.1)) *
        (prodR sp cf raw.2.1 x₁ * prodR sp cf raw'.2.2 XB * prodR sp cf raw.2.2 XT * prodR sp cf raw'.2.1 x₂) := by
  unfold pvLC
  congr 1
  simp only [kernelRaw, List.map_append, List.prod_append]
  rw [placed_prod_untw sp cf id h.coverT.1 (Z := ZL) fun p hp => getD_kernelLetters₁ h₁ h₂ (h.posTa_iff.mp hp),
    placed_prod_untw sp cf (kR4 C N) h.fitC' (Z := ZL) fun p hp =>
      z_R4 h₁ h₂ h₃ (h.posCb_iff.mp hp).1 (h.posCb_iff.mp hp).2,
    placed_prod_untw sp cf (kR3 C N) h.fitC (Z := ZL) fun p hp =>
      z_R3 h₁ h₂ h₃ (h.posCa_iff.mp hp).1 (h.posCa_iff.mp hp).2,
    placed_prod_untw sp cf (kR2 N) h.coverT'.1 (Z := ZL) fun p hp => getD_kernelLetters₂ h₁ h₂ (h.posTb_iff.mp hp)]

/-- The product value of the bras of the kernel test at `x₁ ++ x₂ ++ x₃ ++ x₄` is the Koszul sign of their positions
times the readings of the caps and trees at `x₁`, the bottom and top merged letters, and `x₂`, with the window twist
sign. -/
theorem pv_bras (cf : Fin sp.size → List ℕ → ℂ) (h₁ : x₁.length = N) (h₂ : x₂.length = N) (h₃ : x₃.length = M) :
    pvLC (twistCoeffC sp cf) W (kernelRaw sp C raw raw').2.2 ZL =
      sgn ℂ (kz (parL W ZL) (positions (kernelRaw sp C raw raw').2.2)) *
        (prodR sp cf raw.2.2 x₁ * (sgn ℂ (tot N (clsPart C 1 (parL raw.1 x₁))) * prodR sp cf raw'.2.1 XB) *
          prodR sp cf raw.2.1 XT * prodR sp cf raw'.2.2 x₂) := by
  unfold pvLC
  congr 1
  simp only [kernelRaw, List.map_append, List.prod_append]
  rw [placed_prod_untw sp cf id h.fitC (Z := ZL) fun p hp => getD_kernelLetters₁ h₁ h₂ (h.posCa_iff.mp hp).1,
    placed_prod_tw sp cf _ (kBraB C N) h.coverT'.1 (Z := ZL) fun p hp => z_braB h₁ h₂ h₃ (h.posTb_iff.mp hp),
    h.twist_eq,
    placed_prod_untw sp cf (kBraA C N) h.coverT.1 (Z := ZL) fun p hp => z_braA h₁ h₂ h₃ (h.posTa_iff.mp hp),
    placed_prod_untw sp cf (kR2 N) h.fitC' (Z := ZL) fun p hp => getD_kernelLetters₂ h₁ h₂ (h.posCb_iff.mp hp).1]

/-- **The term of the overlap of the kernel test** (Theorem 15.22) at the letters `x₁ x₂ x₃ x₄`: the constant sign of
the degrees times the summands of the four partial overlaps, the first pair at `x₁`, the second at the letters `x₄`
covered, the window of `x₁` and the free letters of `x₂`, the first at the letters `x₃` covered, the window of `x₂`
and the free letters of `x₁`, and the second pair at `x₂`. -/
theorem kernel_term (cf : Fin sp.size → List ℕ → ℂ) (deg : Fin sp.size → ZMod 2)
    (hom : ∀ k ℓ, ValidLetters (sp.sites k) ℓ → cf k ℓ ≠ 0 → (letterParities S (sp.sites k) ℓ).sum = deg k)
    (hx₁ : x₁ ∈ Factor.validLists raw.1) (hx₂ : x₂ ∈ Factor.validLists raw'.1)
    (hx₃ : x₃ ∈ Factor.validLists (selW C N 0 raw.1)) (hx₄ : x₄ ∈ Factor.validLists (selW C N 0 raw'.1)) :
    star (pvLC (twistCoeffC sp cf) W (kernelRaw sp C raw raw').2.2 ZL) *
        pvLC (twistCoeffC sp cf) W (kernelRaw sp C raw raw').2.1 ZL =
      sgn ℂ (kernelConst (blDeg deg raw.2.2) (blDeg deg raw'.2.2) (blDeg deg raw.2.1) (blDeg deg raw'.2.1)) *
        (gL cf raw x₁ * star (gL cf raw' XB) * star (gL cf raw XT) * gL cf raw' x₂) := by
  have h₁ : x₁.length = N := ((Factor.mem_validLists _ _).mp hx₁).1
  have h₂ : x₂.length = N := ((Factor.mem_validLists _ _).mp hx₂).1.trans h.len
  have h₃ : x₃.length = M := ((Factor.mem_validLists _ _).mp hx₃).1.trans (length_selW 0 rfl)
  rw [h.pv_kets cf h₁ h₂ h₃, h.pv_bras cf h₁ h₂ h₃]
  simp only [gL, pvLC_prodR sp, star_mul', sgnC_star, star_star]
  by_cases hz : prodR sp cf raw.2.1 x₁ = 0 ∨ prodR sp cf raw.2.2 x₁ = 0 ∨ prodR sp cf raw'.2.2 XB = 0 ∨
      prodR sp cf raw'.2.1 XB = 0 ∨ prodR sp cf raw.2.2 XT = 0 ∨ prodR sp cf raw.2.1 XT = 0 ∨
      prodR sp cf raw'.2.1 x₂ = 0 ∨ prodR sp cf raw'.2.2 x₂ = 0
  · rcases hz with hz | hz | hz | hz | hz | hz | hz | hz <;> simp [hz]
  · simp only [not_or] at hz
    obtain ⟨n₁, n₂, n₃, -, n₅, n₆, n₇, n₈⟩ := hz
    have E := h.kernel_exponent cf deg hom hx₁ hx₂ hx₃ hx₄ n₁ n₂ n₃ n₅ n₆ n₇ n₈
    have hs := congrArg (sgn ℂ) E
    simp only [sgnC_add] at hs
    linear_combination (star (prodR sp cf raw.2.2 x₁) * star (prodR sp cf raw'.2.1 XB) *
      star (prodR sp cf raw.2.1 XT) * star (prodR sp cf raw'.2.2 x₂) * prodR sp cf raw.2.1 x₁ *
      prodR sp cf raw'.2.2 XB * prodR sp cf raw.2.2 XT * prodR sp cf raw'.2.1 x₂) * hs

end KernelHyp

end KernelLists

end SymPlGH.Evaluation.Odd.Record
