module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.KernelPlaced
public import SymPlGH.Evaluation.Odd.Overlap.Programs.KernelSums

/-!
# The kernel test is the trace of the product of the reduced operators

The proof of Theorem 15.22: for the Gram kernel the two norm diagrams for `z, z′` are taken
before the next contraction and the two retained bundles are exchanged between the copies according to
`Tr(M_z M_{z′})`; in the reshaping formula the row indices of one matrix contract with the conjugate
row indices of the other, while column indices close within each copy; and the signs.

**Theorem** (`kernelIdentity`, the statement `KernelIdentityStatement`). For homogeneous spinors and two
valid inputs `(a, b)`, `(a′, b′)` on words of equal length with the same site at `j`,
`overlap(kernRaw x x′ j) = Σ_{e,f} M(e, f) M′(f, e)` with `M(e,f) = Σ_{X,Y} u_j(e₁X, e₂Y) conj u_j(f₁X, f₂Y)`.

The word `A⁴ J⁴ C⁴` carries letters `x_c, e_c, X_c` on the copies `c` of the three regions. The kets
read `a(x₀e₀X₀) b(x₁e₁X₁) a′(x₂e₂X₂) b′(x₃e₃X₃)` and the bras `a(x₁e₂X₀) b(x₀e₃X₁) a′(x₃e₀X₂) b′(x₂e₁X₃)`
(`ketPlaces`, `braPlaces`). The signs of the placements are the crossing forms in the region parities
and the twists (`productValueL_four_placed`); by homogeneity of the four states they cancel
(`kern_sign`), so each term is the product of the eight values (`kern_term`), and the sum regroups as
`Σ_{e,f} M(e, f) M′(f, e)` with `e = (e₀, e₃)`, `f = (e₂, e₁)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Tests

open Twist Koszul CapBlocks
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- **The sign identity of the kernel test** in the region parities `aᵢ, eᵢ, gᵢ` of the letters of the
four copies, under homogeneity of the four states. -/
theorem kern_sign (a0 a1 a2 a3 e0 e1 e2 e3 g0 g1 g2 : ZMod 2)
    (ha : a0 + e0 + g0 = a1 + e2 + g0) (hb : a1 + e1 + g1 = a0 + e3 + g1) (ha' : a2 + e2 + g2 = a3 + e0 + g2) :
    (e0*a1 + g0*a1 + g0*e1 + e0*a2 + g0*a2 + g0*e2 + e0*a3 + g0*a3 + g0*e3 + e1*a2 + g1*a2 + g1*e2 +
      e1*a3 + g1*a3 + g1*e3 + e2*a3 + g2*a3 + g2*e3 + a0 + e0 + a2 + e3) +
    (a1*a0 + e2*a0 + g0*a0 + g0*e3 + e2*a3 + e2*e0 + g0*a3 + g0*e0 + e2*a2 + e2*e1 + g0*a2 + g0*e1 +
      e3*a3 + e3*e0 + g1*a3 + g1*e0 + e3*a2 + e3*e1 + g1*a2 + g1*e1 + a3*a2 + e0*a2 + g2*a2 + g2*e1) = 0 := by
  have key : ∀ x y z u v : ZMod 2, x + y + v = z + u + v → z = x + y + u := by decide
  have key2 : ∀ x y z u v : ZMod 2, x + y + v = z + u + v → u = x + y + z := by decide
  have h1 := key a0 e0 a1 e2 g0 ha
  have h3 := key2 a1 e1 a0 e3 g1 hb
  have h4 := key a2 e2 a3 e0 g2 ha'
  subst h1 h3 h4
  clear ha hb ha' key key2
  revert a0 a2 e0 e1 e2 g0 g1 g2
  decide

section Places

variable (spinors : SpinorList L S) {raw raw' : RawProductPair S spinors.size}
  (valid : OverlapValid spinors raw) (valid' : OverlapValid spinors raw') {j : ℕ} (hj : j < raw.1.length)
  (hl : raw'.1.length = raw.1.length) (hjw : raw'.1[j]? = raw.1[j]?)

include hj hl in
/-- Positions placed with copy labels from the left word read the left word. -/
theorem hW_left (cA cJ cC : ℕ) (hA : cA < 2) (hJ : cJ < 4) (hC : cC < 2) :
    ∀ p, p < raw.1.length → (kernWord raw.1 raw'.1 j)[placeK j raw.1.length cA cJ cC p]? = raw.1[p]? := by
  intro p hp
  rw [kernWord_get_gen _ _ hj hl cA cJ cC (by omega) hJ (by omega) p hp]
  simp only [hA, hC, ↓reduceIte]
  split_ifs <;> rfl

include hj hl hjw in
/-- Positions placed with copy labels from the right word read the right word. -/
theorem hW_right (cA cJ cC : ℕ) (hA : 2 ≤ cA) (hA' : cA < 4) (hJ : cJ < 4) (hC : 2 ≤ cC) (hC' : cC < 4) :
    ∀ p, p < raw'.1.length → (kernWord raw.1 raw'.1 j)[placeK j raw.1.length cA cJ cC p]? = raw'.1[p]? := by
  intro p hp
  rw [kernWord_get_gen _ _ hj hl cA cJ cC hA' hJ hC' p (by omega)]
  simp only [show ¬ cA < 2 by omega, show ¬ cC < 2 by omega, ↓reduceIte]
  split_ifs with h1 h2
  · rfl
  · subst h2; exact hjw.symm
  · rfl

/-- The ket `a` on the copies `0`, twisted before and at `j`. -/
def ketA : KPlace spinors raw.1.length j (kernWord raw.1 raw'.1 j) :=
  ⟨raw.1, raw.2.1, 0, 0, 0, fun p => decide (p ≤ j), valid.1, rfl, by decide, by decide, by decide,
    hW_left spinors hj hl 0 0 0 (by decide) (by decide) (by decide)⟩

/-- The ket `b` on the copies `1`. -/
def ketB : KPlace spinors raw.1.length j (kernWord raw.1 raw'.1 j) :=
  ⟨raw.1, raw.2.2, 1, 1, 1, fun _ => false, valid.2, rfl, by decide, by decide, by decide,
    hW_left spinors hj hl 1 1 1 (by decide) (by decide) (by decide)⟩

/-- The ket `a′` on the copies `2`, twisted before `j`. -/
def ketA' : KPlace spinors raw.1.length j (kernWord raw.1 raw'.1 j) :=
  ⟨raw'.1, raw'.2.1, 2, 2, 2, fun p => decide (p < j), valid'.1, hl, by decide, by decide, by decide,
    hW_right spinors hj hl hjw 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- The ket `b′` on the copies `3`, twisted at `j`. -/
def ketB' : KPlace spinors raw.1.length j (kernWord raw.1 raw'.1 j) :=
  ⟨raw'.1, raw'.2.2, 3, 3, 3, fun p => decide (p = j), valid'.2, hl, by decide, by decide, by decide,
    hW_right spinors hj hl hjw 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- The bra `a` on the copies `(1, 2, 0)` in `A, J, C`. -/
def braA : KPlace spinors raw.1.length j (kernWord raw.1 raw'.1 j) :=
  ⟨raw.1, raw.2.1, 1, 2, 0, fun _ => false, valid.1, rfl, by decide, by decide, by decide,
    hW_left spinors hj hl 1 2 0 (by decide) (by decide) (by decide)⟩

/-- The bra `b` on the copies `(0, 3, 1)`. -/
def braB : KPlace spinors raw.1.length j (kernWord raw.1 raw'.1 j) :=
  ⟨raw.1, raw.2.2, 0, 3, 1, fun _ => false, valid.2, rfl, by decide, by decide, by decide,
    hW_left spinors hj hl 0 3 1 (by decide) (by decide) (by decide)⟩

/-- The bra `a′` on the copies `(3, 0, 2)`. -/
def braA' : KPlace spinors raw.1.length j (kernWord raw.1 raw'.1 j) :=
  ⟨raw'.1, raw'.2.1, 3, 0, 2, fun _ => false, valid'.1, hl, by decide, by decide, by decide,
    hW_right spinors hj hl hjw 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- The bra `b′` on the copies `(2, 1, 3)`. -/
def braB' : KPlace spinors raw.1.length j (kernWord raw.1 raw'.1 j) :=
  ⟨raw'.1, raw'.2.2, 2, 1, 3, fun _ => false, valid'.2, hl, by decide, by decide, by decide,
    hW_right spinors hj hl hjw 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- The ket blocks of the kernel instance are the placed ket blocks of the four copies. -/
theorem kernRaw_ket : (kernRaw spinors raw raw' j).2.1 =
    (ketA spinors valid hj hl).placed ++ (ketB spinors valid hj hl).placed ++
      (ketA' spinors valid' hj hl hjw).placed ++ (ketB' spinors valid' hj hl hjw).placed := rfl

/-- The bra blocks of the kernel instance are the placed bra blocks of the four copies. -/
theorem kernRaw_bra : (kernRaw spinors raw raw' j).2.2 =
    (braA spinors valid hj hl).placed ++ (braB spinors valid hj hl).placed ++
      (braA' spinors valid' hj hl hjw).placed ++ (braB' spinors valid' hj hl hjw).placed := rfl

end Places

section Term

variable (spinors : SpinorList L S) {raw raw' : RawProductPair S spinors.size}
  (valid : OverlapValid spinors raw) (valid' : OverlapValid spinors raw') {j : ℕ} (hj : j < raw.1.length)
  (hl : raw'.1.length = raw.1.length) (hjw : raw'.1[j]? = raw.1[j]?)

/-- Conjugating a signed value and multiplying by another signed value adds the sign exponents. -/
theorem kern_sign_pairs (conj : L.K →+* L.K) (E E' : ZMod 2) (P P' : L.K) :
    conj (signOf L E * P) * (signOf L E' * P') = signOf L (E + E') * (conj P * P') := by
  rw [map_mul, Doubling.conj_signOf, Doubling.signOf_add]
  ring

/-- Concatenating valid assignments of the parts of a cut word gives a valid assignment. -/
theorem mem_cut {w : List (Fin S.types)} {j : ℕ} (hj : j < w.length) {x X : List ℕ} {e : ℕ}
    (hx : x ∈ Factor.validLists (w.take j)) (he : e < S.spin w[j]) (hX : X ∈ Factor.validLists (w.drop (j + 1))) :
    x ++ e :: X ∈ Factor.validLists w := by
  have h1 : e :: X ∈ Factor.validLists (w.drop j) := by
    rw [List.drop_eq_getElem_cons hj]
    exact Finset.mem_image.mpr ⟨(e, X), Finset.mem_product.mpr ⟨Finset.mem_range.mpr he, hX⟩, rfl⟩
  have := validLists_append_mem hx h1
  rwa [List.take_append_drop] at this

include hj hl hjw in
/-- A spin below the spin of letter `j` of the left word is below the spin of letter `j` of the
    right word. -/
theorem spin_right (e : ℕ) (he : e < S.spin raw.1[j]) : e < S.spin (raw'.1[j]'(by omega)) := by
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj] at hjw
  rwa [Option.some.inj hjw]

/-- For homogeneous spinors and covering blocks, the total parity of the assembled letters is
    determined by the stated parts. -/
theorem total_parity (homog : Doubling.Homogeneous spinors) {w : List (Fin S.types)} {bl : List (Block spinors.size)}
    (cover : BlocksCover spinors w bl) {j : ℕ} {x x' X X' : List ℕ} {e e' : ℕ} (hx : x.length = j) (hx' : x'.length = j)
    (hs : x ++ e :: X ∈ Factor.validLists w) (hs' : x' ++ e' :: X' ∈ Factor.validLists w)
    (h : productValueL spinors w bl (x ++ e :: X) ≠ 0) (h' : productValueL spinors w bl (x' ++ e' :: X') ≠ 0) :
    parA j w x + parJ j w e + parC j w X = parA j w x' + parJ j w e' + parC j w X' := by
  have := parity_eq_of_ne_zero spinors homog cover hs hs' h h'
  rwa [parSum_true_eq j, parSum_true_eq j, rpar_A _ hx, rpar_J _ hx, rpar_C _ hx, rpar_A _ hx', rpar_J _ hx',
    rpar_C _ hx'] at this

include valid valid' hj hl hjw in
/-- **One term of the kernel test**: the Koszul signs and the twists cancel by homogeneity, leaving
the product of the eight values. -/
theorem kern_term (conj : L.K →+* L.K) (homog : Doubling.Homogeneous spinors)
    {x₀ x₁ x₂ x₃ : List ℕ} {e₀ e₁ e₂ e₃ : ℕ} {X₀ X₁ X₂ X₃ : List ℕ}
    (hx₀ : x₀ ∈ Factor.validLists (raw.1.take j)) (hx₁ : x₁ ∈ Factor.validLists (raw.1.take j))
    (hx₂ : x₂ ∈ Factor.validLists (raw'.1.take j)) (hx₃ : x₃ ∈ Factor.validLists (raw'.1.take j))
    (he₀ : e₀ < S.spin raw.1[j]) (he₁ : e₁ < S.spin raw.1[j]) (he₂ : e₂ < S.spin raw.1[j])
    (he₃ : e₃ < S.spin raw.1[j])
    (hX₀ : X₀ ∈ Factor.validLists (raw.1.drop (j + 1))) (hX₁ : X₁ ∈ Factor.validLists (raw.1.drop (j + 1)))
    (hX₂ : X₂ ∈ Factor.validLists (raw'.1.drop (j + 1))) (hX₃ : X₃ ∈ Factor.validLists (raw'.1.drop (j + 1))) :
    conj (productValueL (twistSpinors spinors) (kernRaw spinors raw raw' j).1 (kernRaw spinors raw raw' j).2.2
        (kernLetters x₀ x₁ x₂ x₃ e₀ e₁ e₂ e₃ X₀ X₁ X₂ X₃)) *
      productValueL (twistSpinors spinors) (kernRaw spinors raw raw' j).1 (kernRaw spinors raw raw' j).2.1
        (kernLetters x₀ x₁ x₂ x₃ e₀ e₁ e₂ e₃ X₀ X₁ X₂ X₃) =
    conj (productValueL spinors raw.1 raw.2.1 (x₁ ++ e₂ :: X₀)) * conj (productValueL spinors raw.1 raw.2.2 (x₀ ++ e₃ :: X₁)) *
        conj (productValueL spinors raw'.1 raw'.2.1 (x₃ ++ e₀ :: X₂)) *
        conj (productValueL spinors raw'.1 raw'.2.2 (x₂ ++ e₁ :: X₃)) *
      (productValueL spinors raw.1 raw.2.1 (x₀ ++ e₀ :: X₀) * productValueL spinors raw.1 raw.2.2 (x₁ ++ e₁ :: X₁) *
        productValueL spinors raw'.1 raw'.2.1 (x₂ ++ e₂ :: X₂) * productValueL spinors raw'.1 raw'.2.2 (x₃ ++ e₃ :: X₃)) := by
  have h₀ : x₀.length = j := by rw [length_of_mem hx₀]; simp; omega
  have h₁ : x₁.length = j := by rw [length_of_mem hx₁]; simp; omega
  have h₂ : x₂.length = j := by rw [length_of_mem hx₂]; simp; omega
  have h₃ : x₃.length = j := by rw [length_of_mem hx₃]; simp; omega
  have H₀ : X₀.length = raw.1.length - j - 1 := by rw [length_of_mem hX₀]; simp; omega
  have H₁ : X₁.length = raw.1.length - j - 1 := by rw [length_of_mem hX₁]; simp; omega
  have H₂ : X₂.length = raw.1.length - j - 1 := by rw [length_of_mem hX₂]; simp; omega
  have H₃ : X₃.length = raw.1.length - j - 1 := by rw [length_of_mem hX₃]; simp; omega
  rw [kernRaw_ket spinors valid valid' hj hl hjw, kernRaw_bra spinors valid valid' hj hl hjw,
    show (kernRaw spinors raw raw' j).1 = kernWord raw.1 raw'.1 j from rfl]
  set Y := kernLetters x₀ x₁ x₂ x₃ e₀ e₁ e₂ e₃ X₀ X₁ X₂ X₃
  set KA := ketA spinors valid hj hl
  set KB := ketB spinors valid hj hl
  set KA' := ketA' spinors valid' hj hl hjw
  set KB' := ketB' spinors valid' hj hl hjw
  set BA := braA spinors valid hj hl
  set BB := braB spinors valid hj hl
  set BA' := braA' spinors valid' hj hl hjw
  set BB' := braB' spinors valid' hj hl hjw
  have lKA : KA.letters Y = x₀ ++ e₀ :: X₀ := KA.letters_kern hj e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ H₀ H₁ H₂ H₃
  have lKB : KB.letters Y = x₁ ++ e₁ :: X₁ := KB.letters_kern hj e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ H₀ H₁ H₂ H₃
  have lKA' : KA'.letters Y = x₂ ++ e₂ :: X₂ := KA'.letters_kern hj e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ H₀ H₁ H₂ H₃
  have lKB' : KB'.letters Y = x₃ ++ e₃ :: X₃ := KB'.letters_kern hj e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ H₀ H₁ H₂ H₃
  have lBA : BA.letters Y = x₁ ++ e₂ :: X₀ := BA.letters_kern hj e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ H₀ H₁ H₂ H₃
  have lBB : BB.letters Y = x₀ ++ e₃ :: X₁ := BB.letters_kern hj e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ H₀ H₁ H₂ H₃
  have lBA' : BA'.letters Y = x₃ ++ e₀ :: X₂ := BA'.letters_kern hj e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ H₀ H₁ H₂ H₃
  have lBB' : BB'.letters Y = x₂ ++ e₁ :: X₃ := BB'.letters_kern hj e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ H₀ H₁ H₂ H₃
  have tKA : KA.twist Y = parA j raw.1 x₀ + parJ j raw.1 e₀ := by
    show (∑ p ∈ Finset.range raw.1.length, if decide (p ≤ j) then parL raw.1 (KA.letters Y) p else 0) = _
    rw [twist_le, lKA, rpar_A _ h₀, rpar_J _ h₀]
  have tKB : KB.twist Y = 0 := by simp [KPlace.twist, KB, ketB]
  have tKA' : KA'.twist Y = parA j raw'.1 x₂ := by
    show (∑ p ∈ Finset.range raw'.1.length, if decide (p < j) then parL raw'.1 (KA'.letters Y) p else 0) = _
    rw [twist_lt, lKA', rpar_A _ h₂]
  have tKB' : KB'.twist Y = parJ j raw'.1 e₃ := by
    show (∑ p ∈ Finset.range raw'.1.length, if decide (p = j) then parL raw'.1 (KB'.letters Y) p else 0) = _
    rw [twist_eq, lKB', rpar_J _ h₃]
  have tBA : BA.twist Y = 0 := by simp [KPlace.twist, BA, braA]
  have tBB : BB.twist Y = 0 := by simp [KPlace.twist, BB, braB]
  have tBA' : BA'.twist Y = 0 := by simp [KPlace.twist, BA', braA']
  have tBB' : BB'.twist Y = 0 := by simp [KPlace.twist, BB', braB']
  rw [productValueL_four_placed spinors hj KA KB KA' KB' (show [(0 : ℕ), 1, 2, 3].Nodup by decide)
      (show [(0 : ℕ), 1, 2, 3].Nodup by decide) Y,
    productValueL_four_placed spinors hj BA BB BA' BB' (show [(1 : ℕ), 0, 3, 2].Nodup by decide)
      (show [(0 : ℕ), 1, 2, 3].Nodup by decide) Y,
    KA.cross_eq KB Y lKA lKB h₀ h₁, KA.cross_eq KA' Y lKA lKA' h₀ h₂, KB.cross_eq KA' Y lKB lKA' h₁ h₂,
    KA.cross_eq KB' Y lKA lKB' h₀ h₃, KB.cross_eq KB' Y lKB lKB' h₁ h₃, KA'.cross_eq KB' Y lKA' lKB' h₂ h₃,
    BA.cross_eq BB Y lBA lBB h₁ h₀, BA.cross_eq BA' Y lBA lBA' h₁ h₃, BB.cross_eq BA' Y lBB lBA' h₀ h₃,
    BA.cross_eq BB' Y lBA lBB' h₁ h₂, BB.cross_eq BB' Y lBB lBB' h₀ h₂, BA'.cross_eq BB' Y lBA' lBB' h₃ h₂,
    tKA, tKB, tKA', tKB', tBA, tBB, tBA', tBB', lKA, lKB, lKA', lKB', lBA, lBB, lBA', lBB', kern_sign_pairs]
  simp (config := {decide := true}) only [KA, KB, KA', KB', BA, BB, BA', BB', ketA, ketB, ketA', ketB', braA, braB,
    braA', braB', ↓reduceIte, one_mul, zero_mul, add_zero, parJ_congr hl hjw]
  have fin : ∀ (E : ZMod 2) (A B : L.K), A = B → (B ≠ 0 → E = 0) → signOf L E * A = B := by
    intro E A B hAB h
    by_cases hB : B = 0
    · rw [hAB, hB, mul_zero]
    · rw [h hB, hAB]; simp [signOf]
  apply fin
  · simp only [map_mul]
  · intro hz
    simp only [ne_eq, mul_eq_zero, map_eq_zero, not_or] at hz
    obtain ⟨⟨⟨⟨nA1, nB1⟩, nA'1⟩, nB'1⟩, ⟨⟨nA0, nB0⟩, nA'0⟩, nB'0⟩ := hz
    have hj' : j < raw'.1.length := by omega
    have ha := total_parity spinors homog valid.1 h₀ h₁ (mem_cut hj hx₀ he₀ hX₀) (mem_cut hj hx₁ he₂ hX₀) nA0 nA1
    have hb := total_parity spinors homog valid.2 h₁ h₀ (mem_cut hj hx₁ he₁ hX₁) (mem_cut hj hx₀ he₃ hX₁) nB0 nB1
    have ha' := total_parity spinors homog valid'.1 h₂ h₃
      (mem_cut hj' hx₂ (spin_right spinors hj hl hjw e₂ he₂) hX₂)
      (mem_cut hj' hx₃ (spin_right spinors hj hl hjw e₀ he₀) hX₂) nA'0 nA'1
    rw [parJ_congr hl hjw, parJ_congr hl hjw] at ha'
    linear_combination kern_sign (parA j raw.1 x₀) (parA j raw.1 x₁) (parA j raw'.1 x₂) (parA j raw'.1 x₃)
      (parJ j raw.1 e₀) (parJ j raw.1 e₁) (parJ j raw.1 e₂) (parJ j raw.1 e₃) (parC j raw.1 X₀)
      (parC j raw.1 X₁) (parC j raw'.1 X₂) ha hb ha'

end Term

/-- The entry table of the reduced operator, expanded. -/
theorem kernM_expand (spinors : SpinorList L S) (conj : L.K →+* L.K) (hinv : ∀ z, conj (conj z) = z)
    (raw : RawProductPair S spinors.size) (j : ℕ) (e f : ℕ × ℕ) :
    kernM spinors conj raw j e f =
      ∑ X₀ ∈ Factor.validLists (raw.1.drop (j + 1)), ∑ X₁ ∈ Factor.validLists (raw.1.drop (j + 1)),
        ∑ x₀ ∈ Factor.validLists (raw.1.take j), ∑ x₁ ∈ Factor.validLists (raw.1.take j),
          conj (productValueL spinors raw.1 raw.2.2 (x₀ ++ e.2 :: X₁)) *
              productValueL spinors raw.1 raw.2.1 (x₀ ++ e.1 :: X₀) *
            (productValueL spinors raw.1 raw.2.2 (x₁ ++ f.2 :: X₁) *
              conj (productValueL spinors raw.1 raw.2.1 (x₁ ++ f.1 :: X₀))) := by
  unfold kernM gramE capR capU normU
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun X₀ _ => Finset.sum_congr rfl fun X₁ _ => ?_
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun x₁ _ => ?_
  rw [map_mul, hinv]

/-- **The kernel identity of the cap rule** (for Theorem 15.22). -/
theorem kernelIdentity : KernelIdentityStatement := by
  intro L S spinors conj hinv homog raw raw' valid valid' j hj hl hjw
  have hJ : (raw.1.drop j).take 1 = [raw.1[j]] := by
    rw [List.drop_eq_getElem_cons hj, List.take_succ_cons, List.take_zero]
  have hW : Factor.validLists (kernRaw spinors raw raw' j).1 = Factor.validLists
      (raw.1.take j ++ raw.1.take j ++ raw'.1.take j ++ raw'.1.take j ++ [raw.1[j]] ++ [raw.1[j]] ++
        [raw.1[j]] ++ [raw.1[j]] ++ raw.1.drop (j + 1) ++ raw.1.drop (j + 1) ++ raw'.1.drop (j + 1) ++
          raw'.1.drop (j + 1)) := by
    rw [show (kernRaw spinors raw raw' j).1 = kernWord raw.1 raw'.1 j from rfl, kernWord, hJ]
  rw [overlapValue_eq_sum_lists, hW]
  simp only [sum_validLists_append (K := L.K), sum_validLists_single]
  refine Eq.trans (Finset.sum_congr rfl fun x₀ hx₀ => Finset.sum_congr rfl fun x₁ hx₁ =>
    Finset.sum_congr rfl fun x₂ hx₂ => Finset.sum_congr rfl fun x₃ hx₃ =>
    Finset.sum_congr rfl fun e₀ he₀ => Finset.sum_congr rfl fun e₁ he₁ =>
    Finset.sum_congr rfl fun e₂ he₂ => Finset.sum_congr rfl fun e₃ he₃ =>
    Finset.sum_congr rfl fun X₀ hX₀ => Finset.sum_congr rfl fun X₁ hX₁ =>
    Finset.sum_congr rfl fun X₂ hX₂ => Finset.sum_congr rfl fun X₃ hX₃ =>
      kern_term spinors valid valid' hj hl hjw conj homog hx₀ hx₁ hx₂ hx₃ (Finset.mem_range.mp he₀)
        (Finset.mem_range.mp he₁) (Finset.mem_range.mp he₂) (Finset.mem_range.mp he₃) hX₀ hX₁ hX₂ hX₃) ?_
  refine (sum_reorder12 _ _ _ _ _ _).trans ?_
  unfold pairs
  simp only [kernM_expand spinors conj hinv, sum4_mul_sum4]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ =>
    Finset.sum_congr rfl fun X₀ _ => Finset.sum_congr rfl fun X₁ _ =>
    Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun x₁ _ =>
    Finset.sum_congr rfl fun X₂ _ => Finset.sum_congr rfl fun X₃ _ =>
    Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₃ _ => ?_
  ring

end Tests

end SymPlGH.Evaluation.Odd.Overlap
