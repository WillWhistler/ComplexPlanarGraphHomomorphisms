module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.KernelWords

/-!
# Four placed block lists on the kernel test word

Theorem 15.22.

`productValueL_four`: the product state of four placed covering lists on the kernel test word is the
product of the four states read through their placements, times the parities of the twisted sites and
the crossing form of every pair of placements in the region parities.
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

/-- The cross exponent is additive in its first list. -/
theorem crossR_append_left (q : ℕ → ZMod 2) (l₁ l₂ l₃ : List ℕ) :
    crossR q (l₁ ++ l₂) l₃ = crossR q l₁ l₃ + crossR q l₂ l₃ := by
  simp [crossR, List.map_append, List.sum_append]

/-- The positions of a concatenation of block lists are the concatenation of positions. -/
theorem positions_append' {m : ℕ} (L₁ L₂ : List (Block m)) :
    positions (L₁ ++ L₂) = positions L₁ ++ positions L₂ := by
  simp [positions]

/-- **The product state of four lists side by side.** -/
theorem productValueL_four (spinors : SpinorList L S) (u : List (Fin S.types))
    (L₁ L₂ L₃ L₄ : List (Block spinors.size)) (y : List ℕ) :
    productValueL spinors u (L₁ ++ L₂ ++ L₃ ++ L₄) y =
      signOf L (crossR (parL u y) (positions L₁) (positions L₂) +
        crossR (parL u y) (positions L₁) (positions L₃) + crossR (parL u y) (positions L₂) (positions L₃) +
        crossR (parL u y) (positions L₁) (positions L₄) + crossR (parL u y) (positions L₂) (positions L₄) +
        crossR (parL u y) (positions L₃) (positions L₄)) *
      (productValueL spinors u L₁ y * productValueL spinors u L₂ y * productValueL spinors u L₃ y *
        productValueL spinors u L₄ y) := by
  rw [productValueL_append', productValueL_append', productValueL_append', positions_append',
    positions_append', crossR_append_left, crossR_append_left, crossR_append_left]
  simp only [Doubling.signOf_add]
  ring

/-- The data of one placed list on the kernel test word: its block list on its word (of the length of
the first word), its copies and its twist. -/
structure KPlace (spinors : SpinorList L S) (n j : ℕ) (W : List (Fin S.types)) where
  w : List (Fin S.types)
  bl : List (Block spinors.size)
  a : ℕ
  b : ℕ
  d : ℕ
  τ : ℕ → Bool
  cover : BlocksCover spinors w bl
  len : w.length = n
  ha : a < 4
  hb : b < 4
  hd : d < 4
  hW : ∀ p, p < w.length → W[placeK j n a b d p]? = w[p]?

namespace KPlace

variable {spinors : SpinorList L S} {n j : ℕ} {W : List (Fin S.types)}

/-- The placed block list. -/
def placed (P : KPlace spinors n j W) : List (Block (twistSpinors spinors).size) :=
  P.bl.map (placeBlock spinors P.τ (placeK j n P.a P.b P.d))

/-- The letters read by the placement. -/
def letters (P : KPlace spinors n j W) (y : List ℕ) : List ℕ := pull n (placeK j n P.a P.b P.d) y

/-- The parity of the twisted sites. -/
def twist (P : KPlace spinors n j W) (y : List ℕ) : ZMod 2 :=
  ∑ p ∈ Finset.range P.w.length, if P.τ p then parL P.w (P.letters y) p else 0

/-- The crossing form of two placements. -/
def cross (P Q : KPlace spinors n j W) (y : List ℕ) : ZMod 2 :=
  ∑ R ∈ Finset.range 3, ∑ R' ∈ Finset.range 3,
    kap (pick P.a P.b P.d P.d) (pick Q.a Q.b Q.d Q.d) R R' * rpar j P.w (P.letters y) R *
      rpar j Q.w (Q.letters y) R'

/-- The placement map of the kernel word is strictly increasing. -/
theorem strictMono (P : KPlace spinors n j W) : StrictMono (placeK j n P.a P.b P.d) := by
  intro p q hpq
  have m1 := Nat.mul_le_mul_right j (show P.a ≤ 3 by have := P.ha; omega)
  have m2 := Nat.mul_le_mul_right (n - j - 1) (show P.d ≤ 3 by have := P.hd; omega)
  have hb := P.hb
  unfold placeK
  split_ifs <;> omega

/-- **One placed list**: its state read through the placement, times its twist. -/
theorem productValueL_placed' (P : KPlace spinors n j W) (y : List ℕ) :
    productValueL (twistSpinors spinors) W P.placed y =
      signOf L (P.twist y) * productValueL spinors P.w P.bl (P.letters y) := by
  unfold placed twist letters
  rw [productValueL_placed spinors P.τ P.strictMono P.cover.1 P.hW y, twist_sum spinors P.cover, P.len]

/-- **The crossing pairs of two placed lists** with different copies before and after `j`. -/
theorem crossR_placed' (P Q : KPlace spinors n j W) (hj : j < n) (dA : P.a ≠ Q.a) (dC : P.d ≠ Q.d)
    (y : List ℕ) :
    crossR (parL W y) (positions P.placed) (positions Q.placed) = P.cross Q y := by
  unfold placed cross letters
  rw [positions_placed, positions_placed]
  have e := cross_regions spinors P.cover Q.cover (by rw [P.len, Q.len]) P.hW Q.hW y j
    (kap (pick P.a P.b P.d P.d) (pick Q.a Q.b Q.d Q.d)) (fun p p' hp hp' =>
      placeK_cond hj P.ha Q.ha P.hb Q.hb P.hd Q.hd dA dC (by rw [P.len] at hp; exact hp)
        (by rw [P.len] at hp'; exact hp'))
  rw [P.len, Q.len] at e
  exact e

end KPlace

/-- **Four placed lists** with pairwise different copies before and after `j`. -/
theorem productValueL_four_placed (spinors : SpinorList L S) {n j : ℕ} (hj : j < n) {W : List (Fin S.types)}
    (P₁ P₂ P₃ P₄ : KPlace spinors n j W)
    (dA : [P₁.a, P₂.a, P₃.a, P₄.a].Nodup) (dC : [P₁.d, P₂.d, P₃.d, P₄.d].Nodup) (y : List ℕ) :
    productValueL (twistSpinors spinors) W (P₁.placed ++ P₂.placed ++ P₃.placed ++ P₄.placed) y =
      signOf L (P₁.cross P₂ y + P₁.cross P₃ y + P₂.cross P₃ y + P₁.cross P₄ y + P₂.cross P₄ y +
        P₃.cross P₄ y + P₁.twist y + P₂.twist y + P₃.twist y + P₄.twist y) *
      (productValueL spinors P₁.w P₁.bl (P₁.letters y) * productValueL spinors P₂.w P₂.bl (P₂.letters y) *
        productValueL spinors P₃.w P₃.bl (P₃.letters y) * productValueL spinors P₄.w P₄.bl (P₄.letters y)) := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at dA dC
  rw [productValueL_four, P₁.productValueL_placed', P₂.productValueL_placed',
    P₃.productValueL_placed', P₄.productValueL_placed',
    P₁.crossR_placed' P₂ hj dA.1.1 dC.1.1, P₁.crossR_placed' P₃ hj dA.1.2.1 dC.1.2.1,
    P₂.crossR_placed' P₃ hj dA.2.1.1 dC.2.1.1, P₁.crossR_placed' P₄ hj dA.1.2.2 dC.1.2.2,
    P₂.crossR_placed' P₄ hj dA.2.1.2 dC.2.1.2, P₃.crossR_placed' P₄ hj dA.2.2 dC.2.2]
  simp only [Doubling.signOf_add]
  ring

namespace KPlace

variable {spinors : SpinorList L S} {n j : ℕ} {W : List (Fin S.types)}

/-- The letters of the kernel test word read from four assignments. -/
theorem letters_kern (P : KPlace spinors n j W) (hj : j < n) {x₀ x₁ x₂ x₃ : List ℕ} (e₀ e₁ e₂ e₃ : ℕ)
    {X₀ X₁ X₂ X₃ : List ℕ} (h₀ : x₀.length = j) (h₁ : x₁.length = j) (h₂ : x₂.length = j)
    (h₃ : x₃.length = j) (H₀ : X₀.length = n - j - 1) (H₁ : X₁.length = n - j - 1)
    (H₂ : X₂.length = n - j - 1) (H₃ : X₃.length = n - j - 1) :
    P.letters (kernLetters x₀ x₁ x₂ x₃ e₀ e₁ e₂ e₃ X₀ X₁ X₂ X₃) =
      pick x₀ x₁ x₂ x₃ P.a ++ pick e₀ e₁ e₂ e₃ P.b :: pick X₀ X₁ X₂ X₃ P.d :=
  pull_placeK hj e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ H₀ H₁ H₂ H₃ P.a P.b P.d P.ha P.hb P.hd

/-- **The crossing form of two placements** in the parities of the letters before, at and after `j`. -/
theorem cross_eq (P Q : KPlace spinors n j W) (y : List ℕ) {xP XP xQ XQ : List ℕ} {eP eQ : ℕ}
    (hP : P.letters y = xP ++ eP :: XP) (hQ : Q.letters y = xQ ++ eQ :: XQ)
    (hxP : xP.length = j) (hxQ : xQ.length = j) :
    P.cross Q y =
      parJ j P.w eP * parA j Q.w xQ + parC j P.w XP * parA j Q.w xQ + parC j P.w XP * parJ j Q.w eQ +
        (if Q.a < P.a then 1 else 0) * parA j P.w xP * parA j Q.w xQ +
        (if Q.b < P.b then 1 else 0) * parJ j P.w eP * parJ j Q.w eQ +
        (if Q.d < P.d then 1 else 0) * parC j P.w XP * parC j Q.w XQ := by
  unfold cross
  rw [hP, hQ, kap_sum]
  simp only [pick, rpar_A _ hxP, rpar_J _ hxP, rpar_C _ hxP, rpar_A _ hxQ, rpar_J _ hxQ, rpar_C _ hxQ]

end KPlace

end Tests

end SymPlGH.Evaluation.Odd.Overlap
