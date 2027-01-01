module

public import SymPlGH.Paper.OddLengths.Lens

/-!
# The membership lengths in plain wires

With the presented objects given by plain strings (`plainW`, no empty leaf at the end), a leaf is a plain wire, and
the lengths of the memberships of the graded realization are counted in plain wires:

* `wrapLenP Λ k ℓ a = 2 wire + a + 1`: the plain wires of a conjugate `g A g^∨` of a letter of chain length `a` by a
  grade wire of at most `wire` parts (`l_cj = 2 l_grw + 2n' + 3` at `a = 2n' + 2`);
* `oddWP Λ k ℓ a`: the plain wires of every presented object, the conjugates and the objects of the steps and of the
  carried wires (chain lengths `relCL`, `carCL`, so at most `relCL + 1` and `carCL + 1` wires);
* `memD0P Mw Mr nr S mg`: **the plain wires of the memberships** when the conjugates have at most `Mw` and the
  objects of the steps and of the carried wires at most `Mr` plain wires: the cups and the outside actions
  `3 Mw + 1`, the conjugates of the generators `Mw mg`, the wires `N(A)` `2 Mr + 2 Mw^nr`, the overlaps
  `2 (1 + r(2 nr) Mw^{2 nr} Mr) + Mw^{2 nr}` and the ranges of the carried wires `2 Mr + Mw^S`;
* `oddD0P Λ k ℓ a mg`: `memD0P` at the lengths `Λ`;
* `memD0P_le_fixLen`: at the lengths of the proof of Theorem 44.4 (`Mw = l_cj`, `Mr = l_rel`, `nr = l_ord`,
  `S = l_gw`) the memberships have at most `max l_fix (l_cj mg)` plain wires.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops.Cut

variable (Λ : OddLengths)

/-- The plain wires of the presented conjugates of a grading letter: words of at most `2 wire + a + 1` letters. -/
def wrapLenP (k ℓ a : ℕ) : ℕ := 2 * Λ.wire k ℓ + a + 1

/-- The plain wires of the presented objects: the conjugates, and the objects of the steps and of the carried wires,
of chain lengths `relCL` and `carCL`. -/
def oddWP (k ℓ a : ℕ) : ℕ := max (wrapLenP Λ k ℓ a) (max (Λ.relCL k ℓ + 1) (Λ.carCL k ℓ + 1))

/-- **The plain wires of the memberships** of a graded realization whose presented conjugates have at most `Mw` and
whose objects of the steps and of the carried wires have at most `Mr` plain wires, with left sides of steps of at
most `nr` letters, reduced grade words of carried wires of at most `S` letters and generators of at most `mg` wires
in all. -/
def memD0P (Mw Mr nr S mg : ℕ) : ℕ :=
  max (3 * Mw + 1) (max (Mw * mg) (max (2 * Mr + 2 * Mw ^ nr)
    (max (2 * (1 + redB (2 * nr) * (Mw ^ (2 * nr) * Mr)) + Mw ^ (2 * nr)) (2 * Mr + Mw ^ S))))

/-- **The plain wires of the memberships at the lengths `Λ`.** -/
def oddD0P (k ℓ a mg : ℕ) : ℕ :=
  memD0P (wrapLenP Λ k ℓ a) (max (Λ.relCL k ℓ + 1) (Λ.carCL k ℓ + 1)) (Λ.side k ℓ) (Λ.word k ℓ) mg

theorem memD0P_mono {Mw Mr nr S mg mg' : ℕ} (h : mg ≤ mg') : memD0P Mw Mr nr S mg ≤ memD0P Mw Mr nr S mg' := by
  unfold memD0P
  exact max_le_max le_rfl (max_le_max (Nat.mul_le_mul_left _ h) le_rfl)

theorem oddD0P_mono {k ℓ a mg mg' : ℕ} (h : mg ≤ mg') : oddD0P Λ k ℓ a mg ≤ oddD0P Λ k ℓ a mg' :=
  memD0P_mono h

theorem one_le_wrapLenP (k ℓ a : ℕ) : 1 ≤ wrapLenP Λ k ℓ a := by unfold wrapLenP; omega

theorem wrapLenP_le_oddWP (k ℓ a : ℕ) : wrapLenP Λ k ℓ a ≤ oddWP Λ k ℓ a := le_max_left _ _

theorem relCL_le_oddWP (k ℓ a : ℕ) : Λ.relCL k ℓ + 1 ≤ oddWP Λ k ℓ a := (le_max_left _ _).trans (le_max_right _ _)

theorem carCL_le_oddWP (k ℓ a : ℕ) : Λ.carCL k ℓ + 1 ≤ oddWP Λ k ℓ a := (le_max_right _ _).trans (le_max_right _ _)

/-! ### The parts of `memD0P` -/

section Parts

variable {Mw Mr nr S mg d₀ : ℕ} (h : memD0P Mw Mr nr S mg ≤ d₀)
include h

theorem memD0P_cups : 3 * Mw + 1 ≤ d₀ := (le_max_left _ _).trans h

theorem memD0P_gens : Mw * mg ≤ d₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h

theorem memD0P_nwire : 2 * Mr + 2 * Mw ^ nr ≤ d₀ :=
  (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h

theorem memD0P_overlap : 2 * (1 + redB (2 * nr) * (Mw ^ (2 * nr) * Mr)) + Mw ^ (2 * nr) ≤ d₀ :=
  ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h

theorem memD0P_carried : 2 * Mr + Mw ^ S ≤ d₀ :=
  ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h

end Parts

/-! ### Primitive recursion -/

section Primrec

open SymPlGH.Algorithm

variable {Λ} (hΛ : Λ.Valid) {α : Type} [Primcodable α] {f₁ f₂ f₃ f₄ f₅ : α → ℕ}

theorem memD0P_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄)
    (h₅ : Primrec f₅) : Primrec fun x => memD0P (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x) := by
  unfold memD0P
  have h2n := Primrec.nat_mul.comp (Primrec.const 2) h₃
  have hw2 := primrec₂_natPow.comp h₁ h2n
  exact Primrec.nat_max.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) h₁) (Primrec.const 1))
    (Primrec.nat_max.comp (Primrec.nat_mul.comp h₁ h₅)
      (Primrec.nat_max.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) h₂)
          (Primrec.nat_mul.comp (Primrec.const 2) (primrec₂_natPow.comp h₁ h₃)))
        (Primrec.nat_max.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
            (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (redB_primrec' h2n)
              (Primrec.nat_mul.comp hw2 h₂)))) hw2)
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) h₂) (primrec₂_natPow.comp h₁ h₄)))))

include hΛ

theorem wrapLenP_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) :
    Primrec fun x => wrapLenP Λ (f₁ x) (f₂ x) (f₃ x) := by
  unfold wrapLenP
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (hΛ.wire_primrec' h₁ h₂)) h₃) (Primrec.const 1)

theorem oddWP_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) :
    Primrec fun x => oddWP Λ (f₁ x) (f₂ x) (f₃ x) := by
  unfold oddWP
  exact Primrec.nat_max.comp (wrapLenP_primrec' hΛ h₁ h₂ h₃) (Primrec.nat_max.comp
    (Primrec.nat_add.comp (hΛ.relCL_primrec' h₁ h₂) (Primrec.const 1))
    (Primrec.nat_add.comp (hΛ.carCL_primrec' h₁ h₂) (Primrec.const 1)))

theorem oddD0P_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun x => oddD0P Λ (f₁ x) (f₂ x) (f₃ x) (f₄ x) := by
  unfold oddD0P
  exact memD0P_primrec' (wrapLenP_primrec' hΛ h₁ h₂ h₃) (Primrec.nat_max.comp
      (Primrec.nat_add.comp (hΛ.relCL_primrec' h₁ h₂) (Primrec.const 1))
      (Primrec.nat_add.comp (hΛ.carCL_primrec' h₁ h₂) (Primrec.const 1)))
    (hΛ.side_primrec' h₁ h₂) (hΛ.word_primrec' h₁ h₂) h₄

end Primrec

/-! ### At the lengths of Theorem 44.4 -/

/-- **The memberships have at most `max l_fix (l_cj mg)` plain wires** at the lengths of Step 4 of the proof of
Theorem 44.4: with conjugates of at most `l_cj` plain wires, objects of the steps and of the carried wires of at most
`l_rel`, at most `l_ord` grade wires on a side of a step and reduced grade words of carried wires of at most `l_gw`,
every row of `memD0P` but the conjugates of the generators is at most `l_fix` (`membership_le_fixLen`), and the
conjugates of the generators have at most `l_cj mg`. -/
theorem memD0P_le_fixLen (k c q p nder lgw mg : ℕ) :
    memD0P (conjLen k c q) (relLen k c nder lgw) (ordLen k c) lgw mg ≤
      max (fixLen k c q p nder lgw) (conjLen k c q * mg) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := membership_le_fixLen k c q p nder lgw
  set C := conjLen k c q
  set R := relLen k c nder lgw
  set O := ordLen k c
  have hC := three_le_conjLen k c q
  have hO := two_le_ordLen k c
  have hR := two_le_relLen k c nder lgw
  have p1 : C ^ 2 ≤ C ^ O := Nat.pow_le_pow_right (by omega) hO
  have p2 : 3 * C ≤ C ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hC
  have e : 2 * (1 + redB (2 * O) * (C ^ (2 * O) * R)) + C ^ (2 * O) =
      2 + 2 * redB (2 * O) * R * C ^ (2 * O) + C ^ (2 * O) := by ring
  unfold memD0P
  refine max_le ?_ (max_le (le_max_right _ _) (max_le (h2.trans (le_max_left _ _))
    (max_le (by rw [e]; exact h3.trans (le_max_left _ _)) (h4.trans (le_max_left _ _)))))
  exact le_trans (by omega) (h2.trans (le_max_left _ _))

end SymPlGH.Decision.Loops.Cut
