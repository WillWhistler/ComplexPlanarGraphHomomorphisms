module

public import SymPlGH.Paper.Section14C8Channel
public import SymPlGH.Paper.Section14Examples
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The matrix `C₈` on two parallel edges: the passages of the label wires and the table

Section 14, the worked instance "The matrix `C₈` on two parallel edges", the paragraphs on the label wires
(Table 17), the table, the permitted lists and the five hypotheses.

**Table 17, the wires `D_{c₁}`, `D_{c₃}` of the square classes.** The square classes are `0, …, 3`; `(0 1)` and `(2 3)`
are transpositions of square classes. Read in the cyclic order `0, 3, 1, 2` (`cyc`, with inverse `pos`), the
permutations of the last column of Table 17 are those of Table 16, for `F₈`:

* `passW_eq`: through a range of the squares at `e_J` the wires pass by `(2 3)` if `J ∈ {0,1}` and by `(0 1)` if
  `J ∈ {2,3}`; read in the cyclic order this is the reflection `L ↦ 2J - L` at the position of `J`;
* `passM_eq`: through `M̂_{f'}` at `X_g` by `1` if `g` is even and by `(0 1)(2 3)` if `g` is odd, the translation by
  `2g`;
* `passColour_eq`: through the left colour wire at `χ_{p,m}` by `1` for `m = 0`, by `(0 1)(2 3)` for `m = 2`, and by
  the cycle `0 → 3 → 1 → 2` or its inverse for odd `m`: the translation by `m`;
* `passRight_eq`: through the right colour wire, for odd `m`, by `(2 3)` on the part `{x₁ = 0}` and by `(0 1)` on the
  other: the reflections at the positions `0` and `1`; these are the two lists of the leaf of `F₈`
  (`Examples14.refl 0`, `Examples14.refl 2`).

**The table** (`table_numbers`): `120 = 8 + 7 · 16` places, `16` names, the term `2√2 · √2/2 · 1 · 4√2 · √2/2 = 8`
(`term_value`), `F(z_J) = 8` at the four tuples `z_J`, `Z = 4^8 · 16 = 2^20` tuples, `S = 4`, and Theorem 12.10
returns `n^q c₊ F(z₀) S = 8 · 4 = 32`, the value `Σ_{x,y} C₈(x,y)²` (`evaluation_returns`).

**The lists.** At `z_J` the two readouts move the names of `D_{c₁}`, `D_{c₃}` by the passage at `e_J` and those of
the algebras by `r₀`; the product of the seven lists is the identity (`lists_product`, (NR3)). Each readout has four
permitted lists, `r₀` or `g ↦ 2 - g` on its algebra and `(2 3)` or `(0 1)` on the wires `D_c`
(`readoutLists_four`); two of them agree on a wire at all its names or at none (`readoutLists_M5`, (M5)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.ExamplesC8

/-! ## The square classes in the cyclic order `0, 3, 1, 2` -/

/-- The square class at a position of the cyclic order `0, 3, 1, 2`. -/
def cyc : ZMod 4 → ZMod 4 := ![0, 3, 1, 2]

/-- The position of a square class in the cyclic order `0, 3, 1, 2`. -/
def pos : ZMod 4 → ZMod 4 := ![0, 2, 3, 1]

theorem cyc_pos : ∀ J : ZMod 4, cyc (pos J) = J := by decide

theorem pos_cyc : ∀ L : ZMod 4, pos (cyc L) = L := by decide

/-- The transposition `(0 1)` of square classes. -/
def swap01 : ZMod 4 → ZMod 4 := ![1, 0, 2, 3]

/-- The transposition `(2 3)` of square classes. -/
def swap23 : ZMod 4 → ZMod 4 := ![0, 1, 3, 2]

/-- The cycle `0 → 3 → 1 → 2 → 0` of square classes. -/
def cycle0312 : ZMod 4 → ZMod 4 := ![3, 2, 0, 1]

/-! ## Table 17 -/

/-- The passage of `D_{c₁}`, `D_{c₃}` through a range of the squares at `e_J`: `(2 3)` if `J ∈ {0,1}`, `(0 1)` if
`J ∈ {2,3}`. -/
def passW (J : ZMod 4) : ZMod 4 → ZMod 4 := if J = 0 ∨ J = 1 then swap23 else swap01

/-- **Through a range of the squares**: read in the cyclic order, the passage at `e_J` is the reflection
`L ↦ 2J - L` at the position of `J`, as for `F₈`. -/
theorem passW_eq : ∀ J K : ZMod 4, passW J K = cyc (2 * pos J - pos K) := by decide

/-- The passage of `D_{c₁}`, `D_{c₃}` through `M̂_{f'}` at `X_g`: `1` if `g` is even, `(0 1)(2 3)` if `g` is odd. -/
def passM (g : ZMod 4) : ZMod 4 → ZMod 4 := if g = 0 ∨ g = 2 then id else swap01 ∘ swap23

/-- **Through `M̂_{f'}`**: the translation by `2g`, as for `F₈`. -/
theorem passM_eq : ∀ g K : ZMod 4, passM g K = cyc (pos K + 2 * g) := by decide

/-- The passage of `D_{c₁}` through the left colour wire at `χ_{p,m}`: `1` for `m = 0`, `(0 1)(2 3)` for `m = 2`, the
cycle `0 → 3 → 1 → 2` for `m = 1` and its inverse for `m = 3`. -/
def passColour (m : ZMod 4) : ZMod 4 → ZMod 4 :=
  if m = 0 then id else if m = 2 then swap01 ∘ swap23 else if m = 1 then cycle0312 else Function.invFun cycle0312

/-- **Through the left colour wire**: the translation by `m` (and by `-m` for `D_{c₃}`), as for `F₈`. -/
theorem passColour_eq : ∀ m K : ZMod 4, passColour m K = cyc (pos K + m) := by
  intro m K
  by_cases h3 : m = 3
  · subst h3
    have inv : ∀ K : ZMod 4, cycle0312 (cyc (pos K + 3)) = K := by decide
    have hinj : Function.Injective cycle0312 := by decide
    show Function.invFun cycle0312 K = _
    conv_lhs => rw [← inv K]
    exact Function.leftInverse_invFun hinj _
  · revert m K
    decide

/-- **The cycle and its inverse**: `cycle0312` is the cycle `0 → 3 → 1 → 2 → 0`, the translation by `1` in the
cyclic order. -/
theorem cycle0312_cycle : cycle0312 0 = 3 ∧ cycle0312 3 = 1 ∧ cycle0312 1 = 2 ∧ cycle0312 2 = 0 := by decide

/-- The passage of `D_{c₁}`, `D_{c₃}` through the right colour wire at `χ_{p,m}` for odd `m`: `(2 3)` on the part
`p = 0` (`x₁ = 0`) and `(0 1)` on the part `p = 1`. -/
def passRight (p : Fin 2) : ZMod 4 → ZMod 4 := if p = 0 then swap23 else swap01

/-- **Through the right colour wire**: read in the cyclic order, the reflections `L ↦ -L` and `L ↦ 2 - L`, the two
lists `r₀`, `r₁` of the leaf of `F₈`. -/
theorem passRight_eq : ∀ (p : Fin 2) (K : ZMod 4),
    passRight p K = cyc (Examples14.refl (if p = 0 then 0 else 2) (pos K)) := by
  intro p K
  simp only [Examples14.refl, Equiv.coe_fn_mk]
  revert p K
  decide

/-! ## The lists at the tuples of the support -/

/-- The reflection `r₀(g) = -g` of the labels of an algebra of a side. -/
def r₀ (g : ZMod 4) : ZMod 4 := -g

/-- The reflection `g ↦ 2 - g` of the labels of an algebra of a side. -/
def r₂ (g : ZMod 4) : ZMod 4 := 2 - g

/-- **(NR3) at the tuples `z_J`**: the product of the seven lists in the order of the front is the identity; on the
wires `D_c` the two readouts both move the names by the passage at `e_J`, an involution, and on each algebra of a
side the box and the readout of the other side both move the names by `r₀`. -/
theorem lists_product : (∀ J K : ZMod 4, passW J (passW J K) = K) ∧ ∀ g : ZMod 4, r₀ (r₀ g) = g := by
  refine ⟨by decide, fun g => neg_neg g⟩

/-- **The permitted lists of a readout** on the algebra of its own side: `r₀` or `g ↦ 2 - g`. -/
def readoutAlgList (a : Fin 2) : ZMod 4 → ZMod 4 := if a = 0 then r₀ else r₂

/-- **The permitted lists of a readout** on the wires `D_c`: `(2 3)` or `(0 1)`. -/
def readoutClassList (b : Fin 2) : ZMod 4 → ZMod 4 := if b = 0 then swap23 else swap01

/-- **A readout has four permitted lists**, the pairs of a list on its algebra and a list on the wires `D_c`, all
different. -/
theorem readoutLists_four : Function.Injective (fun l : Fin 2 × Fin 2 => (readoutAlgList l.1, readoutClassList l.2)) ∧
    Fintype.card (Fin 2 × Fin 2) = 4 := by
  refine ⟨?_, rfl⟩
  have key : ∀ l l' : Fin 2 × Fin 2, (∀ g, readoutAlgList l.1 g = readoutAlgList l'.1 g) →
      (∀ K, readoutClassList l.2 K = readoutClassList l'.2 K) → l = l' := by
    unfold readoutAlgList readoutClassList r₀ r₂
    decide
  intro l l' h
  exact key l l' (fun g => congrFun (congrArg Prod.fst h) g) (fun K => congrFun (congrArg Prod.snd h) K)

/-- **(M5) at a readout**: two permitted lists of a readout agree on a wire of the family at all of its names or at
none. -/
theorem readoutLists_M5 : ∀ a a' b b' : Fin 2,
    ((∀ g, readoutAlgList a g = readoutAlgList a' g) ∨ ∀ g, readoutAlgList a g ≠ readoutAlgList a' g) ∧
      ((∀ K, readoutClassList b K = readoutClassList b' K) ∨ ∀ K, readoutClassList b K ≠ readoutClassList b' K) := by
  unfold readoutAlgList readoutClassList r₀ r₂
  decide

/-! ## The table -/

/-- **One term of the value of the closed diagram**: `2√2 · (√2/2) · 1 · 4√2 · (√2/2) = 8`, the coordinates of
`B_{f'}`, of the closed tree of `y`, of `B_E`, of `B_f` and of the closed tree of `x`. -/
theorem term_value : 2 * Real.sqrt 2 * (Real.sqrt 2 / 2) * 1 * (4 * Real.sqrt 2) * (Real.sqrt 2 / 2) = 8 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e : 2 * Real.sqrt 2 * (Real.sqrt 2 / 2) * 1 * (4 * Real.sqrt 2) * (Real.sqrt 2 / 2) =
      (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2) * 2 := by ring
  rw [e, h]
  norm_num

/-- **The counts of the table**: eight places for the starts and sixteen for each of the seven leaves, `120` in all;
the label set has sixteen elements (four labels for each of the four label wires); the lists are `4 · 4 = 16`
choices (four at each readout, one at each of the other five leaves), so that `Z` has `4^8 · 16 = 2^20` tuples. -/
theorem table_numbers : 8 + 7 * 16 = 120 ∧ 4 * 4 = 16 ∧ 4 ^ 8 * 16 = 2 ^ 20 := by
  norm_num

/-- **Theorem 12.10 returns the value**: `q = 0`, `c₊ = 1`, `F(z₀) = 8`, `S = 4`, and `n^q c₊ F(z₀) S = 32`, which is
the sum `Σ_J F(z_J)` over the four tuples of the support and the value `Σ_{x,y} C₈(x,y)²` of the instance. -/
theorem evaluation_returns :
    (8 : GaussianInt) ^ 0 * 1 * 8 * 4 = ∑ _J : Fin 4, (8 : GaussianInt) ∧
      (8 : GaussianInt) ^ 0 * 1 * 8 * 4 = ∑ x : Fin 8, ∑ y : Fin 8, c8 x y ^ 2 := by
  refine ⟨by decide, ?_⟩
  rw [c8_value]
  decide

end SymPlGH.Paper.ExamplesC8
