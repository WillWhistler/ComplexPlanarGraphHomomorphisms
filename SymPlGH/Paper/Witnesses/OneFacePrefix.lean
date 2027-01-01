module

public import SymPlGH.Paper.Witnesses.PrefixPolytime
public import SymPlGH.Problem.Counting.CountingPathEvaluator

/-!
# Colour weights and prefix sums in a reading order

The native witnesses of a coordinate (Section 48, from the count of
Section 39): with `D₀ = unitScale`, `D = tableScale`, the integer
`[D₀ D^|E| ∏ M_{σ(u)σ(v)}]_j` is the colour weight of a colouring `σ`. In a
reading order of the vertices each colour is a block of `b` bits, `2^b > q - 1`;
a prefix of the concatenated blocks fixes the colours of the first vertices
read and the leading bits of the next one. Its prefix sum is the sum of the
colour weights of the colourings whose blocks extend it. Codes of values at
least `q` extend no colouring and so count zero.

`ColourPrefixProgram` packages a polynomial-time reading order and a
polynomial-time prefix sum; it is what the one-face hypothesis provides.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.GHStatement.CountingEvaluation
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {q : ℕ} (P : Presentation q) (j : Fin P.field.dimension)

/-- **The colour weight** of a colouring: `[D₀ D^|E| ∏ₑ M_{σ(s e) σ(d e)}]_j`,
as the integer sum of the path weights of the colouring. -/
noncomputable def colourWeight (G : PlaneGraphInput) (σ : Fin G.val.vertices → Fin q) : ℤ :=
  ∑ p : Fin G.val.edges.length → Fin P.field.dimension,
    pathWeight P G.val.vertices G.val.edges.length (inputSrc G) (inputDst G) j σ p

theorem cast_colourWeight (G : PlaneGraphInput) (σ : Fin G.val.vertices → Fin q) :
    ((colourWeight P j G σ : ℤ) : ℚ) =
      (unitScale P : ℚ) * (tableScale P : ℚ) ^ G.val.edges.length *
        P.field.coordinates (∏ e : Fin G.val.edges.length,
          P.interaction.table (σ (inputSrc G e)) (σ (inputDst G e))) j := by
  rw [colourWeight]
  push_cast
  rw [← List.prod_ofFn, coordinates_listProd, List.map_ofFn, ofFn_prod_mulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [pathWeight, Function.comp_apply, Int.cast_mul, Int.cast_prod, cast_intTable,
      cast_intUnit,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold entryMatrix
  ring

/-- The number of bits of a colour block. -/
def colourBits (q : ℕ) : ℕ := Nat.size q

/-- A colour fits in `colourBits q` binary digits. -/
theorem lt_two_pow_colourBits {q : ℕ} (c : Fin q) : (c : ℕ) < 2 ^ colourBits q :=
  lt_of_lt_of_le c.isLt (Nat.lt_size_self q).le

/-- The block of a value: its `b` binary digits, the most significant first. -/
def colourCode (b c : ℕ) : List Bool := List.ofFn fun i : Fin b => c.testBit (b - 1 - i)

theorem colourCode_length (b c : ℕ) : (colourCode b c).length = b := by simp [colourCode]

/-- The blocks of a colouring in the reading order `order`. -/
def readCode (n : ℕ) (order : List ℕ) (σ : Fin n → Fin q) : List Bool :=
  order.flatMap fun v => if h : v < n then colourCode (colourBits q) (σ ⟨v, h⟩) else []

/-- **The prefix sum** in the reading order `order`: the sum of the colour
weights of the colourings whose blocks extend `u`. -/
noncomputable def condSum (G : PlaneGraphInput) (order : List ℕ) (u : List Bool) : ℤ := by
  classical
  exact ∑ σ : Fin G.val.vertices → Fin q,
    if u <+: readCode G.val.vertices order σ then colourWeight P j G σ else 0

/-- A reading order: every vertex exactly once. -/
def IsReadingOrder (n : ℕ) (order : List ℕ) : Prop := order.Perm (List.range n)

/-- The encoding of public plane graphs, bit by bit. -/
noncomputable abbrev graphBits : BitEncoding PlaneGraphInput :=
  SymPlGH.Bridge.bitizedEncoding encodePlaneGraphInput encodePlaneGraphInput_injective

/-- **Polynomial-time prefix sums of the colour weights of a coordinate**: a
polynomial-time reading order of the vertices and a polynomial-time prefix sum
in that order. -/
structure ColourPrefixProgram where
  order : Program PlaneGraphInput (List ℕ) graphBits (listBitEncoding natBitEncoding)
  order_isReadingOrder : ∀ G, IsReadingOrder G.val.vertices (order.run G)
  prefixSum : Program (PlaneGraphInput × List Bool) ℤ
      (prodBitEncoding graphBits pathBits) intBitEncoding
  prefixSum_spec : ∀ G u, u.length ≤ G.val.vertices * colourBits q →
    prefixSum.run (G, u) = condSum P j G (order.run G) u

end SymPlGH.Paper.Witnesses
