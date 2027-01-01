module

public import SymPlGH.Core.Finite.FiniteRankOneSequence
public import SymPlGH.Problem.Binary.BinaryMatchgateFourForms

/-!
# Adjacent minors of symmetric parity signatures

For a symmetric signature supported on one Hamming-weight parity, the
two-step coefficient sequence is the natural object in the symmetric
matchgate normal form. Vanishing adjacent minors give a geometric
progression or a final spike. The connection from a matchgate chart to
these minors is a separate Pfaffian identity.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open SymPlGH.Statement SymPlGH.Core

variable {K : Type} [Field K]

/-- The coefficient at Hamming weight `k`, read at a canonical input. -/
def binaryWeightCoefficient (g : Statement.Signature K 2) (k : ℕ) : K :=
  g.table (binaryCanonicalAssignment g.arity k)

omit [Field K] in
/-- A symmetric signature is determined by its weight coefficients. -/
theorem IsBinarySymmetric.table_eq_weightCoefficient
    (g : Statement.Signature K 2) (hsym : IsBinarySymmetric g)
    (x : Fin g.arity → Fin 2) :
    g.table x = binaryWeightCoefficient g (binaryOneCount x) := by
  apply hsym
  exact (binaryOneCount_canonical g.arity (binaryOneCount x)
    (binaryOneCount_le_arity x)).symm

/-- The occupied parity and the rank-one adjacent-minor equations for
the weight sequence. These equations are stated independently of any
particular Pfaffian presentation. -/
def HasBinaryMatchgateAdjacentMinors (g : Statement.Signature K 2) : Prop :=
  IsBinarySymmetric g ∧
    ∃ p : Fin 2,
      (∀ x : Fin g.arity → Fin 2,
        binaryOneCount x % 2 ≠ p.val → g.table x = 0) ∧
      (let m := (g.arity - p.val) / 2
       ∀ i j : ℕ, i + 1 ≤ m → j + 1 ≤ m →
         binaryWeightCoefficient g (p.val + 2 * i) *
           binaryWeightCoefficient g (p.val + 2 * (j + 1)) =
         binaryWeightCoefficient g (p.val + 2 * (i + 1)) *
           binaryWeightCoefficient g (p.val + 2 * j))

/-- The constant-coefficient recurrence in Cai–Gorenstein, *Matchgates
Revisited*, Theorem 9, with its parity condition stated on the actual
Boolean table. This predicate does not assert matchgate realizability. -/
def HasBinaryMatchgateFirstOrder (g : Statement.Signature K 2) : Prop :=
  IsBinarySymmetric g ∧
    ∃ p : Fin 2,
      (∀ x : Fin g.arity → Fin 2,
        binaryOneCount x % 2 ≠ p.val → g.table x = 0) ∧
      HasFiniteFirstOrderRelation
        (fun i => binaryWeightCoefficient g (p.val + 2 * i))
        ((g.arity - p.val) / 2)

/-- The published first-order condition and the adjacent-minor
condition are equivalent for the finite occupied parity sequence. -/
theorem binaryMatchgate_firstOrder_iff_adjacentMinors
    (g : Statement.Signature K 2) :
    HasBinaryMatchgateFirstOrder g ↔
      HasBinaryMatchgateAdjacentMinors g := by
  unfold HasBinaryMatchgateFirstOrder HasBinaryMatchgateAdjacentMinors
  constructor
  · rintro ⟨hsym, p, hparity, hrec⟩
    exact ⟨hsym, p, hparity,
      (finite_rankOne_iff_firstOrder
        (fun i => binaryWeightCoefficient g (p.val + 2 * i))
        ((g.arity - p.val) / 2)).mpr hrec⟩
  · rintro ⟨hsym, p, hparity, hminor⟩
    exact ⟨hsym, p, hparity,
      (finite_rankOne_iff_firstOrder
        (fun i => binaryWeightCoefficient g (p.val + 2 * i))
        ((g.arity - p.val) / 2)).mp hminor⟩

private theorem parity_index
    (n k : ℕ) (p : Fin 2) (hp : p.val ≤ n)
    (hk : k ≤ n) (hparity : k % 2 = p.val) :
    ∃ i ≤ (n - p.val) / 2, k = p.val + 2 * i := by
  refine ⟨(k - p.val) / 2, ?_, ?_⟩
  · omega
  · have hpbound : p.val < 2 := p.isLt
    omega

/-- The table-level consequence of the adjacent-minor equations.
The parity restriction and the terminal spike are kept explicit. -/
theorem HasBinaryMatchgateAdjacentMinors.table_geometric_or_last
    (g : Statement.Signature K 2) (hn : 1 ≤ g.arity)
    (h : HasBinaryMatchgateAdjacentMinors g) :
    ∃ p : Fin 2,
      (∃ c r : K, ∀ x : Fin g.arity → Fin 2,
        g.table x =
          if binaryOneCount x % 2 = p.val then
            c * r ^ ((binaryOneCount x - p.val) / 2)
          else 0) ∨
      (∃ c : K, ∀ x : Fin g.arity → Fin 2,
        g.table x =
          if binaryOneCount x =
              p.val + 2 * ((g.arity - p.val) / 2) then c else 0) := by
  obtain ⟨hsym, p, hparity, hminor⟩ := h
  have hp : p.val ≤ g.arity := by have := p.isLt; omega
  obtain hgeom | hlast := finite_rankOne_geometric_or_last
    (fun i => binaryWeightCoefficient g (p.val + 2 * i))
    ((g.arity - p.val) / 2) hminor
  · obtain ⟨c, r, hcoeff⟩ := hgeom
    refine ⟨p, Or.inl ⟨c, r, ?_⟩⟩
    intro x
    by_cases hpx : binaryOneCount x % 2 = p.val
    · obtain ⟨i, hi, hweight⟩ := parity_index g.arity
        (binaryOneCount x) p hp (binaryOneCount_le_arity x) hpx
      rw [hsym.table_eq_weightCoefficient g x, hweight, hcoeff i hi]
      have hmod : (p.val + 2 * i) % 2 = p.val := by
        have := p.isLt
        omega
      simp only [ite_eq_left hmod]
      simp
    · rw [hparity x hpx]
      simp [hpx]
  · obtain ⟨c, hcoeff⟩ := hlast
    refine ⟨p, Or.inr ⟨c, ?_⟩⟩
    intro x
    by_cases hpx : binaryOneCount x % 2 = p.val
    · obtain ⟨i, hi, hweight⟩ := parity_index g.arity
        (binaryOneCount x) p hp (binaryOneCount_le_arity x) hpx
      rw [hsym.table_eq_weightCoefficient g x, hweight, hcoeff i hi]
      by_cases him : i = (g.arity - p.val) / 2
      · simp [him]
      · simp [him]
    · have hnot : binaryOneCount x ≠
          p.val + 2 * ((g.arity - p.val) / 2) := by
        intro heq
        have hpbound : p.val < 2 := p.isLt
        omega
      rw [hparity x hpx]
      simp [hnot]

end SymPlGH.GHStatement
