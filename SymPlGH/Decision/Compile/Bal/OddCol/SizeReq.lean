module

public import SymPlGH.Decision.Compile.Bal.Graded.Requests
public import SymPlGH.Decision.Compile.Bal.OddBranchB
public import SymPlGH.Paper.Section44MembershipRows

/-!
# The letter lists of the requests of a grading part

Section 44, Step 5 of the proof of Theorem 44.4, and Table 44.lengths: every request of a completed grading part
(`reqList`) is a membership of the grading letters, of the blocks of the presentations, of the checks of the rules
and of the overlaps (`reqMems`), of the input letters (`ansMems`) or of the answer tests of the decoding at the
layout of the shape (`ansTestsAll`). So when the memberships without further tensors and those of the decoding have
at most `fixB` plain wires in their two strings, and the conjugates of the generators at most `genB`
(`MemRows fixB genB`), each of the two letter lists of every request has at most `max fixB genB` letters
(`reqList_length_le`).

The bound of the memberships is its own integer, apart from the length of the generators (Table F.oddweight, rows 22
and 25). On the library path it is `reqLenLib x`, the word length `d₀` of the memberships of Lemma 43.7 at the sum
of the corners, `detD0` at the integers of the odd branch (`reqLenLib_computable`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Paper.PrintedRows

/-- Both letter lists of a membership of at most `B` plain wires have at most `B` letters. -/
theorem lengths_le_of_memWiresOf {m : List ℕ × List ℕ × List MTok} {B : ℕ} (h : memWiresOf m ≤ B) :
    m.1.length ≤ B ∧ m.2.1.length ≤ B := by
  unfold memWiresOf at h
  omega

/-- **The letter lists of the requests of a grading part** (Table 44.lengths): at a shape with the layout `lay`
whose memberships are within `MemRows fixB genB`, both letter lists of every request have at most `max fixB genB`
letters. -/
theorem reqList_length_le {fixB genB : ℕ} {s : Shape} {g : GPart} {lay : Cols.ColsLayout}
    (hl : s.layout Cols.ColsLayout = some lay) (h : MemRows fixB genB s g lay) :
    ∀ m ∈ reqList s g, m.1.length ≤ max fixB genB ∧ m.2.1.length ≤ max fixB genB := by
  intro m hm
  have hfix : ∀ m ∈ fixMems s g, m.1.length ≤ max fixB genB ∧ m.2.1.length ≤ max fixB genB := fun m hm =>
    lengths_le_of_memWiresOf ((h.fix_le m hm).trans (le_max_left _ _))
  unfold reqList at hm
  rw [hl] at hm
  simp only [List.mem_append, Option.elim] at hm
  rcases hm with (hm | hm) | hm
  · rcases mem_reqMems_cases s g hm with hm | hm
    · exact hfix m hm
    · exact lengths_le_of_memWiresOf ((h.gen_le m hm).trans (le_max_right _ _))
  · obtain ⟨a, ha, hm⟩ := List.mem_flatMap.1 hm
    exact hfix m (mem_ansMems_fix s g ha hm)
  · split_ifs at hm with hb
    · exact absurd hm List.not_mem_nil
    · obtain ⟨t, ht, hm⟩ := List.mem_flatMap.1 hm
      exact lengths_le_of_memWiresOf ((h.dec_le m (mem_decMems ht hm)).trans (le_max_left _ _))

/-! ### The bounds of the memberships -/

/-- **The word length of the memberships of the odd branch** (Theorem 44.4, Lemma 43.7): the bound `detD0` of the
memberships at the sum of the corners, at `2q` chains of dimension at most `p`, reference dimension `k`, relators of
length at most `ℓ`, alphabet letters of chain length at most `4q + 4` and prescribed pairs of total word length at most
`2 oddQLen₀`. -/
noncomputable def reqLenLib (x : OddInts) : ℕ :=
  detD0 (2 * oddTableQ x.1 x.2.1) (oddDimP (oddTableQ x.1 x.2.1)) (oddTableK (oddTableQ x.1 x.2.1))
    (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
    (4 * oddTableQ x.1 x.2.1 + 4) (2 * oddQLen₀ x)

/-- The word length of the memberships of the odd branch is computable. -/
theorem reqLenLib_computable : Computable reqLenLib := by
  have hq := oddTableQ_primrec' (f := fun x : OddInts => x) Primrec.id
  have hk := oddTableK_primrec.comp hq
  exact (detD0_computable.comp (Primrec.pair (Primrec.nat_mul.comp (Primrec.const 2) hq)
    (Primrec.pair (Primrec.nat_max.comp hk (oddTableP_primrec.comp hq)) (Primrec.pair hk
      (Primrec.pair (oddRelLen_primrec' (f := fun x : OddInts => x) Primrec.id)
        (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hq) (Primrec.const 4))
          (Primrec.nat_mul.comp (Primrec.const 2) oddQLen₀_primrec)))))).to_comp).of_eq fun _ => rfl

end SymPlGH.Decision.Compile.Bal.OddCol
