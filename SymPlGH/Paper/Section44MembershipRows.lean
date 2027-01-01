module

public import SymPlGH.Decision.Compile.Bal.Graded.DecCheck

/-!
# The memberships of a certificate of Theorem 44.4 and their plain wires (Table 44.lengths, row 24b)

Step 5 of the proof of Theorem 44.4 counts the plain wires in the two strings of each membership of the
certificate (Table 44.lengths). The checker computes every membership that a grading part asks for
from the codes of the shape: the memberships of the grading letters, the blocks of the presentations,
the checks of the rules and the overlaps (`reqMems`), those of the input letters (`ansMems`), and
those of the answer tests of the decoding (`ansTestsAll`). Each membership is a map between two
letter lists; a witness of it is a generated expression with the same two letter lists (`witnessed`).

The memberships are sorted by the place where the checker forms them:

* `genMems`: the conjugates of the generators of the plain calculus by a grade wire (the second row of
  Table 44.lengths, the one that grows with `λ`);
* `fixMems`: all other memberships of the grading part (the third to fifth rows, without further
  tensors);
* `decMems`: the memberships of the answer tests of the decoding at a layout (the map in an answer,
  the last row).

`MemRows fixB genB` bounds the plain wires of the two strings together by `fixB` on `fixMems` and
`decMems` and by `genB` on `genMems` (row 24b of Table 45.bounds and the second row of Table 44.lengths).
The three lists cover every membership that the checker asks for (`mem_reqMems_cases`,
`mem_ansMems_fix`, `fixMems_sub`, `genMems_sub`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded

/-- **The conjugates of the generators of the plain calculus by a grade wire**: the memberships of every
grading letter at the generators of the shape (Table 44.lengths, second row). -/
def genMems (s : Shape) (g : GPart) : List (List ℕ × List ℕ × List MTok) :=
  (List.range g.lets.length).flatMap fun li =>
    s.catGens.flatMap fun e =>
      memsOf (wpj (ltabOf s g) (g.lets.getD li default) g.wraps li e.1)
        (wpj (ltabOf s g) (g.lets.getD li default) g.wraps li e.2.1)
        (fmT (ltabOf s g) (g.lets.getD li default) (LTab.tslot e.1 e.2.1 e.2.2))

/-- **The memberships of the grading part without further tensors**: those of the grading letters other
than the conjugates of the generators, the blocks of the presented wraps and of the objects of the rules,
the checks of the rules, the overlaps and the memberships of the input letters (Table 44.lengths, third
to fifth rows). -/
def fixMems (s : Shape) (g : GPart) : List (List ℕ × List ℕ × List MTok) :=
  ((List.range g.lets.length).flatMap fun li =>
    letMems (ltabOf s g) (g.lets.getD li default) g.wraps li (objCodes s) [] ++
      g.wraps.flatMap fun w => if w.1 = li then wrapMems (g.lets.getD li default) w else []) ++
  g.rules.flatMap ruleMems ++ g.rules.flatMap (ruleNMems (ltabOf s g) g.lets g.wraps (objCodes s) g.fac) ++
  (overlaps g.fac).flatMap (ovlMem (ltabOf s g) g.lets g.wraps g.rules g.fac) ++
  g.ans.flatMap (ansMems (ltabOf s g) g.lets g.wraps g.fac)

/-- **The memberships of the answer tests of the decoding** at the layout `lay` (Table 44.lengths, last
row: a map in an answer). -/
def decMems (s : Shape) (g : GPart) (lay : Cols.ColsLayout) : List (List ℕ × List ℕ × List MTok) :=
  (ansTestsAll s g lay).flatMap Prod.fst

/-- The plain wires of the two strings of a membership: the letters of its source and of its target. -/
def memWiresOf (m : List ℕ × List ℕ × List MTok) : ℕ := m.1.length + m.2.1.length

/-- **The plain wires of the memberships of a certificate** (Table 45.bounds, row 24b, and Table
44.lengths): at most `fixB` in the two strings of a membership without further tensors and of a
membership of the decoding, at most `genB` for the conjugate of a generator of the plain calculus. -/
structure MemRows (fixB genB : ℕ) (s : Shape) (g : GPart) (lay : Cols.ColsLayout) : Prop where
  /-- Row 24b: the memberships without further tensors. -/
  fix_le : ∀ m ∈ fixMems s g, memWiresOf m ≤ fixB
  /-- Row 24b: the memberships of the answer tests of the decoding. -/
  dec_le : ∀ m ∈ decMems s g lay, memWiresOf m ≤ fixB
  /-- The conjugates of the generators of the plain calculus by a grade wire. -/
  gen_le : ∀ m ∈ genMems s g, memWiresOf m ≤ genB

/-! ### The three lists cover the memberships of the checker -/

theorem mem_letMems_cases {V : LTab} {ℓ : GLetC} {W : List WrapC} {li : ℕ} {objs : List ℕ}
    {gens : List (List ℕ × List ℕ × ℕ)} {m : List ℕ × List ℕ × List MTok} (hm : m ∈ letMems V ℓ W li objs gens) :
    m ∈ letMems V ℓ W li objs [] ∨
      m ∈ gens.flatMap fun e => memsOf (wpj V ℓ W li e.1) (wpj V ℓ W li e.2.1) (fmT V ℓ (LTab.tslot e.1 e.2.1 e.2.2)) := by
  simp only [letMems, List.mem_append, List.flatMap_nil, List.not_mem_nil, or_false] at hm ⊢
  tauto

theorem letMems_nil_sub {V : LTab} {ℓ : GLetC} {W : List WrapC} {li : ℕ} {objs : List ℕ}
    {gens : List (List ℕ × List ℕ × ℕ)} {m : List ℕ × List ℕ × List MTok} (hm : m ∈ letMems V ℓ W li objs []) :
    m ∈ letMems V ℓ W li objs gens := by
  simp only [letMems, List.mem_append, List.flatMap_nil, List.not_mem_nil, or_false] at hm ⊢
  tauto

/-- **Every membership of the grading part is a membership without further tensors or the conjugate of
a generator.** -/
theorem mem_reqMems_cases (s : Shape) (g : GPart) {m : List ℕ × List ℕ × List MTok} (hm : m ∈ reqMems s g) :
    m ∈ fixMems s g ∨ m ∈ genMems s g := by
  simp only [reqMems, List.mem_append, List.mem_flatMap, List.mem_range] at hm
  simp only [fixMems, genMems, List.mem_append, List.mem_flatMap, List.mem_range]
  rcases hm with (((⟨li, hli, hm | hm⟩ | hm) | hm) | hm)
  · rcases mem_letMems_cases hm with h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨li, hli, Or.inl h⟩))))
    · obtain ⟨e, he, h⟩ := List.mem_flatMap.1 h
      exact Or.inr ⟨li, hli, e, he, h⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨li, hli, Or.inr hm⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
  · exact Or.inl (Or.inl (Or.inr hm))

/-- The memberships of the input letters are memberships without further tensors. -/
theorem mem_ansMems_fix (s : Shape) (g : GPart) {a : AnsC} (ha : a ∈ g.ans) {m : List ℕ × List ℕ × List MTok}
    (hm : m ∈ ansMems (ltabOf s g) g.lets g.wraps g.fac a) : m ∈ fixMems s g := by
  unfold fixMems
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, hm⟩)

/-- **The memberships without further tensors are memberships that the checker asks for.** -/
theorem fixMems_sub (s : Shape) (g : GPart) {m : List ℕ × List ℕ × List MTok} (hm : m ∈ fixMems s g) :
    m ∈ reqMems s g ∨ ∃ a ∈ g.ans, m ∈ ansMems (ltabOf s g) g.lets g.wraps g.fac a := by
  simp only [fixMems, List.mem_append, List.mem_flatMap, List.mem_range] at hm
  simp only [reqMems, List.mem_append, List.mem_flatMap, List.mem_range]
  rcases hm with ((((⟨li, hli, hm | hm⟩ | hm) | hm) | hm) | hm)
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨li, hli, Or.inl (letMems_nil_sub hm)⟩)))
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨li, hli, Or.inr hm⟩)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
  · exact Or.inl (Or.inl (Or.inr hm))
  · exact Or.inl (Or.inr hm)
  · exact Or.inr hm

/-- **The conjugates of the generators are memberships that the checker asks for.** -/
theorem genMems_sub (s : Shape) (g : GPart) {m : List ℕ × List ℕ × List MTok} (hm : m ∈ genMems s g) :
    m ∈ reqMems s g := by
  simp only [genMems, List.mem_flatMap, List.mem_range] at hm
  obtain ⟨li, hli, e, he, hm⟩ := hm
  simp only [reqMems, List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inl (Or.inl (Or.inl ⟨li, hli, Or.inl ?_⟩))
  simp only [letMems, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inr ⟨e, he, hm⟩)

/-- The memberships of the answer tests at a layout are those of `decMems`. -/
theorem mem_decMems {s : Shape} {g : GPart} {lay : Cols.ColsLayout} {t} (ht : t ∈ ansTestsAll s g lay)
    {m : List ℕ × List ℕ × List MTok} (hm : m ∈ t.1) : m ∈ decMems s g lay :=
  List.mem_flatMap.2 ⟨t, ht, hm⟩

end SymPlGH.Paper.PrintedRows
