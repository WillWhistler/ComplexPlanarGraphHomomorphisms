module

public import SymPlGH.Paper.Section14DecorationsProgramRun

/-!
# Lemma 14.47: decorations (Section 14.10)

The printed statement: for every tuple of `Inv₀` and every node `Y` of the program there is a function `ν_Y` from the
letters of `Y` to the numbers, and for every occurrence `o` of `Y` a bijection `a_o` of the set of the numbers, such
that the name at `o` of every letter of `Y` is the image under `a_o` of its value under `ν_Y`. For a leaf of the
program, `ν_Y` consists of labels at starts, moved by such bijections. For a concatenation `Y = Y₁ Y₂` there are
bijections `b₁, b₂` with `ν_Y = b_i ∘ ν_{Y_i}` on the letters of `Y_i`, and for a dual one bijection `b` of this kind.
Each of the bijections `a_o, b₁, b₂, b` is a product of lists of leaves and of their inverses, in an order that does not
depend on the labels. It is obtained by polynomially many multiplications of bijections of the set of the numbers, each
of two bijections that are lists of leaves, their inverses, or products obtained before, and the sequence of these
multiplications does not depend on the labels.

`lemma_14_47` states it for the data of the proof (`RibbonDiagram`, with the conditions `RibbonDiagram.PathsWF` on the
ribbons). The tuple enters through the lists of the leaves `lst` and through the comparisons of names: `J Y x x' g`
says that every letter of `Y` has at `x'` the image under `g` of its name at `x`, and `St Y x g` the same for the label
at the start of the run of a leaf of the program; `RibbonDiagram.Names` collects the facts of Lemma 14.45 that the proof
uses. `ν_Y` is the names at the reference occurrence of `Y`, the first of its path. The bijections are `aOcc` (of an
occurrence), `bSlot` (of a slot: the two parts of a concatenation, the node of a dual) and `wLeaf` (moving the label at
the start of the run of a leaf of the program). The sequence of the multiplications is `RibbonDiagram.slp`, a function
of the diagram alone, of length at most six times its size; after it, one multiplication for each slot of an
occurrence gives the bijection of the occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open RibbonDiagram

/-- **Lemma 14.47 (decorations).** -/
theorem lemma_14_47_core (D : RibbonDiagram) (hD : D.PathsWF) :
    D.slp.length ≤ 6 * D.diagSize ∧
    ∀ {H : Type} [Group H] (lst : ℕ → H) (J : ℕ → Occ → Occ → H → Prop) (St : ℕ → Occ → H → Prop),
      D.Names lst J St →
      -- the names at every occurrence, from the names `ν_Y` at the reference occurrence
      (∀ Y x0, (D.path Y).head? = some x0 → ∀ x ∈ D.path Y, J Y x0 x (D.aOcc lst Y x.1 x.2)) ∧
      -- a leaf of the program: the label at the start of its run, moved by a bijection
      (∀ Y, D.progNode Y = .leaf → ∀ x0, (D.path Y).head? = some x0 → St Y x0 (D.wLeaf lst Y)) ∧
      -- a slot of a concatenation or of a dual: `ν_Y = b ∘ ν_{Y_i}` on the letters of `Y_i`
      (∀ Y c ch, Y < D.nNodes → D.slotChild Y c = some ch → 0 < D.len ch → ∀ x0 xc,
        (D.path Y).head? = some x0 → (D.path ch).head? = some xc →
        J ch xc (partOcc Y c x0) (D.bSlot lst Y c ch)) ∧
      -- products of the lists of the leaves, in an order fixed by the diagram
      (∀ Y s o, D.aOcc lst Y s o = FreeGroup.lift lst (D.aOcc FreeGroup.of Y s o)) ∧
      (∀ Y c ch, D.bSlot lst Y c ch = FreeGroup.lift lst (D.bSlot FreeGroup.of Y c ch)) ∧
      (∀ Y, D.wLeaf lst Y = FreeGroup.lift lst (D.wLeaf FreeGroup.of Y)) ∧
      -- obtained by the multiplications of the sequence, which the diagram fixes
      (∀ Y c ch, Y < D.nNodes → D.slotChild Y c = some ch →
        runInstrs D.slp (env0 lst) (8, Y, c, 0) = D.bSlot lst Y c ch) ∧
      (∀ Y, Y < D.nNodes → D.progNode Y = .leaf → runInstrs D.slp (env0 lst) (9, Y, 0, 0) = D.wLeaf lst Y) ∧
      (∀ Y, Y < D.nNodes → ∀ x ∈ D.path Y,
        runInstrs (D.slp ++ D.occCode Y x.1 x.2) (env0 lst) (10, 0, 0, x.1.length) = D.aOcc lst Y x.1 x.2 ∧
          (D.occCode Y x.1 x.2).length ≤ D.nNodes) := by
  refine ⟨length_slp, fun {H} _ lst J St hN => ⟨fun Y x0 hx0 x hx => names_eq hD hN hx0 hx,
    fun Y h x0 hx0 => nu_leaf hD hN h hx0, fun Y c ch hY h hl x0 xc hx0 hxc => nu_slot hD hN hY h hl hx0 hxc,
    fun Y s o => aOcc_word lst Y s o, fun Y c ch => bSlot_word lst Y c ch, fun Y => wLeaf_word lst Y,
    fun Y c ch hY h => D.slp_bSlot lst hD hY h, fun Y hY h => D.slp_wLeaf lst hD hY h,
    fun Y hY x hx => ⟨D.run_occCode lst hD x.1 Y x.2 hY hx, ?_⟩⟩⟩
  rw [length_occCode]
  have := length_occ_le hD x.1 Y x.2 hY hx
  omega

end SymPlGH.Paper.Decorations
