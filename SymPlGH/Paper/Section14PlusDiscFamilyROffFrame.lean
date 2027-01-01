module

public import SymPlGH.Paper.Section14PlusDiscFamilyROff

/-! ## The front permutation and the offsets at retained positions (Lemma 14.36) -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB)

variable {W A H : Type} [Group H] (pm dm : List W → H) (leaf : Disc W A → Bool)

mutual
/-- Permutation of the front, together with the right offsets in family order. -/
def rOffDisc : Disc W A → ROffFrame H
  | .local _ _ b =>
    let f := rOffBody b
    (f.1, 1 :: f.2)
  | .wrap _ X _ d =>
    let f := rOffDisc d
    (dm X * (f.1 * pm X), 1 :: f.2.map (· * (dm X)⁻¹))
  | .bend X => (dm X * pm X, [1])
  | .pairing d L Y R p =>
    let f := rOffDisc d
    (pm R * pm L, 1 :: (if leaf (.pairing d L Y R p) then f.2.tail else f.2))
  | .bendFront _ d X =>
    let f := rOffDisc d
    (dm X * f.1, 1 :: f.2.map (· * (dm X)⁻¹))

/-- The frame of the juxtaposition in a local disc. -/
def rOffBody : Body W A → ROffFrame H
  | .nil => (1, [])
  | .disc d r =>
    let f := rOffDisc d
    let g := rOffBody r
    (g.1 * f.1, f.2.map (· * g.1⁻¹) ++ g.2)
  | .leg w r =>
    let f := rOffBody r
    (f.1 * pm w, f.2)
end

end SymPlGH.Paper.Section14Record
