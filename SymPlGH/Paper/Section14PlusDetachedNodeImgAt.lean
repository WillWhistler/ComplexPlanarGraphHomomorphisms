module

public import SymPlGH.Paper.Section14PlusDetachedLetterImg

/-!
# The letters of a detached tree at its disc, range by range (Section 14.10, Lemma 14.47)

`detNodeImg` read on the ranges of leaves of the expansion of a detached tree: the copies in the last local tensor of
`incl`, `1_{A^∨}`, `one` (`detNodeImg_top`) and of `two` (`detNodeImg_two`), the letters of the tree map at the disc of
the tree (`detNodeImg_tree`), and the letters of `χ_Y` and `1_Y` at the letter of the target of the tree map of their
letter of the string (`detNodeImg_cl`, `detNodeImg_iy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (tl : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (i : ℕ) (m : Letter) (t : RTree) (G : List ℕ) (Y : List (ℕ × Bool)) (o : ℕ) {tm : CExpr P.R.signature} {jt : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐨𝐓" => o + (Cat.wl m).length + 10
local notation "𝐨𝐂" => o + (Cat.wl m).length + 10 + leafCount tm + 2
local notation "𝐨𝐖" => o + (Cat.wl m).length + 10 + leafCount tm + 2 + leafCount (Cat.crossLeft ws (Cat.side m) false Y)

variable (htm : Cat.treeMap ws tl i (Cat.side m) t 2 = some (tm, jt))
include htm

theorem detNodeImg_top {x : ℕ × ℕ} (h1 : o ≤ x.1) (h2 : x.1 < 𝐨𝐓) :
    detNodeImg Cat ws tl i m t G Y o x = some ([Step.compL], x.1 - o, x.2) := by
  unfold detNodeImg
  simp only [htm, Option.map_some, Option.getD_some]
  rw [if_neg (by omega), if_pos h2]

theorem detNodeImg_tree {x : ℕ × ℕ} (h1 : 𝐨𝐓 ≤ x.1) (h2 : x.1 < 𝐨𝐓 + leafCount tm) :
    detNodeImg Cat ws tl i m t G Y o x = detTreeImg Cat ws tl i (Cat.side m) t 2 𝐨𝐓 G [Step.compR, Step.tens_l] x := by
  unfold detNodeImg
  simp only [htm, Option.map_some, Option.getD_some]
  rw [if_neg (by omega), if_neg (by omega), if_pos h2]

theorem detNodeImg_cl {x : ℕ × ℕ} (h1 : 𝐨𝐂 ≤ x.1) (h2 : x.1 < 𝐨𝐖) :
    detNodeImg Cat ws tl i m t G Y o x =
      (crossLeftIdx Cat ws (Cat.side m) false Y.reverse 𝐨𝐂 x).bind (detFrontImg Cat ws tl i (Cat.side m) t 𝐨𝐓 G) := by
  unfold detNodeImg
  simp only [htm, Option.map_some, Option.getD_some]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]

theorem detNodeImg_two {x : ℕ × ℕ} (h1 : 𝐨𝐖 ≤ x.1) (h2 : x.1 < 𝐨𝐖 + 5) :
    detNodeImg Cat ws tl i m t G Y o x = some ([Step.compL], (Cat.wl m).length + 13 + (x.1 - 𝐨𝐖), x.2) := by
  unfold detNodeImg
  simp only [htm, Option.map_some, Option.getD_some]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]

theorem detNodeImg_iy {x : ℕ × ℕ} (h1 : 𝐨𝐖 + 5 ≤ x.1) :
    detNodeImg Cat ws tl i m t G Y o x =
      (identsLetter (portLens (Cat.plusProgram ws) Y) (x.1 - (𝐨𝐖 + 5)) x.2).bind
        (detFrontImg Cat ws tl i (Cat.side m) t 𝐨𝐓 G) := by
  unfold detNodeImg
  simp only [htm, Option.map_some, Option.getD_some]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos h1]

/-- **The letter of the target of the tree map at the place `g`**, read at the disc of the tree. -/
theorem detFrontImg_eq (g : ℕ) :
    detFrontImg Cat ws tl i (Cat.side m) t 𝐨𝐓 G g = ((runTgt (Cat.plusProgram ws) tm 𝐨𝐓)[g]?).bind fun y =>
      detTreeImg Cat ws tl i (Cat.side m) t 2 𝐨𝐓 G [Step.compR, Step.tens_l] y.1 := by
  unfold detFrontImg
  rw [htm]

end SymPlGH.Paper.Section14Composite
