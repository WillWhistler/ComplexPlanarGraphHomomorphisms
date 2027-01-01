module

public import SymPlGH.Even.Direct.IslandShape

/-!
# The word of an enlarged strip

Lemma 14.37 (the enlarged strip on the word `Y'`, `[Aᵛ, Aᵛ, A] → Y' [Aᵛ, Aᵛ, A] Y'ᵛ`).
The coupon of an enlarged strip reads its word `Y'` off its target word `Y' ++ [Aᵛ, Aᵛ, A] ++ Y'ᵛ`
(`islandStripWord_eq`), so its label reads no word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **The word of an enlarged strip read off its target word** `Y ++ [Aᵛ, Aᵛ, A] ++ Yᵛ`. -/
def islandStripWord (V : Word) : Word := V.take ((V.length - 3) / 2)

/-- The island strip word of an enlarged strip word is its first part. -/
theorem islandStripWord_eq (Y : Word) (a : ℕ) :
    islandStripWord (Y ++ (enlargedLegWord a ++ WordNode.dualWord Y)) = Y := by
  have hd : (WordNode.dualWord Y).length = Y.length := by simp [WordNode.dualWord]
  have hl : ((Y ++ (enlargedLegWord a ++ WordNode.dualWord Y)).length - 3) / 2 = Y.length := by
    simp only [List.length_append,hd,enlargedLegWord,List.length_cons,List.length_nil]
    omega
  rw [islandStripWord,hl]
  simp

end SymPlGH.Record.Direct
