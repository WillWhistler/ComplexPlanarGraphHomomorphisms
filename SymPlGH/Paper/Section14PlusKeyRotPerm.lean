module

public import SymPlGH.Paper.Section14PlusLiftRotMap

/-!
# Permutation of the context of a rotating transport reader

Reading the suffix of the transport ports beside the original identity gives
the permutation of the dual of the prefix. The additional bank wire and the
other side contribute identity permutations. The result is unchanged when
the disc uses a single empty wrap for an empty list of ports.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws0 : WordProgram) (X : CompressedExpansion P.R.signature)
  {H : Type} [Group H] (σ : Fin P.R.letters → H)
  (hσ : ∀ a : Letter, σ (X.letterOf (a.1, !a.2)) = (σ (X.letterOf a))⁻¹)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐘" ps:arg => (Cat.pws ws0 ps).map X.letterOf
local notation "𝐘𝐝" ps:arg => (WordNode.dualWord (Cat.pws ws0 ps)).map X.letterOf
local notation "𝐐" c:arg => rotPorts Cat ws0 c
local notation "𝐏" c:arg => Cat.ports ws0 c

include hσ in
/-- Cancellation of a transport suffix against the identity ports. -/
theorem wordPerm_rot_cancel (ps qs : List (ℕ × Bool))
    (he : WordNode.dualWord (Cat.pws ws0 qs) = Cat.pws ws0 ps) (t : ℕ) :
    wordPerm σ (𝐘 ps) * wordPerm σ (𝐘 (qs.drop t)) = wordPerm σ (𝐘𝐝 (qs.take t)) := by
  have e : Cat.pws ws0 qs = Cat.pws ws0 (qs.take t) ++ Cat.pws ws0 (qs.drop t) := by
    simp only [PlusCatalogue.pws, ← List.flatMap_append, List.take_append_drop]
  rw [← he, e, WordNode.dualWord_append, List.map_append, wordPerm_append,
    wordPerm_dualWord hσ (Cat.pws ws0 (qs.drop t)), mul_assoc, inv_mul_cancel, mul_one]

/-- The wrap list on the disc side, including its empty fallback. -/
theorem rotPorts_dual_pws (c₁ : List Item) :
    WordNode.dualWord (Cat.pws ws0 (𝐐 c₁)) = Cat.pws ws0 (𝐏 c₁) := by
  unfold rotPorts
  split
  · rename_i hnil
    have : Cat.ports ws0 c₁ = [] := by
      have h := congrArg List.length hnil
      simpa [dualPorts] using h
    rw [this]
    simp [PlusCatalogue.pws, portWordAt_emptyAddr, WordNode.dualWord]
  · rw [pws_dualPorts_eq, dualWord_dualWord]

include hσ in
/-- The permutation of a transport reader on a side, with any intervening
words of permutation one. -/
theorem wordPerm_rot_context (c₁ : List Item) (t : ℕ) (B C : List (Fin P.R.letters))
    (hB : wordPerm σ B = 1) (hC : wordPerm σ C = 1) :
    wordPerm σ (𝐘 ((𝐐 c₁).drop t) ++ B ++ C ++ 𝐘 (𝐏 c₁)) =
      wordPerm σ (𝐘𝐝 ((𝐐 c₁).take t)) := by
  rw [wordPerm_append, wordPerm_append, wordPerm_append, hB, hC, one_mul, one_mul]
  exact wordPerm_rot_cancel Cat ws0 X σ hσ _ _ (rotPorts_dual_pws Cat ws0 c₁) t

include hσ in
/-- On the right side the target of the left side is also present. -/
theorem wordPerm_rot_trans (c₁ cL : List Item) (s : Bool) (M t : ℕ)
    (hM : σ (X.letterOf (M, true)) = 1)
    (hL : wordPerm σ (𝐘 (𝐏 cL)) = 1) :
    wordPerm σ (𝐘 ((𝐐 c₁).drop t) ++ [X.letterOf (M, true)] ++
        (if s then 𝐘 (𝐏 cL) else []) ++ 𝐘 (𝐏 c₁)) = wordPerm σ (𝐘𝐝 ((𝐐 c₁).take t)) := by
  apply wordPerm_rot_context Cat ws0 X σ hσ c₁ t
  · simp [hM]
  · cases s <;> simp [hL]

include hσ in
/-- The source expression uses `dualPorts` directly. With no ports the suffix
and the prefix both read the empty word for every index. -/
theorem wordPerm_rot_text_context (c₁ : List Item) (t : ℕ) (B C : List (Fin P.R.letters))
    (hB : wordPerm σ B = 1) (hC : wordPerm σ C = 1) :
    wordPerm σ (𝐘 ((dualPorts (𝐏 c₁)).drop t) ++ B ++ C ++ 𝐘 (𝐏 c₁)) =
      wordPerm σ (𝐘𝐝 ((𝐐 c₁).take t)) := by
  have he : Cat.pws ws0 ((dualPorts (𝐏 c₁)).drop t) = Cat.pws ws0 ((𝐐 c₁).drop t) := by
    unfold rotPorts
    split
    · rename_i hnil
      rw [hnil]
      cases t <;> simp [PlusCatalogue.pws, portWordAt_emptyAddr]
    · rfl
  rw [he]
  exact wordPerm_rot_context Cat ws0 X σ hσ c₁ t B C hB hC

include hσ in
/-- The version at the actual identity subexpressions of the source. -/
theorem wordPerm_rot_trans_ctgt (c₁ cL : List Item) (s : Bool) (M t : ℕ)
    (hM : σ (X.letterOf (M, true)) = 1)
    (hL : wordPerm σ (𝐘 (𝐏 cL)) = 1) :
    wordPerm σ (𝐘 ((dualPorts (𝐏 c₁)).drop t) ++ [X.letterOf (M, true)] ++
        (if s then CExpr.ctgt X (Cat.plusProgram ws0) (Cat.idPorts ws0 (𝐏 cL)) else []) ++
        CExpr.ctgt X (Cat.plusProgram ws0) (Cat.idPorts ws0 (𝐏 c₁))) =
      wordPerm σ (𝐘𝐝 ((𝐐 c₁).take t)) := by
  rw [ctgt_idPorts, ctgt_idPorts]
  refine wordPerm_rot_text_context Cat ws0 X σ hσ c₁ t [X.letterOf (M, true)]
    (if s then 𝐘 (𝐏 cL) else []) (by simp [hM]) ?_
  cases s <;> simp [hL]

end SymPlGH.Paper.Section14Record
