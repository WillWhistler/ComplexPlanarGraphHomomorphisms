module

public import SymPlGH.Paper.Section14PlusDiscFamilyFinish
public import SymPlGH.Paper.Section14PlusDiscFamilyAllTab

/-!
# The entries of the pruned family of a disc from the tokens of a symbolic disc that spells it (Lemma 14.36)

The pass over the tokens of a symbolic disc, then the entry of every raw entry (its ports spelled, each cut after `b`
letters, its key looked up), gives the entries of the pruned family of the disc the symbolic disc spells, in reverse
order, with the readout test `Q` (`entries_of_root`), where every port of the family has at most `b` letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (windowsOf)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem port_letters_le {d : SDisc P} {d' : Disc Letter (Piece P)} (h : DRel Cat ws d d') {q : SItem}
    (hq : q ∈ d.port) : (portWordAt (Cat.plusProgram ws) q).length ≤ d'.port.length := by
  rw [← port_rel (spellW_nil Cat ws) h]
  unfold spellW
  rw [List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨q, hq, rfl⟩)

theorem sdisc_forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ a ∈ l, ∃ b ∈ l', R a b
  | [], [], _, _, h => by simp at h
  | a :: l, b :: l', List.Forall₂.cons hab t, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, List.mem_cons_self, hab⟩
      · obtain ⟨y, hy, hxy⟩ := sdisc_forall₂_mem_left t x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

/-- **The entries of the pruned family of a disc from the tokens of a symbolic disc that spells it**, where every
port of the pruned family has at most `b` letters. -/
theorem entries_of_root (Q : Letter → Bool) (keys : List (List Step × WrapKey)) (b : ℕ) {Δs : SDisc P}
    {Δ : Disc Letter (Piece P)} (h : DRel Cat ws Δs Δ)
    (hport : ∀ e ∈ discPrunedFamily (readCapLeaf (fun a => Q a = true)) Δ, e.1.port.length ≤ b) :
    ((extractP P).run (mElems (Disc.stoks Cat ws Δs) (allTabF (Cat.plusProgram ws) Q)
        (allTabD (Cat.plusProgram ws) Q))).1.map (finishE b (windowsOf b (Cat.plusProgram ws)) keys) =
      (discPrunedFamily (readCapLeaf (fun a => Q a = true)) Δ).reverse.map (discEntryOf keys) := by
  have hleaf : ∀ d d', DRel Cat ws d d' →
      sReadCapLeaf Cat ws (fun a => Q a = true) d = readCapLeaf (fun a => Q a = true) d' :=
    fun d d' hd => sReadCapLeaf_rel (fun a => Q a = true) d d' hd
  have hrel := discPrunedFamily_rel (sReadCapLeaf Cat ws (fun a => Q a = true)) (readCapLeaf (fun a => Q a = true))
    hleaf Δs Δ h
  rw [extractP_run, finish_famR Cat ws b keys _ Δs ?_, discPrunedFamily_entries_reverse keys _ _ hleaf h]
  intro e he q hq
  obtain ⟨e', he', hee'⟩ := sdisc_forall₂_mem_left hrel e he
  exact le_trans (port_letters_le Cat ws hee'.1 hq) (hport e' he')

end SymPlGH.Paper.Section14Record
