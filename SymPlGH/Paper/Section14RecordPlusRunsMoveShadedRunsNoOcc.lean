module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapShared
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapRot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsFlip
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContentChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeOcc

/-!
# Nodes that the diagram does not use (Lemma 14.40)

The nodes of an interval `[lo, hi)` of the program are unused by the diagram of a record when no node of the
interval has an occurrence block (`Record.NoOcc`). The nodes written for the strings of the new crossings are unused
along the row: the rotations (`Record.NoOcc.rot`), the placed cups for the nodes old for them
(`Record.NoOcc.cupSub`) and the exchanges of the sides of crossings (`Record.NoOcc.flip`) keep it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (Cat K) in
/-- **The nodes of `[lo, hi)` are unused by the diagram of the record.** -/
def Record.NoOcc (s : Record) (lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → 0 < Record.itemLen Cat s q → ∀ B, ¬ Record.WBlockAt Cat K s q B

/-- **A rotation of a content keeps the unused nodes**, when they have letters. -/
theorem Record.NoOcc.rot {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)} (h : Record.RotContent Cat K s V fi Y C)
    {lo hi : ℕ} (hhi : hi ≤ s.program.length)
    (hn : Record.NoOcc Cat K s lo hi) : Record.NoOcc Cat K V lo hi := by
  intro q h₁ h₂ hpos B hB
  have hpos' : 0 < Record.itemLen Cat s q := by unfold Record.itemLen at hpos ⊢; rwa [h.prog] at hpos
  obtain ⟨B₀, hB₀, -⟩ := h.block_back (by omega) hpos' hB
  exact hn q h₁ h₂ hpos' B₀ hB₀

/-- **A placed cup with its crossing keeps the unused nodes that are old for it.** -/
theorem Record.NoOcc.cupSub {r r' : Record} {fa fW u L K₀ Y A : ℕ} {tr : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ)}
    {CF : List (ℕ × ℕ)} {X' : CExpr P.R.signature} {W₁ Wc W₂ : List (ℕ × Bool)} {delay : ℕ → ℕ}
    (H : Record.CupSub Cat K r r' fa fW u L K₀ Y A tr CF)
    (C : Record.CupChain Cat K r r' fa fW u L K₀ Y A X' W₁ Wc W₂ delay)
    {lo hi : ℕ} (hhi : hi ≤ r.program.length)
    (hold : ∀ q, lo ≤ q → q < hi → q + delay q < r.program.length)
    (hn : Record.NoOcc Cat K r lo hi) : Record.NoOcc Cat K r' lo hi := by
  intro q h₁ h₂ hpos B hB
  have hpos' : 0 < Record.itemLen Cat r q := by rw [← C.itemLen q (by omega)]; exact hpos
  obtain ⟨B₀, hB₀, -⟩ := C.block_back H (by omega) (hold q h₁ h₂) hpos' hB
  exact hn q h₁ h₂ hpos' B₀ hB₀

/-- **An exchange of the sides of crossings keeps the unused nodes.** -/
theorem Record.NoOcc.flip {S : List ℕ} {r r' : Record} (h : Record.FlipItems S r r') {lo hi : ℕ}
    (hn : Record.NoOcc Cat K r lo hi) : Record.NoOcc Cat K r' lo hi :=
  fun q h₁ h₂ hpos B hB => hn q h₁ h₂ (by rw [← h.itemLen q]; exact hpos) _ (h.block' hB)

/-- **Unused nodes occur in no content.** -/
theorem Record.NoOcc.occ {s : Record} {lo hi : ℕ} (hn : Record.NoOcc Cat K s lo hi) {q : ℕ} (h₁ : lo ≤ q)
    (h₂ : q < hi) (hpos : 0 < Record.itemLen Cat s q) {f : ℕ} (hf : f < s.faces.length) (B : OccBlock) :
    ¬ OccAt (Cat.plusProgram s.program) (Record.tagF Cat K s f) (Cat.flatAddr s.program q) B :=
  fun hB => hn q h₁ h₂ hpos (.content f B) ⟨hf, hB⟩

/-- **A record whose contents are renamed from a smaller program does not use the nodes beyond it.** -/
theorem Record.noOcc_of_ext {r R : Record} (E : Record.ExtOK Cat K r R) (hF : Cat.FlatCat)
    (hRB : Backward R.program) {s : Record} (hp : s.program = R.program)
    (htag : ∀ f, Record.nodeTagged Cat K s (Record.faceContent s f) =
      renameP (extRen Cat r R) (Record.nodeTagged Cat K r (Record.faceContent s f)))
    (hcross : ∀ x ∈ Record.crossingItems s, x.2 < r.program.length)
    (hread : ∀ x ∈ Record.readoutItems s, x.2.1 < r.program.length) :
    Record.NoOcc Cat K s r.program.length R.program.length := by
  intro q h₁ h₂ _ B
  have hq : q < s.program.length := by rw [hp]; exact h₂
  refine (Record.absent_of_outside (Cat := Cat) (K := K) (r := s) (A := Cat.plusProgram r.program)
    (σ := extRen Cat r R) (by rw [hp]; exact E.ren) (fun a => by rw [hp]; exact E.newAddr h₁ h₂ a) ?_ ?_ ?_).2 B
  · intro f _ e he bp hbp
    rw [htag, leavesFrom_renameP] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hbp' : bp ∈ leafPorts (Cat.plusProgram s.program) (renameP (extRen Cat r R) e₀.2) := hbp
    rw [hp, leafPorts_renameP (wordsKept_of_leaf (wordsKept_of_progRename E.ren _) he₀)] at hbp'
    obtain ⟨bp₀, -, rfl⟩ := List.mem_map.mp hbp'
    exact ⟨bp₀.2.1, rfl⟩
  · intro x hx
    have := hcross x hx
    exact (hF s.program (by rw [hp]; exact hRB) x.2 (by rw [hp]; have := E.grow.more; omega) q hq).2.2
      (by omega)
  · intro x hx
    have := hread x hx
    exact (hF s.program (by rw [hp]; exact hRB) x.2.1 (by rw [hp]; have := E.grow.more; omega) q hq).2.2
      (by omega)

end SymPlGH.Paper.Section14Record
