module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksMap
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansLetters

/-!
# The occurrences of a tangle reach its target (Lemma 14.40, (R3); Lemma 14.22)

In a tangle whose joins carry the occurrences of `Q` (`GoodE`), whose source letters and ends carry none, every
occurrence is chained to an occurrence standing with each of its letters at a place of the target
(`reach_of_tangle`), and an occurrence standing at a place of the target is chained to one standing, letter by letter,
at the partner place (`pair_of_tangle`). The map of a detached tree is such a tangle (`reach_treeMap`,
`pair_treeMap`): its places are paired by `mapTreePart`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **The letters of an occurrence are letters of the expression.** -/
theorem occ_letterAt {c : CExpr P.R.signature} {o Q : ℕ} {B : OccBlock} (hB : OccAtO Cat ws c o Q B) {p : ℕ}
    (hp : p < Cat.qLen ws Q) : LetterAt (Cat.plusProgram ws) c o (blockLetter (Cat.plusProgram ws) Q B p) := by
  obtain ⟨e, he, h1, bp, hbp, h2, hk⟩ := hB
  have hle := portOccs_le_length _ Q _ _ hk
  simp only [PlusCatalogue.qLen] at hp
  have hpos : (if B.rev then B.off + ((Cat.plusProgram ws).word Q).length - 1 - p else B.off + p) <
      (portWordAt (Cat.plusProgram ws) bp.2).length := by split <;> omega
  refine ⟨e, he, h1, ?_⟩
  obtain ⟨o', d⟩ := e
  simp only at h1
  subst h1
  simp only [blockLetter]
  cases d with
  | identity w =>
    simp only [leafPorts, List.mem_singleton] at hbp; subst hbp
    simp only at h2 hpos; rw [← h2]
    left; simp [runSrc, lettersAt]; omega
  | cup w =>
    simp only [leafPorts, List.mem_singleton] at hbp; subst hbp
    simp only at h2 hpos; rw [← h2]
    right; simp [runTgt, lettersAt]; omega
  | cap w =>
    simp only [leafPorts, List.mem_singleton] at hbp; subst hbp
    simp only at h2 hpos; rw [← h2]
    left; simp [runSrc, lettersAt]; omega
  | table l s t =>
    simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
    rcases hbp with rfl | rfl
    · simp only at h2 hpos; rw [← h2]
      left; simp [runSrc, lettersAt]; omega
    · simp only at h2 hpos; rw [← h2]
      right; simp only [runTgt, List.map_map, List.mem_map, List.mem_range, Function.comp_apply, Prod.mk.injEq]
      exact ⟨_, hpos, trivial, rfl⟩
  | occ _ | read _ | select _ | comp _ _ | tensor _ _ => simp [leafPorts] at hbp

variable {Q : ℕ}

/-- **Every occurrence of a tangle reaches its target**, when the joins carry the occurrences and the source letters
and the ends carry none. -/
theorem reach_of_tangle {e : CExpr P.R.signature} {o : ℕ} {π : TPt → TPt} (hT : Tangle (Cat.plusProgram ws) e o π)
    (hG : GoodE Cat ws e o Q) (hS : ∀ x ∈ srcLs (Cat.plusProgram ws) e o, Blockless Cat ws e o Q x)
    (hE : ∀ x ∈ endsAt e o, Blockless Cat ws e o Q x) {B : OccBlock} (hB : OccAtO Cat ws e o Q B) {p : ℕ}
    (hp : p < Cat.qLen ws Q) :
    ∃ j, j < (runTgt (Cat.plusProgram ws) e o).length ∧ ∃ B', OccAtO Cat ws e o Q B' ∧
      (tgtL (Cat.plusProgram ws) e o)[j]? = some (blockLetter (Cat.plusProgram ws) Q B' p) ∧
      ChainX Cat ws e o Q B B' := by
  obtain ⟨b, hb, hl⟩ := hT.cover _ (occ_letterAt hB hp)
  obtain ⟨B', hB', hx, hc⟩ := (hG.linked hl).1 B p hB hp rfl
  cases b with
  | e x =>
    exact absurd hx (hE x hb B' p hB' hp)
  | s k =>
    have hk : k < (srcLs (Cat.plusProgram ws) e o).length := by rw [length_srcLs]; exact hb
    have hm : (srcLs (Cat.plusProgram ws) e o).getD k (0, 0) ∈ srcLs (Cat.plusProgram ws) e o := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    exact absurd hx (hS _ hm B' p hB' hp)
  | t k =>
    have hk : k < (tgtL (Cat.plusProgram ws) e o).length := by rw [length_tgtL]; exact hb
    refine ⟨k, hb, B', hB', ?_, hc⟩
    rw [List.getElem?_eq_getElem hk]
    congr 1
    rw [← List.getD_eq_getElem _ (0, 0) hk]; exact hx.symm

/-- **An occurrence at a place of the target of a tangle is chained to one at the partner place.** -/
theorem pair_of_tangle {e : CExpr P.R.signature} {o : ℕ} {π : TPt → TPt} (hT : Tangle (Cat.plusProgram ws) e o π)
    (hG : GoodE Cat ws e o Q) {j j' : ℕ} (hj : j < (runTgt (Cat.plusProgram ws) e o).length) (hπ : π (.t j) = .t j')
    {B : OccBlock} (hB : OccAtO Cat ws e o Q B) {p : ℕ} (hp : p < Cat.qLen ws Q)
    (hx : (tgtL (Cat.plusProgram ws) e o)[j]? = some (blockLetter (Cat.plusProgram ws) Q B p)) :
    ∃ B', OccAtO Cat ws e o Q B' ∧
      (tgtL (Cat.plusProgram ws) e o)[j']? = some (blockLetter (Cat.plusProgram ws) Q B' p) ∧
      ChainX Cat ws e o Q B B' := by
  have hl := hT.link (.t j) hj
  rw [hπ] at hl
  have hv := hT.valid (.t j) hj
  rw [hπ] at hv
  have hj' : j' < (tgtL (Cat.plusProgram ws) e o).length := by rw [length_tgtL]; exact hv
  have hk : j < (tgtL (Cat.plusProgram ws) e o).length := by rw [length_tgtL]; exact hj
  have hxj : TPt.letter (Cat.plusProgram ws) e o (.t j) = blockLetter (Cat.plusProgram ws) Q B p := by
    simp only [TPt.letter, List.getD_eq_getElem?_getD, hx, Option.getD_some]
  rw [hxj] at hl
  obtain ⟨B', hB', hx', hc⟩ := (hG.linked hl).1 B p hB hp rfl
  refine ⟨B', hB', ?_, hc⟩
  rw [List.getElem?_eq_getElem hj', hx']
  simp only [TPt.letter, List.getD_eq_getElem _ _ hj']

/-- **The ends of a piece of `D⁺` carry no occurrence** of a node of the flattened prefix: they are markers on the
leaves of letters. -/
theorem ends_blockless {Q' : ℕ → ℕ → Word → Word → Prop} {e : CExpr P.R.signature} (hblk : Blk Cat ws Q' e)
    (hQ : Q < Cat.n0 ws) (o : ℕ) : ∀ x ∈ endsAt e o, Blockless Cat ws e o Q x := by
  intro x hx
  simp only [endsAt, List.mem_filterMap] at hx
  obtain ⟨⟨o', d⟩, hm, hd⟩ := hx
  cases d with
  | table l s t =>
    simp only at hd
    split at hd
    · next hst =>
      simp only [Option.some.injEq] at hd
      subst hd
      rcases blk_table hblk o hm with hg | ⟨a, ha, rfl, rfl⟩
      · obtain ⟨hs2, -⟩ := hg
        simp [hs2] at hst
      · exact blockless_of_leaf hm (fun bp hbp => by
          simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
          rcases hbp with rfl | rfl <;> exact portOccs_leaf_plus ha hQ true)
    · simp at hd
  | _ => simp at hd

/-- **Every occurrence in the map of a detached tree reaches its target.** -/
theorem reach_treeMap (hQ : Q < Cat.n0 ws) {i : ℕ} {s : Bool} (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters)
    {t : RTree} {j : ℕ} {e : CExpr P.R.signature} {j' : ℕ}
    (htm : Cat.treeMap ws (Cat.legTag ws) i s t j = some (e, j')) (hok : TreeOK Cat ws s t)
    {Q' : ℕ → ℕ → Word → Word → Prop} (hblk : Blk Cat ws Q' e) (o : ℕ) {B : OccBlock}
    (hB : OccAtO Cat ws e o Q B) {p : ℕ} (hp : p < Cat.qLen ws Q) :
    ∃ k, k < mapTreeLen Cat ws t ∧ ∃ B', OccAtO Cat ws e o Q B' ∧
      (tgtL (Cat.plusProgram ws) e o)[k]? = some (blockLetter (Cat.plusProgram ws) Q B' p) ∧
      ChainX Cat ws e o Q B B' := by
  obtain ⟨π, hT, -, hlen, -, -⟩ := mapSpec_treeMap i s hcol t j e j' htm hok o
  obtain ⟨hG, hS⟩ := blocks_treeMap hQ i s t j e j' htm hok o
  obtain ⟨k, hk, B', h1, h2, h3⟩ := reach_of_tangle hT hG (fun x hx => oneSrcDead_lift hS (fun _ h => h) hx)
    (ends_blockless hblk hQ o) hB hp
  exact ⟨k, by rw [← hlen]; exact hk, B', h1, h2, h3⟩

/-- **The occurrences at two places of the map of a detached tree that it pairs are chained.** -/
theorem pair_treeMap (hQ : Q < Cat.n0 ws) {i : ℕ} {s : Bool} (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters)
    {t : RTree} {j : ℕ} {e : CExpr P.R.signature} {j' : ℕ}
    (htm : Cat.treeMap ws (Cat.legTag ws) i s t j = some (e, j')) (hok : TreeOK Cat ws s t) (o : ℕ) {k k' : ℕ}
    (hk : k < mapTreeLen Cat ws t) (hpart : mapTreePart Cat ws t k = some k') {B : OccBlock}
    (hB : OccAtO Cat ws e o Q B) {p : ℕ} (hp : p < Cat.qLen ws Q)
    (hx : (tgtL (Cat.plusProgram ws) e o)[k]? = some (blockLetter (Cat.plusProgram ws) Q B p)) :
    ∃ B', OccAtO Cat ws e o Q B' ∧
      (tgtL (Cat.plusProgram ws) e o)[k']? = some (blockLetter (Cat.plusProgram ws) Q B' p) ∧
      ChainX Cat ws e o Q B B' := by
  obtain ⟨π, hT, -, hlen, -, hpi⟩ := mapSpec_treeMap i s hcol t j e j' htm hok o
  obtain ⟨hG, -⟩ := blocks_treeMap hQ i s t j e j' htm hok o
  have h := hpi k hk
  rw [hpart] at h
  exact pair_of_tangle hT hG (by rw [hlen]; exact hk) h hB hp hx

end SymPlGH.Paper.Section14Record
