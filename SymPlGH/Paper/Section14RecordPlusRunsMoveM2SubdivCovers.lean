module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2MovedItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenOcc

/-!
# The occurrences in the cup ports stand at the moved sides (Lemma 14.8, Lemma 14.40, the cover of the cups)

The moved letters of the reading of `fW` are the letters of the moved items, one item after the other
(`flatMap_slotG_at`). The port of the piece `j`, read forwards, holds the occurrences of the old nodes in the side
port of the moved item `j` (`M2PieceItems.piecePort_old`), so an occurrence in the ports of the pieces stands, as a
block, at the moved side of its item (`portCoverB_pieces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem length_slotG (r : Record) (it : RItem) : (slotG Cat r it).length = Record.itemLen Cat r it.node := by
  simp [slotG]

/-- **The letter `k` of the item `j` among the letters of a list of items.** -/
theorem flatMap_slotG_at (r : Record) (l : List RItem) {j k : ℕ} (hj : j < l.length)
    (hk : k < Record.itemLen Cat r (l[j]).node) :
    (l.flatMap (slotG Cat r))[((l.take j).flatMap (slotG Cat r)).length + k]? =
      some ((l[j]).key, (l[j]).sideCode, k) := by
  have e : l.flatMap (slotG Cat r) = (l.take j).flatMap (slotG Cat r) ++
      (slotG Cat r l[j] ++ (l.drop (j + 1)).flatMap (slotG Cat r)) := by
    conv_lhs => rw [← List.take_append_drop j l]
    rw [List.flatMap_append, List.drop_eq_getElem_cons hj, List.flatMap_cons]
  rw [e, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [length_slotG]; exact hk)]
  simp [slotG, hk]

section Pieces

variable {r : Record} {ws' : WordProgram} {q : ℕ} {items : List RItem} {pn : List ℕ}
  (hlen : pn.length = items.length)
  (hport : ∀ j (hj : j < items.length),
    portOccs (Cat.plusProgram ws') (Cat.flatAddr ws' q) (Cat.flatAddr ws' (pn[j]'(lt_of_lt_of_eq hj hlen.symm)), false) =
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program (items[j]).node, Record.sideDual r (items[j]).key (items[j]).sideCode) ∧
    Cat.plen ws' (Cat.flatAddr ws' (pn[j]'(lt_of_lt_of_eq hj hlen.symm)), false) = Record.itemLen Cat r (items[j]).node)
include hlen hport

theorem pLen_piecePorts_take : ∀ j ≤ items.length,
    Cat.pLen ws' (piecePorts Cat ws' (pn.take j)) = ((items.take j).flatMap (slotG Cat r)).length := by
  intro j hj
  induction j with
  | zero => simp [piecePorts, PlusCatalogue.pLen]
  | succ j ih =>
    have hj' : j < items.length := by omega
    rw [take_succ_getD' pn j 0 (by omega), pLen_piecePorts_snoc, ih (by omega),
      take_succ_getD' items j ⟨0, none, 0⟩ hj', List.flatMap_append, List.length_append, List.flatMap_singleton,
      length_slotG, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj', (hport j hj').2]

/-- **The occurrences in the ports of the pieces stand at the moved sides of their items.** -/
theorem portCoverB_pieces (hq : q < r.program.length)
    (hitem : ∀ it ∈ items, (∀ b, it.side = some b → (it.key, it.node) ∈ Record.crossingItems r) ∧
      (it.side = none → ∃ e, (it.key, it.node, e) ∈ Record.readoutItems r))
    (hqlen : Cat.qLen ws' (Cat.flatAddr ws' q) = Record.itemLen Cat r q) (T : List WPos) :
    Record.PortCoverB Cat K r ws' q (piecePorts Cat ws' pn) (items.flatMap (slotG Cat r)) T := by
  intro hpos L₀ w R₀ hW kd hk
  obtain ⟨D₁, p, D₂, hD, rfl, rfl⟩ := piecePorts_split hW
  have hjp : D₁.length < pn.length := by rw [hD]; simp
  have hj : D₁.length < items.length := by omega
  have hpj : pn[D₁.length]'hjp = p := by simp [hD]
  have htake : pn.take D₁.length = D₁ := by rw [hD]; simp
  obtain ⟨hpo, hpl⟩ := hport D₁.length hj
  rw [hpj] at hpo hpl
  have hk' := hk
  rw [hpo] at hk'
  set it := items[D₁.length]'hj with hit
  have hmem : it ∈ items := List.getElem_mem hj
  have hle := occ_le Cat ws' hk
  rw [hpl, hqlen] at hle
  refine .inl ⟨it.key, it.sideCode, kd, ⟨?_, it.node, ?_, hk'⟩, fun p' hp' => ?_⟩
  · cases hs : it.side with
    | some b => exact .inl ⟨it.node, (hitem it hmem).1 b hs, by unfold RItem.sideCode; rw [hs]; cases b <;> decide⟩
    | none =>
      obtain ⟨e, he⟩ := (hitem it hmem).2 hs
      exact .inr ⟨it.node, e, he, by unfold RItem.sideCode; rw [hs]; rfl⟩
  · cases hs : it.side with
    | some b => exact .inl ((hitem it hmem).1 b hs)
    | none => exact .inr ((hitem it hmem).2 hs)
  · have hocc : Cat.occPos ws' (Cat.flatAddr ws' q) kd p' = occPos (Record.itemLen Cat r q) kd p' := by
      unfold PlusCatalogue.occPos occPos; rw [hqlen]
    have hle' : kd.1 + Record.itemLen Cat r q ≤ Record.itemLen Cat r (items[D₁.length]'hj).node := hle
    have hk2 : occPos (Record.itemLen Cat r q) kd p' < Record.itemLen Cat r (items[D₁.length]'hj).node := by
      unfold occPos; split <;> omega
    rw [← htake, pLen_piecePorts_take hlen hport D₁.length (by omega), hocc]
    exact flatMap_slotG_at r items hj hk2

end Pieces

end SymPlGH.Paper.Section14Record
