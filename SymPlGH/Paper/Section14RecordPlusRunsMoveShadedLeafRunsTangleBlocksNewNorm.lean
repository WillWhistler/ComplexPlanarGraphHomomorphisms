module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksNewTargets
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksPairsApply
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupPortCovers

/-!
# The occurrences of a node of the normal form in the expansion of a detached tree, all chained (Lemma 14.40, (R3))

The target of the expansion of a detached tree is read by the identities on the ports of the items of the tree
(`tgtRunsAt_detShapeE`). In the expansion of a detached tree, any two occurrences of a node `q` are chained
(`detachedAt_chained`) when `q` occurs in the ports of the items of the tree at one place, or at two places paired by
the map of the tree: every occurrence is chained to one at the target, and two occurrences at paired places of the
target are chained (`pair_detachedAt_in`). (Lemma 14.22.)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem ChainX.cupChainE {ws : WordProgram} {Q : ℕ} {l : List (ℕ × ℕ)} {a b : CExpr P.R.signature × List Item}
    (hc : CupChainE Cat ws l a b) {B B' : OccBlock} (h : ChainX Cat ws a.1 0 Q B B') : ChainX Cat ws b.1 0 Q B B' := by
  induction hc with
  | nil => exact h
  | cons _ _ ih => exact ih h.comp_left

/-- The identities on ports carrying no occurrence carry none. -/
theorem idPorts_noOcc_of_ports {ws : WordProgram} {Q : ℕ} {ps : List (ℕ × Bool)}
    (hps : ∀ w ∈ ps, portOccs (Cat.plusProgram ws) Q w = [])
    (hE : portOccs (Cat.plusProgram ws) Q (Cat.emptyAddr ws, false) = []) (o : ℕ) (B : OccBlock) :
    ¬ OccAtO Cat ws (Cat.idPorts ws ps) o Q B := by
  rintro ⟨e, he, -, bp, hbp, -, hk⟩
  rcases leafPorts_idPorts (Cat := Cat) ws (Cat.plusProgram ws) ps o e he bp hbp with h | h
  · rw [hps _ h] at hk; simp at hk
  · rw [h, hE] at hk; simp at hk

/-- **The occurrences after a chain of placed cups whose ports carry none are those before.** -/
theorem occ_cupChainE_back {ws : WordProgram} {Q : ℕ} {l : List (ℕ × ℕ)} {a b : CExpr P.R.signature × List Item}
    (hc : CupChainE Cat ws l a b) (hE : portOccs (Cat.plusProgram ws) Q (Cat.emptyAddr ws, false) = [])
    (ha : ∀ w ∈ Cat.ports ws a.2, portOccs (Cat.plusProgram ws) Q w = [])
    (hl : ∀ p ∈ l, cupOccs (Cat := Cat) (ws := ws) Q p.2 = []) {B : OccBlock} (hB : OccAtO Cat ws b.1 0 Q B) :
    OccAtO Cat ws a.1 0 Q B := by
  induction hc with
  | nil => exact hB
  | @cons x t c₁ c₂ k q l b hs _ ih =>
    have ht : t = c₁ ++ c₂ := splitItems_append (ws := ws) k t c₁ c₂ hs
    have hports : Cat.ports ws t = Cat.ports ws c₁ ++ Cat.ports ws c₂ := by rw [ht]; simp [PlusCatalogue.ports]
    have hq : portOccs (Cat.plusProgram ws) Q (Cat.flatAddr ws q, false) = [] := hl (k, q) List.mem_cons_self
    have hqd : portOccs (Cat.plusProgram ws) Q (Cat.flatAddr ws q, true) = [] := by
      cases h' : portOccs (Cat.plusProgram ws) Q (Cat.flatAddr ws q, true) with
      | nil => rfl
      | cons kd _ =>
        have hk : kd ∈ portOccs (Cat.plusProgram ws) Q (dualP (Cat.flatAddr ws q, false)) := by
          simp only [dualP, Bool.not_false]; rw [h']; exact List.mem_cons_self
        have := flipK_mem Cat ws hk
        rw [dualP_dualP, hq] at this; simp at this
    have hA : ∀ w ∈ Cat.ports ws c₁, portOccs (Cat.plusProgram ws) Q w = [] := fun w hw =>
      ha w (by rw [hports]; exact List.mem_append_left _ hw)
    have hB₂ : ∀ w ∈ Cat.ports ws c₂, portOccs (Cat.plusProgram ws) Q w = [] := fun w hw =>
      ha w (by rw [hports]; exact List.mem_append_right _ hw)
    have hB' := ih (fun w hw => by
      simp only [PlusCatalogue.ports, List.flatMap_append, List.mem_append] at hw
      rcases hw with (hw | hw) | hw
      · exact hA w hw
      · have : w = (Cat.flatAddr ws q, false) ∨ w = (Cat.flatAddr ws q, true) := by
          simpa [PlusCatalogue.itemPorts] using hw
        rcases this with rfl | rfl
        · exact hq
        · exact hqd
      · exact hB₂ w hw) (fun p hp => hl p (List.mem_cons_of_mem _ hp)) hB
    rcases hB'.of_comp with h | h
    · exact h
    · exfalso
      rcases h.of_tensor with h | h
      · exact idPorts_noOcc_of_ports hA hE _ B h
      · rcases h.of_tensor with h | h
        · obtain ⟨e, he, -, bp, hbp, -, hk⟩ := h
          simp only [leavesFrom, List.mem_singleton] at he
          subst he
          simp only [leafPorts, List.mem_singleton] at hbp
          subst hbp
          rw [hq] at hk; simp at hk
        · exact idPorts_noOcc_of_ports hB₂ hE _ B h

variable {R : Record}

variable {q : ℕ} (hFC : Cat.FlatCat) (hBk : Backward R.program) (hq : q < R.program.length)
  (hQl : 0 < Cat.qLen R.program (Cat.flatAddr R.program q))
include hFC hBk hq hQl

/-- **Any two occurrences of a node in the expansion of a detached tree are chained** (see the head of the file). -/
theorem detachedAt_chained {j w : ℕ} {t : RTree} {m0 : Letter} (he : R.exprs[j]? = some (.detached t w))
    {X : CExpr P.R.signature} (hX : Record.plusAt Cat (Cat.legTag R.program) K R j = some X)
    (hsrc : (K.detached t R.program w).src = [m0]) (hcol : ∀ c, Cat.colourLetter (Cat.side m0) c ∈ Cat.letters)
    (hok : TreeOK Cat R.program (Cat.side m0) t) (hcov : Cat.TreeCovered R.program (Cat.side m0) t)
    (hports : ∀ l, t.items = some l → ∀ q ∈ Cat.ports R.program (dualItems l), q.1 < Cat.n1 R.program)
    (hlenY : ∀ l, t.items = some l →
      mapTreeLen Cat R.program t = Cat.pLen R.program (Cat.ports R.program (dualItems l)))
    (hsh : TreeCatShape R.program t)
    (hcase : ∀ l, t.items = some l → ∀ L w R' kd L' w' R'' kd',
      Cat.ports R.program (dualItems l) = L ++ w :: R' →
      kd ∈ portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) w →
      Cat.ports R.program (dualItems l) = L' ++ w' :: R'' →
      kd' ∈ portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) w' →
      (L = L' ∧ kd = kd') ∨
        mapTreePart Cat R.program t (Cat.pLen R.program L + Cat.occPos R.program (Cat.flatAddr R.program q) kd 0) =
          some (Cat.pLen R.program L' + Cat.occPos R.program (Cat.flatAddr R.program q) kd' 0))
    {B B' : OccBlock} (hB : OccAtO Cat R.program X 0 (Cat.flatAddr R.program q) B)
    (hB' : OccAtO Cat R.program X 0 (Cat.flatAddr R.program q) B') :
    ChainX Cat R.program X 0 (Cat.flatAddr R.program q) B B' := by
  have hQ : Cat.flatAddr R.program q < Cat.n0 R.program := Cat.flatAddr_lt R.program q hq
  obtain ⟨l, hl, hF⟩ := freshRepX_detachedAt (K := K) hQ hQl he hX hsrc hcol hok hcov hports hlenY
    (fun l' hl' => (portMap_mapTree hFC hBk hq _ t l' hl' hok hsh).1)
  have hR : TgtRunsAt Cat R.program X (Cat.ports R.program (dualItems l)) := by
    obtain ⟨m, kI, kO, kW, l', tm, hm, hkI, hkO, htm, hkW, hl', rfl⟩ := plusAt_detached_eq (Cat := Cat) he hX
    rw [hsrc] at hm; cases hm
    rw [hl] at hl'; cases hl'
    have hc2 : ∀ a ∈ [Cat.colourLetter (Cat.side m0) true, Cat.colourLetter (Cat.side m0) false],
        a ∈ Cat.letters := by simp [hcol true, hcol false]
    exact tgtRunsAt_detShapeE fun o' => by
      rw [length_tgtL]
      exact (wrapOcc_lengths (Cat := Cat) (ws := R.program) j tm.2 kW _ [] hc2 (by simp) o').2
  obtain ⟨π, hT, -, hlen, -, hpair⟩ := tangle_detachedAt (Cat := Cat) (K := K) he hX hsrc hcol hok hports
    (fun l' hl' => by
      rw [hlenY l' hl']
      rfl) 0
  refine chained_of_pairTgt hF (fun TB TB' L w R' kd L' w' R'' kd' ht ht' => ?_) hB hB'
  rcases hcase l hl L w R' kd L' w' R'' kd' ht.1 ht.2.1 ht'.1 ht'.2.1 with ⟨rfl, rfl⟩ | hpart
  · rw [tgtBlock_eq hR hQl ht ht']
    exact Relation.EqvGen.refl _
  · have hx := ht.2.2.2 0 hQl
    have hx' := ht'.2.2.2 0 hQl
    have hjl : Cat.pLen R.program L + Cat.occPos R.program (Cat.flatAddr R.program q) kd 0 <
        mapTreeLen Cat R.program t := by
      rw [← hlen, ← length_tgtL]; exact (List.getElem?_eq_some_iff.mp hx).1
    exact pair_detachedAt_in hFC hBk hq hQl he hX hsrc hcol hok hports hlenY hsh (.inr rfl) hT hlen hpair
      ht.2.2.1 ht'.2.2.1 hjl hpart hx hx'

end SymPlGH.Paper.Section14Record
