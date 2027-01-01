module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFacePairs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeReps

/-!
# The merged content gives two faces merged into one (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

The merged content `mgZ6` over the contents of the faces `fB` and `fD`, with its runs (`merge_runs`), its target
(`merge_tgt`) and its markers (`merge_markers`), the letters of the readings through its steps (`Record.MergeRegions`)
and the faces, keys and legs of the merged record, gives two faces merged into one (`Record.FaceMerge`,
`faceMerge_of_parts`): the closed keys are those of the two closings; a closed pair of a closing joins the letters of
the diagram at the two sides of its crossing, read at mirror letters (`closeCut_pair`); the old letter at a closed
side is the letter of the diagram at it (`Record.mgGoneLetter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The closed pairs -/

theorem getElem?_map_getD {α β : Type} {l : List α} {g : α → β} {j : ℕ} (d : α) (hj : j < l.length) :
    (l.map g)[j]? = some (g (l.getD j d)) := by
  rw [List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl

theorem pair_at {α β : Type} {S : List α} {T : List β} (hl : S.length = T.length) {j : ℕ} {s : α} {w : β}
    (hs : S[j]? = some s) (hw : T[j]? = some w) : (s, w) ∈ S.zip T :=
  List.mem_of_getElem? (by rw [List.getElem?_zip_eq_some]; exact ⟨hs, hw⟩)

/-- **A closed pair of a closing of the items `i₁ i₂`**: the letters at the letter `k` of `i₁` and at the mirror
letter of `i₂`. -/
theorem closeCut_pair {r : Record} {x : CExpr P.R.signature} {β : ℕ × ℕ → WPos} {L : List WPos}
    (hL : (tgtL (Cat.plusProgram r.program) x 0).map β = L) {X₁ X₂ : List RItem} {i₁ i₂ : RItem}
    (hn : i₂.node = i₁.node) {S : List (ℕ × ℕ × ℕ)} (hS : S = Record.itemSlots Cat r (X₁ ++ i₁ :: i₂ :: X₂))
    (hl : S.length = L.length) {A : List (ℕ × Bool)} {y : ℕ × Bool}
    (hA : Cat.pLen r.program A = (Record.itemSlots Cat r X₁).length)
    (hm : 2 * Cat.plen r.program y = (Record.itemSlots Cat r [i₁, i₂]).length) :
    Cat.plen r.program y = Record.itemLen Cat r i₁.node ∧
    (∀ a b, (a, b) ∈ RunRep.closeCut Cat r.program x A y β ↔ ∃ k < Record.itemLen Cat r i₁.node,
      ((i₁.key, i₁.sideCode, k), a) ∈ S.zip L ∧
      ((i₂.key, i₂.sideCode, Record.itemLen Cat r i₁.node - 1 - k), b) ∈ S.zip L ∧
      a = β ((tgtL (Cat.plusProgram r.program) x 0).getD (Cat.pLen r.program A + k) (0, 0)) ∧
      b = β ((tgtL (Cat.plusProgram r.program) x 0).getD
        (Cat.pLen r.program A + 2 * Cat.plen r.program y - 1 - k) (0, 0))) ∧
    ∀ k < Record.itemLen Cat r i₁.node, ∃ a b, (a, b) ∈ RunRep.closeCut Cat r.program x A y β ∧
      ((i₁.key, i₁.sideCode, k), a) ∈ S.zip L ∧
      ((i₂.key, i₂.sideCode, Record.itemLen Cat r i₁.node - 1 - k), b) ∈ S.zip L := by
  set m := Record.itemLen Cat r i₁.node with hmdef
  have h2 : (Record.itemSlots Cat r [i₁, i₂]).length = m + m := by
    simp [Record.itemSlots, hn, hmdef]
  have hy : Cat.plen r.program y = m := by omega
  have hLlen : (tgtL (Cat.plusProgram r.program) x 0).length = S.length := by rw [hl, ← hL, List.length_map]
  have hSlen : (Record.itemSlots Cat r X₁).length + m + m ≤ S.length := by
    rw [hS, show X₁ ++ i₁ :: i₂ :: X₂ = X₁ ++ ([i₁, i₂] ++ X₂) by simp, itemSlots_append, itemSlots_append,
      List.length_append, List.length_append, h2]; omega
  have s1 : ∀ k < m, S[Cat.pLen r.program A + k]? = some (i₁.key, i₁.sideCode, k) := by
    intro k hk
    rw [hS, hA]; exact itemSlots_getElem?_of_split Cat r X₁ i₁ (i₂ :: X₂) hk
  have s2 : ∀ k < m, S[Cat.pLen r.program A + 2 * Cat.plen r.program y - 1 - k]? =
      some (i₂.key, i₂.sideCode, m - 1 - k) := by
    intro k hk
    have e : Cat.pLen r.program A + 2 * Cat.plen r.program y - 1 - k =
        (Record.itemSlots Cat r (X₁ ++ [i₁])).length + (m - 1 - k) := by
      rw [itemSlots_append, List.length_append, hA, hy]
      simp [Record.itemSlots, hmdef]; omega
    rw [hS, e, show X₁ ++ i₁ :: i₂ :: X₂ = (X₁ ++ [i₁]) ++ i₂ :: X₂ by simp]
    exact itemSlots_getElem?_of_split Cat r (X₁ ++ [i₁]) i₂ X₂ (by rw [hn]; omega)
  refine ⟨hy, fun a b => ?_, fun k hk => ?_⟩
  · constructor
    · intro hab
      simp only [RunRep.closeCut, List.mem_map, List.mem_range, Prod.mk.injEq] at hab
      obtain ⟨k, hk, rfl, rfl⟩ := hab
      rw [hy] at hk
      refine ⟨k, hk, pair_at hl (s1 k hk) ?_, pair_at hl (s2 k hk) ?_, rfl, rfl⟩
      · rw [← hL]; exact getElem?_map_getD _ (by rw [hLlen, hA]; omega)
      · rw [← hL]; exact getElem?_map_getD _ (by rw [hLlen, hA, hy]; omega)
    · rintro ⟨k, hk, -, -, rfl, rfl⟩
      simp only [RunRep.closeCut, List.mem_map, List.mem_range]
      exact ⟨k, by rw [hy]; exact hk, rfl⟩
  · refine ⟨β ((tgtL (Cat.plusProgram r.program) x 0).getD (Cat.pLen r.program A + k) (0, 0)),
      β ((tgtL (Cat.plusProgram r.program) x 0).getD (Cat.pLen r.program A + 2 * Cat.plen r.program y - 1 - k) (0, 0)),
      ?_, pair_at hl (s1 k hk) ?_, pair_at hl (s2 k hk) ?_⟩
    · simp only [RunRep.closeCut, List.mem_map, List.mem_range]
      exact ⟨k, by rw [hy]; exact hk, rfl⟩
    · rw [← hL]; exact getElem?_map_getD _ (by rw [hLlen, hA]; omega)
    · rw [← hL]; exact getElem?_map_getD _ (by rw [hLlen, hA, hy]; omega)


/-! ## Two faces merged into one, from the merged content -/

/-- **The closed keys**: the key `kP` when there is a first closing, the key `kR` when there is a second. -/
def mgGone (o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (kP kR κ : ℕ) : Prop :=
  ((∃ t, o₃ = some t) ∧ κ = kP) ∨ ((∃ t, o₆ = some t) ∧ κ = kR)

theorem mem_mgPairsT_old {r : Record} {fB fD : ℕ} {o₁ o₂ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    {z : (ℕ × ℕ × ℕ) × WPos} (hz : z ∈ Record.mgPairsT Cat K r fB fD o₁ o₂) :
    z ∈ Record.facePairs Cat K r fB ∨ z ∈ Record.facePairs Cat K r fD := by
  unfold Record.mgPairsT at hz
  rcases List.mem_append.mp hz with h | h
  · exact .inl (List.mem_rotate.mp h)
  · exact .inr (List.mem_rotate.mp h)

theorem mem_mgPairs5_old {r : Record} {fB fD : ℕ} {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    {o₃ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))}
    {z : (ℕ × ℕ × ℕ) × WPos} (hz : z ∈ Record.mgPairs5 Cat K r fB fD o₁ o₂ o₅ o₃) :
    z ∈ Record.facePairs Cat K r fB ∨ z ∈ Record.facePairs Cat K r fD := by
  unfold Record.mgPairs5 at hz
  exact mem_mgPairsT_old (mem_of_mem_closeOTgt (List.mem_rotate.mp hz))

section Parts

variable {r R : Record} {fB fD mF kP kR : ℕ} {φ : ℕ → ℕ}
  {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
  {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))}

theorem pair_linked (hfB : fB < r.faces.length) (hfD : fD < r.faces.length)
    (lB : (Record.readingSlots Cat r fB).length =
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0).length)
    (lD : (Record.readingSlots Cat r fD).length =
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0).length)
    {z : (ℕ × ℕ × ℕ) × WPos} (hz : z ∈ Record.facePairs Cat K r fB ∨ z ∈ Record.facePairs Cat K r fD) :
    Record.WLinked Cat K r (.side z.1.1 z.1.2.1 z.1.2.2) z.2 := by
  rcases hz with h | h
  · exact facePairs_linked Cat K hfB lB h
  · exact facePairs_linked Cat K hfD lD h

/-- **The letters at the two sides of a closed crossing, read at mirror letters, lie on one run.** -/
theorem cut_linked_sides {κ p m k : ℕ} (hc : (κ, p) ∈ Record.crossingItems r) (hm : Record.itemLen Cat r p = m)
    (hk : k < m) {a b : WPos} (ha : Record.WLinked Cat K r (.side κ 0 k) a)
    (hb : Record.WLinked Cat K r (.side κ 1 (m - 1 - k)) b) : Record.WLinked Cat K r a b := by
  have hj : Record.WJoin Cat K r (.side κ 0 k) (.side κ 1 (m - 1 - k)) :=
    ⟨rfl, .inl ⟨p, hc, rfl, rfl, by omega, by rw [hm]⟩⟩
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ha)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hj) hb)

end Parts

end SymPlGH.Paper.Section14Record
