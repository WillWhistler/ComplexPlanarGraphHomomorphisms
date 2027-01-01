module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexSideBack
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexGrow

/-!
# The two sides of a new crossing lie on one old run (Theorem 14.10, Lemma 14.23, Lemma 14.39)

The letter `k` of the near side and the letter `n - 1 - k` of the far side of a crossing of the chains of the
clearing go back (`Record.cvBackSide`) to letters of the diagram with the program of the clearing written first
(`Record.clearGrown`) that lie on one run: the same letter, or the two sides of one old crossing
(`cvBack_cross_linked`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (W : WordProgram)

theorem locateA_mem : ∀ (S : List CAtom) {m : ℕ} {it : RItem} {inv : Bool} {o : ℕ},
    locateA Cat W S m = some (it, inv, o) → CAtom.old it inv ∈ S ∧ o < (CAtom.old it inv).flen Cat W
  | [], _, _, _, _, h => by simp [locateA] at h
  | a :: S, m, it, inv, o, h => by
    unfold locateA at h
    split_ifs at h with hm
    · cases a with
      | old it' inv' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨List.mem_cons_self, hm⟩
      | _ => simp at h
    · obtain ⟨h₁, h₂⟩ := locateA_mem S h
      exact ⟨List.mem_cons_of_mem _ h₁, h₂⟩

theorem Record.clearGrown_program_eq {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
    {ws : WordProgram} (hd : r.clearData x = some (ρ, ch, gp, ws)) : (r.clearGrown x).program = ws := by
  unfold Record.clearGrown; rw [hd]

theorem Record.clearGrown_rtrees (r : Record) (x : ℕ) : (r.clearGrown x).rtrees = r.rtrees := by
  unfold Record.clearGrown; split <;> rfl

theorem mem_oatoms_ritems {t : RTree} {it : RItem} {inv : Bool} (h : CAtom.old it inv ∈ t.oatoms) :
    it ∈ t.ritems := by
  rw [RTree.ritems_oatoms]
  exact List.mem_filterMap.mpr ⟨_, h, rfl⟩

section Hub

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ}
  {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

/-- **An old crossing of the tree of the vertex is a crossing of the record before the clearing.** -/
theorem hub_crossing_grown {κ p : ℕ} {s inv : Bool} (h : CAtom.old ⟨κ, some s, p⟩ inv ∈ (r.hubTree x).oatoms) :
    (κ, p) ∈ Record.crossingItems (r.clearGrown x) := by
  have hit := mem_oatoms_ritems h
  have hc : (κ, p) ∈ (r.hubTree x).crossingsKN := by
    cases s
    · exact (RTree.near_mem_ritems_iff _ κ p).mp hit
    · exact (RTree.far_mem_ritems_iff _ κ p).mp hit
  unfold Record.crossingItems
  change _ ∈ List.flatMap _ (r.clearGrown x).rtrees
  rw [Record.clearGrown_rtrees]
  exact List.mem_flatMap.mpr ⟨_, hubTree_mem hs, hc⟩

/-- **Two old letters on one run by a crossing lie on one run of the diagram before the clearing.** -/
theorem oldRel_linked {a b : RItem × Bool × ℕ} (hab : OldRel Cat ws a b)
    (ha : CAtom.old a.1 a.2.1 ∈ (r.cvTree x).oatoms) :
    Record.WLinked Cat K (r.clearGrown x) (oldPos r.freshKey a) (oldPos r.freshKey b) := by
  rcases hab with rfl | ⟨hside, hb, hinv, hlen⟩
  · exact Relation.EqvGen.refl _
  · obtain ⟨⟨κ, s, p⟩, inv, o⟩ := a
    obtain ⟨⟨κ', s', p'⟩, inv', o'⟩ := b
    simp only at hside hb hinv hlen ha
    subst hside
    subst inv'
    simp only [RItem.mk.injEq] at hb
    obtain ⟨h₁, h₂, h₃⟩ := hb
    subst κ'
    subst s'
    subst p'
    have hm := cvTree_unren_mem hs hS ha rfl (fun c h => by cases h)
    have hlen' : Record.itemLen Cat (r.clearGrown x) p = (Cat.flatW (ws.word p)).length := by
      rw [Record.itemLen, Record.clearGrown_program_eq hd]
    by_cases hb : r.freshKey ≤ κ
    · simp only [CAtom.unren, hb, ↓reduceIte, RItem.unren, Option.map_some, Bool.not_false] at hm
      have hc := hub_crossing_grown hs hS hd hm
      simp only [oldPos, RItem.unren, hb, ↓reduceIte, Option.map_some, Bool.not_false, Bool.not_true]
      refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨rfl, .inl ⟨p, hc, rfl, rfl, ?_, ?_⟩⟩)
      · rw [hlen']; omega
      · rw [hlen']; omega
    · simp only [CAtom.unren, hb, ↓reduceIte] at hm
      have hc := hub_crossing_grown hs hS hd hm
      simp only [oldPos, RItem.unren, hb, ↓reduceIte]
      refine Relation.EqvGen.rel _ _ ⟨rfl, .inl ⟨p, hc, rfl, rfl, ?_, ?_⟩⟩
      · rw [hlen']; omega
      · rw [hlen']; omega

/-- **The two sides of a new crossing of the chains go back to letters on one old run.** -/
theorem cvBack_cross_linked {κ P k : ℕ} (hκ : (⟨κ, some false, P⟩ : RItem) ∈ ch.flatMap RTree.ritems)
    (hk : k < Record.itemLen Cat (r.clearVertex x) P) :
    Record.WLinked Cat K (r.clearGrown x) (r.cvBackSide Cat x ws κ 0 k)
      (r.cvBackSide Cat x ws κ 1 (Record.itemLen Cat (r.clearVertex x) P - 1 - k)) := by
  have htok : CTok.item ⟨κ, some false, P⟩ ∈ (r.hubTok x).map Prod.fst := by
    rw [hubTok_fst hs hS hd, ← secItems_chainToks ch gp] at *
    exact mem_secItems hκ
  obtain ⟨⟨t₁, Lc⟩, hL, ht₁⟩ := List.mem_map.mp htok
  simp only at ht₁; subst ht₁
  obtain ⟨S', Rc, hR, hctx, wS', hG⟩ := (hubTok_pairs Cat hs hS hd).1 κ P Lc hL
  have hc_l := cvChunk_eq hs hS hd hL
  have hcR := cvChunk_eq hs hS hd hR
  simp only at hc_l hcR
  have hn : Record.itemLen Cat (r.clearVertex x) P = atomsFlen Cat ws S' := by
    rw [Record.itemLen, Record.clearVertex_program hd, atomsFlen, wS', flatW_dualWord_length]
  rw [hn] at hk ⊢
  obtain ⟨-, -, hLb, hRb⟩ := hctx
  obtain ⟨a, b, ha, hb, hab⟩ := hRb k hk
  have hLk := hLb k hk
  rw [ha] at hLk
  unfold Record.cvBackSide
  simp only [codeSide, hc_l, hcR, hLk, hb]
  obtain ⟨⟨it, inv, o⟩⟩ := a
  have hmem := (locateA_mem Cat ws S' ha).1
  exact oldRel_linked Cat hs hS hd hab (hG _ hmem).1

end Hub

end SymPlGH.Paper.Section14Record
