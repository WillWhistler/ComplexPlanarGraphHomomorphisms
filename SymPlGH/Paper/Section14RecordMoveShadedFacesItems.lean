module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesContent
public import SymPlGH.Paper.Section14RecordMoveShadedTreesNames
public import SymPlGH.Paper.Section14RecordNormItems

/-!
# The legs of the items of the readings after the shaded bigon (proof of Lemma 14.23)

After the shaded bigon an item of a reading of the record before it is re-keyed when its crossing lies on the path of
a re-rooted tree (`Record.sbRR`) and then follows the steps of the two normal forms (`NormStep.applyAll`). Re-keyed,
the items read under the naming `sbNaming` after the move the legs they read before it (`Record.sb_rr_legs`); after
the steps, where the items that each merge or absorption reads stand in groups, they read the same legs but for the
sides of the crossings that the normal forms remove (`Record.sb_entry_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Re-rooted keys -/

theorem RItem.legs_congr {ws ws' : WordProgram} {nm nm' : Naming} (it : RItem) (hn : nm' it.key = nm it.key)
    (hw : ws'.word it.node = ws.word it.node) : it.legs ws' nm' = it.legs ws nm := by
  simp only [RItem.legs, names, hw, hn]

/-- **An item re-keyed on the path of a re-rooted tree** reads under the re-rooted naming the legs it read. -/
theorem RItem.legs_reroot (ws : WordProgram) (nm : Naming) {b : ℕ} (keys : List ℕ) {it : RItem}
    (hk : it.key < b) : (it.reroot b keys).legs ws (rerootNaming nm b) = it.legs ws nm := by
  rcases it with ⟨k, σ, p⟩
  simp only at hk
  unfold RItem.reroot
  by_cases hm : k ∈ keys
  · rw [if_pos hm]
    rcases σ with _ | ⟨_ | _⟩
    · exact RItem.legs_congr _ (rerootNaming_lt nm hk) rfl
    · simp only [RItem.legs, names, RItem.sideCode, Bool.not_false]
      refine List.map_congr_left fun i _ => ?_
      simp [rerootNaming, nearSide, farSide]
    · simp only [RItem.legs, names, RItem.sideCode, Bool.not_true]
      refine List.map_congr_left fun i _ => ?_
      simp [rerootNaming, nearSide, farSide]
  · rw [if_neg hm]
    exact RItem.legs_congr _ (rerootNaming_lt nm hk) rfl

theorem RItem.reroot_key_lt {b : ℕ} (keys : List ℕ) {it : RItem} (hk : it.key < b) (hkeys : ∀ κ ∈ keys, κ < b) :
    (it.reroot b keys).key < b + b := by
  unfold RItem.reroot
  split
  · split
    · show b + it.key < b + b; omega
    · omega
  · omega

theorem RItem.reroot_of_ge {b : ℕ} (keys : List ℕ) {it : RItem} (hk : b ≤ it.key) (hkeys : ∀ κ ∈ keys, κ < b) :
    it.reroot b keys = it := by
  unfold RItem.reroot
  rw [if_neg fun h => by have := hkeys _ h; omega]

theorem RItem.reroot_cases {b : ℕ} (keys : List ℕ) (it : RItem) :
    it.reroot b keys = it ∨ b ≤ (it.reroot b keys).key := by
  unfold RItem.reroot
  split
  · split
    · exact .inr (Nat.le_add_right _ _)
    · exact .inl rfl
  · exact .inl rfl

/-- **An item re-keyed on the paths of both re-rooted trees** reads its old legs, under a key below `b + b`. -/
theorem RItem.legs_reroot₂ (ws : WordProgram) (nm : Naming) {b : ℕ} (ky kx : List ℕ) {it : RItem}
    (hk : it.key < b) (hky : ∀ κ ∈ ky, κ < b) (hkx : ∀ κ ∈ kx, κ < b) :
    ((it.reroot b ky).reroot b kx).legs ws (rerootNaming nm b) = it.legs ws nm ∧
      ((it.reroot b ky).reroot b kx).key < b + b := by
  rcases RItem.reroot_cases (b := b) ky it with e | hge
  · rw [e]
    exact ⟨RItem.legs_reroot ws nm kx hk, RItem.reroot_key_lt kx hk hkx⟩
  · rw [RItem.reroot_of_ge kx hge hkx]
    exact ⟨RItem.legs_reroot ws nm ky hk, RItem.reroot_key_lt ky hk hky⟩

mutual
theorem RTree.sbPathKeys_sub (k : ℕ) : ∀ t : RTree, ∀ κ ∈ t.sbPathKeys k, κ ∈ t.keys
  | .equality cs, κ, h => RForest.sbPathKeys_sub k cs κ h
  | .crossing key _ _ t, κ, h => by
    simp only [RTree.sbPathKeys] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · simp [RTree.keys]
      · simp [RTree.keys, RTree.sbPathKeys_sub k t κ h]
    · simp at h
  | .readout _ _ _ _, κ, h => by simp [RTree.sbPathKeys] at h
  | .corner _, κ, h => by simp [RTree.sbPathKeys] at h

theorem RForest.sbPathKeys_sub (k : ℕ) : ∀ cs : RForest, ∀ κ ∈ cs.sbPathKeys k, κ ∈ (RTree.equality cs).keys
  | .nil, κ, h => by simp [RForest.sbPathKeys] at h
  | .cons t rest, κ, h => by
    simp only [RForest.sbPathKeys] at h
    split at h
    · simp [RTree.keys, RForest.keys, RTree.sbPathKeys_sub k t κ h]
    · have := RForest.sbPathKeys_sub k rest κ h
      simp only [RTree.keys, RForest.keys, List.mem_append] at this ⊢
      exact .inr this
end

/-! ## The legs of the entries after the shaded bigon -/

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) (nm : Naming) (zpx zpy zLx zLy : List ℕ)
include hI

/-- The keys of the paths of the re-rooted trees lie below the key bound. -/
theorem sb_pathKeys_lt : (∀ κ ∈ (r.sbParts d).vx.2, κ < r.sbKeyBound) ∧ ∀ κ ∈ (r.sbParts d).vy.2, κ < r.sbKeyBound := by
  have h : ∀ (v : ℕ × RTree) (r' : ℕ), v.2.Fine r.program r.sbKeyBound →
      ∀ κ ∈ (sbRerootAt r.graph r.sbKeyBound v r').2, κ < r.sbKeyBound := by
    intro v r' hv κ hκ
    unfold sbRerootAt at hκ
    split at hκ
    · simp at hκ
    · exact hv.2.1 κ (RTree.sbPathKeys_sub _ v.2 κ hκ)
  exact ⟨h _ _ (Record.fine_vertex hI _), h _ _ (Record.fine_vertex hI _)⟩

/-- **The naming after the move below the fresh key** is the naming before the normal forms. -/
theorem sbNaming_low {κ : ℕ} (hκ : κ < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) :
    sbNaming r d nm zpx zpy zLx zLy κ = sbNaming₀ r d nm zpx zpy zLx zLy κ := by
  have hx := Record.sb_norm_x hI d shadedKit₀ false
  have hy := Record.sb_norm_y hI d shadedKit₀ false
  unfold sbNaming
  rw [SBParts.steps, normNaming_append, hy.naming _ κ (.inl (by have := hx.keys; omega)),
    hx.naming _ κ (.inl hκ)]

/-- **The items of an entry, re-keyed, read their old legs** under the naming after the move, when their legs are not
renamed by the move. -/
theorem sb_rr_legs (l : List RItem) (hkey : ∀ it ∈ l, it.key < r.sbKeyBound)
    (hnode : ∀ it ∈ l, it.node < r.program.length)
    (hσ : ∀ n ∈ readingLegs r.program nm l, sbσ r d nm zpy zLx n = n) :
    readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) (l.map (r.sbRR d)) =
      readingLegs r.program nm l := by
  obtain ⟨hpx, hpy⟩ := sb_pathKeys_lt hI d
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  simp only [readingLegs, List.flatMap_map]
  have key : ∀ it ∈ l, (r.sbRR d it).legs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) =
      (it.legs r.program nm).map (sbσ r d nm zpy zLx) := by
    intro it hit
    obtain ⟨e₁, e₂⟩ := RItem.legs_reroot₂ r.program (renameNaming (sbσ r d nm zpy zLx) nm) (r.sbParts d).vy.2
      (r.sbParts d).vx.2 (hkey it hit) hpy hpx
    have hn : (r.sbRR d it).node = it.node := by
      unfold sbRR RItem.reroot; split <;> split <;> (try split) <;> (try split) <;> rfl
    have e₃ : RItem.legs r.program (renameNaming (sbσ r d nm zpy zLx) nm) it =
        (it.legs r.program nm).map (sbσ r d nm zpy zLx) := names_rename _ _ _ _ _ _
    rw [← e₃, ← e₁]
    refine RItem.legs_congr _ ?_ ?_
    · have e₂' : (r.sbRR d it).key < r.sbKeyBound + r.sbKeyBound := e₂
      rw [sbNaming_low hI d nm zpx zpy zLx zLy (by omega), sbNaming₀_lt r d nm zpx zpy zLx zLy (by omega)]
    · rw [hmore, hn]
      exact WordProgram.word_append _ _ (hnode it hit)
  rw [List.flatMap_congr key]
  conv_rhs => rw [← List.map_id (List.flatMap (RItem.legs r.program nm) l)]
  rw [← List.map_flatMap]
  refine List.map_congr_left fun n hn => hσ n (by simpa [readingLegs] using hn)

/-- **The items of an entry keep their legs** after the move, but for the sides of the crossings that the normal forms
remove, when the items that each merge or absorption reads stand in groups (`NormStep.AllSegments`). -/
theorem sb_entry_legs (l : List RItem) (hkey : ∀ it ∈ l, it.key < r.sbKeyBound)
    (hnode : ∀ it ∈ l, it.node < r.program.length)
    (hσ : ∀ n ∈ readingLegs r.program nm l, sbσ r d nm zpy zLx n = n) (hnd : (readingLegs r.program nm l).Nodup)
    {B : ℕ} (hlegs : ∀ x ∈ (r.sbParts d).steps, x.Legs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) B)
    (hseg : NormStep.AllSegments (r.sb d).program (r.sbParts d).steps (l.map (r.sbRR d))) :
    ∃ D : List ℕ, readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy)
        (NormStep.applyAll (r.sbParts d).steps (l.map (r.sbRR d))) =
          (readingLegs r.program nm l).filter (fun n => decide (n ∉ D)) ∧
      ∀ n ∈ D, ∃ key p inv, NormStep.stub key p inv ∈ (r.sbParts d).steps ∧ ∃ σ i, (σ = nearSide ∨ σ = farSide) ∧
        n = sbNaming r d nm zpx zpy zLx zLy key σ i := by
  have e := sb_rr_legs hI d nm zpx zpy zLx zLy l hkey hnode hσ
  obtain ⟨D, hD, hDs⟩ := NormStep.readingLegs_applyAll _ _ hlegs hseg (by rw [e]; exact hnd)
  exact ⟨D, by rw [hD, e], hDs⟩

end Record


end SymPlGH.Paper.Section14Record
