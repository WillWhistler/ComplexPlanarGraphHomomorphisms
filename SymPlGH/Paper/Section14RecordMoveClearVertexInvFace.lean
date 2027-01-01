module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvTrees

/-!
# The readings of the faces after the clearing of a vertex, atom by atom (proof of Theorem 14.10, `Clearing`)

The contour of the cleared tree of the vertex spells its atoms (`hub_TA`), sector by sector; the old atoms of its
sector `j` read, item by item, the letters of the items of the old tree in the sector `j + m` (`hub_old_words`), which
the entries of the darts of that corner read (`ClearSpot.entries`).

The items of the readings split into those outside the sectors of the vertex (the stretches before them, and the
entries of the other darts) and those in the sectors of the vertex (`cvAllItems_perm`); the latter are all the items of
the tree of the vertex, so the former name no item of it (`rest_not_hub`) and are read alike after the clearing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped List

/-! ## Generalities -/

theorem splitAC_sub : ∀ A : List CAtom, ∀ s ∈ splitAC A, ∀ a ∈ s, a ∈ A
  | [] => by simp [splitAC]
  | .corner c :: A => by
    simp only [splitAC]
    intro s hs a ha
    rcases List.mem_cons.mp hs with rfl | hs
    · simp at ha
    · exact List.mem_cons_of_mem _ (splitAC_sub A s hs a ha)
  | a₀ :: A => by
    intro s hs a ha
    by_cases h₀ : a₀.isCorner = true
    · cases a₀ <;> simp [CAtom.isCorner] at h₀
      simp only [splitAC] at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · simp at ha
      · exact List.mem_cons_of_mem _ (splitAC_sub A s hs a ha)
    · rw [splitAC_cons (by simpa using h₀)] at hs
      obtain ⟨s₀, ss, e⟩ := splitAC_eq_cons A
      have hA := splitAC_sub A
      rw [e] at hs hA
      rcases List.mem_cons.mp hs with rfl | hs
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hA s₀ List.mem_cons_self a ha)
      · exact List.mem_cons_of_mem _ (hA s (List.mem_cons_of_mem _ hs) a ha)

theorem TA.free {ws : WordProgram} : ∀ {T : List CTok} {A : List CAtom}, TA ws T A →
    (∀ a ∈ A, a.isCorner = false) → ∀ t ∈ T, t.notCorner = true
  | _, _, .nil, _ => by simp
  | _, _, .item it ch T A _ _ h, hA => by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · exact h.free (fun a ha => hA a (List.mem_append_right _ ha)) t ht
  | _, _, .corner c T A h, hA => absurd (hA _ List.mem_cons_self) (by simp [CAtom.isCorner])
  | _, _, .gap g T A h, hA => by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · exact h.free (fun a ha => hA a (List.mem_cons_of_mem _ ha)) t ht

mutual
theorem RTree.oatoms_node_lt {b : ℕ} : ∀ (t : RTree), t.NodesBelow b → ∀ {it : RItem} {inv : Bool},
    CAtom.old it inv ∈ t.oatoms → it.node < b
  | .equality cs, hn, _, _, h => RForest.oatoms_node_lt cs hn h
  | .crossing key p inv' c, hn, it, inv, h => by
    simp only [RTree.oatoms, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · cases h; exact hn.1
    · exact RTree.oatoms_node_lt c hn.2 h
    · cases h; exact hn.1
  | .readout _ _ _ _, hn, it, inv, h => by
    simp only [RTree.oatoms, List.mem_singleton] at h; cases h; exact hn
  | .corner _, _, _, _, h => by simp [RTree.oatoms] at h

theorem RForest.oatoms_node_lt {b : ℕ} : ∀ (cs : RForest), cs.NodesBelow b → ∀ {it : RItem} {inv : Bool},
    CAtom.old it inv ∈ cs.oatoms → it.node < b
  | .nil, _, _, _, h => by simp [RForest.oatoms] at h
  | .cons t rest, hn, it, inv, h => by
    simp only [RForest.oatoms, List.mem_append] at h
    rcases h with h | h
    · exact RTree.oatoms_node_lt t hn.1 h
    · exact RForest.oatoms_node_lt rest hn.2 h
end

theorem itemWordS_ext {W V : WordProgram} (h : ∃ more, W = V ++ more) {it : RItem} (hlt : it.node < V.length)
    (inv : Bool) : itemWordS W it inv = itemWordS V it inv := by
  have hw := word_ext h hlt
  unfold itemWordS
  split <;> simp [crossWord, hw]

/-! ## The sectors of the vertex -/

section Hub

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
  {ws : WordProgram} (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))

include hs hS hd in
/-- **The contour of the cleared tree of the vertex spells its atoms.** -/
theorem hub_TA : TA ws (chainToks ch gp) ((r.cvTree x).midA none r.cvState) := by
  obtain ⟨-, rfl, rfl, rfl⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  have := RTree.bare_TA (r.cvTree x) none r.cvState ((r.cvTree x).bare none r.cvState).2.1 [] [] hS.backward hn (fun _ h => by cases h)
    ⟨[], by simp⟩ (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (by simp [atomsWord, accWord, WordNode.dualWord])
    (by simp [atomsWord, accWord])
  simpa using this

theorem hubSecs_eq (r : Record) (x : ℕ) :
    r.hubSecs x = (splitAC (r.hubTree x).oatoms).map (List.map atomTok) := by
  unfold Record.hubSecs
  rw [RTree.toks_oatoms, splitCorners_atomToks _ (RTree.oatoms_kept _)]

include hs hS hd in
/-- **The cleared tree has as many sectors as the vertex.** -/
theorem hub_secs_length {m : ℕ} (hm : m < (r.hubSecs x).length) (hx : x = r.graph.Linv^[2 * m] (r.hubRoot x)) :
    (splitCorners (chainToks ch gp)).length = (r.hubSecs x).length ∧
      (splitAC ((r.cvTree x).midA none r.cvState)).length = (r.hubSecs x).length := by
  have h₁ := (hub_TA hs hS hd).sectors.length_eq
  have h₂ := (hub_sectors_rotate hs ws r.freshKey hm hx).length_eq
  change (splitAC (r.cvTree x).oatoms).length = _ at h₂
  have h₃ : (splitAC ((r.cvTree x).midA none r.cvState)).length = (splitAC (r.cvTree x).oatoms).length := by
    rw [← RTree.clean_midA none (r.cvTree x) r.cvState, splitAC_cleanA, List.length_map]
  rw [List.length_rotate] at h₂
  have h₄ : (r.hubSecs x).length = (splitAC (r.hubTree x).oatoms).length := by rw [hubSecs_eq]; simp
  exact ⟨by rw [h₁, h₃, h₂, h₄], by rw [h₃, h₂, h₄]⟩

theorem forall₂_old_words {ws : WordProgram} {r : Record} {t : RTree} (ht : t ∈ r.rtrees)
    (hnd : (r.rtrees.flatMap RTree.keys).Nodup) (hn : t.NodesBelow r.program.length)
    (hW : ∃ more, ws = r.program ++ more) :
    ∀ {X S : List CAtom}, List.Forall₂ (AtomEq ws) X S → (∀ b ∈ S, b ∈ t.oatoms) → (∀ b ∈ S, b.isCorner = false) →
      List.Forall₂ (fun (a : CAtom) (it : RItem) => CAtom.word ws a = r.itemWord it) X (S.filterMap oldItem)
  | _, _, .nil, _, _ => .nil
  | a :: X, b :: S, .cons h t₂, hm, hf => by
    have ih := forall₂_old_words ht hnd hn hW t₂ (fun c hc => hm c (List.mem_cons_of_mem _ hc))
      (fun c hc => hf c (List.mem_cons_of_mem _ hc))
    rcases h with ⟨-, hb⟩ | ⟨it, inv, it', inv', rfl, rfl, e⟩
    · exact absurd hb (by rw [hf b List.mem_cons_self]; simp)
    · simp only [List.filterMap_cons, oldItem]
      refine .cons ?_ ih
      have hmem := hm _ List.mem_cons_self
      rw [CAtom.word, e, itemWord_oatoms ht hnd hmem, itemWordS_ext hW (RTree.oatoms_node_lt t hn hmem)]

include hs hS hd in
/-- **The old atoms of the sector `j` of the cleared tree read the items of the old sector `j + m`**, item by item. -/
theorem hub_old_words {m : ℕ} (hm : m < (r.hubSecs x).length) (hx : x = r.graph.Linv^[2 * m] (r.hubRoot x))
    {j : ℕ} (hj : j < (r.hubSecs x).length) :
    List.Forall₂ (fun (a : CAtom) (it : RItem) => CAtom.word ws a = r.itemWord it)
      (cleanA ((splitAC ((r.cvTree x).midA none r.cvState)).getD j []))
      (secItems ((r.hubSecs x).getD ((j + m) % (r.hubSecs x).length) [])) := by
  have hrot := hub_sectors_rotate hs ws r.freshKey hm hx
  change List.Forall₂ _ (splitAC (r.cvTree x).oatoms) _ at hrot
  have hlen := hrot.length_eq
  rw [List.length_rotate] at hlen
  have hn₀ : (r.hubSecs x).length = (splitAC (r.hubTree x).oatoms).length := by rw [hubSecs_eq]; simp
  have hjA : j < (splitAC (r.cvTree x).oatoms).length := by omega
  have e₁ : cleanA ((splitAC ((r.cvTree x).midA none r.cvState)).getD j []) =
      (splitAC (r.cvTree x).oatoms).getD j [] := by
    rw [← RTree.clean_midA none (r.cvTree x) r.cvState, splitAC_cleanA, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (splitAC ((r.cvTree x).midA none r.cvState))[j]? <;> rfl
  rw [e₁]
  set j₀ := (j + m) % (r.hubSecs x).length
  have hj₀ : j₀ < (splitAC (r.hubTree x).oatoms).length := by rw [← hn₀]; exact Nat.mod_lt _ (by omega)
  have e₂ : (r.hubSecs x).getD j₀ [] = ((splitAC (r.hubTree x).oatoms)[j₀]).map atomTok := by
    rw [hubSecs_eq, List.getD_eq_getElem _ _ (by simpa using hj₀)]; simp
  rw [e₂, secItems_atomToks, List.getD_eq_getElem _ _ hjA]
  have hF := List.forall₂_iff_get.mp hrot
  have h₀ := hF.2 j hjA (by rw [List.length_rotate]; omega)
  simp only [List.get_eq_getElem, List.getElem_rotate] at h₀
  have e₃ : (j + m) % (splitAC (r.hubTree x).oatoms).length = j₀ := by rw [← hn₀]
  simp only [e₃] at h₀
  obtain ⟨hk, hnb, -, -⟩ := hub_keys_facts hs hS
  obtain ⟨-, hW, -⟩ := chains_ext hs hS hd
  exact forall₂_old_words (hubTree_mem hs) hS.keysNodup hnb hW h₀
    (fun b hb => splitAC_sub _ _ (List.getElem_mem _) b hb) (fun b hb => splitAC_free _ _ (List.getElem_mem _) b hb)

end Hub

/-! ## The items outside the sectors of the vertex -/

/-- The length of the stretch items at the start of the entry of a slot. -/
def Record.slotK (r : Record) (q : (ℕ × ℕ) × List RItem) : ℕ := (r.stretchItems (r.graph.R q.1.1)).length

/-- **The items of a slot outside the sectors of the vertex**: the stretch items when its sector is a white corner of
the vertex, the whole entry otherwise. -/
def Record.restPart (r : Record) (x : ℕ) (q : (ℕ × ℕ) × List RItem) : List RItem :=
  match r.graph.sectorOf (r.hubRoot x) (r.hubSecs x).length (r.graph.R q.1.2) with
  | some _ => q.2.take (r.slotK q)
  | none => q.2

/-- The items of a slot in a sector of the vertex. -/
def Record.sfxPart (r : Record) (x : ℕ) (q : (ℕ × ℕ) × List RItem) : List RItem :=
  match r.graph.sectorOf (r.hubRoot x) (r.hubSecs x).length (r.graph.R q.1.2) with
  | some _ => q.2.drop (r.slotK q)
  | none => []

theorem rest_sfx (r : Record) (x : ℕ) (q : (ℕ × ℕ) × List RItem) : r.restPart x q ++ r.sfxPart x q = q.2 := by
  unfold Record.restPart Record.sfxPart
  split <;> simp

theorem faceSlots_snd {f : List ℕ × List (List RItem) × ℕ} (hl : f.2.1.length = f.1.length) :
    (faceSlots f).map Prod.snd = f.2.1 := by
  unfold faceSlots
  exact List.map_snd_zip (by simp [hl])

theorem flatMap_append_perm' {α β : Type} (l : List α) (g h : α → List β) :
    l.flatMap (fun a => g a ++ h a) ~ l.flatMap g ++ l.flatMap h := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine (List.Perm.append_left _ ih).trans ?_
    simp only [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-- The items outside the sectors of the vertex, face by face. -/
def Record.restItems (r : Record) (x : ℕ) : List RItem := r.faces.flatMap fun f => (faceSlots f).flatMap (r.restPart x)

/-- The items in the sectors of the vertex, face by face. -/
def Record.sfxItems (r : Record) (x : ℕ) : List RItem := r.faces.flatMap fun f => (faceSlots f).flatMap (r.sfxPart x)

theorem flatMap_perm_congr {α β : Type} {g h : α → List β} : ∀ (l : List α), (∀ a ∈ l, g a ~ h a) →
    l.flatMap g ~ l.flatMap h
  | [], _ => List.Perm.refl _
  | a :: l, hp => by
    simp only [List.flatMap_cons]
    exact (hp a List.mem_cons_self).append (flatMap_perm_congr l fun b hb => hp b (List.mem_cons_of_mem _ hb))

theorem cvAllItems_perm {r : Record} (x : ℕ) (hl : ∀ f ∈ r.faces, f.2.1.length = f.1.length) :
    r.allItems ~ r.restItems x ++ r.sfxItems x := by
  unfold Record.allItems Record.restItems Record.sfxItems
  have e : r.faces.flatMap (fun f => f.2.1.flatten) =
      r.faces.flatMap (fun f => (faceSlots f).flatMap (fun q => r.restPart x q ++ r.sfxPart x q)) := by
    refine List.flatMap_congr fun f hf => ?_
    rw [← faceSlots_snd (hl f hf), ← List.flatMap_def]
    exact List.flatMap_congr fun q _ => (rest_sfx r x q).symm
  rw [e]
  refine (flatMap_perm_congr _ fun f _ => flatMap_append_perm' _ _ _).trans ?_
  exact flatMap_append_perm' _ _ _

theorem mem_splitAC : ∀ (A : List CAtom), ∀ a ∈ A, a.isCorner = false → ∃ s ∈ splitAC A, a ∈ s
  | [], _, h, _ => absurd h (by simp)
  | b :: A, a, h, ha => by
    by_cases hb : b.isCorner = true
    · cases b <;> simp [CAtom.isCorner] at hb
      simp only [splitAC]
      rcases List.mem_cons.mp h with rfl | h
      · simp [CAtom.isCorner] at ha
      · obtain ⟨s, hs, has⟩ := mem_splitAC A a h ha
        exact ⟨s, List.mem_cons_of_mem _ hs, has⟩
    · rw [splitAC_cons (by simpa using hb)]
      obtain ⟨s₀, ss, e⟩ := splitAC_eq_cons A
      rw [e]
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, List.mem_cons_self, List.mem_cons_self⟩
      · obtain ⟨s, hs, has⟩ := mem_splitAC A a h ha
        rw [e] at hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨_, List.mem_cons_self, List.mem_cons_of_mem _ has⟩
        · exact ⟨s, List.mem_cons_of_mem _ hs, has⟩

section Rest

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x : ℕ} (hs : ClearSpot r x) (hS : StageInv K letters r)

include hs in
/-- **Every item of the tree of the vertex lies in a sector of the vertex in some reading.** -/
theorem hub_items_sfx {h : RItem} (hh : h ∈ (r.hubTree x).ritems) : h ∈ r.sfxItems x := by
  obtain ⟨inv, ha⟩ := RTree.cvMem_ritems hh
  obtain ⟨S, hS', hSa⟩ := mem_splitAC _ _ ha rfl
  obtain ⟨j₀, hj₀, rfl⟩ := List.getElem_of_mem hS'
  have hn : (r.hubSecs x).length = (splitAC (r.hubTree x).oatoms).length := by rw [hubSecs_eq]; simp
  obtain ⟨f, hf, q, hq, hsec⟩ := hs.sectorsRead j₀ (by omega)
  have hent := hs.entries f hf q hq j₀ hsec
  unfold Record.sfxItems
  refine List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨q, hq, ?_⟩⟩
  unfold Record.sfxPart
  rw [hsec]
  simp only [Record.slotK]
  rw [hent, hubSecs_eq, List.getD_eq_getElem _ _ (by simpa using hj₀)]
  simp only [List.getElem_map, secItems_atomToks]
  exact List.mem_filterMap.mpr ⟨_, hSa, rfl⟩

include hs hS in
/-- **No item outside the sectors of the vertex names an item of its tree.** -/
theorem rest_not_hub {it h : RItem} (hit : it ∈ r.restItems x) (hh : h ∈ (r.hubTree x).ritems) :
    (it.key, it.side) ≠ (h.key, h.side) := by
  have hp := ((cvAllItems_perm x hS.facesNodup.2.2).map fun i : RItem => (i.key, i.side)).nodup_iff.mp hS.keyed.1
  rw [List.map_append] at hp
  exact fun e => List.disjoint_of_nodup_append hp (List.mem_map_of_mem hit)
    (e ▸ List.mem_map_of_mem (hub_items_sfx hs hh))

theorem restItems_sub {r : Record} {x : ℕ} (hl : ∀ f ∈ r.faces, f.2.1.length = f.1.length) {it : RItem}
    (hit : it ∈ r.restItems x) : it ∈ r.allItems :=
  (cvAllItems_perm x hl).symm.subset (List.mem_append_left _ hit)

end Rest

/-! ## The strings of the items after the clearing -/

theorem CvChainShape.ritems_key {lo : ℕ} : ∀ {c : RTree}, CvChainShape lo c → ∀ it ∈ c.ritems, ∀ sd, it.side = some sd →
    lo ≤ it.key
  | .equality .nil, _, it, h, _, _ => by simp [RTree.ritems, RForest.ritems] at h
  | .equality (.cons _ _), hc, _, _, _, _ => absurd hc (by simp [CvChainShape])
  | .readout _ _ _ _, _, it, h, sd, hs => by simp [RTree.ritems] at h; subst h; simp at hs
  | .corner _, _, it, h, _, _ => by simp [RTree.ritems] at h
  | .crossing k p inv L, ⟨_, hlo, hL⟩, it, h, _, _ => by
    rcases hL with rfl | ⟨c, rfl⟩ <;>
      simp [RTree.ritems, RForest.ritems] at h <;> rcases h with rfl | rfl <;> exact hlo

theorem splitCorners_sub : ∀ T : List CTok, ∀ s ∈ splitCorners T, ∀ t ∈ s, t ∈ T
  | [] => by simp [splitCorners]
  | .corner c :: T => by
    simp only [splitCorners]
    intro s hs t ht
    rcases List.mem_cons.mp hs with rfl | hs
    · simp at ht
    · exact List.mem_cons_of_mem _ (splitCorners_sub T s hs t ht)
  | .item it :: T => by
    intro s hs t ht
    rw [CTok.splitCorners_cons (fun c => by simp)] at hs
    obtain ⟨s₀, ss, e⟩ := splitCorners_eq_cons T
    have hT := splitCorners_sub T
    rw [e] at hs hT
    rcases List.mem_cons.mp hs with rfl | hs
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hT s₀ List.mem_cons_self t ht)
    · exact List.mem_cons_of_mem _ (hT s (List.mem_cons_of_mem _ hs) t ht)
  | .gap g :: T => by
    intro s hs t ht
    rw [CTok.splitCorners_cons (fun c => by simp)] at hs
    obtain ⟨s₀, ss, e⟩ := splitCorners_eq_cons T
    have hT := splitCorners_sub T
    rw [e] at hs hT
    rcases List.mem_cons.mp hs with rfl | hs
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hT s₀ List.mem_cons_self t ht)
    · exact List.mem_cons_of_mem _ (hT s (List.mem_cons_of_mem _ hs) t ht)

theorem mem_secItems {T : List CTok} {it : RItem} (h : it ∈ secItems T) : CTok.item it ∈ T := by
  unfold secItems at h
  obtain ⟨t, ht, he⟩ := List.mem_filterMap.mp h
  cases t <;> simp at he
  subst he; exact ht

theorem chainToks_items : ∀ (ch : List RTree) (gp : List (Option ℕ)) {it : RItem},
    CTok.item it ∈ chainToks ch gp → ∃ c ∈ ch, it ∈ c.ritems := by
  have key : ∀ (c : RTree) {it : RItem}, CTok.item it ∈ c.toks → it ∈ c.ritems := by
    intro c it h
    rw [RTree.toks_oatoms] at h
    obtain ⟨a, ha, he⟩ := List.mem_map.mp h
    cases a <;> simp [atomTok] at he
    subst he
    rw [RTree.ritems_oatoms]
    exact List.mem_filterMap.mpr ⟨_, ha, rfl⟩
  intro ch
  induction ch with
  | nil => intro gp it h; simp [chainToks] at h
  | cons c cs ih =>
    intro gp it h
    match cs, gp, h with
    | [], _, h => exact ⟨c, List.mem_cons_self, key c h⟩
    | c' :: cs', g :: gs, h =>
      simp only [chainToks, List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · exact ⟨c, List.mem_cons_self, key c h⟩
      · cases h
      · obtain ⟨d, hd, hit⟩ := ih gs h; exact ⟨d, List.mem_cons_of_mem _ hd, hit⟩
    | c' :: cs', [], h =>
      simp only [chainToks, List.mem_append] at h
      rcases h with h | h
      · exact ⟨c, List.mem_cons_self, key c h⟩
      · obtain ⟨d, hd, hit⟩ := ih [] h; exact ⟨d, List.mem_cons_of_mem _ hd, hit⟩

section Words

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
  {ws : WordProgram} (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
  {r'' : Record} (htr : r''.rtrees = (r.clearBase x ch gp ws).rtrees) (hp : r''.program = ws)

include hs hS hd htr hp in
/-- **An item outside the sectors of the vertex is read alike after the clearing.** -/
theorem keep_word {it : RItem} (hit : it ∈ r.restItems x) :
    r''.itemWord it = itemWordS ws it (invR r.rtrees it.key) := by
  have hall := restItems_sub hS.facesNodup.2.2 hit
  obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it hall)
  have hT₀ : T ∈ r.otherTrees x := by
    rcases List.mem_cons.mp ((rtrees_perm_hub hs.hub_lt).subset hT) with rfl | h
    · exact absurd rfl (rest_not_hub hs hS hit hiT)
    · exact h
  have hT'' : T ∈ r''.rtrees := by
    rw [htr]; exact (clearBase_rtrees_perm hs.hub_lt).symm.subset (List.mem_append_left _ hT₀)
  obtain ⟨-, hW, -⟩ := chains_ext hs hS hd
  obtain ⟨inv, hmem⟩ := RTree.cvMem_ritems hiT
  have hlt := RTree.oatoms_node_lt T (hS.treesBelow T hT) hmem
  rw [itemWord_keep hT hT'' hS.keysNodup (by rw [htr]; exact clearBase_keysNodup hs hS hd) (by rw [hp]; exact hW) hiT
    hlt, itemWord_eq_S, itemWordS_ext hW hlt]

include hs hS hd htr hp in
/-- **An item of a chain is read forwards after the clearing.** -/
theorem newWord {c : RTree} (hc : c ∈ ch) {it : RItem} (hit : it ∈ c.ritems) :
    r''.itemWord it = itemWordS ws it false := by
  rw [itemWord_eq_S, hp]
  cases hsd : it.side with
  | none => simp [itemWordS, hsd]
  | some sd =>
    obtain ⟨-, -, hsh⟩ := chains_keys hs hS hd
    have hk := (hsh c hc).ritems_key it hit sd hsd
    rw [invR_false fun T hT v hv => clearBase_invOf_fresh hs hS hd T (htr ▸ hT) it.key hk v hv]

end Words

/-! ## The atoms of a slot -/

/-- **The atoms of a slot after the clearing**: its stretch items and the atoms of the sector `j` of the cleared tree
when its sector is the white corner `j` seen from `x`; its old items otherwise. -/
def Record.slotAtoms (r : Record) (x : ℕ) (secs : List (List CTok)) (secA : List (List CAtom))
    (q : (ℕ × ℕ) × List RItem) : List CAtom :=
  match r.graph.sectorOf x secs.length (r.graph.R q.1.2) with
  | some j => (q.2.take (r.slotK q)).map (fun it => .old it (invR r.rtrees it.key)) ++ secA.getD j []
  | none => q.2.map fun it => .old it (invR r.rtrees it.key)

theorem spell_singletons {ws : WordProgram} {w : RItem → Word} {g : RItem → Bool} :
    ∀ L : List RItem, (∀ it ∈ L, w it = itemWordS ws it (g it)) → Spell ws w L (L.map fun it => .old it (g it))
  | [], _ => .nil
  | it :: L, h => by
    have := Spell.item it [.old it (g it)] L _ (by simp [atomsWord, CAtom.word, h it List.mem_cons_self])
      (by simp [CAtom.IsLetter]) (spell_singletons L fun i hi => h i (List.mem_cons_of_mem _ hi))
    simpa using this

theorem cupped_olds (g : RItem → Bool) : ∀ L : List RItem, Cupped (L.map fun it => CAtom.old it (g it))
  | [] => .nil
  | it :: L => .old _ _ _ (cupped_olds g L)

theorem cleanA_olds (g : RItem → Bool) (L : List RItem) :
    cleanA (L.map fun it => CAtom.old it (g it)) = L.map fun it => CAtom.old it (g it) := by
  unfold cleanA; rw [List.filter_eq_self]; intro a ha; simp at ha; obtain ⟨_, _, rfl⟩ := ha; rfl

theorem atomCups_olds (ws : WordProgram) (g : RItem → Bool) : ∀ (L : List RItem) (n : ℕ),
    atomCups ws (L.map fun it => CAtom.old it (g it)) n = []
  | [], _ => rfl
  | it :: L, n => by simp only [List.map_cons, atomCups]; exact atomCups_olds ws g L _

theorem atomsWord_olds_length (ws : WordProgram) (g : RItem → Bool) (L : List RItem) :
    (atomsWord ws (L.map fun it => CAtom.old it (g it))).length = itemsLetters ws L := by
  induction L with
  | nil => rfl
  | cons it L ih =>
    simp only [List.map_cons, atomsWord, List.flatMap_cons, List.length_append, CAtom.word, length_itemWordS] at ih ⊢
    rw [ih]; simp [itemsLetters, List.sum_cons]

/-- A white corner seen from `ρ` is a white corner seen from `x = L⁻²ᵐ ρ`. -/
theorem sectorOf_back {c : DartCode} {ρ n m x i j₀ : ℕ}
    (horb : ∀ k, c.Linv^[k + 2 * n] ρ = c.Linv^[k] ρ) (hm : m < n)
    (hx : x = c.Linv^[2 * m] ρ) (h : c.sectorOf ρ n i = some j₀) : (c.sectorOf x n i).isSome := by
  obtain ⟨hj₀, hi⟩ := sectorOf_some h
  unfold DartCode.sectorOf
  rw [List.find?_isSome]
  by_cases hmj : m ≤ j₀
  · refine ⟨j₀ - m, List.mem_range.mpr (by omega), ?_⟩
    simp only [beq_iff_eq]
    rw [hx, ← Function.iterate_add_apply, ← hi]; congr 1; omega
  · refine ⟨j₀ + n - m, List.mem_range.mpr (by omega), ?_⟩
    simp only [beq_iff_eq]
    rw [hx, ← Function.iterate_add_apply, ← hi, show 2 * (j₀ + n - m) + 1 + 2 * m = (2 * j₀ + 1) + 2 * n by omega,
      horb]

section Slot

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
  {ws : WordProgram} (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
  {r'' : Record} (htr : r''.rtrees = (r.clearBase x ch gp ws).rtrees) (hp : r''.program = ws)
  {m : ℕ} (hm : m < (r.hubSecs x).length) (hx : x = r.graph.Linv^[2 * m] (r.hubRoot x))

include hs hS hd htr hp hm hx in
/-- **The atoms of a slot**: the new entry spells them, the cups stand at their gaps, they have no corner, their old
atoms read the old entry item by item, and their cups are the cups of the new entry. -/
theorem slot_atoms {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {q : (ℕ × ℕ) × List RItem}
    (hq : q ∈ faceSlots f) :
    Spell ws r''.itemWord (clearEntry r x (splitCorners (chainToks ch gp)) q.1.1 q.1.2 q.2)
        (r.slotAtoms x (splitCorners (chainToks ch gp)) (splitAC ((r.cvTree x).midA none r.cvState)) q) ∧
      Cupped (r.slotAtoms x (splitCorners (chainToks ch gp)) (splitAC ((r.cvTree x).midA none r.cvState)) q) ∧
      (∀ a ∈ r.slotAtoms x (splitCorners (chainToks ch gp)) (splitAC ((r.cvTree x).midA none r.cvState)) q,
        a.isCorner = false) ∧
      List.Forall₂ (fun (a : CAtom) (it : RItem) => CAtom.word ws a = r.itemWord it)
        (cleanA (r.slotAtoms x (splitCorners (chainToks ch gp)) (splitAC ((r.cvTree x).midA none r.cvState)) q)) q.2 ∧
      atomCups ws (r.slotAtoms x (splitCorners (chainToks ch gp)) (splitAC ((r.cvTree x).midA none r.cvState)) q) 0 =
        clearEntryCups r ws x (splitCorners (chainToks ch gp)) q.1.1 q.1.2 q.2 := by
  obtain ⟨hl₁, hl₂⟩ := hub_secs_length hs hS hd hm hx
  have hsec := (hub_TA hs hS hd).sectors
  obtain ⟨-, hW, -⟩ := chains_ext hs hS hd
  set g : RItem → Bool := fun it => invR r.rtrees it.key
  -- the old items of an entry, in the old program
  have hent : ∀ it ∈ q.2, it.node < r.program.length := by
    intro it hit
    have hall : it ∈ r.allItems := List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr
      ⟨q.2, by rw [← faceSlots_snd (hS.facesNodup.2.2 f hf)]; exact List.mem_map_of_mem hq, hit⟩⟩
    obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it hall)
    obtain ⟨inv, hmem⟩ := RTree.cvMem_ritems hiT
    exact RTree.oatoms_node_lt T (hS.treesBelow T hT) hmem
  have holdw : ∀ L : List RItem, (∀ it ∈ L, it ∈ q.2) →
      List.Forall₂ (fun (a : CAtom) (it : RItem) => CAtom.word ws a = r.itemWord it) (L.map fun it => .old it (g it))
        L := by
    intro L hL
    induction L with
    | nil => exact .nil
    | cons it L ih =>
      refine .cons ?_ (ih fun i hi => hL i (List.mem_cons_of_mem _ hi))
      simp only [CAtom.word, g]
      rw [itemWordS_ext hW (hent it (hL it List.mem_cons_self)), ← itemWord_eq_S]
  have hrest : ∀ L : List RItem, (∀ it ∈ L, it ∈ r.restItems x) → ∀ it ∈ L, r''.itemWord it = itemWordS ws it (g it) :=
    fun L hL it hit => keep_word hs hS hd htr hp (hL it hit)
  have hq_rest : ∀ it ∈ r.restPart x q, it ∈ r.restItems x := fun it hit =>
    List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨q, hq, hit⟩⟩
  unfold Record.slotAtoms clearEntry clearEntryCups
  cases hsx : r.graph.sectorOf x (splitCorners (chainToks ch gp)).length (r.graph.R q.1.2) with
  | none =>
    have hρ : r.graph.sectorOf (r.hubRoot x) (r.hubSecs x).length (r.graph.R q.1.2) = none := by
      cases h : r.graph.sectorOf (r.hubRoot x) (r.hubSecs x).length (r.graph.R q.1.2) with
      | none => rfl
      | some j₀ =>
        have := sectorOf_back hs.orbit hm hx h
        rw [← hl₁, hsx] at this; simp at this
    have hr : r.restPart x q = q.2 := by unfold Record.restPart; rw [hρ]
    simp only
    refine ⟨spell_singletons _ (hrest _ fun it hit => hq_rest it (hr ▸ hit)), cupped_olds _ _, ?_, ?_,
      atomCups_olds ws _ _ _⟩
    · intro a ha; obtain ⟨it, -, rfl⟩ := List.mem_map.mp ha; rfl
    · rw [cleanA_olds]; exact holdw _ fun _ h => h
  | some j =>
    have hj : j < (r.hubSecs x).length := by have := (sectorOf_some hsx).1; omega
    have hρ : r.graph.sectorOf (r.hubRoot x) (r.hubSecs x).length (r.graph.R q.1.2) = some ((j + m) % (r.hubSecs x).length) := by
      have := sectorOf_shift hs.orbit hs.orbit_inj hx (by rw [← hl₁]; exact hsx)
      exact this
    have hr : r.restPart x q = q.2.take (r.slotK q) := by unfold Record.restPart; rw [hρ]
    have hdrop := hs.entries f hf q hq _ hρ
    have hjA : j < (splitAC ((r.cvTree x).midA none r.cvState)).length := by omega
    have hjS : j < (splitCorners (chainToks ch gp)).length := by omega
    have hTA : TA ws ((splitCorners (chainToks ch gp)).getD j []) ((splitAC ((r.cvTree x).midA none r.cvState)).getD j []) := by
      rw [List.getD_eq_getElem _ _ hjS, List.getD_eq_getElem _ _ hjA]
      exact (List.forall₂_iff_get.mp hsec).2 j hjS hjA
    have hmemA : (splitAC ((r.cvTree x).midA none r.cvState)).getD j [] ∈ splitAC ((r.cvTree x).midA none r.cvState) := by
      rw [List.getD_eq_getElem _ _ hjA]; exact List.getElem_mem _
    have hfreeA := splitAC_free ((r.cvTree x).midA none r.cvState) _ hmemA
    have hcupA := (RTree.cupped_midA none (r.cvTree x) r.cvState).sectors _ hmemA
    have hfreeT := hTA.free hfreeA
    simp only
    refine ⟨?_, (cupped_olds _ _).append hcupA, ?_, ?_, ?_⟩
    · refine (spell_singletons _ (hrest _ fun it hit => hq_rest it (hr ▸ hit))).append ?_
      refine (hTA.spell hfreeT).congr fun it hit => ?_
      obtain ⟨c, hc, hic⟩ := chainToks_items ch gp
        (splitCorners_sub _ _ (by rw [List.getD_eq_getElem _ _ hjS]; exact List.getElem_mem _) _ (mem_secItems hit))
      exact newWord hs hS hd htr hp hc hic
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨it, -, rfl⟩ := List.mem_map.mp ha; rfl
      · exact hfreeA a ha
    · rw [cleanA_append, cleanA_olds]
      have e : q.2 = q.2.take (r.slotK q) ++ q.2.drop (r.slotK q) := (List.take_append_drop _ _).symm
      conv_rhs => rw [e]
      refine List.rel_append (holdw _ fun it hit => List.mem_of_mem_take hit) ?_
      simp only [Record.slotK] at hdrop ⊢
      rw [hdrop]
      exact hub_old_words hs hS hd hm hx hj
    · rw [atomCups_append, atomCups_olds, List.nil_append, Nat.zero_add, atomsWord_olds_length, ← hTA.secCups_eq]
      rfl

end Slot

end SymPlGH.Paper.Section14Record
