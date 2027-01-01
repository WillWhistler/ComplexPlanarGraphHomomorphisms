module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexAtomOcc

/-!
# The old letters of the tree of the vertex, forward on the cleared diagram (Theorem 14.10, Lemma 14.23)

Every item of the re-rooted tree is an atom of one token of the contour of the cleared tree, at one place
(`hubTok_atom_exists`, `hubTok_atom_unique`), and the renaming of the re-rooting undone is injective on these items
(`cvTree_unren_inj`). So the letter `k` of the item `(κ, c)` of the tree of the vertex has one image on the cleared
diagram: the letter of that atom in its item (`Record.cvFwdSide`, `cvFwdSide_eq`), and it goes back to itself
(`cvBack_cvFwd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **An item of the re-rooted tree at its place in the contour of the cleared tree**: the item `itN` of the token,
the atoms `A₁` before it, the old item `it` with its passage, the atoms after it; the old item renamed back is the
item with key `κ` and side code `c`. -/
def CvAtomAt (r : Record) (x κ c : ℕ) (d : RItem × List PAtom × RItem × Bool × List PAtom) : Prop :=
  (CTok.item d.1, d.2.1 ++ PAtom.old d.2.2.1 d.2.2.2.1 :: d.2.2.2.2) ∈ r.hubTok x ∧
    (d.2.2.1.unren r.freshKey).key = κ ∧ (d.2.2.1.unren r.freshKey).sideCode = c

open Classical in
/-- **The letter `k` of the item `(κ, c)` of the tree of the vertex, forward on the cleared diagram**: the letter of
its atom in the item of its token; itself for an item of no other tree. -/
def Record.cvFwdSide {Pd : PlusData} (Cat : PlusCatalogue Pd) (r : Record) (x : ℕ) (ws : WordProgram)
    (κ c k : ℕ) : WPos :=
  if h : ∃ d, CvAtomAt r x κ c d then
    .side h.choose.1.key h.choose.1.sideCode (patomsFlen Cat ws h.choose.2.1 + k)
  else .side κ c k

/-- A token that is no item spells no old item. -/
def NonItemTok (tk : CTok × List PAtom) : Prop :=
  (∀ g, tk.1 = .gap g → tk.2 = [.gapM g]) ∧ (∀ c, tk.1 = .corner c → tk.2 = [.corner c])

mutual
theorem RTree.ptoks_nonItem : ∀ (S : List CAtom) (L R : List PAtom) (acc : Option ℕ) (t : RTree) (s : BState),
    ∀ tk ∈ t.ptoks S L R acc s, NonItemTok tk
  | _, _, _, none, .equality .nil, _ => by simp [RTree.ptoks]
  | _, _, _, some _, .equality .nil, _ => by simp [RTree.ptoks, NonItemTok]
  | S, L, R, acc, .equality (.cons t rest), s => by rw [RTree.ptoks]; exact RForest.ptoks_nonItem _ _ _ _ _ _
  | S, L, R, acc, .crossing key p inv c, s => by rw [RTree.ptoks]; exact RTree.ptoks_nonItem _ _ _ _ _ _
  | _, _, _, none, .readout _ _ _ _, _ => by simp [RTree.ptoks, NonItemTok]
  | _, _, _, some _, .readout _ _ _ _, _ => by simp [RTree.ptoks, NonItemTok]
  | _, _, _, none, .corner _, _ => by simp [RTree.ptoks, NonItemTok]
  | _, _, _, some _, .corner _, _ => by simp [RTree.ptoks, NonItemTok]

theorem RForest.ptoks_nonItem : ∀ (S : List CAtom) (L R : List PAtom) (acc : Option ℕ) (cs : RForest) (s : BState),
    ∀ tk ∈ cs.ptoks S L R acc s, NonItemTok tk
  | _, _, _, _, .nil, _ => by simp [RForest.ptoks]
  | S, L, R, acc, .cons t .nil, s => by rw [RForest.ptoks]; exact RTree.ptoks_nonItem _ _ _ _ _ _
  | S, L, R, acc, .cons t (.cons t' rest), s => by
    intro tk htk
    rw [RForest.ptoks] at htk
    rcases List.mem_append.mp htk with h | h
    · exact RTree.ptoks_nonItem _ _ _ _ _ _ tk h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨fun g hg => by cases hg; rfl, fun c hc => by cases hc⟩
      · exact RForest.ptoks_nonItem _ _ _ _ _ _ tk h
end

theorem RItem.sideCode_inj {s s' : Option Bool} (k : ℕ) (n n' : ℕ)
    (h : (⟨k, s, n⟩ : RItem).sideCode = (⟨k, s', n'⟩ : RItem).sideCode) : s = s' := by
  rcases s with _ | _ | _ <;> rcases s' with _ | _ | _ <;> simp_all [RItem.sideCode, nearSide, farSide, readSide]

theorem unren_key_eq (b : ℕ) (it : RItem) : (it.unren b).key = keyBase b it.key := by
  unfold RItem.unren keyBase
  by_cases h : b ≤ it.key
  · simp [h, show ¬ it.key < b by omega]
  · simp [h, show it.key < b by omega]

theorem codeSide_sideCode (it : RItem) : codeSide it.sideCode = it.side := by
  obtain ⟨_, s, _⟩ := it
  rcases s with _ | _ | _ <;> rfl

section Hub

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ}
  {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

/-- **Every item of the re-rooted tree is an atom of a token.** -/
theorem hubTok_atom_exists {it : RItem} (hit : it ∈ (r.cvTree x).ritems) :
    ∃ itN A₁ inv A₂, (CTok.item itN, A₁ ++ PAtom.old it inv :: A₂) ∈ r.hubTok x := by
  rw [← hubTok_olds hs hS hd] at hit
  obtain ⟨tk, htk, hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨a, ha, hae⟩ := List.mem_filterMap.mp hit
  cases a with
  | old it' inv =>
    simp only [PAtom.oldItem, Option.some.injEq] at hae
    subst hae
    obtain ⟨A₁, A₂, he⟩ := List.append_of_mem ha
    obtain ⟨t, A⟩ := tk
    simp only at he
    subst he
    have hn := RTree.ptoks_nonItem _ _ _ _ _ _ _ htk
    cases t with
    | item itN => exact ⟨itN, A₁, inv, A₂, htk⟩
    | gap g =>
      have := hn.1 g rfl
      simp only at this
      exfalso
      rcases A₁ with _ | ⟨b, A₁⟩ <;> simp at this
    | corner c =>
      have := hn.2 c rfl
      simp only at this
      exfalso
      rcases A₁ with _ | ⟨b, A₁⟩ <;> simp at this
  | _ => simp [PAtom.oldItem] at hae

/-- **An item of the re-rooted tree is an atom of one token, at one place.** -/
theorem hubTok_atom_unique {itN itN' it : RItem} {A₁ A₂ A₁' A₂' : List PAtom} {inv inv' : Bool}
    (h : (CTok.item itN, A₁ ++ PAtom.old it inv :: A₂) ∈ r.hubTok x)
    (h' : (CTok.item itN', A₁' ++ PAtom.old it inv' :: A₂') ∈ r.hubTok x) :
    itN = itN' ∧ A₁ = A₁' ∧ inv = inv' ∧ A₂ = A₂' := by
  have hnd := hubTok_olds_nodup hs hS hd
  have m₁ : it ∈ (A₁ ++ PAtom.old it inv :: A₂).filterMap PAtom.oldItem :=
    List.mem_filterMap.mpr ⟨PAtom.old it inv, by simp, rfl⟩
  have m₂ : it ∈ (A₁' ++ PAtom.old it inv' :: A₂').filterMap PAtom.oldItem :=
    List.mem_filterMap.mpr ⟨PAtom.old it inv', by simp, rfl⟩
  have e := flatMap_nodup_mem_eq (g := fun tk : CTok × List PAtom => tk.2.filterMap PAtom.oldItem) hnd h h' m₁ m₂
  simp only [Prod.mk.injEq, CTok.item.injEq] at e
  obtain ⟨rfl, e⟩ := e
  have hnd' := (List.nodup_flatMap.mp hnd).1 _ h
  obtain ⟨h₁, h₂, h₃⟩ := split_unique_filterMap PAtom.oldItem A₁ A₂ A₁' A₂' _ _ hnd' e rfl rfl
  simp only [PAtom.old.injEq, true_and] at h₂
  exact ⟨rfl, h₁, h₂, h₃⟩

/-- **The renaming of the re-rooting undone is injective on the items of the re-rooted tree.** -/
theorem cvTree_unren_inj {it it' : RItem} (h : it ∈ (r.cvTree x).ritems) (h' : it' ∈ (r.cvTree x).ritems)
    (hk : (it.unren r.freshKey).key = (it'.unren r.freshKey).key)
    (hc : (it.unren r.freshKey).sideCode = (it'.unren r.freshKey).sideCode) : it = it' := by
  obtain ⟨hkb, -, -, hnd⟩ := hub_keys_facts hs hS
  obtain ⟨-, -, -, hndT, -⟩ := cvTree_facts hs hS
  have hinj : (List.map (keyBase r.freshKey) (r.cvTree x).keys).Nodup := by
    unfold Record.cvTree rerootAt
    split_ifs with hcr
    · have hp := RTree.rerootIn_keys r.freshKey (r.graph.cname x) (r.hubTree x)
        (.corner (r.graph.cname (r.hubRoot x))) hkb hcr.2
      simp only [RTree.keys, List.map_nil, List.append_nil] at hp
      exact hp.nodup_iff.mpr hnd
    · rw [map_keyBase_of_lt hkb]; exact hnd
  have hkm := RTree.ritems_keys _ _ h
  have hkm' := RTree.ritems_keys _ _ h'
  simp only [unren_key_eq] at hk
  have hkey : it.key = it'.key := List.inj_on_of_nodup_map hinj hkm hkm' hk
  have hside : it.side = it'.side := by
    obtain ⟨κ, s, n⟩ := it
    obtain ⟨κ', s', n'⟩ := it'
    simp only at hkey
    subst hkey
    unfold RItem.unren at hc
    by_cases hb : r.freshKey ≤ κ
    · simp only [hb, ↓reduceIte] at hc
      have := RItem.sideCode_inj _ _ _ hc
      cases s <;> cases s' <;> simp_all
    · simp only [hb, ↓reduceIte] at hc
      exact RItem.sideCode_inj _ _ _ hc
  have hks : it.ks = it'.ks := by simp [RItem.ks, hkey, hside]
  exact List.inj_on_of_nodup_map (RTree.cvRitems_ks_nodup _ hndT) h h' hks

theorem mem_cvTree_of_tok {itN it : RItem} {A₁ A₂ : List PAtom} {inv : Bool}
    (h : (CTok.item itN, A₁ ++ PAtom.old it inv :: A₂) ∈ r.hubTok x) : it ∈ (r.cvTree x).ritems := by
  rw [← hubTok_olds hs hS hd]
  exact List.mem_flatMap.mpr ⟨_, h, List.mem_filterMap.mpr ⟨PAtom.old it inv, by simp, rfl⟩⟩

/-- **The image of an old letter is the letter of its atom.** -/
theorem cvFwdSide_eq {itN it : RItem} {A₁ A₂ : List PAtom} {inv : Bool}
    (h : (CTok.item itN, A₁ ++ PAtom.old it inv :: A₂) ∈ r.hubTok x) (k : ℕ) :
    r.cvFwdSide Cat x ws (it.unren r.freshKey).key (it.unren r.freshKey).sideCode k =
      .side itN.key itN.sideCode (patomsFlen Cat ws A₁ + k) := by
  have hex : ∃ d, CvAtomAt r x (it.unren r.freshKey).key (it.unren r.freshKey).sideCode d :=
    ⟨(itN, A₁, it, inv, A₂), h, rfl, rfl⟩
  unfold Record.cvFwdSide
  rw [dif_pos hex]
  obtain ⟨h₁, h₂, h₃⟩ := hex.choose_spec
  have hit := cvTree_unren_inj hs hS hd (mem_cvTree_of_tok hs hS hd h₁) (mem_cvTree_of_tok hs hS hd h) h₂ h₃
  rw [hit] at h₁
  obtain ⟨e₁, e₂, -, -⟩ := hubTok_atom_unique hs hS hd h₁ h
  rw [e₁, e₂]

/-- **The image of an old letter goes back to it.** -/
theorem cvBack_cvFwd {itN it : RItem} {A₁ A₂ : List PAtom} {inv : Bool}
    (h : (CTok.item itN, A₁ ++ PAtom.old it inv :: A₂) ∈ r.hubTok x) {k : ℕ}
    (hk : k < (PAtom.old it inv).flen Cat ws) :
    r.cvBackSide Cat x ws itN.key itN.sideCode (patomsFlen Cat ws A₁ + k) =
      .side (it.unren r.freshKey).key (it.unren r.freshKey).sideCode k := by
  have hc := cvChunk_eq hs hS hd h
  unfold Record.cvBackSide
  rw [codeSide_sideCode, hc]
  simp only [backL_at Cat ws A₁ A₂ _ hk, PAtom.back]
  rfl

end Hub

end SymPlGH.Paper.Section14Record
