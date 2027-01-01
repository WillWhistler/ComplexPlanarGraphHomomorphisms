module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexAlignProof
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexFwd
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexRegSide

/-!
# The old letters of a face of the clearing, forward (Theorem 14.10, Lemma 14.23)

An item of a face after the clearing is an item of the chains, with its own atoms, or an item outside the sectors of
the vertex, an item of another tree (`restItem_other_key`); either way the old letter of an old atom of the item goes
forward to the letter of the item at the place of the atom (`faceTok_cvFwd`). So the letter of the reading of a face
after the clearing at a place of the target tagged by the old letter `a` is the old letter `a` of the reading,
forward (`clear_face_fwd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Even.Open

section Face

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ}
  {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

omit Cat hd in
/-- **An item outside the sectors of the vertex is an item of another tree.** -/
theorem restItem_other_key {it : RItem} (hit : it ∈ r.restItems x) :
    it.key ∈ (r.otherTrees x).flatMap RTree.keys := by
  have hall := restItems_sub hS.facesNodup.2.2 hit
  obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it hall)
  have hT₀ : T ∈ r.otherTrees x := by
    rcases List.mem_cons.mp ((rtrees_perm_hub hs.hub_lt).subset hT) with rfl | h'
    · exact absurd rfl (rest_not_hub hs hS hit hiT)
    · exact h'
  exact List.mem_flatMap.mpr ⟨T, hT₀, RTree.ritems_keys T it hiT⟩

/-- **A letter of an old atom of an item of a face after the clearing goes forward to the letter of the item at the
place of the atom.** -/
theorem faceTok_cvFwd {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {it it₁ : RItem} {inv₁ : Bool}
    {Cp Cs : List PAtom}
    (htk : (CTok.item it, Cp ++ PAtom.old it₁ inv₁ :: Cs) ∈ r.faceTok x (splitCorners (chainToks ch gp)).length f)
    (o : ℕ) :
    r.cvFwdSide Cat x ws (it₁.unren r.freshKey).key (it₁.unren r.freshKey).sideCode o =
      .side it.key it.sideCode (patomsFlen Cat ws Cp + o) := by
  rcases faceTok_mem hs hS hd hf htk with hh | ⟨it', hit', e⟩
  · exact cvFwdSide_eq Cat hs hS hd hh o
  · simp only [Prod.mk.injEq, CTok.item.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨rfl, he, rfl, -⟩ : Cp = [] ∧ PAtom.old it₁ inv₁ = PAtom.old it (invR r.rtrees it.key) ∧ Cs = [] ∧
        True := by
      rcases Cp with _ | ⟨c, Cp⟩
      · simp only [List.nil_append, List.cons.injEq] at e
        exact ⟨rfl, e.1, e.2, trivial⟩
      · simp only [List.cons_append, List.cons.injEq] at e
        exact absurd e.2 (by simp)
    simp only [PAtom.old.injEq] at he
    obtain ⟨rfl, -⟩ := he
    have hlt := restItem_key_lt hS hit'
    have hu : it₁.unren r.freshKey = it₁ := by simp [RItem.unren, Nat.not_le.mpr hlt]
    rw [hu]
    have hκ := restItem_other_key hs hS hit'
    unfold Record.cvFwdSide
    split
    · next hex =>
      exfalso
      obtain ⟨d, hd₁, hd₂, -⟩ := hex
      obtain ⟨-, -, -, -, hkb⟩ := cvTree_facts hs hS
      have hT := mem_cvTree_of_tok hs hS hd hd₁
      have hkey := hkb _ (RTree.ritems_keys _ _ hT)
      rw [← unren_key_eq, hd₂] at hkey
      exact other_hub_keys K hs hS hκ hkey
    · simp [patomsFlen_nil]

/-- **The letter of the reading of a face after the clearing at a place tagged by an old letter** is that letter of
the old reading, forward. -/
theorem clear_face_fwd {Kt : OpenKit} (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hfs : r.FormsSound K Kt)
    (hcov : Record.Covered Cat K r) (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hfc : FaceCover Cat K (r.clearGrown x)) {f : ℕ} (hf : f < r.faces.length) {p a : ℕ}
    (hp : (tagsOf Cat ws (tokAtoms (r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f])) 0 0)[p]? =
      some (CTag.old a)) :
    ((Record.readingSlots Cat (r.clearVertex x) f)[p]?).map (fun t => WPos.side t.1 t.2.1 t.2.2) =
      ((Record.readingSlots Cat (r.clearGrown x) f)[a]?).map (fun t => r.cvFwdSide Cat x ws t.1 t.2.1 t.2.2) := by
  obtain ⟨its, labs, -, -, -, -, -, -, -, -, -, hrs0, hL⟩ :=
    clear_face_data (Kt := Kt) hCat hK hs hS hfs hcov hl hold hfc hd hf
  set FT := r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f] with hFT
  have hok := faceTok_ok hs hS hd r.faces[f]
  have hrs' := faceTok_slots (Cat := Cat) hs hS hd hf
  have hlenR : (FT.flatMap (tokSlots Cat ws)).length =
      (tagsOf Cat ws (tokAtoms FT) 0 0).length := length_tokSlots_flatMap Cat ws FT hok 0 0
  have hplt : p < (FT.flatMap (tokSlots Cat ws)).length := by
    rw [hlenR]; by_contra hc; rw [List.getElem?_eq_none (by omega)] at hp; cases hp
  obtain ⟨pre, tk, post, it, o, eFT, htk1, ho, hpo, hslot, htag'⟩ := tokens_place Cat ws FT hok 0 0 p hplt
  obtain ⟨t₀, C⟩ := tk
  simp only at htk1; subst htk1
  have hmem : (CTok.item it, C) ∈ FT := by rw [eFT]; simp
  have hlet : ∀ a ∈ C, a.erase.IsLetter := (hok _ hmem).2.2 it rfl
  obtain ⟨Cp, a', Cs, o', eC, ho', hoo, htagC, -⟩ := chunk_place Cat ws C hlet _ _ o ho
  rw [hp, htagC] at htag'
  cases a' with
  | old it₁ inv₁ =>
    simp only [PAtom.erase, tagsOf, List.append_nil] at htag'
    obtain ⟨-, e⟩ := getElem?_range_map _ _ _ htag'.symm
    simp only [CTag.old.injEq] at e
    rw [eC] at hmem
    have hfw := faceTok_cvFwd Cat hs hS hd (List.getElem_mem hf) hmem o'
    rw [hrs', hslot, Option.map_some, hrs0]
    have hrel := faceTok_old_items hs hS hd (List.getElem_mem hf)
    have eA : tokAtoms FT = (tokAtoms pre ++ Cp.map PAtom.erase) ++
        CAtom.old it₁ inv₁ :: (Cs.map PAtom.erase ++ tokAtoms post) := by
      rw [eFT, eC]; simp [tokAtoms, PAtom.erase]
    rw [← hFT, eA] at hrel
    have hj : a = oldFlen Cat ws (tokAtoms pre ++ Cp.map PAtom.erase) + o' := by
      rw [e, oldFlen_append]; omega
    have h₀ := oldSlots_at Cat ws r.freshKey (fun it => Record.itemLen Cat (r.clearGrown x) it.node) hL _ _ it₁ inv₁ _
      hrel ho'
    rw [hj, h₀, Option.map_some, hfw, hoo]
  | cupA P S =>
    simp only [PAtom.erase, tagsOf, List.append_nil] at htag'
    exact absurd (List.mem_of_getElem? htag'.symm) (not_old_cups _ _ _)
  | cupB P S =>
    simp only [PAtom.erase, tagsOf, List.append_nil] at htag'
    exact absurd (List.mem_of_getElem? htag'.symm) (not_old_cups_rev _ _ _)
  | gapM g => exact absurd (hlet (PAtom.gapM g) (by rw [eC]; simp)) gapM_not_letter
  | corner c => exact absurd (hlet (PAtom.corner c) (by rw [eC]; simp)) (by simp [PAtom.erase, CAtom.IsLetter])

end Face

end SymPlGH.Paper.Section14Record
