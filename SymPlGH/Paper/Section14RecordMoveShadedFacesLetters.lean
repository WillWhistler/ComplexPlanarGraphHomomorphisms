module

public import SymPlGH.Paper.Section14RecordMoveShadedReadingWords
public import SymPlGH.Paper.Section14RecordMoveShadedFacesReading
public import SymPlGH.Paper.Section14RecordMoveShadedFacesContent
public import SymPlGH.Paper.Section14RecordMoveShadedInvItems
public import SymPlGH.Paper.Section14RecordMoveM2InvContentWord
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsValue

/-!
# The letters of the merged reading before the normal forms (proof of Lemma 14.23)

Every item of the merged reading of the shaded bigon before the normal forms reads, with its legs after the move and
the letters of the state, its string on the program of the move (`sbReading₀_letters`): an old item re-keyed its old
string; an item of a hanging tree its string, its legs renamed to new legs with the same letters; the crossings of the
two grafts the strings of their nodes, by the inverse passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **Re-keying an item keeps its string**, the passages of the re-keyed crossings exchanged. -/
theorem sbV_reroot (r : Record) (d : ℕ) {K : List ℕ} (hK : ∀ κ ∈ K, κ < r.sbKeyBound) {it : RItem}
    (hk : it.key < r.sbKeyBound) :
    itemWordBy (r.sb d).program r.sbInv (it.reroot r.sbKeyBound K) = itemWordBy (r.sb d).program r.sbInv it := by
  unfold RItem.reroot
  split
  · rcases it with ⟨key, _ | _ | _, node⟩
    · rfl
    · simp only at hk
      have h1 : r.sbInv (r.sbKeyBound + key) = !r.passOf key := by
        unfold Record.sbInv
        rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
      have h2 : r.sbInv key = r.passOf key := by unfold Record.sbInv; rw [if_pos hk]
      simp only [itemWordBy, Bool.not_false, h1, h2, crossWord_not]
    · simp only at hk
      have h1 : r.sbInv (r.sbKeyBound + key) = !r.passOf key := by
        unfold Record.sbInv
        rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
      have h2 : r.sbInv key = r.passOf key := by unfold Record.sbInv; rw [if_pos hk]
      simp only [itemWordBy, Bool.not_true, h1, h2, crossWord_not, dualWord_dualWord_sb]
  · rfl

theorem itemWordBy_congr {ws ws' : WordProgram} {inv inv' : ℕ → Bool} (it : RItem)
    (hw : ws.word it.node = ws'.word it.node) (hi : inv it.key = inv' it.key) :
    itemWordBy ws inv it = itemWordBy ws' inv' it := by
  rcases it with ⟨key, _ | _ | _, node⟩ <;> simp_all [itemWordBy, crossWord]

/-- The passage of a crossing of a graft is the inverse one. -/
theorem Record.sbInv_of_ge (r : Record) {k : ℕ} (hk : 2 * r.sbKeyBound ≤ k) : r.sbInv k = true := by
  unfold Record.sbInv
  rw [if_neg (by omega), if_neg (by omega)]

/-! ## Renaming legs to legs with the same letters -/

theorem ltr_renameTo (ltr : ℕ → Letter) :
    ∀ (L z : List ℕ), L.map ltr = z.map ltr → ∀ n ∈ L, ltr (renameTo L z n) = ltr n
  | [], _, _, n, hn => by simp at hn
  | a :: L, [], h, _, _ => by simp at h
  | a :: L, b :: z, h, n, hn => by
    simp only [List.map_cons, List.cons.injEq] at h
    by_cases hna : n = a
    · subst hna; rw [renameTo_cons_self]; exact h.1.symm
    · rw [renameTo_cons_ne _ _ hna]
      exact ltr_renameTo ltr L z h.2 n ((List.mem_cons.mp hn).resolve_left hna)

/-- **The renaming of the moved trees keeps the letters**, when the new legs read the letters of the legs they stand
for. -/
theorem sbσ_letters (r : Record) (d : ℕ) (nm : Naming) (zpy zLx : List ℕ) (ltr : ℕ → Letter)
    (hL : (stretchLegs r.program nm (leftTrees ((r.sbParts d).J ++ (r.sbParts d).I))).map ltr = zLx.map ltr)
    (hI : (stretchLegs r.program nm (r.sbParts d).I).map ltr = zpy.map ltr) (n : ℕ) :
    ltr (sbσ r d nm zpy zLx n) = ltr n := by
  show ltr (sbRename r.program nm (r.sbParts d).J (r.sbParts d).I zpy zLx n) = ltr n
  unfold sbRename
  split
  · exact ltr_renameTo ltr _ _ hL n ‹_›
  · by_cases h : n ∈ stretchLegs r.program nm (r.sbParts d).I
    · exact ltr_renameTo ltr _ _ hI n h
    · rw [renameTo_not_mem_sb h]

/-! ## The letters of hanging trees -/

theorem FrMatch.letters {Kt : OpenKit} {ws : WordProgram} {nm : Naming} {ltr : ℕ → Letter}
    {Fs : List (Bool × CTree)} {fs : List (Bool × RTree)} (h : FrMatch Kt ws nm Fs fs)
    (hF : ∀ F ∈ Fs, F.2.legs.map ltr = F.2.word (Kt.strand F.1)) :
    ∀ g ∈ fs, (g.2.toCTree ws nm).legs.map ltr = (g.2.toCTree ws nm).word (Kt.strand g.1) := by
  intro g hg
  obtain ⟨F, hFm, h1, hm⟩ := forall₂_mem_right_norm h g hg
  rw [← hm.1.legs_eq, ← h1, ← hm.1.2.1]
  exact hF F hFm

theorem stretchLegs_letters {Kt : OpenKit} {ws : WordProgram} {nm : Naming} {ltr : ℕ → Letter}
    {fs : List (Bool × RTree)}
    (h : ∀ g ∈ fs, (g.2.toCTree ws nm).legs.map ltr = (g.2.toCTree ws nm).word (Kt.strand g.1)) :
    (stretchLegs ws nm fs).map ltr = fs.flatMap fun g => (g.2.toCTree ws nm).word (Kt.strand g.1) := by
  unfold stretchLegs
  rw [List.map_flatMap]
  exact List.flatMap_congr h

/-! ## The letters of the old items -/

section Old

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The legs of the items of the trees of a record that describes a state read the strings of the items.** -/
theorem Denotes.rtrees_letters {r : Record} {nm : Naming} {st : OState Dt} (hD : Denotes Kt K r nm st)
    (hu : UInv Kt letters decs PM st) (hI : RunInv K r) :
    ∀ it ∈ r.rtrees.flatMap RTree.ritems, (it.legs r.program nm).map st.ltr = r.itemWord it := by
  obtain ⟨e, -, -, hS, -, -, hV, hFr, -⟩ := hD.darts
  have hT := trees_letters_of hu e hS hV hFr hI.stretchesKeyed hD.letters hD.readoutWords
  exact items_letters st.ltr hI.keysNodup hT

end Old

variable {K : RecordKit} {r : Record}

/-- **An old item reads its old string** on the program of the move. -/
theorem sbV_old (hI : RunInv K r) (d : ℕ) {it : RItem} (hk : it.key < r.sbKeyBound)
    (hn : it.node < r.program.length) : r.sbV d it = r.itemWord it := by
  unfold Record.sbV
  rw [Record.itemWord_by]
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  have h2 : r.sbInv it.key = r.passOf it.key := by unfold Record.sbInv; rw [if_pos hk]
  rcases it with ⟨key, _ | _ | _, node⟩ <;>
    simp only [itemWordBy, h2, hmore, crossWord_append_prog r.program more hn, WordProgram.word_append _ _ hn] at *

/-- **The string of an old item, re-keyed**, is its old string. -/
theorem sbV_rr (hI : RunInv K r) (d : ℕ) {it : RItem} (hit : it ∈ r.allItems) :
    r.sbV d (r.sbRR d it) = r.itemWord it := by
  have hk := key_lt_of_allItems hit
  have hn := sb_node_lt_of_allItems hI hit
  obtain ⟨hx, hy⟩ := Record.sb_pathKeys_lt hI d
  have hstep : itemWordBy (r.sb d).program r.sbInv
      ((it.reroot r.sbKeyBound (r.sbParts d).vy.2).reroot r.sbKeyBound (r.sbParts d).vx.2) =
      itemWordBy (r.sb d).program r.sbInv it := by
    rcases RItem.reroot_key_cases r.sbKeyBound (r.sbParts d).vy.2 it with h | h
    · rw [sbV_reroot r d hx (by rw [h]; exact hk), sbV_reroot r d hy hk]
    · rw [RItem.reroot_of_not_mem (keys := (r.sbParts d).vx.2) fun hm => by
        have := hx _ hm; rw [h] at this; omega, sbV_reroot r d hy hk]
  show itemWordBy (r.sb d).program r.sbInv
      ((it.reroot r.sbKeyBound (r.sbParts d).vy.2).reroot r.sbKeyBound (r.sbParts d).vx.2) = _
  rw [hstep]
  exact sbV_old hI d hk hn

/-- **An item of a hanging tree of the bigon reads its string** after the move, when the renaming of the moved trees
keeps the letters. -/
theorem sb_hang_letters (hI : RunInv K r) (d : ℕ) (nm : Naming) (zpx zpy zLx zLy : List ℕ) (ltr : ℕ → Letter)
    (hold : ∀ it ∈ r.rtrees.flatMap RTree.ritems, (it.legs r.program nm).map ltr = r.itemWord it)
    (hσ : ∀ n, ltr (sbσ r d nm zpy zLx n) = ltr n)
    {f : Bool × RTree} (hf : f ∈ (r.sbParts d).J ++ (r.sbParts d).I) {it : RItem} (hit : it ∈ f.2.ritems) :
    (it.legs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy)).map ltr = r.sbV d it := by
  have hfine := Record.sb_JI_fine hI d f hf
  obtain ⟨hk, hn⟩ := hfine.ritems it hit
  have hrt : f.2 ∈ r.rtrees := by
    unfold Record.rtrees
    refine List.mem_append_right _ ?_
    rcases List.mem_append.mp hf with h | h
    · exact r.mem_stretchTrees_lookup _ f h
    · exact r.mem_stretchTrees_lookup _ f h
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  have hlegs : it.legs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) =
      (it.legs r.program nm).map (sbσ r d nm zpy zLx) := by
    rw [RItem.legs_congr (ws := r.program) (nm := renameNaming (sbσ r d nm zpy zLx) nm) it ?_ ?_]
    · simp only [RItem.legs, names_rename]
    · rw [Record.sbNaming_low hI d nm zpx zpy zLx zLy (by omega), sbNaming₀_lt_b r d nm zpx zpy zLx zLy hk]
    · rw [hmore]; exact WordProgram.word_append _ _ hn
  rw [hlegs, List.map_map, show (ltr ∘ sbσ r d nm zpy zLx) = ltr from funext hσ,
    hold it (List.mem_flatMap.mpr ⟨f.2, hrt, hit⟩), sbV_old hI d hk hn]

/-! ## The crossings of the grafts -/

theorem xgR_ritems_cases (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) :
    ∀ it ∈ (xgR key p fs).ritems, (∃ q, p = some q ∧ (it = ⟨key, some false, q⟩ ∨ it = ⟨key, some true, q⟩)) ∨
      ∃ f ∈ fs, it ∈ f.2.ritems := by
  intro it hit
  have hF : ∀ it ∈ (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd)).ritems, ∃ f ∈ fs, it ∈ f.2.ritems := by
    intro it h
    rw [RForest.ritems_ofListS] at h
    obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp h
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
    exact ⟨f, (List.mem_filter.mp hf).1, h⟩
  cases p with
  | none => exact .inr (hF it hit)
  | some q =>
    simp only [xgR, RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with h | h | h
    · exact .inl ⟨q, rfl, .inl h⟩
    · exact .inr (hF it h)
    · exact .inl ⟨q, rfl, .inr h⟩

/-- **The crossings of the graft at `Q_y` read the strings of their nodes** by the inverse passage, when the names of
the graft read the letters of the legs they stand for. -/
theorem ygR_new_letters (Kt : OpenKit) (ws : WordProgram) (nm nm' : Naming) (ltr : ℕ → Letter) :
    ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)) (zs zLs : List ℕ),
      YgOK Kt ws nm nm' fs keys nodes zs zLs →
      (fs.filter fun f => !f.1).length ≤ keys.length →
      (∀ f ∈ fs, (f.2.toCTree ws nm).legs.map ltr = (f.2.toCTree ws nm).word (Kt.strand f.1)) →
      zs.map ltr = (fs.flatMap fun f => (f.2.toCTree ws nm).legs).map ltr →
      zLs.map ltr = (((fs.filter fun f => !f.1).flatMap fun f => (f.2.toCTree ws nm).legs).map ltr).map flipLetter →
      ∀ it ∈ (ygR fs keys nodes).ritems, (∃ f ∈ fs, it ∈ f.2.ritems) ∨
        (it.key ∈ keys ∧ (it.legs ws nm').map ltr = itemWordBy ws (fun _ => true) it)
  | [], _, _, _, _, _, _, _, _, _, it, h => by simp [ygR, RTree.ritems, RForest.ritems] at h
  | f :: fs, keys, nodes, zs, zLs, hok, hlen, hT, hz, hL, it, hit => by
    have hTf := hT f List.mem_cons_self
    have hT' : ∀ g ∈ fs, (g.2.toCTree ws nm).legs.map ltr = (g.2.toCTree ws nm).word (Kt.strand g.1) :=
      fun g hg => hT g (List.mem_cons_of_mem _ hg)
    set n := (f.2.toCTree ws nm).legs.length with hn
    have hlenm : ((f.2.toCTree ws nm).legs.map ltr).length = n := by rw [List.length_map]
    have hzd : (zs.drop n).map ltr = (fs.flatMap fun f => (f.2.toCTree ws nm).legs).map ltr := by
      rw [List.map_drop, hz, List.flatMap_cons, List.map_append, ← hlenm, List.drop_left]
    have hzt : (zs.take n).map ltr = (f.2.toCTree ws nm).legs.map ltr := by
      rw [List.map_take, hz, List.flatMap_cons, List.map_append, ← hlenm, List.take_left]
    by_cases hf : f.1 = true
    · simp only [YgOK, hf, ite_true] at hok
      have hL' : zLs.map ltr =
          (((fs.filter fun f => !f.1).flatMap fun f => (f.2.toCTree ws nm).legs).map ltr).map flipLetter := by
        rw [hL, List.filter_cons_of_neg (by simp [hf])]
      have hlen' : (fs.filter fun f => !f.1).length ≤ keys.length := by
        rw [List.filter_cons_of_neg (by simp [hf])] at hlen; exact hlen
      simp only [ygR, hf, ite_true, RTree.ritems, RForest.ritems, List.append_nil, List.mem_append] at hit
      rcases hit with h | h
      · exact .inl ⟨f, List.mem_cons_self, h⟩
      · rcases ygR_new_letters Kt ws nm nm' ltr fs keys nodes _ zLs hok.2 hlen' hT' hzd hL' it h with h' | h'
        · obtain ⟨g, hg, h''⟩ := h'
          exact .inl ⟨g, List.mem_cons_of_mem _ hg, h''⟩
        · exact .inr h'
    · have hf' : f.1 = false := by simpa using hf
      simp only [YgOK, hf, ite_false] at hok
      obtain ⟨p, hp, hwp, hnear, hfar, hrest⟩ := hok
      have hfl : (f :: fs).filter (fun f => !f.1) = f :: fs.filter (fun f => !f.1) :=
        List.filter_cons_of_pos (by simp [hf'])
      rw [hfl] at hL hlen
      have hlenm' : (((f.2.toCTree ws nm).legs.map ltr).map flipLetter).length = n := by
        rw [List.length_map, hlenm]
      have hLd : (zLs.drop n).map ltr =
          (((fs.filter fun f => !f.1).flatMap fun f => (f.2.toCTree ws nm).legs).map ltr).map flipLetter := by
        rw [List.map_drop, hL, List.flatMap_cons, List.map_append, List.map_append, ← hlenm', List.drop_left]
      have hLt : (zLs.take n).map ltr = ((f.2.toCTree ws nm).legs.map ltr).map flipLetter := by
        rw [List.map_take, hL, List.flatMap_cons, List.map_append, List.map_append, ← hlenm', List.take_left]
      have hkeys : keys ≠ [] := by
        rintro rfl; simp at hlen
      have hkey : keys.headD 0 ∈ keys := by
        obtain ⟨k, ks, rfl⟩ := List.exists_cons_of_ne_nil hkeys
        simp
      have hlen' : (fs.filter fun f => !f.1).length ≤ keys.tail.length := by
        simp only [List.length_cons, List.length_tail] at hlen ⊢; omega
      have hword : ws.word p = (f.2.toCTree ws nm).legs.map ltr := by rw [hwp, hTf, hf']
      have hyg : ygR (f :: fs) keys nodes = .crossing (keys.headD 0) p true (ygR fs keys.tail nodes.tail) := by
        rw [ygR, if_neg hf, hp]
      rw [hyg] at hit
      simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | h | rfl
      · refine .inr ⟨hkey, ?_⟩
        simp only [RItem.legs, RItem.sideCode, itemWordBy, crossWord, if_true, dualWord_dualWord_sb]
        rw [hnear, hzt, hword]
      · rcases ygR_new_letters Kt ws nm nm' ltr fs keys.tail nodes.tail _ _ hrest hlen' hT' hzd hLd it h with h' | h'
        · obtain ⟨g, hg, h''⟩ := h'
          exact .inl ⟨g, List.mem_cons_of_mem _ hg, h''⟩
        · exact .inr ⟨List.mem_of_mem_tail h'.1, h'.2⟩
      · refine .inr ⟨hkey, ?_⟩
        simp only [RItem.legs, RItem.sideCode, itemWordBy, crossWord, if_true]
        rw [hfar, List.map_reverse, hLt, hword, dualWord_eq_map_flip]

end SymPlGH.Paper.Section14Record
