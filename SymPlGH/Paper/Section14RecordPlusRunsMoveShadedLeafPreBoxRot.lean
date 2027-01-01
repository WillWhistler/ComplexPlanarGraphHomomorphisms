module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxCupR
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsRotFacts

/-!
# The runs of the shaded doubled leaf: the two rotations before the cups (Lemma
14.39(d))

The record of the start of the row, with the program of the move and the expressions of the move with the cups, has
the facts of the row (`Record.slRrE_wrapFacts`) and the nodes of the strings of the move unused
(`Record.slRrE_noOcc`). The two rotations of the content of `W` keep the runs of the diagram and lead to a record with
the facts of the row whose face `W` reads `S_u B S_h ρ A` through the re-rooting and holds the rotated content
(`Record.slRot_wrap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {d : ℕ}

/-- **The record of the start of the row has the facts of the row.** -/
theorem Record.slRrE_wrapFacts (hI : RunInv K r) (h : SLShape r d) (hK : K.DetachedLocal) {Rc : Record}
    (hO : OldExprs K Rc) (hcov : Record.Covered Cat K Rc) (hEr : r.Extends Rc)
    (hFC : FaceCover Cat K (r.slRrE Rc d)) : Record.WrapFacts Cat K (r.slRrE Rc d) := by
  have hRI := Record.slRr_rerootItems hI h Rc
  obtain ⟨more, hmore⟩ := hEr.program
  refine ⟨hO.backward, hO.below, wellTyped_congr_wlp rfl rfl hO.typed, hcov, fun f hf => ?_, ?_, ?_, ?_, hFC⟩
  · have hf' : f < r.faces.length := by simpa [Record.slRrE, Record.slRr, Record.slR] using hf
    obtain ⟨ta, ht⟩ := Record.slRrE_track hI h hK hEr hf'
    exact ⟨ta, ht.legs, by rw [ht.reading]; exact ht.words⟩
  · unfold Record.allItems
    show (((r.faces.map fun f => (f.1, f.2.1.map (List.map (relabel r.sbKeyBound (r.sbRrKeys d))), f.2.2)).flatMap
      fun f => f.2.1.flatten).map RItem.vacPair).Nodup
    rw [List.flatMap_map]
    have e : (r.faces.flatMap fun f => (f.2.1.map (List.map (relabel r.sbKeyBound (r.sbRrKeys d)))).flatten) =
        r.allItems.map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
      unfold Record.allItems
      rw [List.map_flatMap]
      refine List.flatMap_congr fun f _ => ?_
      rw [List.map_flatten]
    simp only at e ⊢
    rw [e, List.map_map]
    have hnd := hI.keyed.1
    refine (hnd.of_map _).map_on fun a ha b hb e => ?_
    exact List.inj_on_of_nodup_map hnd ha hb
      (relabel_vacPair_inj (key_lt_of_allItems' ha) (key_lt_of_allItems' hb) e)
  · intro κ p hc
    have hc' : (κ, p) ∈ Record.crossingItems (r.slRr Rc d) := hc
    obtain ⟨y, hy, e⟩ := (hRI.crossings _).mp hc'
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact lt_of_lt_of_le (crossNode_lt_core hI.toCore hy)
      (by show r.program.length ≤ Rc.program.length; rw [hmore]; simp)
  · intro κ p e hc
    have hc' : (κ, p, e) ∈ Record.readoutItems (r.slRr Rc d) := hc
    obtain ⟨⟨y₁, y₂, y₃⟩, hy, e'⟩ := (hRI.readouts _).mp hc'
    simp only [Prod.mk.injEq] at e'
    obtain ⟨-, rfl, rfl⟩ := e'
    exact lt_of_lt_of_le (readNode_lt_core hI.toCore hy)
      (by show r.program.length ≤ Rc.program.length; rw [hmore]; simp)

/-- **The nodes written by the move are unused at the start of the row.** -/
theorem Record.slRrE_noOcc (hI : RunInv K r) (h : SLShape r d) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hF : Cat.FlatCat) {Rc : Record} (hRB : Backward Rc.program)
    (hcovr : Record.Covered Cat K r) (hEr : r.Extends Rc) (hfl0 : 0 < r.faces.length) :
    Record.NoOcc Cat K (r.slRrE Rc d) r.program.length Rc.program.length := by
  have hgrow : Record.ProgGrow r (r.slR Rc) := ⟨hEr.program, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r (r.slR Rc) := ⟨hCat, hNew, hK, hI.growInv, hcovr, hgrow⟩
  have hRI := Record.slRr_rerootItems hI h Rc
  have hEs : r.Extends (r.slRrE Rc d) := ⟨hEr.program, hEr.exprs⟩
  have hlt : ∀ f, Record.faceContent r f < r.exprs.length := by
    intro f
    by_cases hf : f < r.faces.length
    · obtain ⟨its, hl, -⟩ := hI.contentItems _ (List.getElem_mem hf)
      have := Record.exprLegs_lt hl
      show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_getElem _ _ hf]; exact this
    · obtain ⟨its, hl, -⟩ := hI.contentItems _ (List.getElem_mem hfl0)
      have := Record.exprLegs_lt hl
      show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_default _ _ (by omega)]
      show 0 < _; omega
  have htE : (r.slRrE Rc d).trees = (r.slRr Rc d).trees := rfl
  refine Record.noOcc_of_ext E hF hRB (s := r.slRrE Rc d) rfl (fun f => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · rw [Record.slRrE_faceContent]
    exact nodeTagged_extend hCat hK hI hcovr hEs (hlt f)
  · have hx' : x ∈ Record.crossingItems (r.slRr Rc d) := hx
    obtain ⟨⟨y₁, y₂⟩, hy, -, rfl⟩ := hRI.cross_of' hx'
    exact crossNode_lt_core hI.toCore hy
  · have hx' : x ∈ Record.readoutItems (r.slRr Rc d) := hx
    obtain ⟨⟨y₁, y₂, y₃⟩, hy, -, rfl⟩ := hRI.read_of' hx'
    exact readNode_lt_core hI.toCore hy

section RotWrap

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem Record.itemOf_eq_slItemFlag (r : Record) (it : RItem) :
    r.itemOf it = Item.node (r.slItemFlag it).1 (r.slItemFlag it).2 := by
  unfold Record.itemOf Record.slItemFlag
  rcases it with ⟨k, _ | _ | _, p⟩ <;> rfl

/-- **The two rotations of the content of `W` from the start of the row**, keeping the runs of the diagram, to a record
with the facts of the row whose face `W` reads `S_u B S_h ρ A` through the re-rooting and holds the rotated content. -/
theorem Record.slRot_wrap (hI : RunInv K r) (h : SLShape r d) (hWE : SLWEnds r d) (hK : K.DetachedLocal)
    {Rc : Record} (hWL : Cat.WordsListed Rc.program) (hOW : Cat.OldWords Rc.program)
    (F₀ : Record.WrapFacts Cat K (r.slRrE Rc d)) (hEr : r.Extends Rc)
    (hR : (r.slRf₂ ops d).1.Extends Rc) {lo hi : ℕ}
    (hno : Record.NoOcc Cat K (r.slRrE Rc d) lo hi) (hhi : hi ≤ Rc.program.length) :
    ∃ (rs : List Record) (s₂ : Record), List.IsChain (Record.RunLink Cat K) (r.slRrE Rc d :: rs) ∧
      rs.getLastD (r.slRrE Rc d) = s₂ ∧ Record.WrapFacts Cat K s₂ ∧
      s₂ = { r.slRrE Rc d with faces := s₂.faces } ∧ s₂.faces.length = r.faces.length ∧
      Record.faceReading (s₂.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)) =
        (r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d ++ r.slA d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ∧
      Record.faceContent s₂ (Section14Record.faceOf r (r.graph.L d)) = (r.slRf₂ ops d).2.node ∧
      (∀ f, f ≠ Section14Record.faceOf r (r.graph.L d) →
        s₂.faces.getD f ([], [], 0) = (r.slRrE Rc d).faces.getD f ([], [], 0)) ∧
      (s₂.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1 =
        (r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1 ∧
      Record.NoOcc Cat K s₂ lo hi ∧ (∀ it ∈ s₂.allItems, it.key < 2 * r.sbKeyBound) := by
  set rl := relabel r.sbKeyBound (r.sbRrKeys d) with hrl
  set iW := Section14Record.faceOf r (r.graph.L d) with hiW
  set s₀ := r.slRrE Rc d with hs₀
  obtain ⟨Ms, hread, hMs⟩ := Record.slW_split hI hWE
  have hWlt := hWE.W_lt
  obtain ⟨ta, ht⟩ := Record.slRrE_track hI h hK hEr hWlt
  have hrd0 : (Record.faceReading (r.faces.getD iW ([], [], 0))).map rl =
      (r.slY₀ d).map rl ++ ((r.slA d).map rl ++ Ms.map rl) := by
    rw [show r.faces.getD iW ([], [], 0) = r.slW d from rfl, hread]; simp
  rw [hrd0] at ht
  set Q : Record → Prop := fun s => s = { s₀ with faces := s.faces } ∧ Record.NoOcc Cat K s lo hi with hQd
  have hQ : ∀ {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)}, Record.RotContent Cat K s V fi Y C →
      V = { s with faces := V.faces } → Q s → Q V := by
    rintro s V fi Y C hrc hV ⟨hs, hn⟩
    refine ⟨?_, Record.NoOcc.rot hrc (by rw [hs]; exact hhi) hn⟩
    have e : V = { { s₀ with faces := s.faces } with faces := V.faces } := by rw [← hs]; exact hV
    rw [e]
  have hmemW : ∀ it ∈ Record.faceReading (r.slW d), it ∈ r.allItems := fun it hit =>
    List.mem_flatMap.mpr ⟨r.slW d, hWE.W_mem, (faceReading_mem_iff _ _).mp hit⟩
  have hio : ∀ it ∈ r.allItems, s₀.itemOf (rl it) = Item.node (r.slItemFlag it).1 (r.slItemFlag it).2 := by
    intro it hit
    rw [show s₀.itemOf (rl it) = (r.slRr Rc d).itemOf (rl it) from rfl, hrl, Record.slRr_itemOf hI h hit,
      Record.itemOf_eq_slItemFlag]
  obtain ⟨ms, hms⟩ := Record.slProgram_extends hI d
  have hnl : ∀ it ∈ r.allItems, (rl it).node < (r.slProgram d).length := fun it hit => by
    rw [hrl, relabel_node, hms, List.length_append]; have := Record.item_node_lt hI hit; omega
  have hfo : ∀ g ∈ r.slForms₀ d, g.node ≠ (r.slRf₀ d).2.node := by
    intro g hg
    rw [show (r.slRf₀ d).2.node = (r.slW d).2.2 from Record.slFormOf_node r _]
    exact of_decide_eq_true (List.mem_filter.mp hg).2
  have hfl : ∀ g ∈ r.slForms₀ d, g.node < (r.slRf₀ d).1.exprs.length := by
    intro g hg
    obtain ⟨src, tgt, hl, -⟩ := hI.formItems g (List.mem_filter.mp hg).1
    show g.node < r.exprs.length
    exact Record.exprLegs_lt hl
  have hc0 : (r.slRf₀ d).2.node < (r.slRf₀ d).1.exprs.length := by
    rw [show (r.slRf₀ d).2.node = (r.slW d).2.2 from Record.slFormOf_node r _]
    obtain ⟨its, hl, -⟩ := hI.contentItems _ hWE.W_mem
    show (r.slW d).2.2 < r.exprs.length
    exact Record.exprLegs_lt hl
  obtain ⟨rs, ta', hch, hfc, htr, hcon, hp, he, hv, hs, hl, ho, ⟨hsh, hno'⟩, hpe, hdarts⟩ :=
    Record.slRot_links (Cat := Cat) (K := K) ops Q hQ hfo hfl hc0 (R := Rc) (s := s₀) hWL hOW hR rfl rfl F₀.typed F₀.covered
      (by rw [Record.slRrE_faceContent]; exact (Record.slFormOf_node r _).symm)
      (Ys := (r.slY₀ d).map rl) (As := (r.slA d).map rl) (Ms := Ms.map rl)
      (by rw [List.map_map]; exact List.map_congr_left fun it hit =>
        hio it (hmemW it (by rw [hread]; simp [hit])))
      (by rw [List.map_map]; exact List.map_congr_left fun it hit =>
        hio it (hmemW it (by rw [hread]; simp [hit])))
      (fun a ha => by obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha; exact hnl it (hmemW it (by rw [hread]; simp [hit])))
      (fun a ha => by obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha; exact hnl it (hmemW it (by rw [hread]; simp [hit])))
      ht F₀.cover ⟨by rfl, hno⟩
  set s₂ := rs.getLastD s₀ with hs₂
  have hreadW : Record.faceReading (s₂.faces.getD iW ([], [], 0)) =
      (r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d ++ r.slA d).map rl := by
    rw [htr.reading, ← hMs]; simp
  have hlen₀ : s₀.faces.length = r.faces.length := by simp [hs₀, Record.slRrE, Record.slRr, Record.slR]
  have hpermF : ∀ f, (Record.faceReading (s₂.faces.getD f ([], [], 0))).Perm
      (Record.faceReading (s₀.faces.getD f ([], [], 0))) := by
    intro f
    by_cases h₁ : f = iW
    · subst h₁
      rw [htr.reading, ht.reading, List.append_assoc]
      exact List.perm_append_comm.trans (List.Perm.of_eq (List.append_assoc _ _ _))
    · rw [ho f h₁]
  have F₂ : Record.WrapFacts Cat K s₂ := by
    refine Record.wrapFacts_of_faces F₀ hp he hv hs hl hpermF (fun f hf => ?_) hfc
    by_cases h₁ : f = iW
    · subst h₁; exact ⟨_, htr.legs, by rw [htr.reading]; exact htr.words⟩
    · rw [hl] at hf
      obtain ⟨t, ht', hw⟩ := F₀.words f hf
      refine ⟨t, ?_, ?_⟩
      · have e : Record.faceContent s₂ f = Record.faceContent s₀ f := by
          unfold Record.faceContent; rw [ho f h₁]
        rw [e, exprLegs_congr hp he]; exact ht'
      · rw [ho f h₁, hp, Record.itemWord_congr_trees hp hv hs]; exact hw
  have hkeys : ∀ it ∈ s₂.allItems, it.key < 2 * r.sbKeyBound := by
    intro it hit
    have hit' := (Record.allItems_perm_of_faces hl hpermF).subset hit
    have e : s₀.allItems = r.allItems.map rl := by
      unfold Record.allItems
      show (((r.faces.map fun f => (f.1, f.2.1.map (List.map rl), f.2.2))).flatMap fun f => f.2.1.flatten) = _
      rw [List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun f _ => ?_
      rw [List.map_flatten]
    rw [e] at hit'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit'
    exact relabel_key_lt (key_lt_of_allItems' hx)
  refine ⟨rs, s₂, hch, rfl, F₂, hsh, by rw [hl, hlen₀], hreadW, hcon, ho, ?_, hno', hkeys⟩
  rw [hdarts, Record.slRrE_getD hWlt]

end RotWrap

end SymPlGH.Paper.Section14Record
