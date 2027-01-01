module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxFace

/-!
# The regrouping of a box as an operation on the content of a face (proof of Lemma 14.23, `Boxes`)

The regrouping of a box (`slRegroup`) composes the node of a content and its map with the identity on the duals of
the strings of a list of entries, so that the content has one item for each entry. On a record whose expressions and
forms keep their invariants (`Record.GState`) it is a replacement of the content of a face (`Record.FaceSwap`) whose
new nodes stand above the old ones up to order (`FaceSwap.belowSep_perm`, `GState.of_swap_perm`); it keeps the
invariants, and the content then reads the strings of the entries one item each (`Record.GState.regroupFace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

attribute [local instance] Classical.propDecidable

theorem flatMap_perm_congr_sl {α β : Type} {f g : α → List β} : ∀ {L : List α}, (∀ x ∈ L, (f x).Perm (g x)) →
    (L.flatMap f).Perm (L.flatMap g)
  | [], _ => List.Perm.refl _
  | x :: L, h => by
    simp only [List.flatMap_cons]
    exact (h x List.mem_cons_self).append (flatMap_perm_congr_sl fun y hy => h y (List.mem_cons_of_mem _ hy))

namespace Record.FaceSwap

variable {s s' : Record} {fi : ℕ} {fm fm' : BVForm} {new : List ENode}

/-- **The nodes below the contents and the maps stay visited once each**, the new nodes above the old ones up to order. -/
theorem belowSep_perm (h : s.FaceSwap s' fi fm fm' new) (hBk : s.ExprsBackward) (hsep : s.BelowSep)
    (hcf : s.ContentsFree) (hnd : (s.forms.map BVForm.node).Nodup ∧ (s.forms.map BVForm.map).Nodup)
    (hO : OldBelow s)
    (hA : ∃ A : List ℕ, A.Nodup ∧ (∀ x ∈ A, s.exprs.length ≤ x) ∧
      (s'.below (s'.exprs.length + 1) fm'.node).Perm (A ++ s.below (s.exprs.length + 1) fm.node))
    (hB : ∃ B : List ℕ, B.Nodup ∧ (∀ x ∈ B, s.exprs.length ≤ x) ∧
      (s'.below (s'.exprs.length + 1) fm'.map).Perm (B ++ s.below (s.exprs.length + 1) fm.map)) :
    s'.BelowSep := by
  obtain ⟨A, hAn, hAge, hAe⟩ := hA
  obtain ⟨B, hBn, hBge, hBe⟩ := hB
  set n := s.exprs.length with hn
  have hlt : ∀ u < n, ∀ x ∈ s.below (n + 1) u, x < n := fun u hu x hx => below_lt hBk _ u hu x hx
  have hfi := h.face
  have hc : (s.faces.map fun f => f.2.2)[fi]'(by simpa using hfi) = fm.node := by
    have := h.content
    simp only [Record.contentOf] at this
    rw [List.getD_eq_getElem _ _ hfi] at this
    simpa using this
  have hcn : fm.node < n := (hO.forms fm h.mem).1
  have hmn : fm.map < n := (hO.forms fm h.mem).2
  have hc'n : n ≤ fm'.node := h.node_new.1
  have hm'n : n ≤ fm'.map := h.map_new.1
  have hL : s'.faces.map (fun f => f.2.2) = (s.faces.map fun f => f.2.2).set fi fm'.node := by
    rw [h.faces, map_content_modify]
  obtain ⟨j, hj, hjf, hfs⟩ := h.forms_set hnd.1
  refine ⟨?_, ?_, ?_⟩
  · -- the contents
    set g : ℕ → List ℕ := fun u => if u = fm'.node then A ++ s.below (n + 1) fm.node else s.below (n + 1) u with hg
    have hgo : ∀ u ∈ s.faces.map (fun f => f.2.2), g u = s.below (n + 1) u := by
      intro u hu
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
      have := hO.faces f hf
      simp only [hg, if_neg (show f.2.2 ≠ fm'.node by omega)]
    have h₁ : ((s'.faces.map fun f => f.2.2).flatMap (s'.below (s'.exprs.length + 1))).Perm
        (((s.faces.map fun f => f.2.2).set fi fm'.node).flatMap g) := by
      rw [hL]
      refine flatMap_perm_congr_sl fun u hu => ?_
      rcases set_mem_cases hu with rfl | ⟨k, hk, -, e⟩
      · simp only [hg, if_pos rfl]; exact hAe
      · have hu' : u ∈ s.faces.map (fun f => f.2.2) := e ▸ List.getElem_mem _
        rw [hgo u hu']
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu'
        rw [h.below_old hBk (hO.faces f hf)]
    have hp := flatMap_set_perm g (s.faces.map fun f => f.2.2) (by simpa using hfi) fm'.node
    rw [hc, flatMap_congr_mem hgo] at hp
    have hgc : g fm.node = s.below (n + 1) fm.node := by simp only [hg, if_neg (show fm.node ≠ fm'.node by omega)]
    have hgc' : g fm'.node = A ++ s.below (n + 1) fm.node := by simp only [hg, if_pos rfl]
    rw [hgc, hgc'] at hp
    refine h₁.nodup_iff.mpr ?_
    refine nodup_of_perm_cancel hp hsep.1 hAn fun x hx y hy e => ?_
    obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
    have := hlt _ (hO.faces f hf) x hx
    have := hAge y hy
    omega
  · -- the maps
    have hM : s'.forms.map BVForm.map = (s.forms.map BVForm.map).set j fm'.map := by
      rw [hfs, List.map_set]
    set g : ℕ → List ℕ := fun u => if u = fm'.map then B ++ s.below (n + 1) fm.map else s.below (n + 1) u with hg
    have hgo : ∀ u ∈ s.forms.map BVForm.map, g u = s.below (n + 1) u := by
      intro u hu
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
      have := (hO.forms f hf).2
      simp only [hg, if_neg (show f.map ≠ fm'.map by omega)]
    have h₁ : ((s'.forms.map BVForm.map).flatMap (s'.below (s'.exprs.length + 1))).Perm
        (((s.forms.map BVForm.map).set j fm'.map).flatMap g) := by
      rw [hM]
      refine flatMap_perm_congr_sl fun u hu => ?_
      rcases set_mem_cases hu with rfl | ⟨k, hk, -, e⟩
      · simp only [hg, if_pos rfl]; exact hBe
      · have hu' : u ∈ s.forms.map BVForm.map := e ▸ List.getElem_mem _
        rw [hgo u hu']
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu'
        rw [h.below_old hBk (hO.forms f hf).2]
    have hp := flatMap_set_perm g (s.forms.map BVForm.map) (by simpa using hj) fm'.map
    have hjm : (s.forms.map BVForm.map)[j]'(by simpa using hj) = fm.map := by simp [hjf]
    rw [hjm, flatMap_congr_mem hgo] at hp
    have hgc : g fm.map = s.below (n + 1) fm.map := by simp only [hg, if_neg (show fm.map ≠ fm'.map by omega)]
    have hgc' : g fm'.map = B ++ s.below (n + 1) fm.map := by simp only [hg, if_pos rfl]
    rw [hgc, hgc'] at hp
    refine h₁.nodup_iff.mpr ?_
    refine nodup_of_perm_cancel hp hsep.2.1 hBn fun x hx y hy e => ?_
    obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
    have := hlt _ (hO.forms f hf).2 x hx
    have := hBge y hy
    omega
  · -- across
    intro f' hf' g' hg' hne x hx hx'
    have hgcases : g' = fm' ∨ (g' ∈ s.forms ∧ g'.node ≠ fm.node) := by
      rw [h.forms] at hg'; exact mem_forms_replace hg'
    rcases h.content_cases hcf hf' with e | ⟨f₀, hf₀, e, hne₀⟩
    · rw [e] at hx
      replace hx := hAe.subset hx
      rcases hgcases with rfl | ⟨hg, hgn⟩
      · exact hne e.symm
      · rw [h.below_old hBk (hO.forms g' hg).2] at hx'
        rcases List.mem_append.mp hx with hx | hx
        · have := hAge x hx; have := hlt _ (hO.forms g' hg).2 x hx'; omega
        · obtain ⟨f₁, hf₁, e₁⟩ := h.content_mem
          exact hsep.2.2 f₁ hf₁ g' hg (by rw [e₁]; exact hgn) x (e₁ ▸ hx) hx'
    · rw [← e, h.below_old hBk (hO.faces f₀ hf₀)] at hx
      rcases hgcases with rfl | ⟨hg, hgn⟩
      · replace hx' := hBe.subset hx'
        rcases List.mem_append.mp hx' with hx' | hx'
        · have := hBge x hx'; have := hlt _ (hO.faces f₀ hf₀) x hx; omega
        · exact hsep.2.2 f₀ hf₀ fm h.mem (Ne.symm hne₀) x hx hx'
      · rw [h.below_old hBk (hO.forms g' hg).2] at hx'
        exact hsep.2.2 f₀ hf₀ g' hg (by rw [e]; exact hne) x hx hx'

end Record.FaceSwap

namespace Record.GState

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
variable {s : Record}

/-- **The invariants after a replacement of the content of one face**, from the facts of the new nodes. -/
theorem of_swap_perm (hg : s.GState K Kt letters bank Gen) {s' : Record} {fi : ℕ} {fm fm' : BVForm} {new : List ENode}
    (h : s.FaceSwap s' fi fm fm' new)
    (hO' : OldExprs K s') (hT' : s'.ExprTyped K) (hBk' : s'.ExprsBackward)
    (hne' : ∀ p < s'.program.length, s'.program.word p ≠ [])
    (hon' : ∀ p < s'.program.length, MagicBlocks.OnWord letters (s'.program.word p))
    (hitems : ∃ src tgt, s'.exprLegs K fm'.node = some ([], tgt) ∧ s'.exprLegs K fm'.map = some (src, tgt))
    (hsound : s'.FormSoundAt K Kt fm') (hbank : OptBank bank true fm'.right ∧ OptBank bank false fm'.left)
    (hgen : Gen (nodeValue K s' fm'.map))
    (hA : ∃ A : List ℕ, A.Nodup ∧ (∀ x ∈ A, s.exprs.length ≤ x) ∧
      (s'.below (s'.exprs.length + 1) fm'.node).Perm (A ++ s.below (s.exprs.length + 1) fm.node))
    (hB : ∃ B : List ℕ, B.Nodup ∧ (∀ x ∈ B, s.exprs.length ≤ x) ∧
      (s'.below (s'.exprs.length + 1) fm'.map).Perm (B ++ s.below (s.exprs.length + 1) fm.map))
    (hfix : ∀ e ∈ new, e.NotFixed) : s'.GState K Kt letters bank Gen := by
  have hext := h.extends_
  have hmem := h.mem
  have hm₀ := hg.mapsFree fm hmem
  have hlt₀ := hg.below.forms fm hmem
  have hold : ∀ g ∈ s'.forms, g = fm' ∨ (g ∈ s.forms ∧ g.node ≠ fm.node) := by
    intro g hg'; rw [h.forms] at hg'; exact mem_forms_replace hg'
  have hlen := hext.length_le
  refine ⟨hO', hT', hBk', hne', hon', h.exprsLinear hg.linear hg.exprBackward hg.contentsFree hm₀.1 hm₀.2.2 hlt₀,
    h.contentsFree hg.below hg.exprBackward hg.contentsFree hm₀.2.2,
    h.mapsFree hg.below hg.exprBackward hg.contentsFree hg.mapsFree hg.formsNodup,
    h.formsNodup hg.below hg.formsNodup, ⟨fun g hg' => ?_, fun f hf => ?_⟩, fun g hg' => ?_, fun g hg' => ?_,
    fun g hg' => ?_, fun g hg' => ?_, fun f hf => ?_,
    h.belowSep_perm hg.exprBackward hg.belowSep hg.contentsFree hg.formsNodup hg.below hA hB,
    fixedArity_extend hext hg.old.below hg.fixedArity h.exprs fun e he => ?_⟩
  · rcases hold g hg' with rfl | ⟨hg', -⟩
    · exact ⟨h.node_new.2, h.map_new.2⟩
    · have := hg.below.forms g hg'; omega
  · rcases h.content_cases hg.contentsFree hf with e | ⟨f₀, hf₀, e, -⟩
    · rw [e]; exact h.node_new.2
    · rw [← e]; have := hg.below.faces f₀ hf₀; omega
  · rcases hold g hg' with rfl | ⟨hg', -⟩
    · exact hitems
    · obtain ⟨src, tgt, h₁, h₂⟩ := hg.formItems g hg'
      have hon := itemsOn_of_wellTyped hg.old.typed
      refine ⟨src, tgt, ?_, ?_⟩
      · rw [exprLegs_extend hg.old.detached hext hg.old.backward hg.old.below hon _ (hg.below.forms g hg').1, h₁]
      · rw [exprLegs_extend hg.old.detached hext hg.old.backward hg.old.below hon _ (hg.below.forms g hg').2, h₂]
  · rcases hold g hg' with rfl | ⟨hg', -⟩
    · exact hsound
    · exact formSoundAt_extend hg.old hext (hg.sound g hg')
  · rcases hold g hg' with rfl | ⟨hg', -⟩
    · exact hbank
    · exact hg.banks g hg'
  · rcases hold g hg' with rfl | ⟨hg', -⟩
    · exact hgen
    · rw [nodeValue_extend hg.old.detached hext hg.old.backward hg.old.below _ (hg.below.forms g hg').2]
      exact hg.gen g hg'
  · rcases h.content_cases hg.contentsFree hf with e | ⟨f₀, hf₀, e, hne⟩
    · refine ⟨fm', ?_, e.symm⟩
      rw [h.forms]
      exact List.mem_map.mpr ⟨fm, hmem, by simp⟩
    · obtain ⟨g, hg', hgn⟩ := hg.hasForm f₀ hf₀
      refine ⟨g, ?_, hgn.trans e⟩
      rw [h.forms]
      exact List.mem_map.mpr ⟨g, hg', by rw [if_neg (by rw [hgn]; exact hne)]⟩
  · have := hfix e he
    cases e <;> first | trivial | exact absurd this id

end Record.GState


/-! ## The identity chain -/

section Chain

variable (K : RecordKit) (R : Record)

theorem slIdents_length_pos_rg : ∀ (g : ℕ) (qs : List ℕ), qs ≠ [] → 0 < (slIdents g qs).length
  | _, [], h => absurd rfl h
  | _, [_], _ => by simp [slIdents]
  | _, _ :: _ :: _, _ => by simp [slIdents]

theorem slIdents_split (g q q' : ℕ) (qs : List ℕ) :
    slIdents g (q :: q' :: qs) = ENode.ident q :: (slIdents (g + 1) (q' :: qs) ++
      [ENode.mtensor g (g + (slIdents (g + 1) (q' :: qs)).length)]) := rfl

theorem chain_getElem (pre post : List ENode) (C : List ENode) {k : ℕ} (hk : k < C.length) :
    (R.pushExprs (pre ++ C ++ post)).exprs[R.exprs.length + pre.length + k]? = some C[k] := by
  rw [Record.pushExprs_exprs, List.getElem?_append_right (by omega)]
  rw [show R.exprs.length + pre.length + k - R.exprs.length = pre.length + k by omega, List.append_assoc,
    List.getElem?_append_right (by omega), show pre.length + k - pre.length = k by omega,
    List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

/-- **The nodes below the root of the identity chain** are the nodes of the chain. -/
theorem slIdents_below : ∀ (qs : List ℕ) (pre post : List ENode), qs ≠ [] → ∀ F,
    R.exprs.length + pre.length + (slIdents (R.exprs.length + pre.length) qs).length - 1 < F →
    ((R.pushExprs (pre ++ slIdents (R.exprs.length + pre.length) qs ++ post)).below F
        (R.exprs.length + pre.length + (slIdents (R.exprs.length + pre.length) qs).length - 1)).Perm
      (List.range' (R.exprs.length + pre.length) (slIdents (R.exprs.length + pre.length) qs).length)
  | [], _, _, h, _, _ => absurd rfl h
  | [q], pre, post, _, F, hF => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have := chain_getElem R pre post [ENode.ident q] (k := 0) (by simp)
    simp only [slIdents, List.length_singleton, Nat.add_sub_cancel, Nat.add_zero] at this ⊢
    rw [below_getD_sl this]
    simp [ENode.refs, List.range'_one]
  | q :: q' :: qs, pre, post, _, F, hF => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    set g := R.exprs.length + pre.length with hg
    set L := (slIdents (g + 1) (q' :: qs)).length with hL
    have hL0 : 0 < L := slIdents_length_pos_rg _ _ (by simp)
    have hlen : (slIdents g (q :: q' :: qs)).length = L + 2 := by simp [slIdents_split, hL]
    have hlist : pre ++ slIdents g (q :: q' :: qs) ++ post =
        (pre ++ [ENode.ident q]) ++ slIdents (g + 1) (q' :: qs) ++ (ENode.mtensor g (g + L) :: post) := by
      simp [slIdents_split, hL]
    have hg1 : R.exprs.length + (pre ++ [ENode.ident q]).length = g + 1 := by simp [hg]; omega
    have ih := slIdents_below (q' :: qs) (pre ++ [ENode.ident q]) (ENode.mtensor g (g + L) :: post) (by simp) F
    rw [hg1] at ih
    set R' := R.pushExprs ((pre ++ [ENode.ident q]) ++ slIdents (g + 1) (q' :: qs) ++
      (ENode.mtensor g (g + L) :: post)) with hR'
    have hmt : R'.exprs[g + L + 1]? = some (ENode.mtensor g (g + L)) := by
      have := chain_getElem R (pre ++ [ENode.ident q] ++ slIdents (g + 1) (q' :: qs)) post [ENode.mtensor g (g + L)]
        (k := 0) (by simp)
      have e : R.exprs.length + (pre ++ [ENode.ident q] ++ slIdents (g + 1) (q' :: qs)).length + 0 = g + L + 1 := by
        simp only [List.length_append, List.length_singleton, hg, hL]; omega
      rw [e, show pre ++ [ENode.ident q] ++ slIdents (g + 1) (q' :: qs) ++ [ENode.mtensor g (g + L)] ++ post =
        (pre ++ [ENode.ident q]) ++ slIdents (g + 1) (q' :: qs) ++ (ENode.mtensor g (g + L) :: post) by simp] at this
      rw [hR']; exact this
    have hid : R'.exprs[g]? = some (ENode.ident q) := by
      have := chain_getElem R pre (slIdents (g + 1) (q' :: qs) ++ (ENode.mtensor g (g + L) :: post)) [ENode.ident q]
        (k := 0) (by simp)
      rw [show pre ++ [ENode.ident q] ++ (slIdents (g + 1) (q' :: qs) ++ (ENode.mtensor g (g + L) :: post)) =
        (pre ++ [ENode.ident q]) ++ slIdents (g + 1) (q' :: qs) ++ (ENode.mtensor g (g + L) :: post) by simp] at this
      rw [hR']; simpa using this
    rw [hlen, show g + (L + 2) - 1 = g + L + 1 by omega, hlist]
    rw [below_getD_sl hmt]
    simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [below_getD_sl hid]
    simp only [ENode.refs, List.flatMap_nil]
    have ih' := ih (by omega)
    rw [show g + 1 + L - 1 = g + L by omega] at ih'
    have hr : List.range' g (L + 2) = g :: (List.range' (g + 1) L ++ [g + L + 1]) := by
      rw [List.range'_succ, List.range'_concat]; simp only [Nat.one_mul]; congr 3; omega
    rw [hr]
    have : ((g + L + 1) :: ([g] ++ R'.below (F' + 1) (g + L))).Perm
        (g :: (List.range' (g + 1) L ++ [g + L + 1])) := by
      refine (List.Perm.cons _ (List.Perm.cons _ ih')).trans ?_
      refine List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ ?_)
      exact List.perm_append_singleton _ _ |>.symm
    simpa using this


theorem legs_at_sl (r : Record) {i : ℕ} {x : ENode} (h : r.exprs[i]? = some x) :
    r.exprLegs K i = x.legs K r.program fun j => if j < i then r.exprLegs K j else none := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  rw [exprLegs_eq K r i hi, he]

theorem value_at_sl (r : Record) {i : ℕ} {x : ENode} (h : r.exprs[i]? = some x) :
    nodeValue K r i = x.value K r.program fun j => if j < i then nodeValue K r j else NVal.unit := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  rw [nodeValue_eq K r i hi, he]

/-- The items of a node of the identity chain: the same items on both sides, spelling its source and target. -/
def ChainTyped (r : Record) (i : ℕ) : Prop :=
  ∃ Q : List Item, r.exprLegs K i = some (Q, Q) ∧ itemsWord r.program Q = (nodeValue K r i).src ∧
    itemsWord r.program Q = (nodeValue K r i).tgt ∧ ∀ it ∈ Q, it.InProgram r.program

theorem itemsWord_nodes_false (ws : WordProgram) (qs : List ℕ) :
    itemsWord ws (qs.map (Item.node · false)) = qs.flatMap ws.word := by
  simp [itemsWord, List.flatMap_map, Item.word]

/-- **The nodes of the identity chain have their items**, and its root has the items of the nodes `qs`. -/
theorem slIdents_typed : ∀ (qs : List ℕ) (pre post : List ENode), qs ≠ [] → (∀ q ∈ qs, q < R.program.length) →
    (∀ k < (slIdents (R.exprs.length + pre.length) qs).length,
      ChainTyped K (R.pushExprs (pre ++ slIdents (R.exprs.length + pre.length) qs ++ post))
        (R.exprs.length + pre.length + k)) ∧
    (R.pushExprs (pre ++ slIdents (R.exprs.length + pre.length) qs ++ post)).exprLegs K
        (R.exprs.length + pre.length + (slIdents (R.exprs.length + pre.length) qs).length - 1) =
      some (qs.map (Item.node · false), qs.map (Item.node · false))
  | [], _, _, h, _ => absurd rfl h
  | [q], pre, post, _, hq => by
    have hid := chain_getElem R pre post [ENode.ident q] (k := 0) (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hid
    have hl : (R.pushExprs (pre ++ [ENode.ident q] ++ post)).exprLegs K (R.exprs.length + pre.length) =
        some ([Item.node q false], [Item.node q false]) := by
      rw [legs_at_sl K _ hid]; rfl
    have hv : nodeValue K (R.pushExprs (pre ++ [ENode.ident q] ++ post)) (R.exprs.length + pre.length) =
        ⟨R.program.word q, R.program.word q, fun o i => if o = i then 1 else 0⟩ := by
      rw [value_at_sl K _ hid, Record.pushExprs_program]; rfl
    simp only [slIdents, List.length_singleton, Nat.add_sub_cancel, List.map_cons, List.map_nil]
    refine ⟨fun k hk => ?_, hl⟩
    obtain rfl : k = 0 := by omega
    have hq0 := hq q (by simp)
    refine ⟨[Item.node q false], hl, ?_, ?_, ?_⟩
    · rw [Nat.add_zero, hv]; simp [itemsWord, Item.word, Record.pushExprs_program]
    · rw [Nat.add_zero, hv]; simp [itemsWord, Item.word, Record.pushExprs_program]
    · simpa [Item.InProgram, Record.pushExprs_program] using hq0
  | q :: q' :: qs, pre, post, _, hq => by
    set g := R.exprs.length + pre.length with hg
    set L := (slIdents (g + 1) (q' :: qs)).length with hL
    have hL0 : 0 < L := slIdents_length_pos_rg _ _ (by simp)
    have hlen : (slIdents g (q :: q' :: qs)).length = L + 2 := by simp [slIdents_split, hL]
    have hlist : pre ++ slIdents g (q :: q' :: qs) ++ post =
        (pre ++ [ENode.ident q]) ++ slIdents (g + 1) (q' :: qs) ++ (ENode.mtensor g (g + L) :: post) := by
      simp [slIdents_split, hL]
    have hg1 : R.exprs.length + (pre ++ [ENode.ident q]).length = g + 1 := by simp [hg]; omega
    obtain ⟨ih₁, ih₂⟩ := slIdents_typed (q' :: qs) (pre ++ [ENode.ident q]) (ENode.mtensor g (g + L) :: post)
      (by simp) (fun x hx => hq x (List.mem_cons_of_mem _ hx))
    rw [hg1] at ih₁ ih₂
    rw [show g + 1 + L - 1 = g + L by omega] at ih₂
    set R' := R.pushExprs ((pre ++ [ENode.ident q]) ++ slIdents (g + 1) (q' :: qs) ++
      (ENode.mtensor g (g + L) :: post)) with hR'
    have hmt : R'.exprs[g + L + 1]? = some (ENode.mtensor g (g + L)) := by
      have := chain_getElem R (pre ++ [ENode.ident q] ++ slIdents (g + 1) (q' :: qs)) post [ENode.mtensor g (g + L)]
        (k := 0) (by simp)
      have e : R.exprs.length + (pre ++ [ENode.ident q] ++ slIdents (g + 1) (q' :: qs)).length + 0 = g + L + 1 := by
        simp only [List.length_append, List.length_singleton, hg, hL]; omega
      rw [e, show pre ++ [ENode.ident q] ++ slIdents (g + 1) (q' :: qs) ++ [ENode.mtensor g (g + L)] ++ post =
        (pre ++ [ENode.ident q]) ++ slIdents (g + 1) (q' :: qs) ++ (ENode.mtensor g (g + L) :: post) by simp] at this
      rw [hR']; exact this
    have hid : R'.exprs[g]? = some (ENode.ident q) := by
      have := chain_getElem R pre (slIdents (g + 1) (q' :: qs) ++ (ENode.mtensor g (g + L) :: post)) [ENode.ident q]
        (k := 0) (by simp)
      rw [show pre ++ [ENode.ident q] ++ (slIdents (g + 1) (q' :: qs) ++ (ENode.mtensor g (g + L) :: post)) =
        (pre ++ [ENode.ident q]) ++ slIdents (g + 1) (q' :: qs) ++ (ENode.mtensor g (g + L) :: post) by simp] at this
      rw [hR']; simpa using this
    have hP : R'.program = R.program := Record.pushExprs_program _ _
    have lg : R'.exprLegs K g = some ([Item.node q false], [Item.node q false]) := by
      rw [legs_at_sl K _ hid]; rfl
    have vg : nodeValue K R' g = ⟨R.program.word q, R.program.word q, fun o i => if o = i then 1 else 0⟩ := by
      rw [value_at_sl K _ hid, hP]; rfl
    have vr := slIdents_value K R (q' :: qs) (pre ++ [ENode.ident q]) (ENode.mtensor g (g + L) :: post) (by simp)
    rw [hg1, show g + 1 + L - 1 = g + L by omega] at vr
    have lr : R'.exprLegs K (g + L + 1) =
        some ((q :: q' :: qs).map (Item.node · false), (q :: q' :: qs).map (Item.node · false)) := by
      rw [legs_at_sl K _ hmt]
      simp only [ENode.legs, if_pos (show g < g + L + 1 by omega), if_pos (show g + L < g + L + 1 by omega), lg, ih₂]
      simp
    have vt : nodeValue K R' (g + L + 1) = (nodeValue K R' g).tensor (nodeValue K R' (g + L)) := by
      rw [value_at_sl K _ hmt]
      simp only [ENode.value, if_pos (show g < g + L + 1 by omega), if_pos (show g + L < g + L + 1 by omega)]
    rw [hlist, hlen, show g + (L + 2) - 1 = g + L + 1 by omega, ← hR']
    refine ⟨fun k hk => ?_, lr⟩
    rcases Nat.lt_or_ge k 1 with hk0 | hk0
    · obtain rfl : k = 0 := by omega
      have hq0 := hq q (by simp)
      refine ⟨[Item.node q false], by rw [Nat.add_zero]; exact lg, ?_, ?_, ?_⟩
      · rw [Nat.add_zero, vg, hP]; simp [itemsWord, Item.word]
      · rw [Nat.add_zero, vg, hP]; simp [itemsWord, Item.word]
      · rw [hP]; simpa [Item.InProgram] using hq0
    · rcases Nat.lt_or_ge k (L + 1) with hk1 | hk1
      · have := ih₁ (k - 1) (by omega)
        rw [show g + 1 + (k - 1) = g + k by omega] at this
        exact this
      · obtain rfl : k = L + 1 := by omega
        rw [show g + (L + 1) = g + L + 1 by omega]
        refine ⟨_, lr, ?_, ?_, ?_⟩
        · rw [vt, hP, itemsWord_nodes_false]
          show _ = (nodeValue K R' g).src ++ (nodeValue K R' (g + L)).src
          rw [vg, vr.1]; simp
        · rw [vt, hP, itemsWord_nodes_false]
          show _ = (nodeValue K R' g).tgt ++ (nodeValue K R' (g + L)).tgt
          rw [vg, vr.2.1]; simp
        · intro it hit
          simp only [List.mem_map] at hit
          obtain ⟨x, hx, rfl⟩ := hit
          rw [hP]; exact hq x hx


/-- The nodes of the identity chain are identities and tensor products. -/
theorem slIdents_kinds : ∀ (g : ℕ) (qs : List ℕ), ∀ e ∈ slIdents g qs,
    (∃ q, e = .ident q) ∨ (∃ a b, e = .mtensor a b)
  | _, [], e, he => by simp [slIdents] at he
  | _, [q], e, he => by simp only [slIdents, List.mem_singleton] at he; exact .inl ⟨q, he⟩
  | g, q :: q' :: qs, e, he => by
    rw [slIdents_split] at he
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
    rcases he with rfl | he | rfl
    · exact .inl ⟨q, rfl⟩
    · exact slIdents_kinds (g + 1) (q' :: qs) e he
    · exact .inr ⟨_, _, rfl⟩

/-- The nodes of the identity chain refer to the earlier nodes of the chain. -/
theorem slIdents_refs : ∀ (g : ℕ) (qs : List ℕ) (k : ℕ) (hk : k < (slIdents g qs).length),
    ∀ c ∈ ((slIdents g qs)[k]).refs, g ≤ c ∧ c < g + k
  | _, [], k, hk, _, _ => by simp [slIdents] at hk
  | _, [q], k, hk, c, hc => by
    simp only [slIdents, List.length_singleton] at hk
    obtain rfl : k = 0 := by omega
    simp [slIdents, ENode.refs] at hc
  | g, q :: q' :: qs, k, hk, c, hc => by
    have hlen : (slIdents g (q :: q' :: qs)).length = (slIdents (g + 1) (q' :: qs)).length + 2 := by
      simp [slIdents_split]
    simp only [slIdents_split] at hc
    rcases Nat.lt_or_ge k 1 with h0 | h0
    · obtain rfl : k = 0 := by omega
      simp [ENode.refs] at hc
    · rw [List.getElem_cons, dif_neg (by omega)] at hc
      rcases Nat.lt_or_ge (k - 1) (slIdents (g + 1) (q' :: qs)).length with h1 | h1
      · rw [List.getElem_append_left h1] at hc
        have := slIdents_refs (g + 1) (q' :: qs) (k - 1) h1 c hc
        omega
      · rw [List.getElem_append_right h1] at hc
        have hk' : k - 1 - (slIdents (g + 1) (q' :: qs)).length = 0 := by rw [hlen] at hk; omega
        simp only [hk', List.getElem_cons_zero, ENode.refs, List.mem_cons, List.not_mem_nil, or_false] at hc
        rw [hlen] at hk
        rcases hc with rfl | rfl <;> omega

/-- The nodes of the identity chain refer, all together, to every node of the chain but its root, once each. -/
theorem slIdents_flatRefs : ∀ (g : ℕ) (qs : List ℕ), qs ≠ [] →
    ((slIdents g qs).flatMap ENode.refs).Perm (List.range' g ((slIdents g qs).length - 1))
  | _, [], h => absurd rfl h
  | g, [q], _ => by simp [slIdents, ENode.refs]
  | g, q :: q' :: qs, _ => by
    have ih := slIdents_flatRefs (g + 1) (q' :: qs) (by simp)
    set L := (slIdents (g + 1) (q' :: qs)).length with hL
    have hL0 : 0 < L := slIdents_length_pos_rg _ _ (by simp)
    rw [slIdents_split]
    simp only [List.flatMap_cons, List.flatMap_append, ENode.refs, List.flatMap_nil, List.nil_append,
      List.append_nil, List.length_cons, List.length_append, List.length_singleton, ← hL]
    rw [show L + (([] : List ENode).length + 1) + 1 - 1 = L + 1 by simp]
    have e1 : List.range' g (L + 1) = g :: (List.range' (g + 1) (L - 1) ++ [g + L]) := by
      rw [List.range'_succ]
      congr 1
      conv_lhs => rw [show L = (L - 1) + 1 by omega]
      rw [List.range'_concat]
      congr 2; omega
    rw [e1]
    exact (ih.append_right _).trans List.perm_middle

end Chain

/-! ## The regrouping on a content -/

/-- **The regrouping of the content of the face `fi`** along the nodes `qs` (with the form `fm` of its content): the
map and the node composed with the identity chains on `qs`. -/
def Record.slRegroupAt (s : Record) (fi : ℕ) (fm : BVForm) (qs : List ℕ) : Record :=
  ((s.pushExprs (slIdents s.exprs.length qs ++ slIdents (s.exprs.length + (slIdents s.exprs.length qs).length) qs ++
      [.mcomp fm.map (s.exprs.length + (slIdents s.exprs.length qs).length - 1),
       .mcomp fm.node (s.exprs.length + (slIdents s.exprs.length qs).length +
         (slIdents (s.exprs.length + (slIdents s.exprs.length qs).length) qs).length - 1)])).setContent fi
    (s.exprs.length + (slIdents s.exprs.length qs).length +
      (slIdents (s.exprs.length + (slIdents s.exprs.length qs).length) qs).length + 1)).setForm fm.node
    ⟨s.exprs.length + (slIdents s.exprs.length qs).length +
      (slIdents (s.exprs.length + (slIdents s.exprs.length qs).length) qs).length + 1, fm.right, fm.left,
     s.exprs.length + (slIdents s.exprs.length qs).length +
      (slIdents (s.exprs.length + (slIdents s.exprs.length qs).length) qs).length⟩

/-- **The regrouping is the regrouping of the content of the face `iW` of the scratch record**, the program first
extended by the nodes of the regrouping. -/
theorem slRegroup_scratch {F : List (List ℕ × List (List RItem) × ℕ)} {iW : ℕ} {forms₀ : List BVForm}
    {rf : Record × BVForm} (hn : ∀ g ∈ forms₀, g.node ≠ rf.2.node) {cs : List (ℕ × Bool)} (hcs : cs ≠ []) :
    Record.slScratch F iW forms₀ (slRegroup cs rf) =
      (Record.slScratch F iW forms₀ ({ rf.1 with program := (slRegroupNodes rf.1.program cs).2 }, rf.2)).slRegroupAt
        iW rf.2 (slRegroupNodes rf.1.program cs).1 := by
  unfold slRegroup Record.slRegroupAt Record.slScratch
  rw [if_neg hcs]
  simp only [Record.setForm, Record.setContent, pushExprs_eq_with, modify_modify_content_sl]
  rw [setForm_scratch _ _ _ hn]

section Step

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

section Congr

variable {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs)
include hp he

theorem nodeValue_congr_sl : nodeValue K r' = nodeValue K r := by
  funext i; unfold nodeValue; rw [hp, he]

theorem exprLegs_congr_sl : r'.exprLegs K = r.exprLegs K := by
  funext i; unfold Record.exprLegs; rw [hp, he]

theorem OldExprs.congr_sl (h : OldExprs K r) : OldExprs K r' := by
  refine ⟨by rw [hp]; exact h.backward, by rw [he, hp]; exact h.below, fun i hi => ?_, h.detached⟩
  rw [exprLegs_congr_sl hp he, nodeValue_congr_sl hp he, hp]
  exact h.typed i (by rwa [he] at hi)

theorem ExprsBackward.congr_sl (h : r.ExprsBackward) : r'.ExprsBackward := by
  intro i hi c hc
  rw [List.getElem_of_eq he hi] at hc
  exact h i _ c hc

theorem ExprTyped.congr_sl (h : r.ExprTyped K) : r'.ExprTyped K := by
  intro i hi
  rw [List.getElem_of_eq he hi, nodeValue_congr_sl hp he]
  exact h i _

end Congr

/-- **The regrouping of a content keeps the invariants of the expressions and forms**, and the content then reads the
strings of the nodes `qs`, one item each, when its items spell those strings. -/
theorem Record.GState.slRegroupAt {s : Record} (hg : s.GState K Kt letters bank Gen) (hdim : K.A.dim = Kt.dim)
    (M : MapClosure K.A.dim letters Gen) {fi : ℕ} (hfi : fi < s.faces.length) {fm : BVForm}
    (hfo : s.formOfNode (s.contentOf fi) = some fm) {S T : List Item}
    (hc : s.exprLegs K fm.node = some ([], T)) (hm : s.exprLegs K fm.map = some (S, T))
    {qs : List ℕ} (hqs : qs ≠ []) (hq : ∀ q ∈ qs, q < s.program.length)
    (hTw : itemsWord s.program T = qs.flatMap s.program.word) :
    (s.slRegroupAt fi fm qs).GState K Kt letters bank Gen ∧
      (s.slRegroupAt fi fm qs).FaceW K fi (qs.map s.program.word) ∧
      (s.slRegroupAt fi fm qs).program = s.program ∧
      (s.slRegroupAt fi fm qs).exprs.length = s.exprs.length + (slIdents s.exprs.length qs).length +
        (slIdents (s.exprs.length + (slIdents s.exprs.length qs).length) qs).length + 2 ∧
      s.FaceStep (s.slRegroupAt fi fm qs) fi := by
  obtain ⟨hmem, hnode⟩ := Record.formOfNode_mem_node hfo
  have hnn : fm.node < s.exprs.length := (hg.sound fm hmem).1
  have hnm : fm.map < s.exprs.length := (hg.sound fm hmem).2.1
  set g := s.exprs.length with hg₀
  set I₁ := slIdents g qs with hI₁
  set I₂ := slIdents (g + I₁.length) qs with hI₂
  set n₁ := I₁.length with hn₁
  set n₂ := I₂.length with hn₂
  have hL₁ : 0 < n₁ := slIdents_length_pos_rg _ _ hqs
  have hL₂ : 0 < n₂ := slIdents_length_pos_rg _ _ hqs
  set e₁ : ENode := .mcomp fm.map (g + n₁ - 1) with he₁
  set e₂ : ENode := .mcomp fm.node (g + n₁ + n₂ - 1) with he₂
  set es := I₁ ++ I₂ ++ [e₁, e₂] with hes
  set fm' : BVForm := ⟨g + n₁ + n₂ + 1, fm.right, fm.left, g + n₁ + n₂⟩ with hfm'
  set t := s.pushExprs es with ht
  set s' := s.slRegroupAt fi fm qs with hs'
  have hs't : s' = (t.setContent fi fm'.node).setForm fm.node fm' := rfl
  have hp' : s'.program = s.program := by rw [hs't]; exact Record.pushExprs_program _ _
  have he' : s'.exprs = s.exprs ++ es := by rw [hs't]; exact Record.pushExprs_exprs _ _
  have hlen' : s'.exprs.length = g + n₁ + n₂ + 2 := by rw [he']; simp [hes, hn₁, hn₂]; omega
  have hvt : ∀ i, nodeValue K s' i = nodeValue K t i := fun i => rfl
  have hlt : ∀ i, s'.exprLegs K i = t.exprLegs K i := fun i => rfl
  have hext : s.Extends s' := ⟨⟨[], by rw [hp', List.append_nil]⟩, ⟨es, he'⟩⟩
  have hpt : t.program = s.program := Record.pushExprs_program _ _
  have het : t.exprs = s.exprs ++ es := Record.pushExprs_exprs _ _
  have hextt : s.Extends t := ⟨⟨[], by rw [hpt, List.append_nil]⟩, ⟨es, het⟩⟩
  set Q := qs.map (Item.node · false) with hQ
  have hQw : itemsWord s.program Q = qs.flatMap s.program.word := itemsWord_nodes_false _ _
  -- the identity chains
  have tI₁ : (∀ k < n₁, ChainTyped K t (g + k)) ∧ t.exprLegs K (g + n₁ - 1) = some (Q, Q) := by
    have := slIdents_typed K s qs [] (I₂ ++ [e₁, e₂]) hqs hq
    simpa only [List.nil_append, List.length_nil, Nat.add_zero, ← hg₀, ← hI₁, ← hn₁, hes, ht, List.append_assoc]
      using this
  have vI₁ : IdentOn (nodeValue K t (g + n₁ - 1)) (qs.flatMap s.program.word) := by
    have := slIdents_value K s qs [] (I₂ ++ [e₁, e₂]) hqs
    simpa only [List.nil_append, List.length_nil, Nat.add_zero, ← hg₀, ← hI₁, ← hn₁, hes, ht, List.append_assoc]
      using this
  have tI₂ : (∀ k < n₂, ChainTyped K t (g + n₁ + k)) ∧ t.exprLegs K (g + n₁ + n₂ - 1) = some (Q, Q) :=
    slIdents_typed K s qs I₁ [e₁, e₂] hqs hq
  have vI₂ : IdentOn (nodeValue K t (g + n₁ + n₂ - 1)) (qs.flatMap s.program.word) :=
    slIdents_value K s qs I₁ [e₁, e₂] hqs
  -- the new nodes
  have hesl : (I₁ ++ I₂).length = n₁ + n₂ := by simp [hn₁, hn₂]
  have x₁ : t.exprs[g + n₁ + n₂]? = some e₁ := by
    rw [het, List.getElem?_append_right (by omega), hes, List.getElem?_append_right (by rw [hesl]; omega),
      hesl, show g + n₁ + n₂ - s.exprs.length - (n₁ + n₂) = 0 by omega]; rfl
  have x₂ : t.exprs[g + n₁ + n₂ + 1]? = some e₂ := by
    rw [het, List.getElem?_append_right (by omega), hes, List.getElem?_append_right (by rw [hesl]; omega),
      hesl, show g + n₁ + n₂ + 1 - s.exprs.length - (n₁ + n₂) = 1 by omega]; rfl
  have hold : ∀ i < g, nodeValue K t i = nodeValue K s i := fun i hi => nodeValue_pushExprs_old K s es hi
  have holdl : ∀ i < g, t.exprLegs K i = s.exprLegs K i := fun i hi =>
    exprLegs_extend hg.old.detached hextt hg.old.backward hg.old.below (itemsOn_of_wellTyped hg.old.typed) i hi
  have hwQ : itemsWord t.program T = itemsWord t.program Q := by rw [hpt, hTw, hQw]
  have l₁ : t.exprLegs K (g + n₁ + n₂) = some (S, Q) := by
    rw [legs_at_sl K _ x₁]
    simp only [he₁, ENode.legs, if_pos (show fm.map < g + n₁ + n₂ by omega),
      if_pos (show g + n₁ - 1 < g + n₁ + n₂ by omega), holdl _ hnm, hm, tI₁.2, Option.bind_some, if_pos hwQ]
  have l₂ : t.exprLegs K (g + n₁ + n₂ + 1) = some ([], Q) := by
    rw [legs_at_sl K _ x₂]
    simp only [he₂, ENode.legs, if_pos (show fm.node < g + n₁ + n₂ + 1 by omega),
      if_pos (show g + n₁ + n₂ - 1 < g + n₁ + n₂ + 1 by omega), holdl _ hnn, hc, tI₂.2, Option.bind_some, if_pos hwQ]
  have v₁ : nodeValue K t (g + n₁ + n₂) = NVal.comp K.A.dim (nodeValue K s fm.map) (nodeValue K t (g + n₁ - 1)) := by
    rw [value_at_sl K _ x₁]
    simp only [he₁, ENode.value, if_pos (show fm.map < g + n₁ + n₂ by omega),
      if_pos (show g + n₁ - 1 < g + n₁ + n₂ by omega), hold _ hnm]
  have v₂ : nodeValue K t (g + n₁ + n₂ + 1) =
      NVal.comp K.A.dim (nodeValue K s fm.node) (nodeValue K t (g + n₁ + n₂ - 1)) := by
    rw [value_at_sl K _ x₂]
    simp only [he₂, ENode.value, if_pos (show fm.node < g + n₁ + n₂ + 1 by omega),
      if_pos (show g + n₁ + n₂ - 1 < g + n₁ + n₂ + 1 by omega), hold _ hnn]
  -- the nodes of `t` past the old ones
  have hlt₀ : t.exprs.length = g + n₁ + n₂ + 2 := by rw [het]; simp [hes, hn₁, hn₂]; omega
  have hget : ∀ (i : ℕ) (h : i < t.exprs.length), g ≤ i →
      (i < g + n₁ → ∃ hk : i - g < I₁.length, t.exprs[i] = I₁[i - g]) ∧
      (g + n₁ ≤ i → i < g + n₁ + n₂ → ∃ hk : i - g - n₁ < I₂.length, t.exprs[i] = I₂[i - g - n₁]) ∧
      (i = g + n₁ + n₂ → t.exprs[i] = e₁) ∧ (i = g + n₁ + n₂ + 1 → t.exprs[i] = e₂) := by
    intro i h hi
    have e0 : t.exprs[i]? = es[i - g]? := by
      rw [het, List.getElem?_append_right (by omega)]
    refine ⟨fun h1 => ⟨by omega, ?_⟩, fun h1 h2 => ⟨by omega, ?_⟩, fun h1 => ?_, fun h1 => ?_⟩
    · have : es[i - g]? = some I₁[i - g] := by
        rw [hes, List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_eq_getElem]
      rw [this, List.getElem?_eq_getElem h] at e0
      exact Option.some.inj e0
    · have : es[i - g]? = some I₂[i - g - n₁] := by
        rw [hes, List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem]
      rw [this, List.getElem?_eq_getElem h] at e0
      exact Option.some.inj e0
    · subst h1
      have := x₁
      rw [List.getElem?_eq_getElem h] at this
      exact Option.some.inj this
    · subst h1
      have := x₂
      rw [List.getElem?_eq_getElem h] at this
      exact Option.some.inj this
  obtain ⟨tms, tmt, tme, tmss, tmtt, tmin⟩ := hg.old.typed fm.map hnm
  rw [hm] at tme; cases tme
  obtain ⟨tcs, tct, tce, tcss, tctt, tcin⟩ := hg.old.typed fm.node hnn
  rw [hc] at tce; cases tce
  have hTt : itemsWord s.program T = (nodeValue K s fm.node).tgt := tctt
  have hmT : (nodeValue K s fm.map).tgt = (nodeValue K s fm.node).tgt := hg.mapTgt hmem
  have hWv : (nodeValue K s fm.node).tgt = qs.flatMap s.program.word := by rw [← hTt, hTw]
  have hQin : ∀ it ∈ Q, it.InProgram s.program := by
    intro it hit; simp only [hQ, List.mem_map] at hit; obtain ⟨q, hq', rfl⟩ := hit; exact hq q hq'
  -- typing
  have hWT : t.WellTyped K := by
    refine wellTyped_extend hg.old hextt fun i h₁ h₂ => ?_
    rw [hpt]
    rcases Nat.lt_or_ge i (g + n₁) with c₁ | c₁
    · obtain ⟨Q', hl, hs, ht', hin⟩ := tI₁.1 (i - g) (by omega)
      rw [show g + (i - g) = i by omega] at hl hs ht'
      rw [hpt] at hs ht' hin
      exact ⟨Q', Q', hl, hs, ht', fun it hit => by rcases List.mem_append.mp hit with h | h <;> exact hin it h⟩
    rcases Nat.lt_or_ge i (g + n₁ + n₂) with c₂ | c₂
    · obtain ⟨Q', hl, hs, ht', hin⟩ := tI₂.1 (i - g - n₁) (by omega)
      rw [show g + n₁ + (i - g - n₁) = i by omega] at hl hs ht'
      rw [hpt] at hs ht' hin
      exact ⟨Q', Q', hl, hs, ht', fun it hit => by rcases List.mem_append.mp hit with h | h <;> exact hin it h⟩
    rcases Nat.lt_or_ge i (g + n₁ + n₂ + 1) with c₃ | c₃
    · obtain rfl : i = g + n₁ + n₂ := by omega
      refine ⟨S, Q, l₁, ?_, ?_, ?_⟩
      · rw [v₁]; exact tmss
      · rw [v₁]; show _ = (nodeValue K t (g + n₁ - 1)).tgt; rw [vI₁.2.1, hQw]
      · intro it hit
        rcases List.mem_append.mp hit with h | h
        · exact tmin it (List.mem_append_left _ h)
        · exact hQin it h
    · obtain rfl : i = g + n₁ + n₂ + 1 := by rw [hlt₀] at h₂; omega
      refine ⟨[], Q, l₂, ?_, ?_, ?_⟩
      · rw [v₂]; exact tcss
      · rw [v₂]; show _ = (nodeValue K t (g + n₁ + n₂ - 1)).tgt; rw [vI₂.2.1, hQw]
      · intro it hit
        rcases List.mem_append.mp hit with h | h
        · simp at h
        · exact hQin it h
  have hBk : t.ExprsBackward := by
    intro i h c hcref
    by_cases hi : i < g
    · have e : t.exprs[i] = s.exprs[i]'hi := by
        simp only [het]; exact List.getElem_append_left hi
      rw [e] at hcref
      exact hg.exprBackward i hi c hcref
    · obtain ⟨g₁, g₂, g₃, g₄⟩ := hget i h (by omega)
      rcases Nat.lt_or_ge i (g + n₁) with c₁ | c₁
      · obtain ⟨hk, e⟩ := g₁ c₁
        rw [e] at hcref
        have := slIdents_refs g qs (i - g) hk c hcref
        omega
      rcases Nat.lt_or_ge i (g + n₁ + n₂) with c₂ | c₂
      · obtain ⟨hk, e⟩ := g₂ c₁ c₂
        rw [e] at hcref
        have := slIdents_refs (g + n₁) qs (i - g - n₁) hk c hcref
        omega
      rcases Nat.lt_or_ge i (g + n₁ + n₂ + 1) with c₃ | c₃
      · rw [g₃ (by omega)] at hcref
        simp only [he₁, ENode.refs, List.mem_cons, List.not_mem_nil, or_false] at hcref
        rcases hcref with rfl | rfl <;> omega
      · rw [g₄ (by rw [hlt₀] at h; omega)] at hcref
        simp only [he₂, ENode.refs, List.mem_cons, List.not_mem_nil, or_false] at hcref
        rcases hcref with rfl | rfl <;> omega
  have hbelow : ∀ e ∈ t.exprs, e.NodesBelow t.program.length := by
    intro e he
    rw [hpt]
    rw [het] at he
    rcases List.mem_append.mp he with he | he
    · exact hg.old.below e he
    · simp only [hes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (he | he) | rfl | rfl
      · exact nodesBelow_slIdents _ _ _ hq e he
      · exact nodesBelow_slIdents _ _ _ hq e he
      · trivial
      · trivial
  have hO : OldExprs K t := ⟨by rw [hpt]; exact hg.old.backward, hbelow, hWT, hg.old.detached⟩
  have hTy : t.ExprTyped K := by
    refine exprTyped_extend_of hg.old hextt hg.exprTyped hg.exprBackward fun i h hi => ?_
    obtain ⟨g₁, g₂, g₃, g₄⟩ := hget i h hi
    rcases Nat.lt_or_ge i (g + n₁) with c₁ | c₁
    · obtain ⟨hk, e⟩ := g₁ c₁
      rw [e]
      rcases slIdents_kinds g qs _ (List.getElem_mem hk) with ⟨q, he⟩ | ⟨a, b, he⟩ <;> rw [he] <;> trivial
    rcases Nat.lt_or_ge i (g + n₁ + n₂) with c₂ | c₂
    · obtain ⟨hk, e⟩ := g₂ c₁ c₂
      rw [e]
      rcases slIdents_kinds (g + n₁) qs _ (List.getElem_mem hk) with ⟨q, he⟩ | ⟨a, b, he⟩ <;> rw [he] <;> trivial
    rcases Nat.lt_or_ge i (g + n₁ + n₂ + 1) with c₃ | c₃
    · rw [g₃ (by omega)]
      show (nodeValue K t fm.map).tgt = (nodeValue K t (g + n₁ - 1)).src
      rw [hold _ hnm, vI₁.1, hmT, hWv]
    · rw [g₄ (by rw [hlt₀] at h; omega)]
      show (nodeValue K t fm.node).tgt = (nodeValue K t (g + n₁ + n₂ - 1)).src
      rw [hold _ hnn, vI₂.1, hWv]
  -- the replacement of the content
  have hfs' : s'.forms = s.forms.map (fun h => if h.node = fm.node then fm' else h) := by
    rw [hs't, ht, pushExprs_eq_with]; rfl
  have hfc' : s'.faces = s.faces.modify fi (fun f => (f.1, f.2.1, fm'.node)) := by
    rw [hs't, ht, pushExprs_eq_with]; rfl
  have hrefs : ∀ e ∈ es, e.argRefs = e.refs ∧ e.mapRefs = [] := by
    intro e he
    simp only [hes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | he) | rfl | rfl
    · rcases slIdents_kinds _ _ e he with ⟨q, rfl⟩ | ⟨a, b, rfl⟩ <;> exact ⟨rfl, rfl⟩
    · rcases slIdents_kinds _ _ e he with ⟨q, rfl⟩ | ⟨a, b, rfl⟩ <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hfl : es.flatMap ENode.argRefs = es.flatMap ENode.refs := flatMap_congr_mem fun e he => (hrefs e he).1
  have hR₁ := slIdents_flatRefs g qs hqs
  have hR₂ := slIdents_flatRefs (g + n₁) qs hqs
  rw [← hI₁, ← hn₁] at hR₁
  have hI₂' : slIdents (g + n₁) qs = I₂ := rfl
  rw [hI₂', ← hn₂] at hR₂
  have hrange₁ : List.range' g (n₁ - 1) ++ [g + n₁ - 1] = List.range' g n₁ := by
    conv_rhs => rw [show n₁ = (n₁ - 1) + 1 by omega]
    rw [List.range'_concat]; congr 2; omega
  have hrange₂ : List.range' (g + n₁) (n₂ - 1) ++ [g + n₁ + n₂ - 1] = List.range' (g + n₁) n₂ := by
    conv_rhs => rw [show n₂ = (n₂ - 1) + 1 by omega]
    rw [List.range'_concat]; congr 2; omega
  have hperm : (es.flatMap ENode.argRefs).Perm (fm.node :: fm.map :: List.range' g (n₁ + n₂)) := by
    rw [hfl, ← List.range'_append, Nat.one_mul, ← hrange₁, ← hrange₂]
    simp only [hes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, he₁, he₂,
      ENode.refs]
    refine ((hR₁.append hR₂).append_right _).trans ?_
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  have hswap : s.FaceSwap s' fi fm fm' es :=
    { program := ⟨[], by rw [hp', List.append_nil]⟩
      exprs := he'
      forms := hfs'
      faces := hfc'
      face := hfi
      content := hnode.symm
      mem := hmem
      node_new := ⟨by simp only [hfm']; omega, by rw [hlen']; simp only [hfm']; omega⟩
      map_new := ⟨by simp only [hfm']; omega, by rw [hlen']; simp only [hfm']; omega⟩
      node_ne_map := by simp [hfm']
      argRefs := ⟨List.range' g (n₁ + n₂), hperm, List.nodup_range', fun x hx => by
        rw [List.mem_range'_1] at hx; simp only [hfm']; omega⟩
      mapRefs := by
        rw [List.flatMap_eq_nil_iff]
        exact fun e he => (hrefs e he).2 }
  -- the form after the regrouping
  have hs₀ := hg.sound fm hmem
  have hmsrc : (nodeValue K s fm.map).src = (K.baseOf fm.right fm.left).tgt := hs₀.2.2.1
  have hmW : (nodeValue K s fm.map).tgt = qs.flatMap s.program.word := hmT.trans hWv
  have hmap' : ∀ o i, Valid K.A.dim (qs.flatMap s.program.word) o →
      (nodeValue K s' (g + n₁ + n₂)).f o i = (nodeValue K s fm.map).f o i := by
    intro o i ho
    rw [hvt, v₁]; exact vI₁.comp_f hmW o i ho
  have hnode' : ∀ o, Valid K.A.dim (qs.flatMap s.program.word) o →
      (nodeValue K s' (g + n₁ + n₂ + 1)).f o [] = (nodeValue K s fm.node).f o [] := by
    intro o ho
    rw [hvt, v₂]; exact vI₂.comp_f hWv o [] ho
  have hmsrc' : (nodeValue K s' (g + n₁ + n₂)).src = (K.baseOf fm.right fm.left).tgt := by
    rw [hvt, v₁]; exact hmsrc
  have hntgt' : (nodeValue K s' (g + n₁ + n₂ + 1)).tgt = qs.flatMap s.program.word := by
    rw [hvt, v₂]; exact vI₂.2.1
  have hmtgt' : (nodeValue K s' (g + n₁ + n₂)).tgt = qs.flatMap s.program.word := by
    rw [hvt, v₁]; exact vI₁.2.1
  have nI : NaturalVal Kt (nodeValue K t (g + n₁ - 1)) := by
    intro s₀
    obtain ⟨a, b, c⟩ := vI₁
    rw [a, b]
    exact IsNaturalMap.congr_valid (fun y x hy hx => (c y x (valid_length hy) (valid_length hx)).symm)
      (isNaturalMap_identity (dim := Kt.dim) (n := Kt.q) (h := Kt.pass s₀) _)
  have hsound : s'.FormSoundAt K Kt fm' := by
    refine ⟨by rw [hlen']; simp only [hfm']; omega, by rw [hlen']; simp only [hfm']; omega, hmsrc', ?_, ?_⟩
    · intro o ho
      show (nodeValue K s' (g + n₁ + n₂ + 1)).f o [] =
        (NVal.comp K.A.dim (K.baseOf fm.right fm.left) (nodeValue K s' (g + n₁ + n₂))).f o []
      rw [hntgt'] at ho
      rw [hnode' o ho, hs₀.2.2.2.1 o (by rw [hWv]; exact ho), NVal.comp_f hmsrc.symm, NVal.comp_f hmsrc'.symm]
      exact sumOver_congr _ _ fun k _ => by rw [hmap' o k ho]
    · intro s₀
      show IsNaturalMap Kt.dim Kt.q (Kt.pass s₀) (nodeValue K t (g + n₁ + n₂)).src (nodeValue K t (g + n₁ + n₂)).tgt
        (nodeValue K t (g + n₁ + n₂)).f
      rw [v₁, hdim]
      exact natural_comp (Kt := Kt) (by rw [hmW, vI₁.1]) (fun s₁ => hs₀.2.2.2.2 s₁) nI s₀
  have hgen : Gen (nodeValue K s' fm'.map) := by
    show Gen (nodeValue K s' (g + n₁ + n₂))
    refine M.congr (A := nodeValue K s fm.map) (by rw [hmsrc', hmsrc]) (by rw [hmtgt', hmW])
      (fun o i ho _ => (hmap' o i (by rwa [hmW] at ho)).symm) (hg.gen fm hmem)
  -- the nodes below the new content and the new map
  have hbt : s'.below = t.below := below_eq_of_exprs_eq rfl
  have hold_below : ∀ u < g, t.below (g + n₁ + n₂ + 2) u = s.below (g + 1) u := fun u hu => by
    rw [below_append_eq het hg.exprBackward _ u hu,
      below_fuel_eq hg.exprBackward u (g + n₁ + n₂ + 2) (g + 1) (by omega) (by omega)]
  have hA : ∃ A : List ℕ, A.Nodup ∧ (∀ x ∈ A, s.exprs.length ≤ x) ∧
      (s'.below (s'.exprs.length + 1) fm'.node).Perm (A ++ s.below (s.exprs.length + 1) fm.node) := by
    refine ⟨fm'.node :: List.range' (g + n₁) n₂, ?_, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_range'⟩
      rw [List.mem_range'_1] at h; simp only [hfm'] at h; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [hfm']; omega
      · rw [List.mem_range'_1] at hx; omega
    · have hch := slIdents_below s qs I₁ [e₁, e₂] hqs (g + n₁ + n₂ + 2)
        (by show g + n₁ + n₂ - 1 < g + n₁ + n₂ + 2; omega)
      rw [hbt, hlen', show g + n₁ + n₂ + 2 + 1 = (g + n₁ + n₂ + 1) + 1 + 1 by omega]
      show (t.below ((g + n₁ + n₂ + 2) + 1) (g + n₁ + n₂ + 1)).Perm _
      rw [below_getD_sl x₂]
      simp only [he₂, ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil, hold_below _ hnn]
      exact List.Perm.cons _ (List.perm_append_comm.trans (hch.append_right _))
  have hB : ∃ B : List ℕ, B.Nodup ∧ (∀ x ∈ B, s.exprs.length ≤ x) ∧
      (s'.below (s'.exprs.length + 1) fm'.map).Perm (B ++ s.below (s.exprs.length + 1) fm.map) := by
    refine ⟨fm'.map :: List.range' g n₁, ?_, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_range'⟩
      rw [List.mem_range'_1] at h; simp only [hfm'] at h; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [hfm']; omega
      · rw [List.mem_range'_1] at hx; omega
    · have hch : (t.below (g + n₁ + n₂ + 1) (g + n₁ - 1)).Perm (List.range' g n₁) := by
        have := slIdents_below s qs [] (I₂ ++ [e₁, e₂]) hqs (g + n₁ + n₂ + 1)
          (by show g + 0 + n₁ - 1 < g + n₁ + n₂ + 1; omega)
        simpa only [List.nil_append, List.length_nil, Nat.add_zero, ← hg₀, ← hI₁, ← hn₁, hes, ht, List.append_assoc]
          using this
      rw [hbt, hlen', show g + n₁ + n₂ + 2 + 1 = (g + n₁ + n₂ + 1) + 1 + 1 by omega]
      show (t.below ((g + n₁ + n₂ + 1) + 1 + 1) (g + n₁ + n₂)).Perm _
      rw [below_getD_sl x₁]
      simp only [he₁, ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [below_fuel_eq hBk (g + n₁ - 1) ((g + n₁ + n₂ + 1) + 1) (g + n₁ + n₂ + 1) (by omega) (by omega),
        show (g + n₁ + n₂ + 1) + 1 = g + n₁ + n₂ + 2 by omega, hold_below _ hnm]
      exact List.Perm.cons _ (List.perm_append_comm.trans (hch.append_right _))
  have hfix : ∀ e ∈ es, e.NotFixed := by
    intro e he
    simp only [hes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | he) | rfl | rfl
    · rcases slIdents_kinds _ _ e he with ⟨q, rfl⟩ | ⟨a, b, rfl⟩ <;> trivial
    · rcases slIdents_kinds _ _ e he with ⟨q, rfl⟩ | ⟨a, b, rfl⟩ <;> trivial
    · trivial
    · trivial
  have gs' : s'.GState K Kt letters bank Gen :=
    hg.of_swap_perm hswap (OldExprs.congr_sl (r := t) (r' := s') (by rw [hp', hpt]) (by rw [he', het]) hO)
      (ExprTyped.congr_sl (r := t) (r' := s') (by rw [hp', hpt]) (by rw [he', het]) hTy)
      (ExprsBackward.congr_sl (r := t) (r' := s') (by rw [hp', hpt]) (by rw [he', het]) hBk)
      (by rw [hp']; exact hg.ne) (by rw [hp']; exact hg.on)
      ⟨S, Q, l₂, l₁⟩ hsound (hg.banks fm hmem) hgen hA hB hfix
  have hcon' : s'.contentOf fi = fm'.node := by
    unfold Record.contentOf
    rw [hfc', List.getD_eq_getElem _ _ (by simpa using hfi), List.getElem_modify_eq]
  have hmem' : fm' ∈ s'.forms := by
    rw [hfs']; exact List.mem_map.mpr ⟨fm, hmem, by simp⟩
  refine ⟨gs', ⟨fm', by rw [hcon']; exact Record.FaceAt.formOfNode_of_mem gs'.formsNodup.1 hmem', S,
    Q.map fun x => [x], by rw [flatten_map_single_sl]; exact l₂, by rw [flatten_map_single_sl]; exact l₁, ?_, ?_⟩,
    hp', hlen', Record.FaceStep.of_swap hswap⟩
  · rw [hp']; simp [hQ, itemsWord, Item.word]
  · intro l hl x hx
    simp only [hQ, List.map_map, List.mem_map, Function.comp_apply] at hl
    obtain ⟨q, hq', rfl⟩ := hl
    simp only [List.mem_singleton] at hx
    subst hx
    rw [hp']
    exact ⟨hq q hq', by simpa [Item.word] using hg.ne q (hq q hq')⟩

end Step

end SymPlGH.Paper.Section14Record
