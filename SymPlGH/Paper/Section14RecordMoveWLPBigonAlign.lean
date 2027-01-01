module

public import SymPlGH.Paper.Section14RecordMoveWLPDenotesMain
public import SymPlGH.Paper.Section14RecordMoveWLPEmission
public import SymPlGH.Paper.Section14RecordMoveShadedFacesContent

/-!
# The bigon of the unshaded doubled leaf, read from the near side of `U` (Lemma 14.11, Lemma 14.20(a))

At an unshaded doubled leaf at `d` the bigon reads, cyclically, the interval (the hanging trees of the edge before
`P_z`, the tree of the leaf, the hanging trees of the edge after it) and then the near side of the string `U` of the
hub. So the reading of the bigon in the record is the items before the near side of `U` (`Record.bigonPre`) followed
by the rest, and the rest followed by them is the near side of `U` and then the interval (`wlp_bigon_reading`).

For the stored form of the content of the bigon this gives the alignment the emission of the term uses
(`wlp_bigon_aligned`): its node and its map end in the string of the items of `bigonPre`, after a string `R₁` with
`R₁` followed by that string the string `Pu` of the near side of `U` and then the string `Y` of the interval; all
these items lie below the program, and the strings are on the letters of the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Lists cut into blocks -/

section Blocks

variable {α β : Type}

/-- Two rotations of a list without repetitions with the same first entry agree. -/
theorem rotate_eq_of_head? [DecidableEq β] {X : List β} (hnd : X.Nodup) {s t : ℕ}
    (h : (X.rotate s).head? = (X.rotate t).head?) : X.rotate s = X.rotate t := by
  by_cases hX : X = []
  · subst hX; simp
  have hpos : 0 < X.length := List.length_pos_iff.mpr hX
  rw [← List.rotate_mod X s, ← List.rotate_mod X t] at h ⊢
  have hs := Nat.mod_lt s hpos
  have ht := Nat.mod_lt t hpos
  rw [List.head?_rotate hs, List.head?_rotate ht, List.getElem?_eq_getElem hs, List.getElem?_eq_getElem ht,
    Option.some.injEq] at h
  rw [(hnd.getElem_inj_iff).mp h]

/-- A list cut into nonempty blocks without repetitions has no repetitions. -/
theorem nodup_of_flatMap {g : α → List β} {A : List α} (hne : ∀ a ∈ A, g a ≠ []) (hnd : (A.flatMap g).Nodup) :
    A.Nodup := by
  rw [List.nodup_flatMap] at hnd
  refine hnd.2.imp_of_mem fun {a b} ha _ hd e => ?_
  subst e
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hne a ha)
  exact hd hx hx

/-- **Lists cut into the same blocks agree**: a permutation of a list whose blocks are nonempty and repeat no entry,
with the same concatenation of blocks, is the list. -/
theorem flatMap_inj_of_perm {g : α → List β} : ∀ {C B : List α}, C.Perm B → (∀ a ∈ B, g a ≠ []) →
    (B.flatMap g).Nodup → C.flatMap g = B.flatMap g → C = B
  | C, [], hp, _, _, _ => hp.eq_nil
  | C, b :: B, hp, hne, hnd, h => by
    obtain ⟨c, C', rfl⟩ : ∃ c C', C = c :: C' := by
      cases C with
      | nil => exact absurd hp.length_eq (by simp)
      | cons c C' => exact ⟨c, C', rfl⟩
    have hc : c ∈ b :: B := hp.subset List.mem_cons_self
    obtain ⟨x, gc, hgc⟩ := List.exists_cons_of_ne_nil (hne c hc)
    obtain ⟨y, gb, hgb⟩ := List.exists_cons_of_ne_nil (hne b List.mem_cons_self)
    simp only [List.flatMap_cons] at h hnd
    have hxy : x = y := by
      rw [hgc, hgb] at h
      simpa using congrArg List.head? h
    have hcb : c = b := by
      by_contra hcb
      have hcB : c ∈ B := (List.mem_cons.mp hc).resolve_left hcb
      have h₁ : y ∈ g b := by rw [hgb]; exact List.mem_cons_self
      have h₂ : y ∈ B.flatMap g := List.mem_flatMap.mpr ⟨c, hcB, by rw [hgc, hxy]; exact List.mem_cons_self⟩
      exact (List.nodup_append.mp hnd).2.2 y h₁ y h₂ rfl
    subst hcb
    rw [flatMap_inj_of_perm (List.Perm.cons_inv hp) (fun a ha => hne a (List.mem_cons_of_mem _ ha))
      (List.nodup_append.mp hnd).2.1 (List.append_cancel_left h)]

/-- **A rotation of the blocks is a rotation of the list**: when a list cut into nonempty blocks without repetitions,
rotated, is the concatenation of the blocks of a permutation of the list, a rotation of the list is that
permutation. -/
theorem rotate_of_flatMap_rotate {g : α → List β} [DecidableEq β] {A B : List α} (hp : A.Perm B)
    (hne : ∀ a ∈ A, g a ≠ []) (hnd : (A.flatMap g).Nodup) {t : ℕ} (h : (A.flatMap g).rotate t = B.flatMap g) :
    ∃ k, A.rotate k = B := by
  cases B with
  | nil => exact ⟨0, by rw [hp.eq_nil]; rfl⟩
  | cons b B' =>
    obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem (hp.symm.subset (List.mem_cons_self (a := b) (l := B')))
    refine ⟨A₁.length, ?_⟩
    rw [List.rotate_append_length_eq]
    have hp' : (b :: A₂ ++ A₁).Perm (b :: B') := (List.perm_append_comm.trans hp)
    have hne' : ∀ a ∈ b :: B', g a ≠ [] := fun a ha => hne a (hp.symm.subset ha)
    have hnd' : ((b :: B').flatMap g).Nodup := (List.Perm.flatMap_right g hp).nodup_iff.mp hnd
    refine flatMap_inj_of_perm hp' hne' hnd' ?_
    have e₁ : (A₁ ++ b :: A₂).flatMap g = A₁.flatMap g ++ (b :: A₂).flatMap g := List.flatMap_append
    have e₂ : (b :: A₂ ++ A₁).flatMap g = ((A₁ ++ b :: A₂).flatMap g).rotate (A₁.flatMap g).length := by
      rw [e₁, List.rotate_append_length_eq, List.flatMap_append]
    rw [e₂, ← h]
    refine rotate_eq_of_head? hnd ?_
    rw [← e₂, h]
    obtain ⟨y, gb, hgb⟩ := List.exists_cons_of_ne_nil (hne' b List.mem_cons_self)
    simp [List.flatMap_cons, hgb]

/-- The first index of an entry after a prefix without it. -/
theorem findIdx_append_of {p : α → Bool} : ∀ (P : List α) {a : α} (A : List α), (∀ x ∈ P, p x = false) →
    p a = true → (P ++ a :: A).findIdx p = P.length
  | [], a, A, _, ha => by simp [List.findIdx_cons, ha]
  | x :: P, a, A, hP, ha => by
    rw [List.cons_append, List.findIdx_cons, hP x List.mem_cons_self, findIdx_append_of P A
      (fun y hy => hP y (List.mem_cons_of_mem _ hy)) ha]
    simp

end Blocks

/-- Two items are the same exactly when they are equal. -/
theorem Record.sameItem_iff {x y : RItem} : Record.sameItem x y = true ↔ x = y := by
  cases x; cases y; simp [Record.sameItem, and_assoc]

/-- **The cut of a rotation at its first entry**: a rotation of a list `h :: T` without repetitions is the part
before `h` followed by the rest, and the rest followed by that part is the list. -/
theorem take_findIdx_rotate {h : RItem} {T : List RItem} (hnd : (h :: T).Nodup) (k : ℕ) :
    ∃ A, ((h :: T).rotate k) = ((h :: T).rotate k).take (((h :: T).rotate k).findIdx (Record.sameItem h)) ++ A ∧
      A ++ ((h :: T).rotate k).take (((h :: T).rotate k).findIdx (Record.sameItem h)) = h :: T := by
  set N := h :: T with hN
  have hpos : 0 < N.length := by simp [hN]
  rw [← List.rotate_mod N k]
  set k' := k % N.length with hk'
  have hlt : k' < N.length := Nat.mod_lt k hpos
  rw [List.rotate_eq_drop_append_take hlt.le]
  rcases Nat.eq_zero_or_pos k' with h0 | h0
  · rw [h0]
    refine ⟨N, ?_, ?_⟩ <;> simp [hN, List.findIdx_cons, (Record.sameItem_iff).mpr rfl]
  · obtain ⟨j, hj⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
    rw [hj]
    have hT : N.take (j + 1) = h :: T.take j := by simp [hN]
    have hD : N.drop (j + 1) = T.drop j := by simp [hN]
    have hoff : ∀ x ∈ T.drop j, Record.sameItem h x = false := fun x hx => by
      cases e : Record.sameItem h x with
      | false => rfl
      | true =>
        rw [Record.sameItem_iff] at e
        subst e
        exact absurd (List.mem_of_mem_drop hx) (List.nodup_cons.mp hnd).1
    rw [hT, hD, findIdx_append_of (T.drop j) (T.take j) hoff ((Record.sameItem_iff).mpr rfl)]
    refine ⟨h :: T.take j, ?_, ?_⟩
    · simp
    · simp [hN]

/-- The string of items through their pairs of the move is the string of their words. -/
theorem itemsString_wlpItemPair (r : Record) (l : List RItem) :
    itemsString r.program (l.map r.wlpItemPair) = l.flatMap r.itemWord := by
  induction l with
  | nil => rfl
  | cons it l ih =>
    simp only [List.map_cons, itemsString, List.flatMap_cons] at ih ⊢
    rw [ih]
    congr 1
    unfold Record.wlpItemPair Record.itemWord crossWord
    rcases it with ⟨key, side, node⟩
    rcases side with _ | _ | _
    · rfl
    · cases ((r.rtrees.map (RTree.invOf key)).reduceOption.headD false) <;>
        simp [WordNode.dualWord, List.map_reverse, Function.comp_def]
    · rfl

/-- **The hub before the move is crossed by `U`**: when the cleared tree of the hub has the shape of `hubSplit` and
is merged with the stack on the leaf of `P_i`, the leaf is the corner leaf and the stack is the crossing by `U`. -/
theorem hub_stack_cross {ps : StripStack} {Pi : ℕ} {Th : List CTree}
    (hPi : Pi ≠ markOne ∧ Pi ≠ markTwo) {ws : WordProgram} {nm : Naming} {U : Option (ℕ × ℕ × Bool)}
    {cz : ℕ} {th : RForest} {t : RTree} (hs : hubSplit t = some (U, cz, th))
    (hold : CTree.Merged (t.toCTree ws nm)
      (CTree.stripMarks (.copy (CForest.ofList (SymPlGH.Decision.Even.Open.stackOn ps (.leaf Pi) :: Th)))).clean) :
    Pi = cz ∧ StackIsCrossing ws nm ps U := by
  set A := SymPlGH.Decision.Even.Open.stackOn ps (.leaf Pi)
  set G := CForest.stripMarks (CForest.ofList Th)
  have hA : CTree.stripMarks A = A := stripMarks_stackOn_leaf hPi ps
  have eA : CTree.stripMarks (.copy (CForest.ofList (A :: Th))) = .copy (.cons A G) := by
    show CTree.stripMarks (.copy (.cons A (CForest.ofList Th))) = _
    rw [stripMarks_copy_cons, hA]
  rw [eA] at hold
  have hAc : ¬ CTree.IsCopy A.clean := by
    rw [CTree.clean_ostack_leaf]; exact ostack_leaf_not_copy Pi _
  have hAe := ostack_leaf_clean_not_empty Pi ps
  rcases hubSplit_shape hs with rfl | ⟨rfl, rfl⟩
  · obtain ⟨-, hA', -⟩ := hub_merged_split hAc hAe hold
    rw [CTree.clean_ostack_leaf] at hA'
    obtain ⟨hcz, hst⟩ := hub_first_cross hA'
    exact ⟨hcz, hst.of_clean⟩
  · rw [CTree.clean_copy, CForest.clean_cons_of_not_empty G hAe] at hold
    have hG : G.clean = .nil := by
      cases hGc : G.clean with
      | nil => rfl
      | cons T rest =>
        rw [hGc] at hold
        exact (hubFirst_not_merged_copy hold).elim
    rw [hG] at hold
    simp only [CForest.collapse] at hold
    rw [CTree.clean_ostack_leaf] at hold
    obtain ⟨hcz, hst⟩ := hub_first_cross hold
    exact ⟨hcz, hst.of_clean⟩

/-! ## The reading of the bigon -/

section Bigon

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  (inv : StateInv Kt letters decs PM c) {pl : LeafPlan Dt} (dat : LeafData Kt decs c pl)

include inv dat in
/-- **The reading of the bigon from the near side of `U`.** When the record describes the stripped state, the reading
of the bigon is the items before the near side of `U` followed by a rest `A`, and `A` followed by them is the near
side of `U` and then the items of the interval. -/
theorem wlp_bigon_reading {K : RecordKit} {lr : List ℕ} {r : Record} {nm : Naming} (e : Dt ≃ Fin r.graph.count)
    (hD : DenotesE Kt K r nm e c.strip) (hI : StageInv K lr r) (hT : LeafTrees r (e pl.d).val)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ (e pl.d).val)) = some (U, cz, th))
    (hFU : LeafFaces r (e pl.d).val U) (hdout : (e pl.d).val ∉ r.outerDarts) :
    ∃ A, Record.faceReading (r.faceWith (e pl.d).val) = r.bigonPre (e pl.d).val ++ A ∧
      A ++ r.bigonPre (e pl.d).val =
        leafNear (r.leafU (e pl.d).val) ++ (r.leafInterval (e pl.d).val).flatMap (fun t => t.2.ritems) := by
  obtain ⟨-, ⟨hL, hR, hSh, -, -, hvs, hfr, hfold⟩, -, -, -, -⟩ := hD
  have hU : r.leafU (e pl.d).val = U := by unfold Record.leafU; rw [hs]
  have r₂e : r.graph.leafR₂ (e pl.d).val = (e (c.lpR₂ pl)).val := by
    unfold DartCode.leafR₂ OState.lpR₂
    rw [show r.graph.L (e pl.d) = (e (c.S.left pl.d)).val from (hL _).symm,
      show r.graph.R (e (c.S.left pl.d)) = _ from (hR _).symm]
    rfl
  have hs' : hubSplit (r.vertexTreeAt (e (c.lpR₂ pl)).val) = some (U, cz, th) := r₂e ▸ hs
  have hcross : StackIsCrossing r.program nm pl.ps U :=
    (hub_stack_cross (inv.cname_mark _ (dat.black_ki inv)) hs' (wlp_hub_old dat e hvs hT.vertexKeys).2).2
  -- the interval
  have hfr₀ : ∀ x, List.Forall₂ (FringeRel Kt r.program nm) (c.fringes x) (r.stretchAt (e x).val) := hfr
  have hIntRel : List.Forall₂ (FringeRel Kt r.program nm) (c.lpInterval pl) (r.leafInterval (e pl.d).val) := by
    obtain ⟨wU, hwU, hrootU, hmU⟩ := wlp_vertex_of_state hvs dat.memU
    have e₁ : r.vertexTreeAt (e pl.d).val = wU.2 := by
      rw [show (e pl.d).val = wU.1 from hrootU]; exact vertexTreeAt_of_mem hT.vertexKeys hwU
    have e₂ : CTree.stripMarks pl.Tu = pl.Tu := by
      have hl := (dat.u_legs inv).2
      exact CTree.stripMarks_of_not (by rw [hl]; simp) (by rw [hl]; simp)
    have hTu : CTree.Matches Kt (c.C.shore pl.d) pl.Tu ((r.vertexTreeAt (e pl.d)).toCTree r.program nm) := by
      rw [e₁]
      have := hmU
      simp only [stripV, OState.lpU, e₂] at this
      exact this
    unfold OState.lpInterval Record.leafInterval
    rw [show r.graph.R (e pl.d) = (e (c.S.right pl.d)).val from (hR _).symm,
      show r.graph.L (e pl.d) = (e (c.S.left pl.d)).val from (hL _).symm]
    exact List.rel_append (hfr₀ _) (List.Forall₂.cons ⟨hSh pl.d, hSh pl.d ▸ hTu⟩ (hfr₀ _))
  have hIntTrees : ∀ t ∈ r.leafInterval (e pl.d).val, t.2 ∈ r.trees := fun t ht => by
    unfold Record.leafInterval at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact mem_trees_of_stretchAt ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact mem_trees_of_vertex hT.leafTree
    · exact mem_trees_of_stretchAt ht
  set I := (r.leafInterval (e pl.d).val).flatMap (fun t => t.2.ritems) with hIdef
  have hIntLegs : readingLegs r.program nm I = intervalLegs (c.lpInterval pl) :=
    stretch_readingLegs hIntRel fun t ht => hI.fit _ (hIntTrees t ht)
  have hnear := near_readingLegs hcross
  -- the bigon matches the petal
  obtain ⟨outer, inner, hrf, -, ws, hwp, hwf⟩ := hfold
  set F := r.faceWith (e pl.d).val with hFdef
  have hFin : F ∈ inner := by
    have hm := hFU.bigon.1
    rw [hrf] at hm
    rcases List.mem_cons.mp hm with h | h
    · exfalso
      apply hdout
      rw [Record.outerDarts, hrf, List.headD_cons, ← h]
      exact hFU.bigon.2
    · exact h
  obtain ⟨w, hw, hf⟩ := forall₂_exists_of_mem_left hwf F hFin
  have hdw : pl.d ∈ w.ds := by
    obtain ⟨-, j, t, hds, -⟩ := hf
    rw [hds, List.mem_rotate, dartsOf_mem_iff]
    exact hFU.bigon.2
  have hwP : w = ⟨[c.lpR₂ pl, pl.d], pl.petal⟩ := by
    have hw' : w ∈ c.whites := hwp.subset hw
    rw [dat.whites] at hw'
    rcases List.mem_cons.mp hw' with h | h
    · exact h
    · exact absurd hdw (LeafData.d_not_rest dat inv h)
  rw [hwP] at hf
  obtain ⟨t, ht⟩ := faceMatch_reading_rot hf
  rw [dat.petal_reading inv] at ht
  -- the reading is a rotation of the interval and the near side of `U`
  have hB : ((Record.faceReading F).flatMap (RItem.legs r.program nm)).rotate t =
      (I ++ leafNear U).flatMap (RItem.legs r.program nm) := by
    show (readingLegs r.program nm (Record.faceReading F)).rotate t = readingLegs r.program nm (I ++ leafNear U)
    rw [readingLegs_app, hIntLegs, hnear]
    exact ht.symm
  have hperm : (Record.faceReading F).Perm (I ++ leafNear U) := by
    unfold Record.faceReading
    exact (List.reverse_perm _).flatten.trans hFU.bigonItems
  have hFR : ∀ it ∈ Record.faceReading F, it.node < r.program.length := fun it hit =>
    (item_node_key hI.treesBelow hI.itemsOfTrees (List.mem_flatMap.mpr ⟨F, hFU.bigon.1, by
      obtain ⟨its, hits, hit'⟩ := List.mem_flatten.mp hit
      exact List.mem_flatten.mpr ⟨its, List.mem_reverse.mp hits, hit'⟩⟩)).1
  have hne : ∀ it ∈ Record.faceReading F, RItem.legs r.program nm it ≠ [] := fun it hit h0 => by
    have hl := congrArg List.length h0
    rw [RItem.legs, length_names, List.length_nil] at hl
    exact hI.wordsNonempty _ (hFR it hit) (List.eq_nil_of_length_eq_zero hl)
  have hndB : ((I ++ leafNear U).flatMap (RItem.legs r.program nm)).Nodup := by
    show (readingLegs r.program nm (I ++ leafNear U)).Nodup
    rw [readingLegs_app, hIntLegs, hnear]
    exact List.nodup_append_comm.mp (List.nodup_append.mp (dat.del_nodup inv)).2.1
  have hndA := (List.Perm.flatMap_right (RItem.legs r.program nm) hperm).nodup_iff.mpr hndB
  obtain ⟨k, hk⟩ := rotate_of_flatMap_rotate hperm hne hndA hB
  have hN : (Record.faceReading F).rotate (k + I.length) = leafNear U ++ I := by
    rw [← List.rotate_rotate, hk, List.rotate_append_length_eq]
  have hndN : (leafNear U ++ I).Nodup := by
    refine nodup_of_flatMap (g := RItem.legs r.program nm)
      (fun a ha => hne a (hperm.symm.subset (List.perm_append_comm.subset ha))) ?_
    exact (List.Perm.flatMap_right (RItem.legs r.program nm) List.perm_append_comm).nodup_iff.mp hndB
  rw [List.rotate_eq_iff] at hN
  unfold Record.bigonPre
  rw [hU, ← hFdef, hN]
  revert hndN
  generalize leafNear U ++ I = N
  intro hndN
  cases N with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons h T =>
    simp only [List.head?_cons]
    exact take_findIdx_rotate hndN _

/-- The word of a concatenation of lists of items. -/
theorem itemsWord_flatten (ws : WordProgram) : ∀ L : List (List Item), itemsWord ws L.flatten = L.flatMap (itemsWord ws)
  | [] => rfl
  | a :: L => by
    rw [List.flatten_cons, List.flatMap_cons, ← itemsWord_flatten ws L]
    simp [itemsWord]

/-- Blocks of the same lengths with the same concatenation agree. -/
theorem forall₂_eq_of_flatMap {α γ δ : Type} (f : α → List δ) (g : γ → List δ) :
    ∀ {A : List α} {B : List γ}, List.Forall₂ (fun a b => (g b).length = (f a).length) A B →
      B.flatMap g = A.flatMap f → List.Forall₂ (fun a b => g b = f a) A B
  | [], [], .nil, _ => .nil
  | a :: A, b :: B, .cons hl hs, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj h hl
    exact .cons h₁ (forall₂_eq_of_flatMap f g hs h₂)

/-- The string of the near side of `U` through the pairs of the move is the string of its words. -/
theorem wlp_bigon_hnear (r : Record) (d : ℕ) :
    itemsString r.program ((leafNear (r.leafU d)).map r.wlpItemPair) = (leafNear (r.leafU d)).flatMap r.itemWord :=
  itemsString_wlpItemPair r _

/-- The node of the stored form of the bigon is the content of the bigon. -/
theorem bigonForm_node (r : Record) (d : ℕ) : (r.bigonForm d).node = (r.faceWith d).2.2 := by
  unfold Record.bigonForm
  cases h : r.forms.find? (fun h => decide (h.node = (r.faceWith d).2.2)) with
  | none => rfl
  | some fm => simpa using List.find?_some h

include inv dat in
/-- **The items of the content of the bigon, aligned at the near side of `U`.** The target items of the node of the
stored form of the bigon are `T₁ ++ T₂`: `T₁` reads the string of the items before the near side of `U`, and `T₂`
followed by `T₁` is a list `TU` reading the string of the near side of `U`, then one list of items for each item of
the interval, reading its word. -/
theorem wlp_bigon_legs {K : RecordKit} {lr : List ℕ} {r : Record} {nm : Naming} (e : Dt ≃ Fin r.graph.count)
    (hD : DenotesE Kt K r nm e c.strip) (hI : StageInv K lr r) (hT : LeafTrees r (e pl.d).val)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ (e pl.d).val)) = some (U, cz, th))
    (hFU : LeafFaces r (e pl.d).val U) (hdout : (e pl.d).val ∉ r.outerDarts) :
    ∃ T₁ T₂ TU Ns, r.exprLegs K (r.bigonForm (e pl.d).val).node = some ([], T₁ ++ T₂) ∧
      T₂ ++ T₁ = TU ++ Ns.flatten ∧
      itemsWord r.program T₁ = itemsString r.program ((r.bigonPre (e pl.d).val).map r.wlpItemPair) ∧
      (∀ it ∈ T₁, it.word r.program ≠ []) ∧
      itemsWord r.program TU = itemsString r.program ((leafNear (r.leafU (e pl.d).val)).map r.wlpItemPair) ∧
      (∀ it ∈ TU, it.word r.program ≠ []) ∧
      List.Forall₂ (fun (it : RItem) (l : List Item) => itemsWord r.program l = r.itemWord it)
        ((r.leafInterval (e pl.d).val).flatMap (fun t => t.2.ritems)) Ns := by
  obtain ⟨A, hFR, hAP⟩ := wlp_bigon_reading inv dat e hD hI hT hs hFU hdout
  set F := r.faceWith (e pl.d).val with hFdef
  set P := r.bigonPre (e pl.d).val
  set N := leafNear (r.leafU (e pl.d).val)
  set I := (r.leafInterval (e pl.d).val).flatMap (fun t => t.2.ritems)
  have hF := hFU.bigon.1
  obtain ⟨its, hex, hlen⟩ := hI.contentItems F hF
  obtain ⟨src, tgt, hex', hsrc, htgt, hin⟩ := hI.typed F.2.2 (content_lt_wlp hI.contentItems hF)
  rw [hex] at hex'
  simp only [Option.some.injEq, Prod.mk.injEq] at hex'
  obtain ⟨-, rfl⟩ := hex'
  -- every target item reads the word of its item
  have hlen' : List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord r.program l).length =
      (r.itemWord it).length) (Record.faceReading F) its :=
    hlen.imp fun it l h => by rw [h, itemWord_length]
  have hW : List.Forall₂ (fun (it : RItem) (l : List Item) => itemsWord r.program l = r.itemWord it)
      (Record.faceReading F) its := by
    refine forall₂_eq_of_flatMap r.itemWord (itemsWord r.program) hlen' ?_
    rw [← hI.contentWord F hF, ← htgt, itemsWord_flatten]
  have hne : ∀ it ∈ its.flatten, it.word r.program ≠ [] := fun it hit => by
    have hp := hin it (List.mem_append_right _ hit)
    rcases it with ⟨i, b⟩ | a
    · have hw := hI.wordsNonempty i hp
      cases b
      · exact hw
      · simpa [Item.word, WordNode.dualWord] using hw
    · simp [Item.word]
  -- cut at the items before the near side of `U`
  rw [hFR] at hW
  have hW₁ := List.forall₂_take P.length hW
  have hW₂ := List.forall₂_drop P.length hW
  simp only [List.take_left', List.drop_left'] at hW₁ hW₂
  set its₁ := its.take P.length
  set its₂ := its.drop P.length
  have hW₃ : List.Forall₂ (fun (it : RItem) (l : List Item) => itemsWord r.program l = r.itemWord it)
      (N ++ I) (its₂ ++ its₁) := hAP ▸ List.rel_append hW₂ hW₁
  have hU₁ := List.forall₂_take N.length hW₃
  have hU₂ := List.forall₂_drop N.length hW₃
  simp only [List.take_left', List.drop_left'] at hU₁ hU₂
  have hfl : ∀ (X : List RItem) (Y : List (List Item)), List.Forall₂ (fun (it : RItem) (l : List Item) =>
      itemsWord r.program l = r.itemWord it) X Y → itemsWord r.program Y.flatten = X.flatMap r.itemWord := by
    intro X Y h
    rw [itemsWord_flatten]
    induction h with
    | nil => rfl
    | cons h₀ _ ih => rw [List.flatMap_cons, List.flatMap_cons, ih, h₀]
  have hsub : ∀ l ∈ its₁ ++ its₂, ∀ it ∈ l, it.word r.program ≠ [] := fun l hl it hit =>
    hne it (List.mem_flatten.mpr ⟨l, by rw [List.take_append_drop] at hl; exact hl, hit⟩)
  refine ⟨its₁.flatten, its₂.flatten, ((its₂ ++ its₁).take N.length).flatten, (its₂ ++ its₁).drop N.length,
    ?_, ?_, ?_, ?_, ?_, ?_, hU₂⟩
  · rw [bigonForm_node, hex, ← List.flatten_append, List.take_append_drop]
  · rw [← List.flatten_append, ← List.flatten_append, List.take_append_drop]
  · rw [hfl _ _ hW₁, itemsString_wlpItemPair]
  · intro it hit
    obtain ⟨l, hl, hit'⟩ := List.mem_flatten.mp hit
    exact hsub l (List.mem_append_left _ hl) it hit'
  · rw [hfl _ _ hU₁, itemsString_wlpItemPair]
  · intro it hit
    obtain ⟨l, hl, hit'⟩ := List.mem_flatten.mp hit
    have hl' := List.mem_of_mem_take hl
    rcases List.mem_append.mp hl' with h | h
    · exact hsub l (List.mem_append_right _ h) it hit'
    · exact hsub l (List.mem_append_left _ h) it hit'

include inv dat in
/-- **The items of the bigon lie below the program**: those before the near side of `U` and those of the near side. -/
theorem wlp_bigon_nodes {K : RecordKit} {lr : List ℕ} {r : Record} {nm : Naming} (e : Dt ≃ Fin r.graph.count)
    (hD : DenotesE Kt K r nm e c.strip) (hI : StageInv K lr r) (hT : LeafTrees r (e pl.d).val)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ (e pl.d).val)) = some (U, cz, th))
    (hFU : LeafFaces r (e pl.d).val U) (hdout : (e pl.d).val ∉ r.outerDarts) :
    (∀ x ∈ (r.bigonPre (e pl.d).val).map r.wlpItemPair, x.1 < r.program.length) ∧
      ∀ x ∈ (leafNear (r.leafU (e pl.d).val)).map r.wlpItemPair, x.1 < r.program.length := by
  obtain ⟨A, hFR, hAP⟩ := wlp_bigon_reading inv dat e hD hI hT hs hFU hdout
  have hFRn : ∀ it ∈ Record.faceReading (r.faceWith (e pl.d).val), it.node < r.program.length := fun it hit =>
    (item_node_key hI.treesBelow hI.itemsOfTrees (List.mem_flatMap.mpr ⟨_, hFU.bigon.1, by
      obtain ⟨its, hits, hit'⟩ := List.mem_flatten.mp hit
      exact List.mem_flatten.mpr ⟨its, List.mem_reverse.mp hits, hit'⟩⟩)).1
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    exact hFRn it (by rw [hFR]; exact List.mem_append_left _ hit)
  · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    have h₁ : it ∈ A ++ r.bigonPre (e pl.d).val := by rw [hAP]; exact List.mem_append_left _ hit
    refine hFRn it ?_
    rw [hFR]
    rcases List.mem_append.mp h₁ with h | h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h

end Bigon

end SymPlGH.Paper.Section14Record
