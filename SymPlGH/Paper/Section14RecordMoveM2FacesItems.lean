module

public import SymPlGH.Paper.Section14RecordMoveM2FacesWRa

/-!
# The items after the contraction against blocks of old legs (Lemma 14.8)

Every item of an entry after the contraction reads the legs of a block of old items (`LegBlocks`): an old item
re-labelled reads its own legs, an item of the moved interval its new legs, a merged or absorbed crossing the legs of
the items it replaces with those of the new crossing, which read the strip legs reversed at `ra` and the old legs of
the moved interval at `L b`. So the entries after the contraction are read block by block from the old entries
(`M2Run.items_other`, `M2Run.items_ra`, ...).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The items of a list read blocks of a list of legs**: each item reads the concatenation of its block. -/
def LegBlocks (ws : WordProgram) (N : Naming) (news : List RItem) (olds : List (List ℕ)) : Prop :=
  ∃ Ls : List (List (List ℕ)), Ls.flatten = olds ∧ List.Forall₂ (fun it L => it.legs ws N = L.flatten) news Ls

namespace LegBlocks

variable {ws : WordProgram} {N : Naming}

theorem nil : LegBlocks ws N [] [] := ⟨[], rfl, .nil⟩

theorem append {n₁ n₂ : List RItem} {o₁ o₂ : List (List ℕ)} (h₁ : LegBlocks ws N n₁ o₁) (h₂ : LegBlocks ws N n₂ o₂) :
    LegBlocks ws N (n₁ ++ n₂) (o₁ ++ o₂) := by
  obtain ⟨L₁, e₁, f₁⟩ := h₁
  obtain ⟨L₂, e₂, f₂⟩ := h₂
  exact ⟨L₁ ++ L₂, by rw [List.flatten_append, e₁, e₂], List.rel_append f₁ f₂⟩

theorem single {y : RItem} {o : List (List ℕ)} (h : y.legs ws N = o.flatten) : LegBlocks ws N [y] o :=
  ⟨[o], by simp, .cons h .nil⟩

theorem pointwise {l : List RItem} {g : RItem → RItem} {h : RItem → List ℕ}
    (hg : ∀ a ∈ l, (g a).legs ws N = h a) : LegBlocks ws N (l.map g) (l.map h) := by
  induction l with
  | nil => exact nil
  | cons a l ih =>
    have := (single (ws := ws) (N := N) (y := g a) (o := [h a]) (by simp [hg a List.mem_cons_self])).append
      (ih fun b hb => hg b (List.mem_cons_of_mem _ hb))
    simpa using this

theorem ident (l : List RItem) : LegBlocks ws N l (l.map (RItem.legs ws N)) := by
  have := pointwise (ws := ws) (N := N) (l := l) (g := id) (h := RItem.legs ws N) fun _ _ => rfl
  simpa using this

theorem readingLegs_eq {n : List RItem} {o : List (List ℕ)} (h : LegBlocks ws N n o) :
    readingLegs ws N n = o.flatten := by
  obtain ⟨Ls, e, f⟩ := h
  subst e
  induction f with
  | nil => rfl
  | @cons it L n' Ls' h₁ _ ih =>
    have e : readingLegs ws N (it :: n') = it.legs ws N ++ readingLegs ws N n' := by simp [readingLegs]
    rw [e, ih, h₁]
    simp

/-- An empty block of legs sits with the next item. -/
theorem cons_nil {n : List RItem} {o : List (List ℕ)} (h : LegBlocks ws N n o) (hn : n ≠ []) :
    LegBlocks ws N n ([] :: o) := by
  obtain ⟨Ls, e, f⟩ := h
  cases f with
  | nil => exact absurd rfl hn
  | @cons it L n' Ls' h₁ f' =>
    exact ⟨([] :: L) :: Ls', by rw [← e]; simp, .cons (by simpa using h₁) f'⟩

end LegBlocks

theorem readingLegs_single (ws : WordProgram) (N : Naming) (it : RItem) : readingLegs ws N [it] = it.legs ws N := by
  simp [readingLegs]

/-- Steps leaving a list keep it. -/
theorem fuseSteps_keeps : ∀ (steps : List NormStep) (l : List RItem), (∀ x ∈ steps, x.Keeps l) →
    fuseSteps steps l = l
  | [], _, _ => rfl
  | x :: steps, l, h => by
    simp only [fuseSteps, List.foldl_cons]
    rw [NormStep.fuse_keeps (h x List.mem_cons_self)]
    exact fuseSteps_keeps steps l fun y hy => h y (List.mem_cons_of_mem _ hy)

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **An item whose key the steps do not write reads the same legs before and after the steps' naming.** -/
theorem M2Run.item_naming (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) {it : RItem} (hk : it.key ≠ 2 * r.keyBound + 1) :
    it.legs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) =
      it.legs (r.m2Nf d).2.1.1 (m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys) := by
  rw [Record.m2Naming_eq]
  rcases R.m2St_single hu hI with h | ⟨x, h⟩
  · rw [h]; rfl
  · rw [h]
    have hx : x ∈ r.m2St d := by rw [h]; exact List.mem_singleton_self x
    have := readingLegs_naming_of_keys (r.m2Nf d).2.1.1
      (m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys) x [it]
      (fun it' hit' hw => by
        rw [List.mem_singleton] at hit'; subst hit'
        exact hk (R.m2St_written hu hI x hx _ hw))
    simpa [readingLegs_single, normNaming] using this

/-- **An old item outside the moved interval, re-labelled, reads its old legs after the contraction.** -/
theorem M2Run.old_item (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) {a : RItem} (ha : a ∈ faceItems f i)
    (hIK : a.key ∉ intervalKeys (r.m2Interval (r.m2z d))) :
    (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) a).legs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) =
      a.legs r.program nm := by
  have hk := relabel_key_lt (B := r.keyBound) (N := (r.m2Tx d).keys ++ (r.m2Tx' d).keys) (faceItems_key_lt hf ha)
  rw [R.item_naming hu hI yf ys (by omega)]
  have := R.relab_legs hu hI hD yf ys hf hi (l := [a]) (fun _ h => by rw [List.mem_singleton] at h; subst h; exact ha)
    (fun _ h => by rw [List.mem_singleton] at h; subst h; exact hIK)
  simpa [readingLegs_single] using this

/-- **The items of the entry of a dart other than `ra` and `L b` after the contraction read their old legs.** -/
theorem M2Run.items_other (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) (hk : r.graph.m2Keep (r.m2z d) i = true) (hra : i ≠ r.m2Ra d)
    (hLb : i ≠ r.graph.L (r.graph.R (r.m2z d))) :
    LegBlocks (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d f i)
      ((faceItems f i).map (RItem.legs r.program nm)) := by
  unfold Record.m2FaceE
  rw [m2Entry_other _ _ _ _ _ _ _ _ _ hLb hra,
    fuseSteps_keeps _ _ (R.keeps_other hu hI hD hf hi hra hLb fun _ h => h)]
  exact LegBlocks.pointwise fun a ha =>
    R.old_item hu hI hD yf ys hf hi ha ((M2IntervalItemsAt hu hI hD R hf).1 i hi hk a ha).1

open Classical in
/-- **The items of the entry of `ra` after the contraction, `ra` other than `L b`**: the items of the stretch of `a`
read their old legs, the items of the moved interval their new legs, the near side of the new crossing (merged with the
near side of the crossing at the root of the first neighbour, when there is one) the strip legs reversed, and the
rest their old legs. -/
theorem M2Run.items_ra (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) (hnd : r.m2Tx d ≠ .equality .nil ∨ intervalPieces (r.m2Fz d) = [])
    {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1) (hne : r.m2Ra d ≠ r.graph.L (r.graph.R (r.m2z d)))
    (hYs : intervalPieces (r.m2Fz d) ≠ [] → ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = ys.length) :
    LegBlocks (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d f (r.m2Ra d))
      (((faceItems f (r.m2Ra d)).take (r.stretchItems (r.graph.R (r.m2Ra d))).length).map (RItem.legs r.program nm) ++
        (intervalItems (r.m2Fz d)).map (RItem.legs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys)) ++
        (if intervalPieces (r.m2Fz d) = [] then [] else [ys.reverse]) ++
        ((faceItems f (r.m2Ra d)).drop (r.stretchItems (r.graph.R (r.m2Ra d))).length).map (RItem.legs r.program nm)) := by
  set E := faceItems f (r.m2Ra d) with hE
  set na := (r.stretchItems (r.graph.R (r.m2Ra d))).length with hna
  set relab := relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) with hrelab
  set N := m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys with hN
  set ws' := (r.m2Nf d).2.1.1 with hws'
  set nm' := r.m2Naming nm d yf ys with hnm'
  set moved := intervalItems (r.m2Fz d) with hmoved
  have hk : r.graph.m2Keep (r.m2z d) (r.m2Ra d) = true := R.ra_keep hu
  have hIK : ∀ it ∈ E, it.key ∉ intervalKeys (r.m2Interval (r.m2z d)) :=
    fun it hit => ((M2IntervalItemsAt hu hI hD R hf).1 _ hra hk it hit).1
  have hold : ∀ l : List RItem, (∀ a ∈ l, a ∈ E) →
      LegBlocks ws' nm' (l.map relab) (l.map (RItem.legs r.program nm)) := fun l hl =>
    LegBlocks.pointwise fun a ha => R.old_item hu hI hD yf ys hf hra (hl a ha) (hIK a (hl a ha))
  have hT : LegBlocks ws' nm' ((E.map relab).take na) ((E.take na).map (RItem.legs r.program nm)) := by
    rw [← List.map_take]; exact hold _ fun a ha => List.mem_of_mem_take ha
  have hDr : LegBlocks ws' nm' ((E.map relab).drop na) ((E.drop na).map (RItem.legs r.program nm)) := by
    rw [← List.map_drop]; exact hold _ fun a ha => List.mem_of_mem_drop ha
  have hM : LegBlocks ws' nm' moved (moved.map (RItem.legs ws' nm')) := LegBlocks.ident moved
  have hK0 : intervalPieces (r.m2Fz d) ≠ [] →
      (⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩ : RItem).legs ws' nm' = ys.reverse := by
    intro hps
    rw [hnm', R.item_naming hu hI yf ys (by simp)]
    have := readingLegs_K₀_near ws' nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys _ (hYs hps)
    simpa [readingLegs_single] using this
  have hkeyE : ∀ it ∈ E.map relab, it.key < 2 * r.keyBound := by
    intro it hit
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    exact relabel_key_lt (faceItems_key_lt hf ha)
  have hkeyM : ∀ it ∈ moved, it.key < r.keyBound := fun it hit => (R.moved_keys hu it hit).2
  have hkA : ∀ it ∈ (E.map relab).take na ++ moved, it.key < 2 * r.keyBound := by
    intro it hit
    rcases List.mem_append.mp hit with hit | hit
    · exact hkeyE it (List.mem_of_mem_take hit)
    · have := hkeyM it hit; omega
  unfold Record.m2FaceE
  rw [m2Entry_ra _ _ _ _ _ _ _ _ _ hne]
  simp only [← hrelab, ← hE, ← hna, ← hws', ← hmoved]
  rcases R.m2St_cases hu hI with ⟨hps, h⟩ | ⟨hps2, htx, -⟩ | ⟨hps, -, h | ⟨k₂, p₂, inv₂, c₂, htx, h⟩ | ⟨kr, k, z, dd, htx, h⟩⟩
  · -- no piece: the new crossing is removed
    rw [h, if_pos hps]
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
    rw [fuse_stub_near _ _ _ _ _ _ (NormStep.keeps_stub fun it hit _ => by have := hkA it hit; omega)
      (NormStep.keeps_stub fun it hit _ => by have := hkeyE it (List.mem_of_mem_drop hit); omega)]
    have hb := (hT.append hM).append hDr
    simpa only [List.append_nil, List.append_assoc] using hb
  · exact hnd.elim (fun h' => absurd htx h') (fun h' => absurd h' hps2)
  · rw [h, if_neg hps]
    simp only [fuseSteps, List.foldl_nil]
    have hb := ((hT.append hM).append (LegBlocks.single (y := ⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩) (o := [ys.reverse]) (by simp [hK0 hps]))).append hDr
    simpa only [List.append_assoc, List.singleton_append] using hb
  · rw [if_neg hps]
    obtain ⟨R', hR'⟩ := R.ra_head hu hI hD hf hra htx
    have hR'' := hR'
    obtain ⟨g₀, rest, hd₀, hg₀, hrest⟩ := List.map_eq_cons_iff.mp hR''
    have hk₂ : k₂ < 2 * r.keyBound := m2Tx_keys_lt hI (by rw [htx]; simp [RTree.keys])
    have ex := R.merge_excl hu hI hD htx
    have hEnd : E.Nodup := faceItems_nodup hI hf hra
    have hg₀E : g₀ ∈ E := List.mem_of_mem_drop (hd₀ ▸ List.mem_cons_self)
    set x := NormStep.merge (2 * r.keyBound + 1) (2 * r.keyBound) k₂
        (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length (crossWord (r.m2Wy d).1 p₂ inv₂).length
        (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1 with hx
    have hA : x.Keeps ((E.map relab).take na ++ moved) := by
      refine NormStep.keeps_merge fun it hit hs => ⟨by have := hkA it hit; omega, fun hk2 => ?_⟩
      rcases List.mem_append.mp hit with hit | hit
      · rw [← List.map_take] at hit
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
        have hag : a ≠ g₀ := fun e =>
          List.disjoint_take_drop hEnd (le_refl na) ha (e ▸ hd₀ ▸ List.mem_cons_self)
        rcases hside : (relab a).side with _ | s
        · rw [hside] at hs; simp at hs
        · cases s
          · exact relabel_ks_ne hI _ hf hf hra hra hg₀E (List.mem_of_mem_take ha) (fun _ => hag)
              (by rw [hg₀]; exact Prod.ext hk2 hside)
          · exact (ex f hf _ hra a (List.mem_of_mem_take ha)).2 hne (Prod.ext hk2 hside)
      · exact R.m2Tx_keys_not_IK hu hI k₂ (by rw [htx]; simp [RTree.keys]) (hk2 ▸ (R.moved_keys hu it hit).1)
    have hB : x.Keeps R' := by
      refine NormStep.keeps_merge fun it hit hs => ?_
      rw [← hrest] at hit
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
      have haE : a ∈ E := List.mem_of_mem_drop (hd₀ ▸ List.mem_cons_of_mem _ ha)
      have hkey : (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) a).key < 2 * r.keyBound :=
        relabel_key_lt (faceItems_key_lt hf haE)
      refine ⟨by omega, fun hk2 => ?_⟩
      have hag : a ≠ g₀ := by
        have hnd := (List.drop_sublist na E).nodup hEnd
        rw [hd₀] at hnd
        exact fun e => (List.nodup_cons.mp hnd).1 (e ▸ ha)
      rcases hside : (relab a).side with _ | s
      · rw [hside] at hs; simp at hs
      · cases s
        · exact relabel_ks_ne hI _ hf hf hra hra hg₀E haE (fun _ => hag) (by rw [hg₀]; exact Prod.ext hk2 hside)
        · exact (ex f hf _ hra a haE).2 hne (Prod.ext hk2 hside)
    have hLg := R.m2St_legs hu hI hps N _ (by rw [h]; exact List.mem_cons_self)
    rw [h] at hLg
    obtain ⟨hwY, hwp⟩ := R.merge_words hu hI hD hps htx
    have hG := readingLegs_group_merge_near ws' _ hLg (by omega) (p₁ := (r.m2Wy d).2) hwY hwp
    have hfuse : x.fuse [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩, ⟨k₂, some false, p₂⟩] =
        [⟨2 * r.keyBound + 1, some false, (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1⟩] :=
      NormStep.fuse_merge_near _ _ _ _ _ _ _ _ (by omega)
    have hnmx : nm' = normNaming [x] N := by rw [hnm', Record.m2Naming_eq, h]
    have hmerged : (⟨2 * r.keyBound + 1, some false, (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1⟩ :
        RItem).legs ws' nm' = [ys.reverse, g₀.legs r.program nm].flatten := by
      rw [hfuse] at hG
      have e2 : readingLegs ws' (normNaming [x] N) [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩, ⟨k₂, some false, p₂⟩] =
          (⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩ : RItem).legs ws' nm' ++
            (⟨k₂, some false, p₂⟩ : RItem).legs ws' nm' := by
        rw [hnmx]; simp [readingLegs]
      rw [readingLegs_single, e2, ← hnmx] at hG
      rw [hG, hK0 hps, ← hg₀, R.old_item hu hI hD yf ys hf hra hg₀E (hIK g₀ hg₀E)]
      simp
    have e1 : (E.map relab).take na ++ moved ++ [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] ++ (E.map relab).drop na =
        ((E.map relab).take na ++ moved) ++ [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩, ⟨k₂, some false, p₂⟩] ++
          R' := by
      rw [← List.map_drop, hR']; simp
    rw [h, e1]
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
    rw [x.fuse_app, x.fuse_app, NormStep.fuse_keeps hA, NormStep.fuse_keeps hB, hfuse]
    have hRest : LegBlocks ws' nm' R' (rest.map (RItem.legs r.program nm)) := by
      rw [← hrest]; exact hold _ fun a ha => List.mem_of_mem_drop (hd₀ ▸ List.mem_cons_of_mem _ ha)
    have hb := ((hT.append hM).append (LegBlocks.single hmerged)).append hRest
    have hDd : (E.drop na).map (RItem.legs r.program nm) = g₀.legs r.program nm :: rest.map (RItem.legs r.program nm) := by
      rw [hd₀]; rfl
    rw [hDd]
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hb
  · obtain ⟨f₀, hf₀, hra₀⟩ := R.face_of_ra hu
    exact absurd (R.ra_absorb hu hI hD hf₀ hra₀ htx).1 hne

/-- **The old legs of the moved interval are read by the items of `z` and of the stretch of `c`.** -/
theorem M2Run.zrc_legs (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) {W : List ℕ × List (List RItem) × ℕ} (hW : W ∈ r.faces)
    (hzW : r.m2z d ∈ W.1) :
    readingLegs r.program nm (faceItems W (r.m2z d) ++ (faceItems W (r.graph.R (r.graph.L (r.m2z d)))).take
      (r.stretchItems (r.graph.L (r.m2z d))).length) = r.m2OldLegs nm d := by
  have h := R.oldLegs_W hu hI hW hzW
  conv_rhs at h => rw [← List.take_append_drop (r.stretchItems (r.graph.L (r.m2z d))).length
    (faceItems W (r.graph.R (r.graph.L (r.m2z d)))), readingLegs_app_fuse (ws := r.program) (nm := nm)]
  rw [← List.append_assoc] at h
  rw [readingLegs_app_fuse]
  exact (List.append_cancel_right h).symm

/-- **Items of a face without legs are none**: every node of the program reads a nonempty string. -/
theorem nil_of_readingLegs_nil {K : RecordKit} {r : Record} (hI : RunInvCore K r) (nm : Naming)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {l : List RItem}
    (hl : ∀ a ∈ l, a ∈ r.allItems) (h : readingLegs r.program nm l = []) : l = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro a ha
  obtain ⟨t, ht, hat⟩ := List.mem_flatMap.mp (hI.itemsOfTrees a (hl a ha))
  have hb := (RTree.mem_ritems t (hI.treesBelow t ht) a hat).2
  have hne := hI.wordsNonempty a.node hb
  have : a.legs r.program nm = [] := by
    unfold readingLegs at h
    exact List.flatMap_eq_nil_iff.mp h a ha
  unfold RItem.legs names at this
  simp only [List.map_eq_nil_iff, List.range_eq_nil, List.length_eq_zero_iff] at this
  exact hne this

/-- **The items of the entry of `L b` after the contraction, `L b` other than `ra`**: its old items and those of the
rest of the entry of `rc` read their old legs, the far side of the new crossing (merged with the far side of the
crossing at the root of the first neighbour, when there is one) the old legs of `z` and of the stretch of `c`. -/
theorem M2Run.items_Lb (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) (hnd : r.m2Tx d ≠ .equality .nil ∨ intervalPieces (r.m2Fz d) = [])
    {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) (hLb : r.graph.L (r.graph.R (r.m2z d)) ∈ f.1)
    (hne : r.graph.L (r.graph.R (r.m2z d)) ≠ r.m2Ra d)
    (hYo : intervalPieces (r.m2Fz d) ≠ [] →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length)
    (hps0 : intervalPieces (r.m2Fz d) = [] → r.m2OldLegs nm d = []) :
    LegBlocks (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d f (r.graph.L (r.graph.R (r.m2z d))))
      ((faceItems f (r.graph.L (r.graph.R (r.m2z d))) ++ faceItems f (r.m2z d) ++
        faceItems f (r.graph.R (r.graph.L (r.m2z d)))).map (RItem.legs r.program nm)) := by
  set E := faceItems f (r.graph.L (r.graph.R (r.m2z d))) with hE
  set Ez := faceItems f (r.m2z d) with hEz
  set Erc := faceItems f (r.graph.R (r.graph.L (r.m2z d))) with hErc
  set nc := (r.stretchItems (r.graph.L (r.m2z d))).length with hnc
  set relab := relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) with hrelab
  set N := m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys with hN
  set ws' := (r.m2Nf d).2.1.1 with hws'
  set nm' := r.m2Naming nm d yf ys with hnm'
  have hk : r.graph.m2Keep (r.m2z d) (r.graph.L (r.graph.R (r.m2z d))) = true := R.Lb_keep
  have hzW := (R.zFace_Lb hu hI hf hLb).1
  have hrc : r.graph.R (r.graph.L (r.m2z d)) ∈ f.1 := (R.zFace_Lb hu hI hf hLb).2
  obtain ⟨hrcra, hrcLb⟩ := R.rc_ne hu
  have hIK : ∀ it ∈ E, it.key ∉ intervalKeys (r.m2Interval (r.m2z d)) :=
    fun it hit => ((M2IntervalItemsAt hu hI hD R hf).1 _ hLb hk it hit).1
  have hIKc : ∀ it ∈ Erc.drop nc, it.key ∉ intervalKeys (r.m2Interval (r.m2z d)) :=
    fun it hit => ((M2IntervalItemsAt hu hI hD R hf).2 hrc it hit).1
  have hE' : ∀ l : List RItem, (∀ a ∈ l, a ∈ E) → LegBlocks ws' nm' (l.map relab) (l.map (RItem.legs r.program nm)) :=
    fun l hl => LegBlocks.pointwise fun a ha => R.old_item hu hI hD yf ys hf hLb (hl a ha) (hIK a (hl a ha))
  have hRc : LegBlocks ws' nm' ((Erc.map relab).drop nc) ((Erc.drop nc).map (RItem.legs r.program nm)) := by
    rw [← List.map_drop]
    exact LegBlocks.pointwise fun a ha => R.old_item hu hI hD yf ys hf hrc (List.mem_of_mem_drop ha) (hIKc a ha)
  have hZ := R.zrc_legs hu hI hf hzW
  have hK0 : intervalPieces (r.m2Fz d) ≠ [] →
      (⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩ : RItem).legs ws' nm' = r.m2OldLegs nm d := by
    intro hps
    rw [hnm', R.item_naming hu hI yf ys (by simp)]
    have := readingLegs_K₀_far ws' nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys _ (hYo hps)
    simpa [readingLegs_single] using this
  have hblock : ((Ez ++ Erc.take nc).map (RItem.legs r.program nm)).flatten = r.m2OldLegs nm d := by
    rw [← hZ]; unfold readingLegs; rw [List.flatMap_def]
  have holds : (E ++ Ez ++ Erc).map (RItem.legs r.program nm) =
      E.map (RItem.legs r.program nm) ++ (Ez ++ Erc.take nc).map (RItem.legs r.program nm) ++
        (Erc.drop nc).map (RItem.legs r.program nm) := by
    conv_lhs => rw [← List.take_append_drop nc Erc]
    simp [List.append_assoc]
  have hkeyE : ∀ it ∈ E.map relab, it.key < 2 * r.keyBound := by
    intro it hit
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    exact relabel_key_lt (faceItems_key_lt hf ha)
  have hkeyC : ∀ it ∈ (Erc.map relab).drop nc, it.key < 2 * r.keyBound := by
    intro it hit
    rw [← List.map_drop] at hit
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    exact relabel_key_lt (faceItems_key_lt hf (List.mem_of_mem_drop ha))
  rw [holds]
  unfold Record.m2FaceE
  rw [m2Entry_Lb _ _ _ _ _ _ _ _ _ hne]
  simp only [← hrelab, ← hE, ← hErc, ← hnc]
  rcases R.m2St_cases hu hI with ⟨hps, h⟩ | ⟨hps2, htx, -⟩ | ⟨hps, -, h | ⟨k₂, p₂, inv₂, c₂, htx, h⟩ | ⟨kr, k, z, dd, htx, h⟩⟩
  · -- no piece: no old legs, hence no items of `z` nor of the stretch of `c`
    rw [h]
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
    rw [fuse_stub_far _ _ _ _ _ _ (NormStep.keeps_stub fun it hit _ => by have := hkeyE it hit; omega)
      (NormStep.keeps_stub fun it hit _ => by have := hkeyC it hit; omega)]
    have hnil : Ez ++ Erc.take nc = [] := by
      have hnd : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
      refine nil_of_readingLegs_nil hI nm hf (fun a ha => ?_) (by rw [hZ]; exact hps0 hps)
      rcases List.mem_append.mp ha with ha | ha
      · exact mem_allItems hf hzW hnd (hI.facesNodup.2.2 f hf) ha
      · exact mem_allItems hf hrc hnd (hI.facesNodup.2.2 f hf) (List.mem_of_mem_take ha)
    rw [hnil]
    have hb := (hE' E fun _ h => h).append hRc
    simpa using hb
  · exact hnd.elim (fun h' => absurd htx h') (fun h' => absurd h' hps2)
  · rw [h]
    simp only [fuseSteps, List.foldl_nil]
    have hb := ((hE' E fun _ h => h).append (LegBlocks.single (y := ⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩)
      (o := (Ez ++ Erc.take nc).map (RItem.legs r.program nm)) (by rw [hblock, hK0 hps]))).append hRc
    simpa only [List.append_assoc, List.singleton_append] using hb
  · obtain ⟨M, hM⟩ := R.Lb_last hu hI hD hf hLb htx
    obtain ⟨D0, D1, hDs, hD0, hD1⟩ := List.map_eq_append_iff.mp hM
    obtain ⟨g₁, rest, hg₁d, hg₁, hrest⟩ := List.map_eq_cons_iff.mp hD1
    have hrest0 : rest = [] := List.map_eq_nil_iff.mp hrest
    subst hrest0
    have hk₂ : k₂ < 2 * r.keyBound := m2Tx_keys_lt hI (by rw [htx]; simp [RTree.keys])
    have ex := R.merge_excl hu hI hD htx
    have hEnd : E.Nodup := faceItems_nodup hI hf hLb
    have hEsplit : E = E.take (r.stretchItems (r.graph.R (r.graph.L (r.graph.R (r.m2z d))))).length ++ D0 ++ [g₁] := by
      rw [List.append_assoc, ← hg₁d, ← hDs, List.take_append_drop]
    have hg₁E : g₁ ∈ E := by rw [hEsplit]; simp
    set x := NormStep.merge (2 * r.keyBound + 1) (2 * r.keyBound) k₂
        (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length (crossWord (r.m2Wy d).1 p₂ inv₂).length
        (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1 with hx
    have hA : x.Keeps ((E.take (r.stretchItems (r.graph.R (r.graph.L (r.graph.R (r.m2z d))))).length ++ D0).map relab) := by
      refine NormStep.keeps_merge fun it hit hs => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
      have haE : a ∈ E := by rw [hEsplit]; exact List.mem_append_left _ ha
      have hkey : (relab a).key < 2 * r.keyBound := relabel_key_lt (faceItems_key_lt hf haE)
      refine ⟨by omega, fun hk2 => ?_⟩
      have hag : a ≠ g₁ := by
        have hnd := hEnd
        rw [hEsplit] at hnd
        intro e
        rw [e] at ha
        exact (List.nodup_append.mp hnd).2.2 _ ha _ List.mem_cons_self rfl
      rcases hside : (relab a).side with _ | s
      · rw [hside] at hs; simp at hs
      · cases s
        · exact (ex f hf _ hLb a haE).1 hne (Prod.ext hk2 hside)
        · exact relabel_ks_ne hI _ hf hf hLb hLb hg₁E haE (fun _ => hag) (by rw [hg₁]; exact Prod.ext hk2 hside)
    have hB : x.Keeps ((Erc.map relab).drop nc) := by
      refine NormStep.keeps_merge fun it hit hs => ⟨by have := hkeyC it hit; omega, fun hk2 => ?_⟩
      rw [← List.map_drop] at hit
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
      have haE := List.mem_of_mem_drop ha
      rcases hside : (relab a).side with _ | s
      · rw [hside] at hs; simp at hs
      · cases s
        · exact (ex f hf _ hrc a haE).1 hrcra (Prod.ext hk2 hside)
        · exact (ex f hf _ hrc a haE).2 hrcLb (Prod.ext hk2 hside)
    have hLg := R.m2St_legs hu hI hps N _ (by rw [h]; exact List.mem_cons_self)
    rw [h] at hLg
    obtain ⟨hwY, hwp⟩ := R.merge_words hu hI hD hps htx
    have hG := readingLegs_group_merge_far ws' _ hLg (by omega) (p₁ := (r.m2Wy d).2) hwY hwp
    have hfuse : x.fuse [⟨k₂, some true, p₂⟩, ⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] =
        [⟨2 * r.keyBound + 1, some true, (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1⟩] :=
      NormStep.fuse_merge_far _ _ _ _ _ _ _ _ (by omega)
    have hnmx : nm' = normNaming [x] N := by rw [hnm', Record.m2Naming_eq, h]
    have hmerged : (⟨2 * r.keyBound + 1, some true, (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1⟩ :
        RItem).legs ws' nm' = (g₁.legs r.program nm :: (Ez ++ Erc.take nc).map (RItem.legs r.program nm)).flatten := by
      rw [hfuse] at hG
      have e2 : readingLegs ws' (normNaming [x] N) [⟨k₂, some true, p₂⟩, ⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] =
          (⟨k₂, some true, p₂⟩ : RItem).legs ws' nm' ++
            (⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩ : RItem).legs ws' nm' := by
        rw [hnmx]; simp [readingLegs]
      rw [readingLegs_single, e2, ← hnmx] at hG
      rw [hG, hK0 hps, ← hg₁, R.old_item hu hI hD yf ys hf hLb hg₁E (hIK g₁ hg₁E), List.flatten_cons, hblock]
    have e1 : E.map relab ++ [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++ (Erc.map relab).drop nc =
        (E.take (r.stretchItems (r.graph.R (r.graph.L (r.graph.R (r.m2z d))))).length ++ D0).map relab ++
          [⟨k₂, some true, p₂⟩, ⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++ (Erc.map relab).drop nc := by
      conv_lhs => rw [hEsplit]
      rw [List.map_append, List.map_append, List.map_singleton, show relab g₁ = _ from hg₁]
      simp
    rw [h, e1]
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
    rw [x.fuse_app, x.fuse_app, NormStep.fuse_keeps hA, NormStep.fuse_keeps hB, hfuse]
    have hb := ((hE' _ fun a ha => by rw [hEsplit]; exact List.mem_append_left _ ha).append
      (LegBlocks.single hmerged)).append hRc
    have hEm : E.map (RItem.legs r.program nm) =
        (E.take (r.stretchItems (r.graph.R (r.graph.L (r.graph.R (r.m2z d))))).length ++ D0).map
          (RItem.legs r.program nm) ++ [g₁.legs r.program nm] := by
      conv_lhs => rw [hEsplit]
      simp
    rw [hEm]
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hb
  · obtain ⟨f₀, hf₀, hra₀⟩ := R.face_of_ra hu
    exact absurd (R.ra_absorb hu hI hD hf₀ hra₀ htx).1.symm hne

open Classical in
/-- **The items of the entry of `ra = L b` after the contraction**: the items of the stretch of `a`, then those of the
moved interval, the near side of the new crossing (reading the strip legs reversed), the rest of the old entry, the far
side of the new crossing (reading the old legs of `z` and of the stretch of `c`) and the rest of the entry of `rc`,
merged or absorbed with the crossing or readout leaf at the root of the first neighbour when there is one. -/
theorem M2Run.items_raLb (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) (hnd : r.m2Tx d ≠ .equality .nil ∨ intervalPieces (r.m2Fz d) = [])
    {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1) (heq : r.m2Ra d = r.graph.L (r.graph.R (r.m2z d)))
    (hYs : intervalPieces (r.m2Fz d) ≠ [] → ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = ys.length)
    (hYo : intervalPieces (r.m2Fz d) ≠ [] →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length)
    (hps0 : intervalPieces (r.m2Fz d) = [] → r.m2OldLegs nm d = []) :
    LegBlocks (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d f (r.m2Ra d))
      (((faceItems f (r.m2Ra d)).take (r.stretchItems (r.graph.R (r.m2Ra d))).length).map (RItem.legs r.program nm) ++
        (intervalItems (r.m2Fz d)).map (RItem.legs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys)) ++
        (if intervalPieces (r.m2Fz d) = [] then [] else [ys.reverse]) ++
        ((faceItems f (r.m2Ra d)).drop (r.stretchItems (r.graph.R (r.m2Ra d))).length ++ faceItems f (r.m2z d) ++
          faceItems f (r.graph.R (r.graph.L (r.m2z d)))).map (RItem.legs r.program nm)) := by
  set E := faceItems f (r.m2Ra d) with hE
  set Ez := faceItems f (r.m2z d) with hEz
  set Erc := faceItems f (r.graph.R (r.graph.L (r.m2z d))) with hErc
  set na := (r.stretchItems (r.graph.R (r.m2Ra d))).length with hna
  set nc := (r.stretchItems (r.graph.L (r.m2z d))).length with hnc
  set relab := relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) with hrelab
  set N := m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys with hN
  set ws' := (r.m2Nf d).2.1.1 with hws'
  set nm' := r.m2Naming nm d yf ys with hnm'
  set moved := intervalItems (r.m2Fz d) with hmoved
  have hk : r.graph.m2Keep (r.m2z d) (r.m2Ra d) = true := R.ra_keep hu
  have hzW := (R.zFace_Lb hu hI hf (heq ▸ hra)).1
  have hrc : r.graph.R (r.graph.L (r.m2z d)) ∈ f.1 := (R.zFace_Lb hu hI hf (heq ▸ hra)).2
  obtain ⟨hrcra, hrcLb⟩ := R.rc_ne hu
  have hIK : ∀ it ∈ E, it.key ∉ intervalKeys (r.m2Interval (r.m2z d)) :=
    fun it hit => ((M2IntervalItemsAt hu hI hD R hf).1 _ hra hk it hit).1
  have hIKc : ∀ it ∈ Erc.drop nc, it.key ∉ intervalKeys (r.m2Interval (r.m2z d)) :=
    fun it hit => ((M2IntervalItemsAt hu hI hD R hf).2 hrc it hit).1
  have hold : ∀ l : List RItem, (∀ a ∈ l, a ∈ E) →
      LegBlocks ws' nm' (l.map relab) (l.map (RItem.legs r.program nm)) := fun l hl =>
    LegBlocks.pointwise fun a ha => R.old_item hu hI hD yf ys hf hra (hl a ha) (hIK a (hl a ha))
  have hT : LegBlocks ws' nm' ((E.map relab).take na) ((E.take na).map (RItem.legs r.program nm)) := by
    rw [← List.map_take]; exact hold _ fun a ha => List.mem_of_mem_take ha
  have hDr : LegBlocks ws' nm' ((E.map relab).drop na) ((E.drop na).map (RItem.legs r.program nm)) := by
    rw [← List.map_drop]; exact hold _ fun a ha => List.mem_of_mem_drop ha
  have hRc : LegBlocks ws' nm' ((Erc.map relab).drop nc) ((Erc.drop nc).map (RItem.legs r.program nm)) := by
    rw [← List.map_drop]
    exact LegBlocks.pointwise fun a ha => R.old_item hu hI hD yf ys hf hrc (List.mem_of_mem_drop ha) (hIKc a ha)
  have hMv : LegBlocks ws' nm' moved (moved.map (RItem.legs ws' nm')) := LegBlocks.ident moved
  have hZ := R.zrc_legs hu hI hf hzW
  have hblock : ((Ez ++ Erc.take nc).map (RItem.legs r.program nm)).flatten = r.m2OldLegs nm d := by
    rw [← hZ]; unfold readingLegs; rw [List.flatMap_def]
  have hK0 : intervalPieces (r.m2Fz d) ≠ [] →
      (⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩ : RItem).legs ws' nm' = ys.reverse := by
    intro hps
    rw [hnm', R.item_naming hu hI yf ys (by simp)]
    have := readingLegs_K₀_near ws' nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys _ (hYs hps)
    simpa [readingLegs_single] using this
  have hK1 : intervalPieces (r.m2Fz d) ≠ [] →
      (⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩ : RItem).legs ws' nm' = r.m2OldLegs nm d := by
    intro hps
    rw [hnm', R.item_naming hu hI yf ys (by simp)]
    have := readingLegs_K₀_far ws' nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys _ (hYo hps)
    simpa [readingLegs_single] using this
  have holds : (E.drop na ++ Ez ++ Erc).map (RItem.legs r.program nm) =
      (E.drop na).map (RItem.legs r.program nm) ++ (Ez ++ Erc.take nc).map (RItem.legs r.program nm) ++
        (Erc.drop nc).map (RItem.legs r.program nm) := by
    conv_lhs => rw [← List.take_append_drop nc Erc]
    simp [List.append_assoc]
  have hkeyE : ∀ it ∈ E.map relab, it.key < 2 * r.keyBound := by
    intro it hit
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    exact relabel_key_lt (faceItems_key_lt hf ha)
  have hkeyC : ∀ it ∈ (Erc.map relab).drop nc, it.key < 2 * r.keyBound := by
    intro it hit
    rw [← List.map_drop] at hit
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    exact relabel_key_lt (faceItems_key_lt hf (List.mem_of_mem_drop ha))
  have hkeyM : ∀ it ∈ moved, it.key < r.keyBound := fun it hit => (R.moved_keys hu it hit).2
  have hkA : ∀ it ∈ (E.map relab).take na ++ moved, it.key < 2 * r.keyBound := by
    intro it hit
    rcases List.mem_append.mp hit with hit | hit
    · exact hkeyE it (List.mem_of_mem_take hit)
    · have := hkeyM it hit; omega
  have hkD : ∀ it ∈ (E.map relab).drop na, it.key < 2 * r.keyBound :=
    fun it hit => hkeyE it (List.mem_of_mem_drop hit)
  have hn : na ≤ (E.map relab).length := by
    rw [List.length_map]
    exact (entry_starts hI.entriesStart hf hra ((List.nodup_flatMap.mp hI.facesNodup.1).1 f hf)
      (hI.facesNodup.2.2 f hf)).length_le
  rw [holds]
  unfold Record.m2FaceE
  have hLbE : faceItems f (r.graph.L (r.graph.R (r.m2z d))) = E := by rw [hE, heq]
  rw [m2Entry_raLb _ _ _ _ _ _ _ _ _ heq (by rw [hLbE]; exact hn), hLbE]
  simp only [← hrelab, ← hE, ← hErc, ← hna, ← hnc, ← hmoved]
  rcases R.m2St_cases hu hI with ⟨hps, h⟩ | ⟨hps2, htx, -⟩ | ⟨hps, -, h | ⟨k₂, p₂, inv₂, c₂, htx, h⟩ | ⟨kr, k, z, dd, htx, h⟩⟩
  · rw [h, if_pos hps]
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
    rw [fuse_stub_both _ _ _ _ _ _ _ (NormStep.keeps_stub fun it hit _ => by have := hkA it hit; omega)
      (NormStep.keeps_stub fun it hit _ => by have := hkD it hit; omega)
      (NormStep.keeps_stub fun it hit _ => by have := hkeyC it hit; omega)]
    have hnil : Ez ++ Erc.take nc = [] := by
      have hnd : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
      refine nil_of_readingLegs_nil hI nm hf (fun a ha => ?_) (by rw [hZ]; exact hps0 hps)
      rcases List.mem_append.mp ha with ha | ha
      · exact mem_allItems hf hzW hnd (hI.facesNodup.2.2 f hf) ha
      · exact mem_allItems hf hrc hnd (hI.facesNodup.2.2 f hf) (List.mem_of_mem_take ha)
    rw [hnil]
    have hb := ((hT.append hMv).append hDr).append hRc
    simpa only [List.append_nil, List.append_assoc, List.map_nil] using hb
  · exact hnd.elim (fun h' => absurd htx h') (fun h' => absurd h' hps2)
  · rw [h, if_neg hps]
    simp only [fuseSteps, List.foldl_nil]
    have hb := ((((hT.append hMv).append (LegBlocks.single (y := ⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩)
      (o := [ys.reverse]) (by simp [hK0 hps]))).append hDr).append
      (LegBlocks.single (y := ⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩)
        (o := (Ez ++ Erc.take nc).map (RItem.legs r.program nm)) (by rw [hblock, hK1 hps]))).append hRc
    simpa only [List.append_assoc, List.singleton_append, List.cons_append] using hb
  · rw [if_neg hps]
    obtain ⟨R', hR'⟩ := R.ra_head hu hI hD hf hra htx
    obtain ⟨M, hM⟩ := R.Lb_last hu hI hD hf (heq ▸ hra : r.graph.L (r.graph.R (r.m2z d)) ∈ f.1) htx
    rw [← heq] at hM
    obtain ⟨g₀, D', hd₀, hg₀, hD'⟩ := List.map_eq_cons_iff.mp hR'
    obtain ⟨D0, D1, hDs, hD0, hD1⟩ := List.map_eq_append_iff.mp hM
    obtain ⟨g₁, rest, hg₁d, hg₁, hrest⟩ := List.map_eq_cons_iff.mp hD1
    have hrest0 : rest = [] := List.map_eq_nil_iff.mp hrest
    subst hrest0
    have hEnd : E.Nodup := faceItems_nodup hI hf hra
    have hDnd : (E.drop na).Nodup := (List.drop_sublist na E).nodup hEnd
    obtain ⟨Dm, hDm⟩ : ∃ Dm, E.drop na = g₀ :: (Dm ++ [g₁]) := by
      rcases D0 with _ | ⟨g, Dm⟩
      · exfalso
        rw [hd₀, hg₁d] at hDs
        simp only [List.nil_append, List.cons.injEq] at hDs
        have := congrArg RItem.side (hg₀.symm.trans ((congrArg relab hDs.1).trans hg₁))
        simp at this
      · refine ⟨Dm, ?_⟩
        rw [hd₀, hg₁d] at hDs
        simp only [List.cons_append, List.cons.injEq] at hDs
        rw [hd₀, hDs.2, hDs.1, ← hg₁d]
    have hg₀E : g₀ ∈ E := List.mem_of_mem_drop (by rw [hDm]; exact List.mem_cons_self)
    have hg₁E : g₁ ∈ E := List.mem_of_mem_drop (by rw [hDm]; simp)
    have hk₂ : k₂ < 2 * r.keyBound := m2Tx_keys_lt hI (by rw [htx]; simp [RTree.keys])
    have hk₂IK : k₂ ∉ r.m2IK d := R.m2Tx_keys_not_IK hu hI k₂ (by rw [htx]; simp [RTree.keys])
    have ex := R.merge_excl hu hI hD htx
    have hDnd' := hDnd
    rw [hDm] at hDnd'
    set x := NormStep.merge (2 * r.keyBound + 1) (2 * r.keyBound) k₂
        (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length (crossWord (r.m2Wy d).1 p₂ inv₂).length
        (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1 with hx
    have hA : x.Keeps ((E.map relab).take na ++ moved) := by
      refine NormStep.keeps_merge fun it hit hs => ⟨by have := hkA it hit; omega, fun hk2 => ?_⟩
      rcases List.mem_append.mp hit with hit | hit
      · rw [← List.map_take] at hit
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
        have hne : ∀ g ∈ E.drop na, a ≠ g := fun g hg e => List.disjoint_take_drop hEnd (le_refl na) ha (e ▸ hg)
        rcases hside : (relab a).side with _ | s
        · rw [hside] at hs; simp at hs
        · cases s
          · exact relabel_ks_ne hI _ hf hf hra hra hg₀E (List.mem_of_mem_take ha)
              (fun _ => hne g₀ (by rw [hDm]; exact List.mem_cons_self)) (by rw [hg₀]; exact Prod.ext hk2 hside)
          · exact relabel_ks_ne hI _ hf hf hra hra hg₁E (List.mem_of_mem_take ha)
              (fun _ => hne g₁ (by rw [hDm]; simp)) (by rw [hg₁]; exact Prod.ext hk2 hside)
      · exact hk₂IK (hk2 ▸ (R.moved_keys hu it hit).1)
    have hM' : x.Keeps (Dm.map relab) := by
      refine NormStep.keeps_merge fun it hit hs => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
      have haE : a ∈ E := List.mem_of_mem_drop (by rw [hDm]; simp [ha])
      have hkey : (relab a).key < 2 * r.keyBound := relabel_key_lt (faceItems_key_lt hf haE)
      refine ⟨by omega, fun hk2 => ?_⟩
      have h0 : a ≠ g₀ := fun e => (List.nodup_cons.mp hDnd').1 (by rw [← e]; simp [ha])
      have h1 : a ≠ g₁ := by
        have := (List.nodup_cons.mp hDnd').2
        exact fun e => (List.nodup_append.mp this).2.2 _ ha _ List.mem_cons_self e
      rcases hside : (relab a).side with _ | s
      · rw [hside] at hs; simp at hs
      · cases s
        · exact relabel_ks_ne hI _ hf hf hra hra hg₀E haE (fun _ => h0) (by rw [hg₀]; exact Prod.ext hk2 hside)
        · exact relabel_ks_ne hI _ hf hf hra hra hg₁E haE (fun _ => h1)
            (by rw [hg₁]; exact Prod.ext hk2 hside)
    have hB : x.Keeps ((Erc.map relab).drop nc) := by
      refine NormStep.keeps_merge fun it hit hs => ⟨by have := hkeyC it hit; omega, fun hk2 => ?_⟩
      rw [← List.map_drop] at hit
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
      have haE := List.mem_of_mem_drop ha
      rcases hside : (relab a).side with _ | s
      · rw [hside] at hs; simp at hs
      · cases s
        · exact (ex f hf _ hrc a haE).1 hrcra (Prod.ext hk2 hside)
        · exact (ex f hf _ hrc a haE).2 hrcLb (Prod.ext hk2 hside)
    have hLg := R.m2St_legs hu hI hps N _ (by rw [h]; exact List.mem_cons_self)
    rw [h] at hLg
    obtain ⟨hwY, hwp⟩ := R.merge_words hu hI hD hps htx
    have hG := readingLegs_group_merge_near ws' _ hLg (by omega) (p₁ := (r.m2Wy d).2) hwY hwp
    have hG' := readingLegs_group_merge_far ws' _ hLg (by omega) (p₁ := (r.m2Wy d).2) hwY hwp
    have hfuse : x.fuse [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩, ⟨k₂, some false, p₂⟩] =
        [⟨2 * r.keyBound + 1, some false, (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1⟩] :=
      NormStep.fuse_merge_near _ _ _ _ _ _ _ _ (by omega)
    have hfuse' : x.fuse [⟨k₂, some true, p₂⟩, ⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] =
        [⟨2 * r.keyBound + 1, some true, (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1⟩] :=
      NormStep.fuse_merge_far _ _ _ _ _ _ _ _ (by omega)
    have hnmx : nm' = normNaming [x] N := by rw [hnm', Record.m2Naming_eq, h]
    have hmn : (⟨2 * r.keyBound + 1, some false, (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1⟩ :
        RItem).legs ws' nm' = [ys.reverse, g₀.legs r.program nm].flatten := by
      rw [hfuse] at hG
      have e2 : readingLegs ws' (normNaming [x] N) [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩, ⟨k₂, some false, p₂⟩] =
          (⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩ : RItem).legs ws' nm' ++
            (⟨k₂, some false, p₂⟩ : RItem).legs ws' nm' := by
        rw [hnmx]; simp [readingLegs]
      rw [readingLegs_single, e2, ← hnmx] at hG
      rw [hG, hK0 hps, ← hg₀, R.old_item hu hI hD yf ys hf hra hg₀E (hIK g₀ hg₀E)]
      simp
    have hmf : (⟨2 * r.keyBound + 1, some true, (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1⟩ :
        RItem).legs ws' nm' = (g₁.legs r.program nm :: (Ez ++ Erc.take nc).map (RItem.legs r.program nm)).flatten := by
      rw [hfuse'] at hG'
      have e2 : readingLegs ws' (normNaming [x] N) [⟨k₂, some true, p₂⟩, ⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] =
          (⟨k₂, some true, p₂⟩ : RItem).legs ws' nm' ++
            (⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩ : RItem).legs ws' nm' := by
        rw [hnmx]; simp [readingLegs]
      rw [readingLegs_single, e2, ← hnmx] at hG'
      rw [hG', hK1 hps, ← hg₁, R.old_item hu hI hD yf ys hf hra hg₁E (hIK g₁ hg₁E), List.flatten_cons, hblock]
    have e1 : (E.map relab).take na ++ moved ++ [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] ++
        ((E.map relab).drop na ++ [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++ (Erc.map relab).drop nc) =
        ((E.map relab).take na ++ moved) ++ [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩, ⟨k₂, some false, p₂⟩] ++
          Dm.map relab ++ [⟨k₂, some true, p₂⟩, ⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++
            (Erc.map relab).drop nc := by
      rw [← List.map_drop, hDm, List.map_cons, List.map_append, List.map_singleton, show relab g₀ = _ from hg₀,
        show relab g₁ = _ from hg₁]
      simp
    rw [h, e1]
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
    rw [x.fuse_app, x.fuse_app, x.fuse_app, x.fuse_app, NormStep.fuse_keeps hA, NormStep.fuse_keeps hM',
      NormStep.fuse_keeps hB, hfuse, hfuse']
    have hDmB : LegBlocks ws' nm' (Dm.map relab) (Dm.map (RItem.legs r.program nm)) :=
      hold _ fun a ha => List.mem_of_mem_drop (by rw [hDm]; simp [ha])
    have hb := ((((hT.append hMv).append (LegBlocks.single hmn)).append hDmB).append
      (LegBlocks.single hmf)).append hRc
    have hDd : (E.drop na).map (RItem.legs r.program nm) =
        g₀.legs r.program nm :: (Dm.map (RItem.legs r.program nm) ++ [g₁.legs r.program nm]) := by
      rw [hDm]; simp
    rw [hDd]
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hb
  · rw [if_neg hps]
    obtain ⟨-, hR'⟩ := R.ra_absorb hu hI hD hf hra htx
    obtain ⟨g₀, D', hd₀, hg₀, hD'⟩ := List.map_eq_cons_iff.mp hR'
    have hD'0 : D' = [] := List.map_eq_nil_iff.mp hD'
    subst hD'0
    have hEnd : E.Nodup := faceItems_nodup hI hf hra
    have hg₀E : g₀ ∈ E := List.mem_of_mem_drop (by rw [hd₀]; exact List.mem_cons_self)
    have hkr : kr ∉ r.m2IK d := R.m2Tx_keys_not_IK hu hI kr (by rw [htx]; simp [RTree.keys])
    have exa := R.absorb_excl hu hI hD htx
    set x := NormStep.absorb (2 * r.keyBound + 1) (2 * r.keyBound) kr
        (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length ((r.m2Wy d).1.word z).length
        ((r.m2Wy d).1.length + 2) with hx
    have hA : x.Keeps ((E.map relab).take na ++ moved) := by
      refine NormStep.keeps_absorb fun it hit => ⟨fun _ => by have := hkA it hit; omega, fun hs hk2 => ?_⟩
      rcases List.mem_append.mp hit with hit | hit
      · rw [← List.map_take] at hit
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
        have hne : a ≠ g₀ := fun e => List.disjoint_take_drop hEnd (le_refl na) ha (e ▸ hd₀ ▸ List.mem_cons_self)
        exact relabel_ks_ne hI _ hf hf hra hra hg₀E (List.mem_of_mem_take ha) (fun _ => hne)
          (by rw [hg₀]; exact Prod.ext hk2 hs)
      · exact hkr (hk2 ▸ (R.moved_keys hu it hit).1)
    have hB : x.Keeps ((Erc.map relab).drop nc) := by
      refine NormStep.keeps_absorb fun it hit => ⟨fun _ => by have := hkeyC it hit; omega, fun hs hk2 => ?_⟩
      rw [← List.map_drop] at hit
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
      exact exa f hf _ hrc a (List.mem_of_mem_drop ha) hrcra (Prod.ext hk2 hs)
    have hLg := R.m2St_legs hu hI hps N _ (by rw [h]; exact List.mem_cons_self)
    rw [h] at hLg
    obtain ⟨hwY, hwz⟩ := R.absorb_words hu hI hps htx
    have hkrB : kr < 2 * r.keyBound := m2Tx_keys_lt hI (by rw [htx]; simp [RTree.keys])
    have hG := readingLegs_group_absorb ws' _ hLg (by omega) (p := (r.m2Wy d).2) (p' := (r.m2Wy d).2) hwY hwY hwz
    have hfuse : x.fuse [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩, ⟨kr, none, z⟩,
        ⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] = [⟨2 * r.keyBound + 1, none, (r.m2Wy d).1.length + 2⟩] :=
      NormStep.fuse_absorb _ _ _ _ _ _ _ _ (by omega)
    have hnmx : nm' = normNaming [x] N := by rw [hnm', Record.m2Naming_eq, h]
    have hnew : (⟨2 * r.keyBound + 1, none, (r.m2Wy d).1.length + 2⟩ : RItem).legs ws' nm' =
        (ys.reverse :: g₀.legs r.program nm :: (Ez ++ Erc.take nc).map (RItem.legs r.program nm)).flatten := by
      rw [hfuse] at hG
      have e2 : readingLegs ws' (normNaming [x] N) [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩, ⟨kr, none, z⟩,
          ⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] =
          (⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩ : RItem).legs ws' nm' ++
            (⟨kr, none, z⟩ : RItem).legs ws' nm' ++ (⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩ : RItem).legs ws' nm' := by
        rw [hnmx]; simp [readingLegs]
      rw [readingLegs_single, e2, ← hnmx] at hG
      rw [hG, hK0 hps, hK1 hps, ← hg₀, R.old_item hu hI hD yf ys hf hra hg₀E (hIK g₀ hg₀E), List.flatten_cons,
        List.flatten_cons, hblock, List.append_assoc]
    have e1 : (E.map relab).take na ++ moved ++ [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] ++
        ((E.map relab).drop na ++ [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++ (Erc.map relab).drop nc) =
        ((E.map relab).take na ++ moved) ++
          [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩, ⟨kr, none, z⟩, ⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++
            (Erc.map relab).drop nc := by
      rw [← List.map_drop, hd₀, List.map_singleton, show relab g₀ = _ from hg₀]
      simp
    rw [h, e1]
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
    rw [x.fuse_app, x.fuse_app, NormStep.fuse_keeps hA, NormStep.fuse_keeps hB, hfuse]
    have hb := ((hT.append hMv).append (LegBlocks.single hnew)).append hRc
    have hDd : (E.drop na).map (RItem.legs r.program nm) = [g₀.legs r.program nm] := by rw [hd₀]; rfl
    rw [hDd]
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hb

/-- **The items of the entry of `ra` after the contraction at a first neighbour that is a leg ending nowhere**: the
items of the stretch of `a`, those of the moved interval and the rest of the entry of `rc`, both sides of the new
crossing removed. -/
theorem M2Run.items_dead (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) (htx : r.m2Tx d = .equality .nil)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1) :
    r.m2Ra d = r.graph.L (r.graph.R (r.m2z d)) ∧
    LegBlocks (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d f (r.m2Ra d))
      (((faceItems f (r.m2Ra d)).take (r.stretchItems (r.graph.R (r.m2Ra d))).length).map (RItem.legs r.program nm) ++
        (intervalItems (r.m2Fz d)).map (RItem.legs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys)) ++
        ((faceItems f (r.graph.R (r.graph.L (r.m2z d)))).drop (r.stretchItems (r.graph.L (r.m2z d))).length).map
          (RItem.legs r.program nm)) := by
  have heq : r.m2Ra d = r.graph.L (r.graph.R (r.m2z d)) := (R.x_deg2 hu (by rw [htx]; rfl)).2
  refine ⟨heq, ?_⟩
  set E := faceItems f (r.m2Ra d) with hE
  set Erc := faceItems f (r.graph.R (r.graph.L (r.m2z d))) with hErc
  set na := (r.stretchItems (r.graph.R (r.m2Ra d))).length with hna
  set nc := (r.stretchItems (r.graph.L (r.m2z d))).length with hnc
  set relab := relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) with hrelab
  set ws' := (r.m2Nf d).2.1.1 with hws'
  set nm' := r.m2Naming nm d yf ys with hnm'
  set moved := intervalItems (r.m2Fz d) with hmoved
  have hk : r.graph.m2Keep (r.m2z d) (r.m2Ra d) = true := R.ra_keep hu
  have hrc : r.graph.R (r.graph.L (r.m2z d)) ∈ f.1 := (R.zFace_Lb hu hI hf (heq ▸ hra)).2
  have hIK : ∀ it ∈ E, it.key ∉ intervalKeys (r.m2Interval (r.m2z d)) :=
    fun it hit => ((M2IntervalItemsAt hu hI hD R hf).1 _ hra hk it hit).1
  have hIKc : ∀ it ∈ Erc.drop nc, it.key ∉ intervalKeys (r.m2Interval (r.m2z d)) :=
    fun it hit => ((M2IntervalItemsAt hu hI hD R hf).2 hrc it hit).1
  have hT : LegBlocks ws' nm' ((E.map relab).take na) ((E.take na).map (RItem.legs r.program nm)) := by
    rw [← List.map_take]
    exact LegBlocks.pointwise fun a ha =>
      R.old_item hu hI hD yf ys hf hra (List.mem_of_mem_take ha) (hIK a (List.mem_of_mem_take ha))
  have hRc : LegBlocks ws' nm' ((Erc.map relab).drop nc) ((Erc.drop nc).map (RItem.legs r.program nm)) := by
    rw [← List.map_drop]
    exact LegBlocks.pointwise fun a ha => R.old_item hu hI hD yf ys hf hrc (List.mem_of_mem_drop ha) (hIKc a ha)
  have hMv : LegBlocks ws' nm' moved (moved.map (RItem.legs ws' nm')) := LegBlocks.ident moved
  have hD0 : (E.map relab).drop na = [] := by rw [← List.map_drop, hE, hna, R.dead_drop hu hI hD htx hf hra]; rfl
  have hkeyE : ∀ it ∈ E.map relab, it.key < 2 * r.keyBound := by
    intro it hit
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    exact relabel_key_lt (faceItems_key_lt hf ha)
  have hkeyC : ∀ it ∈ (Erc.map relab).drop nc, it.key < 2 * r.keyBound := by
    intro it hit
    rw [← List.map_drop] at hit
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    exact relabel_key_lt (faceItems_key_lt hf (List.mem_of_mem_drop ha))
  have hkeyM : ∀ it ∈ moved, it.key < r.keyBound := fun it hit => (R.moved_keys hu it hit).2
  have hkA : ∀ it ∈ (E.map relab).take na ++ moved, it.key < 2 * r.keyBound := by
    intro it hit
    rcases List.mem_append.mp hit with hit | hit
    · exact hkeyE it (List.mem_of_mem_take hit)
    · have := hkeyM it hit; omega
  have hn : na ≤ (E.map relab).length := by
    rw [List.length_map]
    exact (entry_starts hI.entriesStart hf hra ((List.nodup_flatMap.mp hI.facesNodup.1).1 f hf)
      (hI.facesNodup.2.2 f hf)).length_le
  unfold Record.m2FaceE
  have hLbE : faceItems f (r.graph.L (r.graph.R (r.m2z d))) = E := by rw [hE, heq]
  rw [m2Entry_raLb _ _ _ _ _ _ _ _ _ heq (by rw [hLbE]; exact hn), hLbE]
  simp only [← hrelab, ← hErc, ← hna, ← hnc, ← hmoved]
  rcases R.m2St_cases hu hI with ⟨hps, h⟩ | ⟨-, -, h⟩ | ⟨-, hn', -⟩
  · rw [h]
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
    rw [fuse_stub_both _ _ _ _ _ _ _ (NormStep.keeps_stub fun it hit _ => by have := hkA it hit; omega)
      (NormStep.keeps_stub fun it hit _ => by rw [hD0] at hit; simp at hit)
      (NormStep.keeps_stub fun it hit _ => by have := hkeyC it hit; omega), hD0]
    have hb := (hT.append hMv).append hRc
    simpa only [List.append_nil, List.nil_append, List.append_assoc] using hb
  · rw [h]
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
    rw [fuse_stub_both _ _ _ _ _ _ _ (NormStep.keeps_stub fun it hit _ => by have := hkA it hit; omega)
      (NormStep.keeps_stub fun it hit _ => by rw [hD0] at hit; simp at hit)
      (NormStep.keeps_stub fun it hit _ => by have := hkeyC it hit; omega), hD0]
    have hb := (hT.append hMv).append hRc
    simpa only [List.append_nil, List.nil_append, List.append_assoc] using hb
  · exfalso
    rw [htx] at hn'
    exact absurd hn'.1 (by simp [RForest.length])

end SymPlGH.Paper.Section14Record
