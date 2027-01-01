module

public import SymPlGH.Paper.Section14RecordMoveM2FacesStCases
public import SymPlGH.Paper.Section14RecordMoveM2FacesCupMatch
public import SymPlGH.Paper.Section14RecordMoveM2DenotesKeys
public import SymPlGH.Paper.Section14RecordMoveM2DenotesDarts

/-!
# The legs of the entries after the contraction, dart by dart (Lemma 14.8)

Every surviving dart of a face of the record after the contraction (`Record.m2FaceE`) reads the legs of its old entry
(`M2Run.dart_other`), except the dart `ra`, which reads the renamed legs `yf` and the strip legs `ys` reversed after the
stretch of `a`, and the dart `L b`, which reads after its old entry the old legs of the moved interval and the rest of
the entry of `rc`. The steps of the normal form keep the legs of every entry: a merged or absorbed crossing is read
where its items stand side by side (`M2Run.ra_head`, `M2Run.Lb_last`, `M2Run.ra_absorb`), and no other item is touched,
since items keep their places after re-labelling (`relabel_ks_ne`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- The naming after the contraction is that of the steps for the items, over the naming before the normal form. -/
theorem Record.m2Naming_eq (r : Record) (nm : Naming) (d : ℕ) (yf ys : List ℕ) :
    r.m2Naming nm d yf ys =
      normNaming (r.m2St d) (m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys) := by
  unfold Record.m2Naming Record.m2St Record.m2Nf m2Steps
  split <;> rfl

/-- **Steps that leave every item of a list and name no key of it** keep the list and its legs. -/
theorem readingLegs_fuseSteps_keeps (ws : WordProgram) (N : Naming) {steps : List NormStep} {l : List RItem}
    (hs : steps = [] ∨ ∃ x, steps = [x]) (hk : ∀ x ∈ steps, x.Keeps l)
    (hw : ∀ x ∈ steps, ∀ it ∈ l, x.written ≠ some it.key) :
    readingLegs ws (normNaming steps N) (fuseSteps steps l) = readingLegs ws N l := by
  rcases hs with rfl | ⟨x, rfl⟩
  · rfl
  · refine readingLegs_fuseSteps_eq ws N [x] l (Or.inr ⟨x, rfl, hw x List.mem_cons_self, ?_⟩)
    rw [NormStep.fuse_keeps (hk x List.mem_cons_self)]

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- The program after the contraction extends the program before it. -/
theorem M2Run.m2Nf_program (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) : ∃ more, (r.m2Nf d).2.1.1 = r.program ++ more := by
  obtain ⟨hthree, -, -, -⟩ := R.vertexTrees_three hu
  have hx := hthree (r.graph.m2ra (r.m2z d)) (by simp)
  have hx' := hthree (r.graph.R (r.graph.L (r.m2z d))) (by simp)
  obtain ⟨⟨m₁, h₁⟩, -, -⟩ := m2Wy_facts (d := d) hI
  obtain ⟨⟨m₂, h₂⟩, -⟩ := m2Nf_facts (d := d) hI hx hx' Kt
  exact ⟨m₁ ++ m₂, by rw [h₂, h₁, List.append_assoc]⟩

/-- The steps for the items are at most one. -/
theorem M2Run.m2St_single (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) : r.m2St d = [] ∨ ∃ x, r.m2St d = [x] := by
  rcases R.m2St_cases hu hI with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h | ⟨_, _, _, _, -, h⟩ | ⟨_, _, _, _, -, h⟩⟩ <;>
    simp [h]

/-- The step for the items writes the key `2B + 1`, or nothing. -/
theorem M2Run.m2St_written (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) : ∀ x ∈ r.m2St d, ∀ κ, x.written = some κ → κ = 2 * r.keyBound + 1 := by
  rcases R.m2St_cases hu hI with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h | ⟨_, _, _, _, -, h⟩ | ⟨_, _, _, _, -, h⟩⟩ <;>
    simp [h, NormStep.written]

/-- The trees of the moved interval are trees of the record. -/
theorem M2Run.m2Interval_mem (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st)
    {g : Bool × RTree} (hg : g ∈ r.m2Interval (r.m2z d)) : g.2 ∈ r.rtrees := by
  unfold Record.m2Interval at hg
  simp only [List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact stretchOf_mem_rtrees r _ g hg
  · split_ifs at hg
    · simp at hg
    simp only [List.mem_singleton] at hg
    subst hg
    obtain ⟨v, -, -, hmem, -⟩ := R.treeAt_spec hu R.x₀
    rw [R.hx] at hmem
    exact List.mem_append_left _ (List.mem_map_of_mem hmem)
  · exact stretchOf_mem_rtrees r _ g hg

/-- **The items of the entries of the surviving darts, re-labelled, read their old legs** under the naming before the
normal form. -/
theorem M2Run.relab_legs (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) {l : List RItem} (hl : ∀ it ∈ l, it ∈ faceItems f i)
    (hIK : ∀ it ∈ l, it.key ∉ intervalKeys (r.m2Interval (r.m2z d))) :
    readingLegs (r.m2Nf d).2.1.1 (m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys)
      (l.map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys))) = readingLegs r.program nm l := by
  obtain ⟨more, hmore⟩ := R.m2Nf_program hu hI
  obtain ⟨hN, -, hlen⟩ := hI.facesNodup
  obtain ⟨-, -, hTw⟩ := treeItems_facts hu hI hD
  rw [hmore]
  refine readingLegs_relabel r.program more nm r.keyBound _ _ yf ys _ ?_ l fun it hit => ?_
  · intro κ hκ
    obtain ⟨g, hg, hκ⟩ := List.mem_flatMap.mp hκ
    exact keys_lt_keyBound (R.m2Interval_mem hu hg) hκ
  · have hit' := hl it hit
    refine ⟨faceItems_key_lt hf hit', hIK it hit, (hTw it (hI.itemsOfTrees _ ?_)).1⟩
    exact mem_allItems hf hi ((List.nodup_flatMap.mp hN).1 f hf) (hlen f hf) hit'

/-- The dart `ra` lies in a face of the record. -/
theorem M2Run.face_of_ra (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    ∃ f ∈ r.faces, r.m2Ra d ∈ f.1 := by
  have hb := R.ra_black
  have hw : st.C.faceColour (st.S.left⁻¹ (st.S.right R.x₀)) = false := by
    have h2 := st.C.colour_at_next_vertex (st.S.left⁻¹ (st.S.right R.x₀))
    unfold OState.black at hb
    have h3 : (!st.C.faceColour (st.S.left⁻¹ (st.S.right R.x₀))) = true := h2.symm.trans hb
    simpa using h3
  obtain ⟨f, hf, hm⟩ := R.white_mem_face hu hw
  exact ⟨f, hf, R.ra_enum ▸ hm⟩

/-- The dart `L b` lies in a face of the record. -/
theorem M2Run.face_of_Lb (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    ∃ f ∈ r.faces, r.graph.L (r.graph.R (r.m2z d)) ∈ f.1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hbw⟩ := R.x_contour hu
  have hw : st.C.faceColour (st.S.left (st.S.right R.x₀)) = false := hbw
  obtain ⟨f, hf, hm⟩ := R.white_mem_face hu hw
  have he : (R.e (st.S.left (st.S.right R.x₀))).val = r.graph.L (r.graph.R (r.m2z d)) := by
    rw [R.hL, R.hR, R.hx]; rfl
  exact ⟨f, hf, he ▸ hm⟩

/-- **With a crossing at the root of the re-rooted first neighbour**, its near side is read only at `ra` and its far
side only at `L b`, among the items of the readings re-labelled. -/
theorem M2Run.merge_excl (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) {k₂ p₂ : ℕ} {inv₂ : Bool} {c₂ : RTree}
    (htx : r.m2Tx d = .crossing k₂ p₂ inv₂ c₂) :
    ∀ f' ∈ r.faces, ∀ j ∈ f'.1, ∀ a ∈ faceItems f' j,
      (j ≠ r.m2Ra d → (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) a).ks ≠ (k₂, some false)) ∧
      (j ≠ r.graph.L (r.graph.R (r.m2z d)) →
        (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) a).ks ≠ (k₂, some true)) := by
  intro f' hf' j hj a ha
  obtain ⟨f, hf, hra⟩ := R.face_of_ra hu
  obtain ⟨g, hg, hLb⟩ := R.face_of_Lb hu
  obtain ⟨R', hR'⟩ := R.ra_head hu hI hD hf hra htx
  obtain ⟨M, hM⟩ := R.Lb_last hu hI hD hg hLb htx
  obtain ⟨g₀, rest, hd₀, hg₀, -⟩ := List.map_eq_cons_iff.mp hR'
  have hg₀m : g₀ ∈ faceItems f (r.m2Ra d) := List.mem_of_mem_drop (hd₀ ▸ List.mem_cons_self)
  have hfar : (⟨k₂, some true, p₂⟩ : RItem) ∈ ((faceItems g (r.graph.L (r.graph.R (r.m2z d)))).drop
      (r.stretchItems (r.graph.R (r.graph.L (r.graph.R (r.m2z d))))).length).map
        (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)) := by rw [hM]; simp
  obtain ⟨g₁, hg₁d, hg₁⟩ := List.mem_map.mp hfar
  have hg₁m := List.mem_of_mem_drop hg₁d
  refine ⟨fun hne => ?_, fun hne => ?_⟩
  · have := relabel_ks_ne hI ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) hf hf' hra hj hg₀m ha (fun e => absurd e hne)
    rwa [hg₀] at this
  · have := relabel_ks_ne hI ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) hg hf' hLb hj hg₁m ha (fun e => absurd e hne)
    rwa [hg₁] at this

/-- **With a readout leaf at the root of the re-rooted first neighbour**, it is read only at `ra`. -/
theorem M2Run.absorb_excl (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) {kr k z dd : ℕ} (htx : r.m2Tx d = .readout kr k z dd) :
    ∀ f' ∈ r.faces, ∀ j ∈ f'.1, ∀ a ∈ faceItems f' j, j ≠ r.m2Ra d →
      (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) a).ks ≠ (kr, none) := by
  intro f' hf' j hj a ha hne
  obtain ⟨f, hf, hra⟩ := R.face_of_ra hu
  obtain ⟨-, hR'⟩ := R.ra_absorb hu hI hD hf hra htx
  obtain ⟨g₀, rest, hd₀, hg₀, -⟩ := List.map_eq_cons_iff.mp hR'
  have hg₀m : g₀ ∈ faceItems f (r.m2Ra d) := List.mem_of_mem_drop (hd₀ ▸ List.mem_cons_self)
  have := relabel_ks_ne hI ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) hf hf' hra hj hg₀m ha (fun e => absurd e hne)
  rwa [hg₀] at this

/-- **The steps for the items leave the re-labelled entry of a dart other than `ra` and `L b`.** -/
theorem M2Run.keeps_other (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ}
    (hi : i ∈ f.1) (hra : i ≠ r.m2Ra d) (hLb : i ≠ r.graph.L (r.graph.R (r.m2z d))) {l : List RItem}
    (hl : ∀ it ∈ l, it ∈ faceItems f i) :
    ∀ x ∈ r.m2St d, x.Keeps (l.map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys))) := by
  have hkey : ∀ it ∈ l.map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)), it.key < 2 * r.keyBound := by
    intro it hit
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    exact relabel_key_lt (faceItems_key_lt hf (hl a ha))
  rcases R.m2St_cases hu hI with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h | ⟨k₂, p₂, inv₂, c₂, htx, h⟩ | ⟨kr, k, z, dd, htx, h⟩⟩ <;>
    rw [h] <;> intro x hx <;> simp only [List.mem_singleton, List.not_mem_nil] at hx
  · subst hx
    exact NormStep.keeps_stub fun it hit _ => by have := hkey it hit; omega
  · subst hx
    exact NormStep.keeps_stub fun it hit _ => by have := hkey it hit; omega
  · subst hx
    refine NormStep.keeps_merge fun it hit hs => ⟨by have := hkey it hit; omega, fun hk => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    have ex := R.merge_excl hu hI hD htx f hf i hi a (hl a ha)
    rcases hside : (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) a).side with _ | s
    · rw [hside] at hs; simp at hs
    · cases s
      · exact ex.1 hra (by simp [RItem.ks, hk, hside])
      · exact ex.2 hLb (by simp [RItem.ks, hk, hside])
  · subst hx
    refine NormStep.keeps_absorb fun it hit => ⟨fun _ => by have := hkey it hit; omega, fun hs hk => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    exact R.absorb_excl hu hI hD htx f hf i hi a (hl a ha) hra (by simp [RItem.ks, hk, hs])

/-- **The legs of the entry of a dart other than `ra` and `L b` after the contraction** are its old legs. -/
theorem M2Run.dart_other (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) (hk : r.graph.m2Keep (r.m2z d) i = true) (hra : i ≠ r.m2Ra d)
    (hLb : i ≠ r.graph.L (r.graph.R (r.m2z d))) :
    readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d f i) =
      readingLegs r.program nm (faceItems f i) := by
  unfold Record.m2FaceE
  rw [m2Entry_other _ _ _ _ _ _ _ _ _ hLb hra, Record.m2Naming_eq,
    readingLegs_fuseSteps_keeps _ _ (R.m2St_single hu hI) (R.keeps_other hu hI hD hf hi hra hLb fun _ h => h)]
  · exact R.relab_legs hu hI hD yf ys hf hi (fun _ h => h)
      fun it hit => ((M2IntervalItemsAt hu hI hD R hf).1 i hi hk it hit).1
  · intro x hx it hit hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    have := R.m2St_written hu hI x hx _ hw
    have := relabel_key_lt (B := r.keyBound) (N := (r.m2Tx d).keys ++ (r.m2Tx' d).keys) (faceItems_key_lt hf ha)
    omega

/-- **A group replaced by one step among items it leaves keeps the legs**, the step writing no key of them. -/
theorem readingLegs_fuse_group (ws : WordProgram) (N : Naming) (x : NormStep) {A G B : List RItem}
    (hA : x.Keeps A) (hB : x.Keeps B)
    (hG : readingLegs ws (x.naming N) (x.fuse G) = readingLegs ws (x.naming N) G)
    (hw : ∀ it ∈ A ++ G ++ B, x.written ≠ some it.key) :
    readingLegs ws (normNaming [x] N) (fuseSteps [x] (A ++ G ++ B)) = readingLegs ws N (A ++ G ++ B) :=
  readingLegs_fuseSteps_eq ws N [x] _ (Or.inr ⟨x, rfl, hw, readingLegs_fuse_mid ws _ x hA hB hG⟩)

/-- **Two groups replaced by one step among items it leaves keep the legs.** -/
theorem readingLegs_fuse_group₂ (ws : WordProgram) (N : Naming) (x : NormStep) {A G M G' B : List RItem}
    (hA : x.Keeps A) (hM : x.Keeps M) (hB : x.Keeps B)
    (hG : readingLegs ws (x.naming N) (x.fuse G) = readingLegs ws (x.naming N) G)
    (hG' : readingLegs ws (x.naming N) (x.fuse G') = readingLegs ws (x.naming N) G')
    (hw : ∀ it ∈ A ++ G ++ M ++ G' ++ B, x.written ≠ some it.key) :
    readingLegs ws (normNaming [x] N) (fuseSteps [x] (A ++ G ++ M ++ G' ++ B)) =
      readingLegs ws N (A ++ G ++ M ++ G' ++ B) :=
  readingLegs_fuseSteps_eq ws N [x] _ (Or.inr ⟨x, rfl, hw, readingLegs_fuse_mid₂ ws _ x hA hM hB hG hG'⟩)

/-- The steps of a moved interval with pieces read their groups on the program and naming after the normal form. -/
theorem M2Run.m2St_legs (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) (hps : intervalPieces (r.m2Fz d) ≠ []) (N' : Naming) :
    ∀ x ∈ r.m2St d, x.Legs (r.m2Nf d).2.1.1 (normNaming (r.m2St d) N') (r.m2Nf d).2.1.2 := by
  obtain ⟨hthree, -, -, -⟩ := R.vertexTrees_three hu
  have hx := hthree (r.graph.m2ra (r.m2z d)) (by simp)
  have hx' := hthree (r.graph.R (r.graph.L (r.m2z d))) (by simp)
  obtain ⟨a₁, a₂, a₃⟩ := m2Merge_facts (d := d) hI hx hx'
  obtain ⟨-, hB, -⟩ := m2Wy_facts (d := d) hI
  have hst : r.m2St d = (r.m2Nf d).2.2 := by unfold Record.m2St m2Steps; rw [if_neg hps]
  rw [hst]
  exact RTree.norm_legs Kt (r.m2Mg d) ((r.m2Wy d).1, 2 * r.keyBound + 1) hB a₁ a₂ a₃ N'

/-- The keys of the re-rooted first neighbour are not keys of the moved interval. -/
theorem M2Run.m2Tx_keys_not_IK (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) : ∀ κ ∈ (r.m2Tx d).keys, κ ∉ r.m2IK d := by
  obtain ⟨-, hza, -, -⟩ := R.vertexTrees_three hu
  have hz : r.treeAt (r.m2z d) ∈ r.vertexTrees := by rw [← R.hx]; exact (R.treeAt_mem hu _).1
  have hm : r.treeAt (r.m2Ra d) ∈ r.vertexTrees := by rw [← R.ra_enum]; exact (R.treeAt_mem hu _).1
  intro κ hκ hIK
  rcases (rerootAt_keys_facts hI (r.m2Ra d)).2 κ hκ with ⟨h₁, -⟩ | ⟨κ', -, rfl⟩
  · exact vertex_keys_not_moved hI hz hm (Ne.symm hza) κ h₁ hIK
  · obtain ⟨g, hg, hκ'⟩ := List.mem_flatMap.mp hIK
    have := keys_lt_keyBound (R.m2Interval_mem hu hg) hκ'
    omega

/-- The items of the moved interval have keys of the moved interval, below the key bound. -/
theorem M2Run.moved_keys (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    ∀ it ∈ intervalItems (r.m2Fz d), it.key ∈ r.m2IK d ∧ it.key < r.keyBound := by
  intro it hit
  obtain ⟨g, hg, hit⟩ := List.mem_flatMap.mp hit
  have hk := RTree.key_mem_of_ritems_path g.2 it hit
  exact ⟨List.mem_flatMap.mpr ⟨g, hg, hk⟩, keys_lt_keyBound (R.m2Interval_mem hu hg) hk⟩

theorem normNaming_stub (key p : ℕ) (inv : Bool) (N : Naming) : normNaming [.stub key p inv] N = N := rfl

/-- The dart `ra` survives the contraction. -/
theorem M2Run.ra_keep (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    r.graph.m2Keep (r.m2z d) (r.m2Ra d) = true := by
  have hflag := m2Keep_flag ((st.liftAt R.c).m2Norm R.x₀).C R.move₁ r.graph R.e R.hL R.hR
  have hra := m2ra_enum r.graph R.e R.hL R.hR (x₀ := R.x₀)
  have := (hflag _).1 (m2ra_survives _ R.move₁)
  unfold Record.m2Ra
  rw [← R.hx, hra]
  exact this

/-- The words of a merge read on the program after the normal form. -/
theorem M2Run.merge_words (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (hps : intervalPieces (r.m2Fz d) ≠ []) {k₂ p₂ : ℕ} {inv₂ : Bool}
    {c₂ : RTree} (htx : r.m2Tx d = .crossing k₂ p₂ inv₂ c₂) :
    ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length ∧
      ((r.m2Nf d).2.1.1.word p₂).length = (crossWord (r.m2Wy d).1 p₂ inv₂).length := by
  obtain ⟨hthree, -, -, -⟩ := R.vertexTrees_three hu
  have hx := hthree (r.graph.m2ra (r.m2z d)) (by simp)
  have hx' := hthree (r.graph.R (r.graph.L (r.m2z d))) (by simp)
  obtain ⟨⟨more, hm⟩, -⟩ := m2Nf_facts (d := d) hI hx hx' Kt
  obtain ⟨⟨m₁, h₁⟩, -, hlt⟩ := m2Wy_facts (d := d) hI
  have tx : (r.treeAt (r.m2Ra d)).2 ∈ r.trees := by
    simp only [Record.trees, List.mem_append, List.mem_map]
    exact Or.inl ⟨_, by rw [← R.ra_enum]; exact (R.treeAt_mem hu _).1, rfl⟩
  have hb := (rerootAt_facts (r := r) (ws := r.program) r.keyBound (r.m2Ra d) (hI.treesBelow _ tx)
    (hI.fit _ tx)).1
  change (r.m2Tx d).NodesBelow r.program.length at hb
  rw [htx] at hb
  have hp : p₂ < r.program.length := hb.1
  refine ⟨?_, ?_⟩
  · rw [length_crossWord, hm, WordProgram.word_append _ _ (hlt hps)]
  · rw [length_crossWord, hm, h₁, WordProgram.word_append _ _ (by rw [List.length_append]; omega),
      WordProgram.word_append _ _ hp]

/-- **The dart `L b` after the mate of `x₀` survives the contraction.** -/
theorem m2Lb_survives {S : PermutationSystem Dt} {marked : Dt → Prop} (C : S.CheckerboardColouring) {x₀ : Dt}
    (move : M2At S marked x₀) : ∃ y, (move.cut C).flag y = S.left (S.right x₀) := by
  have hra : S.left.SameCycle (S.left (S.right x₀)) (S.right x₀) := ⟨-1, by simp⟩
  have hzL : S.left.SameCycle x₀ (S.left x₀) := ⟨1, by simp⟩
  refine (move.cut_flag_iff C _).2 ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h] at hra; exact C.mate_at_differentVertex x₀ hra
  · rw [h] at hra; exact C.mate_at_differentVertex x₀ (hzL.trans hra)
  · have := C.colour_at_next_vertex (S.right x₀)
    rw [h] at this
    cases hc : C.faceColour (S.right x₀) <;> simp [hc] at this
  · rw [h] at hra; exact move.2.2 hra.symm

/-- The dart `L b` survives the contraction. -/
theorem M2Run.Lb_keep (R : M2Run Kt K letters decs PM r nm d st) :
    r.graph.m2Keep (r.m2z d) (r.graph.L (r.graph.R (r.m2z d))) = true := by
  have hflag := m2Keep_flag ((st.liftAt R.c).m2Norm R.x₀).C R.move₁ r.graph R.e R.hL R.hR
  have := (hflag _).1 (m2Lb_survives _ R.move₁)
  have he : (R.e (st.S.left (st.S.right R.x₀))).val = r.graph.L (r.graph.R (r.m2z d)) := by
    rw [R.hL, R.hR, R.hx]; rfl
  rw [← he, ← R.hx]
  exact this

/-- **The white face of the contracted vertex holds `z`, `rc` and `L b`.** -/
theorem M2Run.zFace_Lb (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (R : M2Run Kt K letters decs PM r nm d st)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hLb : r.graph.L (r.graph.R (r.m2z d)) ∈ f.1) :
    r.m2z d ∈ f.1 ∧ r.graph.R (r.graph.L (r.m2z d)) ∈ f.1 := by
  obtain ⟨W, hW, hzW, hrcW, -⟩ := R.zFace hu hI
  obtain ⟨ds, Rm, rd, hm, hc, -⟩ := R.face_matched hu hW
  have hxds : R.x₀ ∈ ds := by
    obtain ⟨-, j, t, hds, -⟩ := hm
    rw [hds, List.mem_rotate]; exact (mem_dartsOf R.e).mpr (R.hx ▸ hzW)
  have hLds : facePerm st.S R.x₀ ∈ ds := hc.apply_mem hxds
  have hLW : r.graph.L (r.graph.R (r.m2z d)) ∈ W.1 := by
    obtain ⟨-, j, t, hds, -⟩ := hm
    rw [hds, List.mem_rotate] at hLds
    have := (mem_dartsOf R.e).mp hLds
    have he : (R.e (facePerm st.S R.x₀)).val = r.graph.L (r.graph.R (r.m2z d)) := by
      show (R.e (st.S.left (st.S.right R.x₀))).val = _
      rw [R.hL, R.hR, R.hx]; rfl
    rwa [he] at this
  have := face_of_dart hI hf hW hLb hLW
  subst this
  exact ⟨hzW, hrcW⟩

open Classical in
/-- **The legs of the entry of `ra` after the contraction**, when `ra ≠ L b`: after the old items of the stretch of
`a`, the legs of the moved interval, the strip legs reversed unless the new crossing is removed, and the rest of the
old entry. -/
theorem M2Run.dart_ra (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1) (hne : r.m2Ra d ≠ r.graph.L (r.graph.R (r.m2z d)))
    (hYs : (¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false]) →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = ys.length) :
    readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d f (r.m2Ra d)) =
      readingLegs r.program nm ((faceItems f (r.m2Ra d)).take (r.stretchItems (r.graph.R (r.m2Ra d))).length) ++
        readingLegs (r.m2Nf d).2.1.1 (m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys)
          (intervalItems (r.m2Fz d)) ++
        (if ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] then [] else ys.reverse) ++
        readingLegs r.program nm ((faceItems f (r.m2Ra d)).drop (r.stretchItems (r.graph.R (r.m2Ra d))).length) := by
  set E := faceItems f (r.m2Ra d) with hE
  set na := (r.stretchItems (r.graph.R (r.m2Ra d))).length with hna
  set relab := relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) with hrelab
  set N := m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys with hN
  set ws' := (r.m2Nf d).2.1.1 with hws'
  set moved := intervalItems (r.m2Fz d) with hmoved
  have hk : r.graph.m2Keep (r.m2z d) (r.m2Ra d) = true := R.ra_keep hu
  have hIK : ∀ it ∈ E, it.key ∉ intervalKeys (r.m2Interval (r.m2z d)) :=
    fun it hit => ((M2IntervalItemsAt hu hI hD R hf).1 _ hra hk it hit).1
  have hT : readingLegs ws' N ((E.map relab).take na) = readingLegs r.program nm (E.take na) := by
    rw [← List.map_take]
    exact R.relab_legs hu hI hD yf ys hf hra (fun _ h => List.mem_of_mem_take h)
      fun it h => hIK it (List.mem_of_mem_take h)
  have hDr : readingLegs ws' N ((E.map relab).drop na) = readingLegs r.program nm (E.drop na) := by
    rw [← List.map_drop]
    exact R.relab_legs hu hI hD yf ys hf hra (fun _ h => List.mem_of_mem_drop h)
      fun it h => hIK it (List.mem_of_mem_drop h)
  have hK0 : (¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false]) →
      readingLegs ws' N [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] = ys.reverse :=
    fun hn => readingLegs_K₀_near ws' nm r.keyBound _ _ yf ys _ (hYs hn)
  have hkeyE : ∀ it ∈ E.map relab, it.key < 2 * r.keyBound := by
    intro it hit
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    exact relabel_key_lt (faceItems_key_lt hf ha)
  have hkeyM : ∀ it ∈ moved, it.key < r.keyBound := fun it hit => (R.moved_keys hu it hit).2
  have hwr : ∀ x ∈ r.m2St d, ∀ it ∈ (E.map relab).take na ++ moved ++ [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] ++
      (E.map relab).drop na, x.written ≠ some it.key := by
    intro x hx it hit hw
    have h1 := R.m2St_written hu hI x hx _ hw
    simp only [List.mem_append, List.mem_singleton] at hit
    rcases hit with ((hit | hit) | rfl) | hit
    · have := hkeyE it (List.mem_of_mem_take hit); omega
    · have := hkeyM it hit; omega
    · simp at h1
    · have := hkeyE it (List.mem_of_mem_drop hit); omega
  have hkA : ∀ it ∈ (E.map relab).take na ++ moved, it.key < 2 * r.keyBound := by
    intro it hit
    rcases List.mem_append.mp hit with hit | hit
    · exact hkeyE it (List.mem_of_mem_take hit)
    · have := hkeyM it hit; omega
  unfold Record.m2FaceE
  rw [m2Entry_ra _ _ _ _ _ _ _ _ _ hne, Record.m2Naming_eq]
  simp only [← hrelab, ← hE, ← hna, ← hN, ← hws', ← hmoved]
  rcases R.m2St_cases hu hI with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨hps, -, h | ⟨k₂, p₂, inv₂, c₂, htx, h⟩ | ⟨kr, k, z, dd, htx, h⟩⟩
  · have hc : ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] := ⟨0, h⟩
    rw [if_pos hc, h, normNaming_stub]
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
    rw [fuse_stub_near _ _ _ _ _ _ (NormStep.keeps_stub fun it hit _ => by have := hkA it hit; omega)
      (NormStep.keeps_stub fun it hit _ => by have := hkeyE it (List.mem_of_mem_drop hit); omega)]
    simp only [readingLegs_app_fuse, hT, hDr, List.append_nil]
  · have hc : ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] := ⟨_, h⟩
    rw [if_pos hc, h, normNaming_stub]
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
    rw [fuse_stub_near _ _ _ _ _ _ (NormStep.keeps_stub fun it hit _ => by have := hkA it hit; omega)
      (NormStep.keeps_stub fun it hit _ => by have := hkeyE it (List.mem_of_mem_drop hit); omega)]
    simp only [readingLegs_app_fuse, hT, hDr, List.append_nil]
  · have hc : ¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] := by rintro ⟨p, hp⟩; rw [h] at hp; simp at hp
    rw [if_neg hc, h]
    simp only [fuseSteps, List.foldl_nil, normNaming, readingLegs_app_fuse, hT, hDr, hK0 hc]
  · have hc : ¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] := by rintro ⟨p, hp⟩; rw [h] at hp; simp at hp
    rw [if_neg hc]
    obtain ⟨R', hR'⟩ := R.ra_head hu hI hD hf hra htx
    have hR'' := hR'
    obtain ⟨g₀, rest, hd₀, hg₀, hrest⟩ := List.map_eq_cons_iff.mp hR''
    have hk₂ : k₂ < 2 * r.keyBound := m2Tx_keys_lt hI (by rw [htx]; simp [RTree.keys])
    have hk₂IK : k₂ ∉ r.m2IK d := R.m2Tx_keys_not_IK hu hI k₂ (by rw [htx]; simp [RTree.keys])
    have ex := R.merge_excl hu hI hD htx
    have hEnd : E.Nodup := faceItems_nodup hI hf hra
    have hg₀E : g₀ ∈ E := List.mem_of_mem_drop (hd₀ ▸ List.mem_cons_self)
    have hA : (NormStep.merge (2 * r.keyBound + 1) (2 * r.keyBound) k₂
        (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length (crossWord (r.m2Wy d).1 p₂ inv₂).length
        (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1).Keeps ((E.map relab).take na ++ moved) := by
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
      · exact hk₂IK (hk2 ▸ (R.moved_keys hu it hit).1)
    have hB : (NormStep.merge (2 * r.keyBound + 1) (2 * r.keyBound) k₂
        (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length (crossWord (r.m2Wy d).1 p₂ inv₂).length
        (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1).Keeps R' := by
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
    have e1 : (E.map relab).take na ++ moved ++ [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] ++ (E.map relab).drop na =
        ((E.map relab).take na ++ moved) ++ [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩, ⟨k₂, some false, p₂⟩] ++
          R' := by
      rw [← List.map_drop, hR']; simp
    have hw' := hwr
    rw [h, e1] at hw'
    rw [h, e1, readingLegs_fuse_group ws' N _ hA hB hG (hw' _ List.mem_cons_self), ← e1]
    simp only [readingLegs_app_fuse, hT, hDr, hK0 hc]
  · obtain ⟨f₀, hf₀, hra₀⟩ := R.face_of_ra hu
    exact absurd (R.ra_absorb hu hI hD hf₀ hra₀ htx).1 hne

/-- The dart `rc` is removed by the contraction, `ra` and `L b` are not, so `rc` is neither. -/
theorem M2Run.rc_ne (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    r.graph.R (r.graph.L (r.m2z d)) ≠ r.m2Ra d ∧
      r.graph.R (r.graph.L (r.m2z d)) ≠ r.graph.L (r.graph.R (r.m2z d)) := by
  have hrc : r.graph.m2Keep (r.m2z d) (r.graph.R (r.graph.L (r.m2z d))) = false := by
    simp [DartCode.m2Keep]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := R.ra_keep hu; rw [← e, hrc] at this; exact absurd this (by decide)
  · have := R.Lb_keep; rw [← e, hrc] at this; exact absurd this (by decide)

open Classical in
/-- **The legs of the entry of `L b` after the contraction**, when `L b ≠ ra`: its old legs, the old legs of the moved
interval unless the new crossing is removed, and the rest of the old entry of `rc` after the stretch of `c`. -/
theorem M2Run.dart_Lb (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) (hLb : r.graph.L (r.graph.R (r.m2z d)) ∈ f.1)
    (hne : r.graph.L (r.graph.R (r.m2z d)) ≠ r.m2Ra d)
    (hYo : (¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false]) →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length) :
    readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d f (r.graph.L (r.graph.R (r.m2z d)))) =
      readingLegs r.program nm (faceItems f (r.graph.L (r.graph.R (r.m2z d)))) ++
        (if ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] then [] else r.m2OldLegs nm d) ++
        readingLegs r.program nm ((faceItems f (r.graph.R (r.graph.L (r.m2z d)))).drop
          (r.stretchItems (r.graph.L (r.m2z d))).length) := by
  set E := faceItems f (r.graph.L (r.graph.R (r.m2z d))) with hE
  set Erc := faceItems f (r.graph.R (r.graph.L (r.m2z d))) with hErc
  set nc := (r.stretchItems (r.graph.L (r.m2z d))).length with hnc
  set relab := relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) with hrelab
  set N := m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys with hN
  set ws' := (r.m2Nf d).2.1.1 with hws'
  have hk : r.graph.m2Keep (r.m2z d) (r.graph.L (r.graph.R (r.m2z d))) = true := R.Lb_keep
  have hrc : r.graph.R (r.graph.L (r.m2z d)) ∈ f.1 := (R.zFace_Lb hu hI hf hLb).2
  obtain ⟨hrcra, hrcLb⟩ := R.rc_ne hu
  have hIK : ∀ it ∈ E, it.key ∉ intervalKeys (r.m2Interval (r.m2z d)) :=
    fun it hit => ((M2IntervalItemsAt hu hI hD R hf).1 _ hLb hk it hit).1
  have hIKc : ∀ it ∈ Erc.drop nc, it.key ∉ intervalKeys (r.m2Interval (r.m2z d)) :=
    fun it hit => ((M2IntervalItemsAt hu hI hD R hf).2 hrc it hit).1
  have hE' : readingLegs ws' N (E.map relab) = readingLegs r.program nm E :=
    R.relab_legs hu hI hD yf ys hf hLb (fun _ h => h) hIK
  have hRc : readingLegs ws' N ((Erc.map relab).drop nc) = readingLegs r.program nm (Erc.drop nc) := by
    rw [← List.map_drop]
    exact R.relab_legs hu hI hD yf ys hf hrc (fun _ h => List.mem_of_mem_drop h) hIKc
  have hK0 : (¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false]) →
      readingLegs ws' N [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] = r.m2OldLegs nm d :=
    fun hn => readingLegs_K₀_far ws' nm r.keyBound _ _ yf ys _ (hYo hn)
  have hkeyE : ∀ it ∈ E.map relab, it.key < 2 * r.keyBound := by
    intro it hit
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    exact relabel_key_lt (faceItems_key_lt hf ha)
  have hkeyC : ∀ it ∈ (Erc.map relab).drop nc, it.key < 2 * r.keyBound := by
    intro it hit
    rw [← List.map_drop] at hit
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    exact relabel_key_lt (faceItems_key_lt hf (List.mem_of_mem_drop ha))
  have hwr : ∀ x ∈ r.m2St d, ∀ it ∈ E.map relab ++ [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++
      (Erc.map relab).drop nc, x.written ≠ some it.key := by
    intro x hx it hit hw
    have h1 := R.m2St_written hu hI x hx _ hw
    simp only [List.mem_append, List.mem_singleton] at hit
    rcases hit with (hit | rfl) | hit
    · have := hkeyE it hit; omega
    · simp at h1
    · have := hkeyC it hit; omega
  unfold Record.m2FaceE
  rw [m2Entry_Lb _ _ _ _ _ _ _ _ _ hne, Record.m2Naming_eq]
  simp only [← hrelab, ← hE, ← hErc, ← hnc, ← hN, ← hws']
  rcases R.m2St_cases hu hI with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨hps, -, h | ⟨k₂, p₂, inv₂, c₂, htx, h⟩ | ⟨kr, k, z, dd, htx, h⟩⟩
  · have hc : ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] := ⟨0, h⟩
    rw [if_pos hc, h, normNaming_stub]
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
    rw [fuse_stub_far _ _ _ _ _ _ (NormStep.keeps_stub fun it hit _ => by have := hkeyE it hit; omega)
      (NormStep.keeps_stub fun it hit _ => by have := hkeyC it hit; omega)]
    simp only [readingLegs_app_fuse, hE', hRc, List.append_nil]
  · have hc : ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] := ⟨_, h⟩
    rw [if_pos hc, h, normNaming_stub]
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
    rw [fuse_stub_far _ _ _ _ _ _ (NormStep.keeps_stub fun it hit _ => by have := hkeyE it hit; omega)
      (NormStep.keeps_stub fun it hit _ => by have := hkeyC it hit; omega)]
    simp only [readingLegs_app_fuse, hE', hRc, List.append_nil]
  · have hc : ¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] := by rintro ⟨p, hp⟩; rw [h] at hp; simp at hp
    rw [if_neg hc, h]
    simp only [fuseSteps, List.foldl_nil, normNaming, readingLegs_app_fuse, hE', hRc, hK0 hc]
  · have hc : ¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] := by rintro ⟨p, hp⟩; rw [h] at hp; simp at hp
    rw [if_neg hc]
    obtain ⟨M, hM⟩ := R.Lb_last hu hI hD hf hLb htx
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
    have hA : (NormStep.merge (2 * r.keyBound + 1) (2 * r.keyBound) k₂
        (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length (crossWord (r.m2Wy d).1 p₂ inv₂).length
        (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1).Keeps
        ((E.take (r.stretchItems (r.graph.R (r.graph.L (r.graph.R (r.m2z d))))).length ++ D0).map relab) := by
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
    have hB : (NormStep.merge (2 * r.keyBound + 1) (2 * r.keyBound) k₂
        (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length (crossWord (r.m2Wy d).1 p₂ inv₂).length
        (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1).Keeps ((Erc.map relab).drop nc) := by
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
    have e1 : E.map relab ++ [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++ (Erc.map relab).drop nc =
        (E.take (r.stretchItems (r.graph.R (r.graph.L (r.graph.R (r.m2z d))))).length ++ D0).map relab ++
          [⟨k₂, some true, p₂⟩, ⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++ (Erc.map relab).drop nc := by
      conv_lhs => rw [hEsplit]
      rw [List.map_append, List.map_append, List.map_singleton, show relab g₁ = _ from hg₁]
      simp
    have hw' := hwr
    rw [h, e1] at hw'
    rw [h, e1, readingLegs_fuse_group ws' N _ hA hB hG (hw' _ List.mem_cons_self), ← e1]
    simp only [readingLegs_app_fuse, hE', hRc, hK0 hc]
  · obtain ⟨f₀, hf₀, hra₀⟩ := R.face_of_ra hu
    exact absurd (R.ra_absorb hu hI hD hf₀ hra₀ htx).1.symm hne

/-- The words of an absorption read on the program after the normal form. -/
theorem M2Run.absorb_words (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) (hps : intervalPieces (r.m2Fz d) ≠ []) {kr k z dd : ℕ}
    (htx : r.m2Tx d = .readout kr k z dd) :
    ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length ∧
      ((r.m2Nf d).2.1.1.word z).length = ((r.m2Wy d).1.word z).length := by
  obtain ⟨hthree, -, -, -⟩ := R.vertexTrees_three hu
  have hx := hthree (r.graph.m2ra (r.m2z d)) (by simp)
  have hx' := hthree (r.graph.R (r.graph.L (r.m2z d))) (by simp)
  obtain ⟨⟨more, hm⟩, -⟩ := m2Nf_facts (d := d) hI hx hx' Kt
  obtain ⟨⟨m₁, h₁⟩, -, hlt⟩ := m2Wy_facts (d := d) hI
  have tx : (r.treeAt (r.m2Ra d)).2 ∈ r.trees := by
    simp only [Record.trees, List.mem_append, List.mem_map]
    exact Or.inl ⟨_, by rw [← R.ra_enum]; exact (R.treeAt_mem hu _).1, rfl⟩
  have hb := (rerootAt_facts (r := r) (ws := r.program) r.keyBound (r.m2Ra d) (hI.treesBelow _ tx)
    (hI.fit _ tx)).1
  change (r.m2Tx d).NodesBelow r.program.length at hb
  rw [htx] at hb
  have hp : z < r.program.length := hb
  refine ⟨?_, ?_⟩
  · rw [length_crossWord, hm, WordProgram.word_append _ _ (hlt hps)]
  · rw [hm, WordProgram.word_append _ _ (by rw [h₁, List.length_append]; omega)]

open Classical in
/-- **The legs of the entry of `ra = L b` after the contraction**: after the old items of the stretch of `a`, the legs
of the moved interval and the strip legs reversed, then the rest of the old entry, the old legs of the interval, and
the rest of the old entry of `rc`; without the strip legs and the old legs when the new crossing is removed. -/
theorem M2Run.dart_raLb (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1) (heq : r.m2Ra d = r.graph.L (r.graph.R (r.m2z d)))
    (hYs : (¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false]) →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = ys.length)
    (hYo : (¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false]) →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length) :
    readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d f (r.m2Ra d)) =
      readingLegs r.program nm ((faceItems f (r.m2Ra d)).take (r.stretchItems (r.graph.R (r.m2Ra d))).length) ++
        readingLegs (r.m2Nf d).2.1.1 (m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys)
          (intervalItems (r.m2Fz d)) ++
        (if ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] then [] else ys.reverse) ++
        (readingLegs r.program nm ((faceItems f (r.m2Ra d)).drop (r.stretchItems (r.graph.R (r.m2Ra d))).length) ++
          (if ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] then [] else r.m2OldLegs nm d) ++
          readingLegs r.program nm ((faceItems f (r.graph.R (r.graph.L (r.m2z d)))).drop
            (r.stretchItems (r.graph.L (r.m2z d))).length)) := by
  set E := faceItems f (r.m2Ra d) with hE
  set Erc := faceItems f (r.graph.R (r.graph.L (r.m2z d))) with hErc
  set na := (r.stretchItems (r.graph.R (r.m2Ra d))).length with hna
  set nc := (r.stretchItems (r.graph.L (r.m2z d))).length with hnc
  set relab := relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) with hrelab
  set N := m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys with hN
  set ws' := (r.m2Nf d).2.1.1 with hws'
  set moved := intervalItems (r.m2Fz d) with hmoved
  have hk : r.graph.m2Keep (r.m2z d) (r.m2Ra d) = true := R.ra_keep hu
  have hrc : r.graph.R (r.graph.L (r.m2z d)) ∈ f.1 := (R.zFace_Lb hu hI hf (heq ▸ hra)).2
  obtain ⟨hrcra, hrcLb⟩ := R.rc_ne hu
  have hIK : ∀ it ∈ E, it.key ∉ intervalKeys (r.m2Interval (r.m2z d)) :=
    fun it hit => ((M2IntervalItemsAt hu hI hD R hf).1 _ hra hk it hit).1
  have hIKc : ∀ it ∈ Erc.drop nc, it.key ∉ intervalKeys (r.m2Interval (r.m2z d)) :=
    fun it hit => ((M2IntervalItemsAt hu hI hD R hf).2 hrc it hit).1
  have hT : readingLegs ws' N ((E.map relab).take na) = readingLegs r.program nm (E.take na) := by
    rw [← List.map_take]
    exact R.relab_legs hu hI hD yf ys hf hra (fun _ h => List.mem_of_mem_take h)
      fun it h => hIK it (List.mem_of_mem_take h)
  have hDr : readingLegs ws' N ((E.map relab).drop na) = readingLegs r.program nm (E.drop na) := by
    rw [← List.map_drop]
    exact R.relab_legs hu hI hD yf ys hf hra (fun _ h => List.mem_of_mem_drop h)
      fun it h => hIK it (List.mem_of_mem_drop h)
  have hRc : readingLegs ws' N ((Erc.map relab).drop nc) = readingLegs r.program nm (Erc.drop nc) := by
    rw [← List.map_drop]
    exact R.relab_legs hu hI hD yf ys hf hrc (fun _ h => List.mem_of_mem_drop h) hIKc
  have hK0 : (¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false]) →
      readingLegs ws' N [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] = ys.reverse :=
    fun hn => readingLegs_K₀_near ws' nm r.keyBound _ _ yf ys _ (hYs hn)
  have hK1 : (¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false]) →
      readingLegs ws' N [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] = r.m2OldLegs nm d :=
    fun hn => readingLegs_K₀_far ws' nm r.keyBound _ _ yf ys _ (hYo hn)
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
  have hwr : ∀ x ∈ r.m2St d, ∀ it ∈ (E.map relab).take na ++ moved ++ [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] ++
      ((E.map relab).drop na ++ [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++ (Erc.map relab).drop nc),
      x.written ≠ some it.key := by
    intro x hx it hit hw
    have h1 := R.m2St_written hu hI x hx _ hw
    simp only [List.mem_append, List.mem_singleton] at hit
    rcases hit with ((hit | hit) | rfl) | (hit | rfl) | hit
    · have := hkeyE it (List.mem_of_mem_take hit); omega
    · have := hkeyM it hit; omega
    · simp at h1
    · have := hkD it hit; omega
    · simp at h1
    · have := hkeyC it hit; omega
  unfold Record.m2FaceE
  have hLbE : faceItems f (r.graph.L (r.graph.R (r.m2z d))) = E := by rw [hE, heq]
  rw [m2Entry_raLb _ _ _ _ _ _ _ _ _ heq (by rw [hLbE]; exact hn), Record.m2Naming_eq, hLbE]
  simp only [← hrelab, ← hE, ← hErc, ← hna, ← hnc, ← hN, ← hws', ← hmoved]
  rcases R.m2St_cases hu hI with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨hps, -, h | ⟨k₂, p₂, inv₂, c₂, htx, h⟩ | ⟨kr, k, z, dd, htx, h⟩⟩
  · have hc : ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] := ⟨0, h⟩
    rw [if_pos hc, if_pos hc, h, normNaming_stub]
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
    rw [fuse_stub_both _ _ _ _ _ _ _ (NormStep.keeps_stub fun it hit _ => by have := hkA it hit; omega)
      (NormStep.keeps_stub fun it hit _ => by have := hkD it hit; omega)
      (NormStep.keeps_stub fun it hit _ => by have := hkeyC it hit; omega)]
    simp only [readingLegs_app_fuse, hT, hDr, hRc, List.append_nil, List.append_assoc]
  · have hc : ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] := ⟨_, h⟩
    rw [if_pos hc, if_pos hc, h, normNaming_stub]
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
    rw [fuse_stub_both _ _ _ _ _ _ _ (NormStep.keeps_stub fun it hit _ => by have := hkA it hit; omega)
      (NormStep.keeps_stub fun it hit _ => by have := hkD it hit; omega)
      (NormStep.keeps_stub fun it hit _ => by have := hkeyC it hit; omega)]
    simp only [readingLegs_app_fuse, hT, hDr, hRc, List.append_nil, List.append_assoc]
  · have hc : ¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] := by rintro ⟨p, hp⟩; rw [h] at hp; simp at hp
    rw [if_neg hc, if_neg hc, h]
    simp only [fuseSteps, List.foldl_nil, normNaming, readingLegs_app_fuse, hT, hDr, hRc, hK0 hc, hK1 hc, List.append_assoc]
  · have hc : ¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] := by rintro ⟨p, hp⟩; rw [h] at hp; simp at hp
    rw [if_neg hc, if_neg hc]
    obtain ⟨R', hR'⟩ := R.ra_head hu hI hD hf hra htx
    obtain ⟨M, hM⟩ := R.Lb_last hu hI hD hf (heq ▸ hra : r.graph.L (r.graph.R (r.m2z d)) ∈ f.1) htx
    rw [← heq] at hM
    -- the rest of the entry starts with the near side and ends with the far side of the crossing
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
    have hA : (NormStep.merge (2 * r.keyBound + 1) (2 * r.keyBound) k₂
        (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length (crossWord (r.m2Wy d).1 p₂ inv₂).length
        (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1).Keeps ((E.map relab).take na ++ moved) := by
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
    have hM' : (NormStep.merge (2 * r.keyBound + 1) (2 * r.keyBound) k₂
        (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length (crossWord (r.m2Wy d).1 p₂ inv₂).length
        (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1).Keeps (Dm.map relab) := by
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
    have hB : (NormStep.merge (2 * r.keyBound + 1) (2 * r.keyBound) k₂
        (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length (crossWord (r.m2Wy d).1 p₂ inv₂).length
        (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1).Keeps ((Erc.map relab).drop nc) := by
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
    have e1 : (E.map relab).take na ++ moved ++ [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] ++
        ((E.map relab).drop na ++ [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++ (Erc.map relab).drop nc) =
        ((E.map relab).take na ++ moved) ++ [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩, ⟨k₂, some false, p₂⟩] ++
          Dm.map relab ++ [⟨k₂, some true, p₂⟩, ⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++
            (Erc.map relab).drop nc := by
      rw [← List.map_drop, hDm, List.map_cons, List.map_append, List.map_singleton, show relab g₀ = _ from hg₀,
        show relab g₁ = _ from hg₁]
      simp
    have hw' := hwr
    rw [h, e1] at hw'
    rw [h, e1, readingLegs_fuse_group₂ ws' N _ hA hM' hB hG hG' (hw' _ List.mem_cons_self), ← e1]
    simp only [readingLegs_app_fuse, hT, hDr, hRc, hK0 hc, hK1 hc, List.append_assoc]
  · have hc : ¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] := by rintro ⟨p, hp⟩; rw [h] at hp; simp at hp
    rw [if_neg hc, if_neg hc]
    obtain ⟨-, hR'⟩ := R.ra_absorb hu hI hD hf hra htx
    obtain ⟨g₀, D', hd₀, hg₀, hD'⟩ := List.map_eq_cons_iff.mp hR'
    have hD'0 : D' = [] := List.map_eq_nil_iff.mp hD'
    subst hD'0
    have hEnd : E.Nodup := faceItems_nodup hI hf hra
    have hg₀E : g₀ ∈ E := List.mem_of_mem_drop (by rw [hd₀]; exact List.mem_cons_self)
    have hkr : kr ∉ r.m2IK d := R.m2Tx_keys_not_IK hu hI kr (by rw [htx]; simp [RTree.keys])
    have exa := R.absorb_excl hu hI hD htx
    have hA : (NormStep.absorb (2 * r.keyBound + 1) (2 * r.keyBound) kr
        (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length ((r.m2Wy d).1.word z).length
        ((r.m2Wy d).1.length + 2)).Keeps ((E.map relab).take na ++ moved) := by
      refine NormStep.keeps_absorb fun it hit => ⟨fun _ => by have := hkA it hit; omega, fun hs hk2 => ?_⟩
      rcases List.mem_append.mp hit with hit | hit
      · rw [← List.map_take] at hit
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
        have hne : a ≠ g₀ := fun e => List.disjoint_take_drop hEnd (le_refl na) ha (e ▸ hd₀ ▸ List.mem_cons_self)
        exact relabel_ks_ne hI _ hf hf hra hra hg₀E (List.mem_of_mem_take ha) (fun _ => hne)
          (by rw [hg₀]; exact Prod.ext hk2 hs)
      · exact hkr (hk2 ▸ (R.moved_keys hu it hit).1)
    have hB : (NormStep.absorb (2 * r.keyBound + 1) (2 * r.keyBound) kr
        (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length ((r.m2Wy d).1.word z).length
        ((r.m2Wy d).1.length + 2)).Keeps ((Erc.map relab).drop nc) := by
      refine NormStep.keeps_absorb fun it hit => ⟨fun _ => by have := hkeyC it hit; omega, fun hs hk2 => ?_⟩
      rw [← List.map_drop] at hit
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
      exact exa f hf _ hrc a (List.mem_of_mem_drop ha) hrcra (Prod.ext hk2 hs)
    have hLg := R.m2St_legs hu hI hps N _ (by rw [h]; exact List.mem_cons_self)
    rw [h] at hLg
    obtain ⟨hwY, hwz⟩ := R.absorb_words hu hI hps htx
    have hkrB : kr < 2 * r.keyBound := m2Tx_keys_lt hI (by rw [htx]; simp [RTree.keys])
    have hG := readingLegs_group_absorb ws' _ hLg (by omega) (p := (r.m2Wy d).2) (p' := (r.m2Wy d).2) hwY hwY hwz
    have e1 : (E.map relab).take na ++ moved ++ [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩] ++
        ((E.map relab).drop na ++ [⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++ (Erc.map relab).drop nc) =
        ((E.map relab).take na ++ moved) ++
          [⟨2 * r.keyBound, some false, (r.m2Wy d).2⟩, ⟨kr, none, z⟩, ⟨2 * r.keyBound, some true, (r.m2Wy d).2⟩] ++
            (Erc.map relab).drop nc := by
      rw [← List.map_drop, hd₀, List.map_singleton, show relab g₀ = _ from hg₀]
      simp
    have hw' := hwr
    rw [h, e1] at hw'
    rw [h, e1, readingLegs_fuse_group ws' N _ hA hB hG (hw' _ List.mem_cons_self), ← e1]
    simp only [readingLegs_app_fuse, hT, hDr, hRc, hK0 hc, hK1 hc, List.append_assoc]

end SymPlGH.Paper.Section14Record
