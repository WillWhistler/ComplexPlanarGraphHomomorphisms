module

public import SymPlGH.Paper.Section14RecordNormRec
public import SymPlGH.Paper.Section14RecordNormRecLive
public import SymPlGH.Paper.Section14RecordMoveWBPieces

/-!
# The entries of the readings, against the state (proof of Lemma 14.23, `Trees`)

Let a record describe an unmarked state with the invariant. The entry of a dart of a face reads the fringe trees of
its edge and then one white corner. So the items of the entry are the items of the stretch of that edge, followed
by one run of the contour of the tree of a vertex between two of its corner leaves (or an end) (`entry_split`): the
white corner lies between two black corners of its vertex, the contour of the tree of the state is the contour of
the tree of the record spelt out by its legs, and items of the trees with distinct legs are determined by their legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Lists -/

theorem dartsOf_val_norm {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) :
    ∀ l : List ℕ, (∀ i ∈ l, i < m) → (dartsOf e l).map (fun x => (e x).val) = l
  | [], _ => rfl
  | i :: l, h => by
    have hi := h i List.mem_cons_self
    have ih := dartsOf_val_norm e l fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [show dartsOf e (i :: l) = e.symm ⟨i, hi⟩ :: dartsOf e l by simp [dartsOf, hi], List.map_cons, ih]
    simp

theorem mem_of_mem_runs {α β : Type} {G : List α} {x : α} :
    ∀ {L : List (α ⊕ β)}, G ∈ contourRuns L → x ∈ G → Sum.inl x ∈ L
  | [], hG, hx => by simp [contourRuns] at hG; subst hG; simp at hx
  | .inr _ :: L, hG, hx => by
    simp only [contourRuns, List.mem_cons] at hG
    rcases hG with rfl | hG
    · simp at hx
    · exact List.mem_cons_of_mem _ (mem_of_mem_runs hG hx)
  | .inl a :: L, hG, hx => by
    obtain ⟨g, gs, h₁, h₂⟩ := runs_cons_inl (β := β) a L
    rw [h₂] at hG
    simp only [List.mem_cons] at hG
    rcases hG with rfl | hG
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_runs (by rw [h₁]; exact List.mem_cons_self) hx)
    · exact List.mem_cons_of_mem _ (mem_of_mem_runs (by rw [h₁]; exact List.mem_cons_of_mem _ hG) hx)

theorem altDarts_getElem {D : Type} {bl : D → Bool} :
    ∀ (l : List D), AltDarts bl l → ∀ (i : ℕ) (h : i < l.length), bl l[i] = decide (i % 2 = 1)
  | [], h, _, _ => absurd h id
  | [w], h, i, hi => by
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    simp only [AltDarts] at h
    simpa using h
  | w :: b :: rest, h, i, hi => by
    obtain ⟨h₁, h₂, h₃⟩ := h
    match i, hi with
    | 0, _ => simpa using h₁
    | 1, _ => simpa using h₂
    | i + 2, hi =>
      simp only [List.getElem_cons_succ]
      rw [altDarts_getElem rest h₃ i (by simp at hi; omega)]
      congr 1
      simp only [eq_iff_iff]
      omega

/-- **A white entry of an alternating list lies between black entries** (or an end). -/
theorem altDarts_split {D : Type} {bl : D → Bool} {A B : List D} {c : D} (h : AltDarts bl (A ++ c :: B))
    (hc : bl c = false) :
    (A = [] ∨ ∃ A₀ a, A = A₀ ++ [a] ∧ bl a = true) ∧ (B = [] ∨ ∃ b B₀, B = b :: B₀ ∧ bl b = true) := by
  have hg := altDarts_getElem _ h
  have hcA : A.length % 2 = 0 := by
    have := hg A.length (by simp)
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero, hc] at this
    by_contra hne
    have : A.length % 2 = 1 := by omega
    simp_all
  refine ⟨?_, ?_⟩
  · rcases List.eq_nil_or_concat A with hA | ⟨A₀, a, hA⟩
    · exact .inl hA
    · rw [List.concat_eq_append] at hA
      subst hA
      refine .inr ⟨A₀, a, rfl, ?_⟩
      have := hg A₀.length (by simp)
      simp only [List.append_assoc, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.singleton_append, List.getElem_cons_zero] at this
      rw [this]
      simp only [List.length_append, List.length_singleton] at hcA
      simp; omega
  · cases B with
    | nil => exact .inl rfl
    | cons b B₀ =>
      refine .inr ⟨b, B₀, rfl, ?_⟩
      have := hg (A.length + 1) (by simp)
      rw [List.getElem_append_right (by omega)] at this
      simp only [show A.length + 1 - A.length = 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [this]; simp; omega

theorem flatten_map_split {D : Type} {ci : D → List (ℕ ⊕ ℕ)} {A B : List D} {c : D} :
    ((A ++ c :: B).map ci).flatten = (A.map ci).flatten ++ ci c ++ (B.map ci).flatten := by
  rw [List.map_append, List.flatten_append, List.map_cons, List.flatten_cons, List.append_assoc]

theorem mem_lookup_getD_key {β : Type} {l : List (ℕ × List β)} {k : ℕ} {x : β}
    (h : x ∈ (l.lookup k).getD []) : ∃ s ∈ l, s.1 = k ∧ x ∈ s.2 := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hk : k = a
    · subst hk
      exact ⟨(k, b), List.mem_cons_self, rfl, by simpa [List.lookup] using h⟩
    · have e : List.lookup k ((a, b) :: l) = List.lookup k l := by
        have : (k == a) = false := by simpa using hk
        simp [List.lookup, this]
      rw [e] at h
      obtain ⟨s, hs, hsk, hx⟩ := ih h
      exact ⟨s, List.mem_cons_of_mem _ hs, hsk, hx⟩

/-! ## The entries -/

section Entries

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- The trees of the diagram of a record are its trees. -/
theorem Record.ctrees_eq_map (r : Record) (nm : Naming) :
    r.ctrees nm = r.rtrees.map fun t => t.toCTree r.program nm := by
  simp [Record.ctrees, Record.rtrees, List.map_flatMap, Function.comp_def]

/-- **The items of the trees have distinct nonempty legs.** -/
theorem items_legs_nodup (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hs : StageInv K letters r) :
    ((r.rtrees.flatMap RTree.ritems).flatMap (RItem.legs r.program nm)).Nodup ∧
      ∀ it ∈ r.rtrees.flatMap RTree.ritems, it.legs r.program nm ≠ [] := by
  have hlegs := hd.2.2.2.2.1
  have e₁ : (r.ctrees nm).flatMap CTree.legs = (r.rtrees.flatMap RTree.ritems).flatMap (RItem.legs r.program nm) := by
    rw [Record.ctrees_eq_map, List.flatMap_map, List.flatMap_assoc]
    refine List.flatMap_congr fun t ht => ?_
    rw [RTree.legs_toCTree _ _ t (hs.fit t ht)]
    rfl
  refine ⟨by rw [← e₁]; exact hlegs.nodup_iff.mp hu.legs_nodup, fun it hit => ?_⟩
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
  rw [RTree.ritems_eq] at hit
  obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.mp hit
  cases y with
  | inr c => simp at hy'
  | inl it' =>
    simp only [Sum.getLeft?_inl, Option.some.injEq] at hy'
    subst hy'
    obtain ⟨-, hnode⟩ := RTree.citems_facts t (hs.treesBelow t ht) _ hy
    have hw := hs.wordsNonempty _ hnode
    simp only [RItem.legs, names, ne_eq, List.map_eq_nil_iff, List.range_eq_nil, List.length_eq_zero_iff]
    exact hw

/-- **The legs of the hanging trees of a stretch** are the legs of the fringe of its edge. -/
theorem fringe_legs (hd : DenotesE Kt K r nm e st) (hs : StageInv K letters r) (d : Dt) :
    (st.fringes d).flatMap (fun f => f.2.legs) = readingLegs r.program nm (r.stretchItems (e d).val) := by
  have hfr := hd.2.1.2.2.2.2.2.2.1 d
  unfold Record.stretchItems
  rw [readingLegs, List.flatMap_assoc]
  have key : ∀ (L : List (Bool × CTree)) (M : List (Bool × RTree)), (∀ g ∈ M, ∃ s ∈ r.stretches, g ∈ s.2) →
      List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
        CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) L M →
      L.flatMap (fun f => f.2.legs) = M.flatMap fun g => g.2.ritems.flatMap (RItem.legs r.program nm) := by
    intro L
    induction L with
    | nil => intro M _ h; obtain rfl := List.forall₂_nil_left_iff.mp h; rfl
    | cons f L ih =>
      intro M hM h
      cases h with
      | cons hfg h' =>
        rename_i g M'
        simp only [List.flatMap_cons]
        obtain ⟨s, hs', hg⟩ := hM g List.mem_cons_self
        have hgt : g.2 ∈ r.rtrees :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs', List.mem_map_of_mem hg⟩)
        rw [hfg.2.1.legs, RTree.legs_toCTree _ _ _ (hs.fit _ hgt),
          ih M' (fun g' hg' => hM g' (List.mem_cons_of_mem _ hg')) h']
        rfl
  exact key _ _ (fun g hg => by obtain ⟨s, hs, -, hx⟩ := mem_lookup_getD_key hg; exact ⟨s, hs, hx⟩) hfr

/-- **The items of an entry**: the items of the stretch of the edge, then one run of the contour of the tree of a
vertex. -/
theorem entry_split (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hs : StageInv K letters r)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {ds : List Dt} {R : List ℕ → ℂ}
    {reading : List (ℕ ⊕ ℕ)} (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f ds R reading)
    (hwhite : ∀ w ∈ ds, st.C.faceColour w = false) :
    ∀ its ∈ f.2.1, ∃ i, ∃ t ∈ r.vertexTrees.map Prod.snd, ∃ G ∈ contourRuns t.citems,
      its = r.stretchItems i ++ G := by
  intro its hits
  obtain ⟨hF, j, t₀, hds, -, -⟩ := hm
  set D := dartsOf e f.1 with hD
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hs.facesNodup.2.1 f hf i hi
  have hval := dartsOf_val_norm e f.1 hlt
  have hlenD : D.length = f.1.length := by rw [← hval, List.length_map]
  have hlen : f.2.1.length = f.1.length := hs.facesNodup.2.2 f hf
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hits
  have hkD : k < D.length := by omega
  have hzip : k < (D.zip (D.rotate (D.length - 1))).length := by simp; omega
  have hent := (List.forall₂_iff_get.mp hF).2 k hzip hk
  simp only [List.get_eq_getElem, List.getElem_zip] at hent
  set w := D[k]
  set w' := (D.rotate (D.length - 1))[k]'(by simp; omega)
  have hew : (e w).val = f.1[k] := by
    have := congrArg (·[k]?) hval
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem hkD, List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  -- the stretch at the front
  have hstart := hs.entriesStart f hf (f.1[k], f.2.1[k]) (by
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp; omega, by simp⟩)
  obtain ⟨rest, hrest⟩ := hstart
  simp only at hrest
  have hR := hd.2.1.2.1 w
  have hSI : r.stretchItems (r.graph.right.getD (f.1[k]) 0) = r.stretchItems (e (st.S.right w)).val := by
    rw [hR, hew]
  rw [hSI] at hrest
  -- the white corner
  have hlegsF := fringe_legs hd hs (st.S.right w)
  have hsegeq : st.seg (st.S.right w') = (readingLegs r.program nm rest).map Sum.inl := by
    have h' := hent
    simp only [Deco.entry, OState.frame, OState.deco, Deco.fringeLegs] at h'
    rw [hlegsF, ← hrest, readingLegs_append, List.map_append] at h'
    exact List.append_cancel_left h'
  set c := st.S.right w'
  have hw'mem : w' ∈ ds := by
    rw [hds, List.mem_rotate]
    exact List.mem_rotate.mp (List.getElem_mem _)
  have hcw : st.black c = false := by rw [OState.black_right]; exact hwhite w' hw'mem
  obtain ⟨u, hu', hcu⟩ := uinv_white_mem hu hcw
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hcu
  have halt := uinv_altDarts hu hu'
  rw [hAB] at halt
  obtain ⟨hA, hB⟩ := altDarts_split halt hcw
  have hitems := hu.items u hu'
  rw [hAB, flatten_map_split] at hitems
  have hcc : st.cornerItems c = (readingLegs r.program nm rest).map Sum.inl := by
    simp [OState.cornerItems, hcw, hsegeq]
  rw [hcc] at hitems
  have hrun : readingLegs r.program nm rest ∈ contourRuns u.tree.items := by
    refine mem_runs_of_split hitems ?_ ?_
    · rcases hA with rfl | ⟨A₀, a, rfl, ha⟩
      · exact .inl rfl
      · exact .inr ⟨(A₀.map st.cornerItems).flatten, st.cname a, by simp [OState.cornerItems, ha]⟩
    · rcases hB with rfl | ⟨b, B₀, rfl, hb⟩
      · exact .inl rfl
      · exact .inr ⟨st.cname b, (B₀.map st.cornerItems).flatten, by simp [OState.cornerItems, hb]⟩
  -- the record tree of the vertex
  obtain ⟨vs, hperm, hvs⟩ := hd.2.1.2.2.2.2.2.1
  obtain ⟨vr, hvr, hmatch⟩ : ∃ vr ∈ r.vertexTrees, CTree.Matches Kt (st.C.shore u.root) u.tree
      (vr.2.toCTree r.program nm) := by
    have hu'' : u ∈ vs := hperm.mem_iff.mpr hu'
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hu''
    exact ⟨r.vertexTrees[n]'(by rw [← hvs.length_eq]; exact hn), List.getElem_mem _,
      ((List.forall₂_iff_get.mp hvs).2 n hn _).2⟩
  have hvt : vr.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hvr)
  rw [hmatch.1.1, RTree.items_toCTree _ _ _ (hs.fit _ hvt),
    runs_flatMap (cexp r.program nm) (RItem.legs r.program nm) id (fun _ => rfl) (fun _ => rfl)] at hrun
  obtain ⟨G, hG, hGl⟩ := List.mem_map.mp hrun
  refine ⟨(e (st.S.right w)).val, vr.2, List.mem_map_of_mem hvr, G, hG, ?_⟩
  rw [← hrest]
  congr 1
  obtain ⟨hnd, hne⟩ := items_legs_nodup hd hu hs
  refine items_eq_of_legs hnd hne rest G (fun x hx => ?_) (fun x hx => ?_) hGl.symm
  · refine hs.itemsOfTrees x ?_
    refine List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨f.2.1[k], List.getElem_mem hk, ?_⟩⟩
    rw [← hrest]; exact List.mem_append_right _ hx
  · have := mem_of_mem_runs hG hx
    refine List.mem_flatMap.mpr ⟨vr.2, hvt, ?_⟩
    rw [RTree.ritems_eq]
    exact List.mem_filterMap.mpr ⟨_, this, rfl⟩

end Entries

end SymPlGH.Paper.Section14Record
