module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeShapeContent
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsContent

/-!
# The unshaded bigon on records: the shape of the two faces of the merge (Theorem 14.10)

At the dart `d` of a white bigon `[d, φ d]` of a state described by a record, whose vertex has the root crossing of
the visit above the chain of the deleted `P`: the face beyond the stem and the disk are two faces, `P` has its far side
after the stretch in the entry of its dart exactly when it has its crossing, and the disk reads the near side of the
root crossing, then the near side of `P` (`mergeContentShape_of_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Shape

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
  (hD : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hS : StageInv K letters r)

/-- A list without repetition of two members, each of its members one of them, is the two in some order. -/
theorem eq_pair_of_mem {α : Type} {l : List α} (hnd : l.Nodup) {x y : α} (hl : ∀ z ∈ l, z = x ∨ z = y) (hx : x ∈ l)
    (hy : y ∈ l) (hxy : x ≠ y) : l = [x, y] ∨ l = [y, x] := by
  match l, hnd, hl, hx, hy with
  | [], _, _, hx, _ => exact absurd hx List.not_mem_nil
  | [z], _, _, hx, hy =>
    simp only [List.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  | [z₁, z₂], hnd, hl, hx, hy =>
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx hy
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      at hnd
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hxy
  | z₁ :: z₂ :: z₃ :: l, hnd, hl, _, _ =>
    exfalso
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    have h₁ := hl z₁ (by simp)
    have h₂ := hl z₂ (by simp)
    have h₃ := hl z₃ (by simp)
    rcases h₁ with rfl | rfl <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;> simp_all

include hD hu hS

/-- **The shape of the two faces of the merge, with the exact readings of the disk.** -/
theorem merge_shape_core (d : Dt) (vis : Bool)
    (hkb : st.black (st.S.left⁻¹ (st.S.left⁻¹ d)) = true) (hdw : st.C.faceColour d = false)
    (hφφ : facePerm st.S (facePerm st.S d) = d) (hφd : facePerm st.S d ≠ d)
    (hkd : st.S.left⁻¹ (st.S.left⁻¹ d) ≠ d) (hkφ : st.S.left⁻¹ (st.S.left⁻¹ d) ≠ facePerm st.S d)
    {W W' : Word} {a b c a' b' : List ℕ} (hshape : MergeShape r nm (e d).val (r.mgRoot (e d).val vis) W' a' b')
    (hroot : MergeRootOK r.program nm (r.mgRoot (e d).val vis) W a b)
    (hX : ∃ w ∈ r.vertexTrees, w.1 = (e d).val)
    (hent₁ : itemLegs (st.deco.entry d (facePerm st.S d)) = a ++ c)
    (hent₂ : itemLegs (st.deco.entry (facePerm st.S d) d) = [])
    (hchain : ∀ w ∈ r.vertexTrees, w.1 = (e d).val → ∀ (body Ar : RTree) (rest : RForest),
      w.2 = wrapRoot (r.mgRoot (e d).val vis) body → (body = .equality (.cons Ar rest) ∨ body = Ar) →
      Ar.chainTo (r.mgKzN (e d).val) = true →
      (∃ κ p inv, Ar = .crossing κ p inv (.corner (r.mgKzN (e d).val)) ∧
        c = names nm κ nearSide 0 (crossWord r.program p inv).length) ∨
      (Ar = .corner (r.mgKzN (e d).val) ∧ c = [])) :
    MergeContentShape r (e d).val vis ∧
      (∀ κ p, r.mgS (e d).val vis = [⟨κ, some true, p⟩] →
        Record.faceReading (r.mgFD (e d).val) = rootItems (r.mgRoot (e d).val vis) ++ [⟨κ, some false, p⟩] ∧
          r.mgDiskPre (e d).val vis = rootItems (r.mgRoot (e d).val vis)) ∧
      (r.mgS (e d).val vis = [] → Record.faceReading (r.mgFD (e d).val) = rootItems (r.mgRoot (e d).val vis)) := by
  set i := (e d).val with hi
  set kz := st.S.left⁻¹ (st.S.left⁻¹ d) with hkzdef
  have hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0 := hD.2.1.1
  have hR : ∀ x, (e (st.S.right x)).val = r.graph.right.getD (e x) 0 := hD.2.1.2.1
  have hkz : r.graph.mgKz i = (e kz).val := by
    show r.graph.Linv (r.graph.Linv (e d).val) = _
    rw [DartCode.Linv_enum e hL, DartCode.Linv_enum e hL]
  have hcn : r.mgKzN i = st.cname kz := by
    show r.graph.cornerNames.getD (r.graph.mgKz i) 0 = _
    rw [hkz, ← hD.2.1.2.2.2.2.1 kz hkb]
  have hnd := hS.facesNodup.1
  obtain ⟨hTnd, hTL, hTw⟩ := treeItems_facts_stage hu hS hD
  -- the tree of the vertex of `d`
  obtain ⟨w₀, hf₀⟩ : ∃ w₀, r.vertexTrees.find? (fun v => decide (v.1 = i)) = some w₀ := by
    obtain ⟨w, hw, h1⟩ := hX
    exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨w, hw, by simp [h1]⟩)
  have hw₀ : w₀ ∈ r.vertexTrees := List.mem_of_find?_eq_some hf₀
  have hw₀1 : w₀.1 = i := by simpa using List.find?_some hf₀
  have hTX : r.mgTreeX i = w₀.2 := by unfold Record.mgTreeX; rw [hf₀]; rfl
  obtain ⟨body, Ar, rest, hw2, hbody, hAr⟩ := hshape.treeX w₀ hw₀ hw₀1
  -- the two faces
  obtain ⟨fB, hfB, hkfB, dsB, RB, rdB, hmB, hcB⟩ := spot_faceMatch hD hu (black_dart_white hkb)
  obtain ⟨fD, hfD, hifD, dsD, RD, rdD, hmD, hcD⟩ := spot_faceMatch hD hu hdw
  have hkfB' : r.graph.mgKz i ∈ fB.1 := hkz ▸ hkfB
  obtain ⟨hBlt, hBget⟩ := faces_findIdx_getD (([], [], 0) : List ℕ × List (List RItem) × ℕ) r.faces hnd fB hfB _ hkfB'
  obtain ⟨hDlt, hDget⟩ := faces_findIdx_getD (([], [], 0) : List ℕ × List (List RItem) × ℕ) r.faces hnd fD hfD _ hifD
  have hFB : r.mgFB i = fB := hBget
  have hFD : r.mgFD i = fD := hDget
  have huniq : ∀ f ∈ r.faces, ∀ g ∈ r.faces, ∀ j, j ∈ f.1 → j ∈ g.1 → f = g := fun f hf g hg j hjf hjg => by
    rw [← (faces_findIdx_getD (([], [], 0) : List ℕ × List (List RItem) × ℕ) r.faces hnd f hf j hjf).2,
      (faces_findIdx_getD (([], [], 0) : List ℕ × List (List RItem) × ℕ) r.faces hnd g hg j hjg).2]
  -- the darts of the disk
  obtain ⟨hDnd, hDlt', hDlen⟩ := face_facts hS hfD
  have hdD : d ∈ dsD := by
    obtain ⟨-, j, -, hj, -⟩ := hmD
    rw [hj, List.mem_rotate, mem_dartsOf]; exact hifD
  have hmemD : ∀ x, x ∈ dsD ↔ (e x).val ∈ fD.1 := fun x => by
    obtain ⟨-, j, -, hj, -⟩ := hmD
    rw [hj, List.mem_rotate, mem_dartsOf]
  have hφD : facePerm st.S d ∈ dsD := hcD.apply_mem hdD
  have hφinv : (facePerm st.S)⁻¹ d = facePerm st.S d := by
    rw [Equiv.Perm.inv_eq_iff_eq, hφφ]
  -- the entries of the disk
  have hentD : ∀ x, (e x).val ∈ fD.1 →
      itemLegs (st.deco.entry x ((facePerm st.S)⁻¹ x)) = readingLegs r.program nm (faceItems fD (e x).val) := by
    intro x hx
    have := faceMatch_entry e hmD hcD hDnd hDlt' hDlen hx
    exact (congrArg itemLegs this).trans (itemLegs_map_inl _)
  have hlD : ∀ j ∈ fD.1, ∀ it ∈ faceItems fD j, it ∈ r.treeItems := fun j hj it h =>
    hS.itemsOfTrees it (mem_allItems hfD hj hDnd hDlen h)
  have hφiD : (e (facePerm st.S d)).val ∈ fD.1 := (hmemD _).1 hφD
  have hLd : readingLegs r.program nm (faceItems fD i) = a ++ c := by
    rw [← hentD d hifD, hφinv, hent₁]
  have hφnil : faceItems fD (e (facePerm st.S d)).val = [] := by
    refine items_nil_of_legs (nm := nm) (fun it h => (hTw it (hlD _ hφiD it h)).2) ?_
    rw [← hentD _ hφiD, show (facePerm st.S)⁻¹ (facePerm st.S d) = d by simp, hent₂]
  have hiφ : i ≠ (e (facePerm st.S d)).val := fun h => hφd (e.injective (Fin.ext h)).symm
  have hpair : fD.1 = [i, (e (facePerm st.S d)).val] ∨ fD.1 = [(e (facePerm st.S d)).val, i] := by
    refine eq_pair_of_mem hDnd (fun z hz => ?_) hifD hφiD hiφ
    have hz' : e.symm ⟨z, hDlt' z hz⟩ ∈ dsD := (hmemD _).2 (by simpa using hz)
    rcases cycleList_two hcD hdD hφφ _ hz' with h | h
    · left; rw [hi, ← h]; simp
    · right; rw [← h]; simp
  have hlen2 : fD.2.1.length = 2 := by
    rw [hDlen]; rcases hpair with h | h <;> rw [h] <;> rfl
  have hread : Record.faceReading fD = faceItems fD i := faceReading_two hpair hiφ hlen2 hφnil
  -- the two faces apart
  have hfB_ne : r.faceIdx (r.graph.mgKz i) ≠ r.faceIdx i := by
    intro h
    have hBD : fB = fD := by
      rw [← hBget, ← hDget]
      exact congrArg (fun j => r.faces.getD j (([], [], 0) : List ℕ × List (List RItem) × ℕ)) h
    have hkD : kz ∈ dsD := (hmemD kz).2 (hBD ▸ hkfB)
    rcases cycleList_two hcD hdD hφφ _ hkD with h' | h'
    · exact hkd h'
    · exact hkφ h'
  -- the items of the near side of the root crossing
  have hw₀r : w₀.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hw₀)
  have hρ : ∀ l : List RItem, (∀ it ∈ l, it ∈ r.treeItems) → readingLegs r.program nm l = a →
      l = rootItems (r.mgRoot i vis) := by
    intro l hl hla
    revert hroot hw2
    cases r.mgRoot i vis with
    | none =>
      intro hroot _
      obtain ⟨-, rfl, -⟩ := hroot
      exact items_nil_of_legs (fun it h => (hTw it (hl it h)).2) hla
    | some x =>
      intro hroot hw2
      obtain ⟨hW, ha, hb, hne⟩ := hroot
      have hWne : W ≠ [] := by
        intro hW0
        apply hne
        refine ⟨hW0, ?_, ?_⟩
        · rw [← ha, hW0]; rfl
        · rw [← hb, hW0]; rfl
      set g : RItem := ⟨x.1, some false, x.2.1⟩ with hg
      have hgT : g ∈ r.treeItems := by
        refine List.mem_flatMap.mpr ⟨w₀.2, hw₀r, ?_⟩
        rw [hw2]
        simp [wrapRoot, RTree.ritems, hg]
      have hgl : g.legs r.program nm = a := by
        rw [← ha, ← hW]
        show names nm x.1 nearSide 0 (r.program.word x.2.1).length = _
        rw [length_crossWord]
      obtain ⟨m, hm⟩ : ∃ m, W.length = m + 1 := ⟨W.length - 1, by
        have := List.length_pos_of_ne_nil hWne; omega⟩
      have hhd : readingLegs r.program nm l = nm g.key g.sideCode 0 :: (names nm x.1 nearSide 1 m) := by
        rw [hla, ← ha, hm]
        simp [names, List.range_succ_eq_map, hg, RItem.sideCode, Function.comp_def, Nat.add_comm]
      obtain ⟨l', rfl⟩ := head_of_legs r.program nm hTnd hTL (fun it h => (hTw it h).2) hl hgT hhd
      have hl' : readingLegs r.program nm l' = [] := by
        have : g.legs r.program nm ++ readingLegs r.program nm l' = a := by simpa [readingLegs] using hla
        rw [hgl] at this
        simpa using this
      rw [items_nil_of_legs (fun it h => (hTw it (hl it (List.mem_cons_of_mem _ h))).2) hl']
      rfl
  have hlDi : ∀ it ∈ faceItems fD i, it ∈ r.treeItems := hlD i hifD
  have hEntry : r.mgEntry i = faceItems fB (e kz).val := by
    show (r.mgFB i).2.1.getD ((r.mgFB i).1.idxOf (r.graph.mgKz i)) [] = _
    rw [hFB, hkz]; rfl
  have hN₀ : r.mgN₀ i = r.passNR (e kz).val := by
    show (r.stretchItems (r.graph.R (r.graph.mgKz i))).length = _
    rw [hkz]; rfl
  rcases hchain w₀ hw₀ hw₀1 body Ar rest hw2 hbody hAr with ⟨κ, p, inv, hArE, hc⟩ | ⟨hArE, hc⟩
  · -- the deleted `P` has its crossing
    have hPK : r.mgPKey i vis = some κ := by
      unfold Record.mgPKey
      rw [hTX, hw2, pKey_wrapRoot]
      exact (bodyChainKey_chain hbody).1 κ p inv hArE
    have hHas : r.mgHasP i vis = true := by unfold Record.mgHasP; rw [hPK]; rfl
    have hcc : w₀.2.cornerCrossing (st.cname kz) = some (κ, p, inv) := by
      rw [hw2, ← hcn]; exact cornerCrossing_chain _ hbody hArE
    obtain ⟨f₁, hf₁, hkf₁, l, hl⟩ := merge_far hD hu hS hkb hw₀ hcc
    have hf₁B : f₁ = fB := huniq f₁ hf₁ fB hfB _ hkf₁ hkfB
    have hSeq : r.mgS i vis = [⟨κ, some true, p⟩] := by
      unfold Record.mgS
      rw [hHas, hEntry, hN₀, ← hf₁B, hl]
      rfl
    obtain ⟨f₂, hf₂, hdf₂, l₂, hl₂⟩ := merge_near hD hu hS hkb hw₀ hcc
    have hLL : st.S.left (st.S.left kz) = d := by simp [hkzdef]
    rw [hLL] at hdf₂ hl₂
    have hf₂D : f₂ = fD := huniq f₂ hf₂ fD hfD _ hdf₂ hifD
    rw [hf₂D] at hl₂
    have hPl : (⟨κ, some false, p⟩ : RItem).legs r.program nm = c := by
      rw [hc]; show names nm κ nearSide 0 (r.program.word p).length = _; rw [length_crossWord]
    have hl₂a : readingLegs r.program nm l₂ = a := by
      have h := hLd
      rw [hl₂] at h
      simp only [readingLegs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
      rw [show RItem.legs r.program nm ⟨κ, some false, p⟩ = c from hPl] at h
      exact List.append_cancel_right h
    have hl₂ρ := hρ l₂ (fun it h => hlDi it (by rw [hl₂]; exact List.mem_append_left _ h)) hl₂a
    have hread' : Record.faceReading fD = rootItems (r.mgRoot i vis) ++ [⟨κ, some false, p⟩] := by
      rw [hread, hl₂, hl₂ρ]
    have hkeys : ∀ it ∈ rootItems (r.mgRoot i vis), it.key ≠ κ := by
      intro it hit
      have hknd := (List.nodup_flatMap.mp hS.keysNodup).1 w₀.2 hw₀r
      revert hit hw2
      cases r.mgRoot i vis with
      | none => intro _ hit; simp [rootItems] at hit
      | some x =>
        intro hw2 hit
        simp only [rootItems, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hit
        subst hit
        rw [hw2] at hknd
        simp only [wrapRoot, RTree.keys, List.nodup_cons] at hknd
        intro hx
        have hx' : x.1 = κ := hx
        exact hknd.1 (hx' ▸ keys_chain hbody hArE)
    have hPre : r.mgDiskPre i vis = rootItems (r.mgRoot i vis) := by
      unfold Record.mgDiskPre
      rw [hPK, hFD, hread']
      show List.takeWhile (fun it => decide (it.key ≠ κ)) (rootItems (r.mgRoot i vis) ++ [⟨κ, some false, p⟩]) = _
      rw [List.takeWhile_append_of_pos (fun it hit => by simpa using hkeys it hit)]
      simp
    have hMCS : MergeContentShape r i vis :=
      { fB_lt := hBlt, fD_lt := hDlt, fB_ne := hfB_ne, kz_mem := by rw [hFB]; exact hkfB'
        s_iff := by rw [hSeq, hHas]; simp
        far := fun it hit => by
          rw [hSeq] at hit
          obtain rfl := (List.singleton_inj.mp hit).symm
          exact ⟨κ, p, hPK, rfl, [], by rw [hFD, hread', hPre], by rw [hPre, List.append_nil]⟩
        bare := fun h => by rw [hSeq] at h; exact absurd h (List.cons_ne_nil _ _) }
    refine ⟨hMCS, fun κ' p' h => ?_, fun h => by rw [hSeq] at h; exact absurd h (List.cons_ne_nil _ _)⟩
    rw [hSeq] at h
    obtain ⟨rfl, rfl⟩ : κ = κ' ∧ p = p' := by simpa using h
    exact ⟨by rw [hFD, hread'], hPre⟩
  · -- the deleted `P` is bare
    have hPK : r.mgPKey i vis = none := by
      unfold Record.mgPKey
      rw [hTX, hw2, pKey_wrapRoot]
      exact (bodyChainKey_chain hbody).2 hArE
    have hHas : r.mgHasP i vis = false := by unfold Record.mgHasP; rw [hPK]; rfl
    have hSeq : r.mgS i vis = [] := by
      unfold Record.mgS; rw [hHas]; simp
    have hdρ : faceItems fD i = rootItems (r.mgRoot i vis) := hρ _ hlDi (by rw [hLd, hc, List.append_nil])
    have hMCS : MergeContentShape r i vis :=
      { fB_lt := hBlt, fD_lt := hDlt, fB_ne := hfB_ne, kz_mem := by rw [hFB]; exact hkfB'
        s_iff := by rw [hSeq, hHas]; simp
        far := fun it hit => by rw [hSeq] at hit; exact absurd hit.symm (List.cons_ne_nil _ _)
        bare := fun _ => by rw [hFD, hread, hdρ] }
    exact ⟨hMCS, fun κ' p' h => by rw [hSeq] at h; exact absurd h.symm (List.cons_ne_nil _ _),
      fun _ => by rw [hFD, hread, hdρ]⟩


/-- **The shape of the two faces of the merge read off the state** at the dart `d` of a white bigon `[d, φ d]`: the
corner at `L⁻¹ L⁻¹ d` is black (the deleted `P`), the entry of `d` reads the near side `a` of the root strip and the
legs `c`, and the entry of `φ d` reads nothing; the tree of the vertex of `d` is the root crossing of the visit above
the chain of `P`, whose near side is `c` (none when `P` is bare). -/
theorem mergeContentShape_of_state (d : Dt) (vis : Bool)
    (hkb : st.black (st.S.left⁻¹ (st.S.left⁻¹ d)) = true) (hdw : st.C.faceColour d = false)
    (hφφ : facePerm st.S (facePerm st.S d) = d) (hφd : facePerm st.S d ≠ d)
    (hkd : st.S.left⁻¹ (st.S.left⁻¹ d) ≠ d) (hkφ : st.S.left⁻¹ (st.S.left⁻¹ d) ≠ facePerm st.S d)
    {W W' : Word} {a b c a' b' : List ℕ} (hshape : MergeShape r nm (e d).val (r.mgRoot (e d).val vis) W' a' b')
    (hroot : MergeRootOK r.program nm (r.mgRoot (e d).val vis) W a b)
    (hX : ∃ w ∈ r.vertexTrees, w.1 = (e d).val)
    (hent₁ : itemLegs (st.deco.entry d (facePerm st.S d)) = a ++ c)
    (hent₂ : itemLegs (st.deco.entry (facePerm st.S d) d) = [])
    (hchain : ∀ w ∈ r.vertexTrees, w.1 = (e d).val → ∀ (body Ar : RTree) (rest : RForest),
      w.2 = wrapRoot (r.mgRoot (e d).val vis) body → (body = .equality (.cons Ar rest) ∨ body = Ar) →
      Ar.chainTo (r.mgKzN (e d).val) = true →
      (∃ κ p inv, Ar = .crossing κ p inv (.corner (r.mgKzN (e d).val)) ∧
        c = names nm κ nearSide 0 (crossWord r.program p inv).length) ∨
      (Ar = .corner (r.mgKzN (e d).val) ∧ c = [])) :
    MergeContentShape r (e d).val vis :=
  (merge_shape_core hD hu hS d vis hkb hdw hφφ hφd hkd hkφ hshape hroot hX hent₁ hent₂ hchain).1

end Shape

end SymPlGH.Paper.Section14Record
