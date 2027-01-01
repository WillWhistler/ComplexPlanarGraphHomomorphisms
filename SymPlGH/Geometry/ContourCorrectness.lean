module

public import SymPlGH.Geometry.ContourCode

/-!
# Correctness of the contour code of a spanning forest

Lemmas 17.22 and 15.7 and Section 13.

For pairing-closed tree flags forming a spanning forest of a well-formed planar map, the code
`contourCodeFrom` written from the flags, the contour table and the pairing table satisfies
every clause of `ContourCorrect` (`contourCorrect_of_forest`): one root per cycle of the
contour step, hence per component (`contour_counts`); the walks are the cycles; the off-tree
and tree words are noncrossing and closed, so the stack scans are cap orders.
-/

@[expose] public section

namespace SymPlGH.Geometry

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation Equiv
open SymPlGH.Algorithm.Pfaffian

/-- Attaching and mapping back recovers the list. -/
theorem attach_map_val_mk {n : ℕ} (X : List (Fin n)) (hc : ∀ a ∈ X.map Fin.val, a < n) :
    ((X.map Fin.val).attach.map fun a => (⟨a.1, hc a.1 a.2⟩ : Fin n)) = X := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  apply Fin.ext
  simp

/-- Flat-mapping an attached list by a function that agrees with `G` is flat-mapping the list by
    `G`. -/
theorem flatMap_attach_eq {β γ : Type*} (l : List β) (P : β → Prop) (hP : ∀ x ∈ l, P x)
    (F : (x : β) → P x → List γ) (G : β → List γ) (hFG : ∀ x h, F x h = G x) :
    (l.attach.flatMap fun x => F x.1 (hP x.1 x.2)) = l.flatMap G := by
  have : (fun x : {x // x ∈ l} => F x.1 (hP x.1 x.2)) = fun x => G x.1 :=
    funext fun x => hFG _ _
  rw [this]
  have h2 := List.flatMap_map (f := Subtype.val) (g := G) l.attach
  rw [List.attach_map_subtype_val] at h2
  rw [← h2]

/-- Attaching a list of values recovers the corresponding list. -/
theorem attach_map_eq {n : ℕ} (X : List ℕ) (Y : List (Fin n)) (hX : X = Y.map Fin.val)
    (hc : ∀ a ∈ X, a < n) : (X.attach.map fun a => (⟨a.1, hc a.1 a.2⟩ : Fin n)) = Y := by
  subst hX
  exact attach_map_val_mk Y hc

/-- The contour walk depends only on the dart. -/
theorem contourWalk_mk_eq (M : MapCode) (f : Fin M.dartCount → Bool) (r : Fin M.dartCount)
    {e1 : ℕ} (h : e1 < M.dartCount) (he : e1 = r.val) (k : ℕ) :
    contourWalk M f ⟨e1, h⟩ k = contourWalk M f r k := by
  subst he; rfl

variable (M : MapCode) (flags : List Bool)

/-- The flag function of a flag list. -/
def flagOf : Fin M.dartCount → Bool := fun d => flags[d.val]?.getD false

variable {M flags}

/-- **The contour code of a spanning forest is correct.** -/
theorem contourCorrect_of_forest (hM : M.WellFormed) (plane : M.IsPlanar)
    (hlen : flags.length = M.dartCount)
    (hf : ∀ a, flagOf M flags (M.pairing a) = flagOf M flags a)
    (connects : (treeMap M (flagOf M flags)).componentCount = M.componentCount)
    (acyclic : M.vertexCount = treeDartCount M (flagOf M flags) / 2 + M.componentCount) :
    ContourCorrect M (contourCodeFrom flags (numericSuccessorTable (contourStep M (flagOf M flags)))
      (numericSuccessorTable M.pairing)) := by
  set f := flagOf M flags with hfdef
  set c := contourPerm M hM f hf
  have hcf : (c : Fin M.dartCount → Fin M.dartCount) = contourStep M f :=
    funext (contourPerm_apply M hM f hf)
  have htab : numericSuccessorTable (contourStep M f) = numericSuccessorTable c := by rw [hcf]
  set table := numericSuccessorTable (contourStep M f)
  set pt := numericSuccessorTable M.pairing
  have hgetD : ∀ d : Fin M.dartCount, flags.getD d.val false = f d := fun d => by
    simp [hfdef, flagOf, List.getD_eq_getElem?_getD]
  -- roots
  let rootsF : List (Fin M.dartCount) := (List.finRange M.dartCount).filter
    fun d => decide (d.val = (permutationOrbitId (contourStep M f) d).val)
  have hroots : numericVertexRepresentatives.run table = rootsF.map Fin.val := by
    have := numericVertexRepresentatives_mapCode ⟨M.dartCount, contourStep M f, id⟩
    exact this
  have hroot_fix : ∀ r ∈ rootsF, permutationOrbitId c r = r := by
    intro r hr
    have := (List.mem_filter.1 hr).2
    rw [← hcf] at this
    exact (Fin.ext (of_decide_eq_true this)).symm
  -- the walk of a root
  let L : Fin M.dartCount → ℕ := fun r => (numericOrbitTour table r.val).length
  let walkOf : Fin M.dartCount → List (Fin M.dartCount) := fun r => contourWalk M f r (L r)
  have hwalk : ∀ r, walkOf r = (List.range (L r)).map fun t => (c ^ t) r := fun r =>
    contourWalk_eq M hM f hf r (L r)
  have hfacts : ∀ r : Fin M.dartCount, 0 < L r ∧ (c ^ L r) r = r ∧ (walkOf r).Nodup ∧
      ∀ y, y ∈ walkOf r ↔ c.SameCycle r y := by
    intro r
    have := tour_facts c r
    simp only [L, walkOf, htab] at this ⊢
    rw [contourWalk_eq M hM f hf]
    exact this
  have htour : ∀ r : Fin M.dartCount, numericOrbitTour table r.val = (walkOf r).map Fin.val := by
    intro r
    rw [hwalk]
    have := tour_eq_walk c r
    simp only [L, htab] at this ⊢
    exact this
  -- the code
  set code := contourCodeFrom flags table pt with hcode
  let g : Fin M.dartCount → ℕ × ℕ × List ℕ × List ℕ := fun r =>
    (r.val, L r,
      (capScanN pt [] ((numericOrbitTour table r.val).filter fun x => !flags.getD x false)).2,
      (capScanN pt [] ((numericOrbitTour table r.val).filter fun x => flags.getD x false)).2)
  have hcode2 : code.2 = rootsF.map g := by
    simp only [code, contourCodeFrom, hroots, List.map_map]
    rfl
  have hmem : ∀ e ∈ code.2, ∃ r ∈ rootsF, e = g r := by
    intro e he
    rw [hcode2] at he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
    exact ⟨r, hr, rfl⟩
  have hflag : (fun d : Fin M.dartCount => code.1[d.val]?.getD false) = f := rfl
  -- the two words
  have hoff : ∀ r : Fin M.dartCount, ((numericOrbitTour table r.val).filter
      fun x => !flags.getD x false) = (contourWord M f r (L r)).map Fin.val := by
    intro r
    rw [htour, contourWord, List.filter_map]
    congr 1
  have htree : ∀ r : Fin M.dartCount, ((numericOrbitTour table r.val).filter
      fun x => flags.getD x false) = (treeWord M f r (L r)).map Fin.val := by
    intro r
    rw [htour, treeWord, List.filter_map]
    congr 1
  have hcapsOff : ∀ r, (g r).2.2.1 = (capScan M [] (contourWord M f r (L r))).2.map Fin.val := by
    intro r
    simp only [g, hoff]
    have := capScanN_map M [] (contourWord M f r (L r))
    simp only [List.map_nil] at this
    exact congrArg Prod.snd this
  have hcapsTree : ∀ r, (g r).2.2.2 = (capScan M [] (treeWord M f r (L r))).2.map Fin.val := by
    intro r
    simp only [g, htree]
    have := capScanN_map M [] (treeWord M f r (L r))
    simp only [List.map_nil] at this
    exact congrArg Prod.snd this
  -- closedness of both words
  have hcount := (contour_counts (hM := hM) (hf := hf) plane connects acyclic)
  have hclosedOff : ∀ r, WordClosed M (contourWord M f r (L r)) := by
    intro r x hx
    simp only [contourWord, List.mem_filter, Bool.not_eq_true'] at hx ⊢
    have hσ : flagPairing M hM f hf false x = M.pairing x := by
      simp [flagPairing_apply, hx.2]
    have hsame := sameCycle_of_orbitCount_eq c _ (flagPairing_mul_self M hM f hf false)
      hcount.2 (by rw [hσ]; exact hM.2.2 x)
    rw [hσ] at hsame
    refine ⟨((hfacts r).2.2.2 _).2 (((hfacts r).2.2.2 x).1 hx.1 |>.trans hsame), ?_⟩
    rw [hf]; exact hx.2
  have hclosedTree : ∀ r, WordClosed M (treeWord M f r (L r)) := by
    intro r x hx
    simp only [treeWord, List.mem_filter] at hx ⊢
    have hσ : flagPairing M hM f hf true x = M.pairing x := by
      simp [flagPairing_apply, hx.2]
    have hsame := sameCycle_of_orbitCount_eq c _ (flagPairing_mul_self M hM f hf true)
      (orbitCount_tree_eq (hM := hM) (hf := hf) plane connects acyclic)
      (by rw [hσ]; exact hM.2.2 x)
    rw [hσ] at hsame
    refine ⟨((hfacts r).2.2.2 _).2 (((hfacts r).2.2.2 x).1 hx.1 |>.trans hsame), ?_⟩
    rw [hf]; exact hx.2
  refine
    { flags_length := hlen
      roots_valid := ?_
      caps_valid := ?_
      treeCaps_valid := ?_
      tree_pairing := fun a => (hf a).symm
      tree_connects := connects
      tree_acyclic := acyclic
      one_walk := ?_
      closes := ?_
      covers := ?_
      noncrossing := ?_
      caps := ?_
      tree_caps := ?_ }
  · intro e he
    obtain ⟨r, -, rfl⟩ := hmem e he
    exact r.isLt
  · intro e he a ha
    obtain ⟨r, -, rfl⟩ := hmem e he
    rw [hcapsOff] at ha
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 ha
    exact d.isLt
  · intro e he a ha
    obtain ⟨r, -, rfl⟩ := hmem e he
    rw [hcapsTree] at ha
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 ha
    exact d.isLt
  · rw [hcode2, List.length_map, ← List.length_map (f := Fin.val), ← hroots,
      ← numericPermutationOrbitCountProgram_run, htab,
      numericPermutationOrbitCountProgram_permutation, countOrbits_eq_orbitCount c c (fun _ => rfl),
      hcount.1]
  · intro e he h
    obtain ⟨r, -, rfl⟩ := hmem e he
    change (contourStep M f)^[L r] r = r
    rw [← hcf, ← Perm.coe_pow]
    exact (hfacts r).2.1
  · -- the walks of the roots are the cycles, each once
    have hrootsnd : rootsF.Nodup := (List.nodup_finRange _).filter _
    have hwalkEq : ∀ e ∈ code.2, ∃ r ∈ rootsF, e.1 = r.val ∧ e.2.1 = L r := by
      intro e he
      obtain ⟨r, hr, rfl⟩ := hmem e he
      exact ⟨r, hr, rfl, rfl⟩
    have hdisj : ∀ r ∈ rootsF, ∀ r' ∈ rootsF, ∀ x, x ∈ walkOf r → x ∈ walkOf r' → r = r' := by
      intro r hr r' hr' x hx hx'
      have h1 := ((hfacts r).2.2.2 x).1 hx
      have h2 := ((hfacts r').2.2.2 x).1 hx'
      rw [← hroot_fix r hr, ← hroot_fix r' hr']
      exact (permutationOrbitId_eq_iff_sameCycle c r r').2 (h1.trans h2.symm)
    have hcode2nd : code.2.Nodup := by
      rw [hcode2]
      exact hrootsnd.map (fun r r' h => Fin.ext (congrArg Prod.fst h))
    refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).2 fun x => ?_
    · rw [List.nodup_flatMap]
      refine ⟨fun e _ => ?_, ?_⟩
      · obtain ⟨r, -, hv, hl⟩ := hwalkEq e.1 e.2
        change (contourWalk M f _ _).Nodup
        rw [contourWalk_mk_eq M f r _ hv, hl]; exact (hfacts r).2.2.1
      · refine (List.nodup_iff_pairwise_ne.1 hcode2nd.attach).imp_of_mem ?_
        intro e e' _ _ hne
        rw [Function.onFun, List.disjoint_left]
        intro x hx hx'
        obtain ⟨r, hr, hv, hl⟩ := hwalkEq e.1 e.2
        obtain ⟨r', hr', hv', hl'⟩ := hwalkEq e'.1 e'.2
        change x ∈ contourWalk M f _ _ at hx
        change x ∈ contourWalk M f _ _ at hx'
        rw [contourWalk_mk_eq M f r _ hv, hl] at hx
        rw [contourWalk_mk_eq M f r' _ hv', hl'] at hx'
        have := hdisj r hr r' hr' x hx hx'
        subst this
        apply hne
        apply Subtype.ext
        obtain ⟨q, -, hq⟩ := hmem e.1 e.2
        obtain ⟨q', -, hq'⟩ := hmem e'.1 e'.2
        have a1 : q.val = r.val := by rw [← hv, hq]
        have a2 : q'.val = r.val := by rw [← hv', hq']
        have : q = q' := Fin.ext (a1.trans a2.symm)
        rw [hq, hq', this]
    · simp only [List.mem_finRange, iff_true, List.mem_flatMap, List.mem_attach, true_and,
        Subtype.exists]
      let r := permutationOrbitId c x
      have hr : r ∈ rootsF := by
        refine List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩
        have := permutationOrbitId_idempotent c x
        rw [hcf] at this
        simp [r, hcf, this]
      refine ⟨g r, by rw [hcode2]; exact List.mem_map.2 ⟨r, hr, rfl⟩, ?_⟩
      change x ∈ contourWalk M f ⟨r.val, _⟩ (L r)
      exact ((hfacts r).2.2.2 x).2 (permutationOrbitId_sameCycle c x).symm
  · intro e he h
    obtain ⟨r, -, rfl⟩ := hmem e he
    exact chordWordNoncrossing_contourWord (hM := hM) (hf := hf) plane connects acyclic r (L r)
      (hfacts r).2.2.1
  · intro e he h hc
    obtain ⟨r, -, rfl⟩ := hmem e he
    rw [attach_map_eq _ _ (hcapsOff r) hc]
    exact isCapOrder_capScan_nil hM.2.2 hM.2.1 ((hfacts r).2.2.1.sublist List.filter_sublist)
      (hclosedOff r)
      (chordWordNoncrossing_contourWord (hM := hM) (hf := hf) plane connects acyclic r (L r)
        (hfacts r).2.2.1)
  · intro e he h hc
    obtain ⟨r, -, rfl⟩ := hmem e he
    rw [attach_map_eq _ _ (hcapsTree r) hc]
    exact isCapOrder_capScan_nil hM.2.2 hM.2.1 ((hfacts r).2.2.1.sublist List.filter_sublist)
      (hclosedTree r)
      (chordWordNoncrossing_treeWord (hM := hM) (hf := hf) plane connects acyclic r (L r)
        (hfacts r).2.2.1)

end SymPlGH.Geometry
