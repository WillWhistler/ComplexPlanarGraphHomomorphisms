module

public import SymPlGH.Paper.Section14RecordEntranceRunInvForms

/-!
# The words of the contents of the faces of `D₀` (Lemma 14.21, proof of Lemma 14.23)

The content of a face of `D₀` is the juxtaposition of its pairs of sectors against the walk; each pair has as output
the letters of the legs of its right sector, then those of its left one (`pair_word`), and the letters of the legs of
the sector of a dart are the words of the items of the dart (`dartItems_words`): the far side of a crossing reads the
dual of the class wire of the crossing, the near side the class wire, a readout leaf the dual of the wire type of its
readout. So the output of the content of every face is the word of its reading (`entranceWithForms_contentWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

/-! ## Juxtapositions -/

theorem tgt_foldl_juxt (K : RecordKit) (ws : WordProgram) : ∀ (ts : List ETree) (t : ETree),
    ((ts.foldl ETree.juxt t).efVal K ws).tgt = (t.efVal K ws).tgt ++ (ts.map fun u => (u.efVal K ws).tgt).flatten
  | [], t => by simp
  | u :: ts, t => by
    rw [List.foldl_cons, tgt_foldl_juxt K ws ts (t.juxt u)]
    simp [ETree.efVal, NVal.tensor]

theorem tgt_withScalars (K : RecordKit) (ws : WordProgram) : ∀ (cs : List ℕ) (t : ETree),
    ((withScalars t cs).efVal K ws).tgt = (t.efVal K ws).tgt
  | [], t => rfl
  | c :: cs, t => by
    unfold withScalars
    rw [List.foldl_cons]
    have := tgt_withScalars K ws cs (ETree.scalar c t)
    unfold withScalars at this
    rw [this]
    rfl

/-! ## The orientation of the crossings of `D₀` -/

theorem reduceOption_headD_true : ∀ l : List (Option Bool), (∀ o ∈ l, o = none ∨ o = some true) →
    some true ∈ l → l.reduceOption.headD false = true
  | [], _, h => by simp at h
  | none :: l, hl, h => by
    simp only [List.reduceOption_cons_of_none]
    exact reduceOption_headD_true l (fun o ho => hl o (by simp [ho])) (by simpa using h)
  | some b :: l, hl, _ => by
    rcases hl (some b) (by simp) with h | h
    · cases h
    · simp only [Option.some.injEq] at h
      subst h
      simp

theorem invOf_crossings (key o : ℕ) : ∀ (l : List (ℕ × ℕ)) (rest : List RTree),
    (∀ t ∈ rest, ∀ b, t.invOf key = some b → b = true) →
    ∀ b, (RForest.ofList ((l.map fun p => RTree.crossing (o + p.2) (o + p.2) true (.corner (p.1 + 2))) ++
      rest)).invOf key = some b → b = true
  | [], rest, h => by
    intro b hb
    induction rest with
    | nil => simp [RForest.ofList, RForest.invOf] at hb
    | cons t rest ih =>
      simp only [List.nil_append, List.map_nil, RForest.ofList, RForest.invOf] at hb ih
      cases ht : t.invOf key with
      | none =>
        rw [ht] at hb
        exact ih (fun u hu => h u (by simp [hu])) (by simpa using hb)
      | some c =>
        rw [ht] at hb
        simp only [Option.orElse, Option.some.injEq] at hb
        subst hb
        exact h t (by simp) _ ht
  | p :: l, rest, h => by
    intro b hb
    simp only [List.map_cons, List.cons_append, RForest.ofList, RForest.invOf, RTree.invOf] at hb
    split_ifs at hb
    · simp only [Option.orElse, Option.some.injEq] at hb
      exact hb.symm
    · simp only [RTree.invOf, Option.orElse] at hb
      exact invOf_crossings key o l rest h b hb

theorem siteTree_invOf (o k : ℕ) (bs : List ℕ) (key : ℕ) (b : Bool) (h : (siteTree o k bs).invOf key = some b) :
    b = true := by
  match bs with
  | [] => simp [siteTree, RTree.invOf] at h
  | [_] => simp [siteTree, RTree.invOf] at h
  | c :: d :: cs =>
    simp only [siteTree, RTree.invOf] at h
    exact invOf_crossings key o _ [RTree.readout o k o 0] (fun t ht b hb => by
      simp only [List.mem_singleton] at ht; subst ht; simp [RTree.invOf] at hb) b h

theorem invOf_crossings_mem (key o : ℕ) : ∀ (l : List (ℕ × ℕ)) (rest : List RTree), (∃ p ∈ l, o + p.2 = key) →
    (RForest.ofList ((l.map fun p => RTree.crossing (o + p.2) (o + p.2) true (.corner (p.1 + 2))) ++
      rest)).invOf key = some true
  | [], _, h => by simp at h
  | p :: l, rest, h => by
    simp only [List.map_cons, List.cons_append, RForest.ofList, RForest.invOf, RTree.invOf]
    by_cases hp : o + p.2 = key
    · rw [if_pos hp]; rfl
    · rw [if_neg hp]
      have : ∃ q ∈ l, o + q.2 = key := by
        obtain ⟨q, hq, e⟩ := h
        rcases List.mem_cons.mp hq with rfl | hq
        · exact absurd e hp
        · exact ⟨q, hq, e⟩
      simp only [RTree.invOf, Option.orElse]
      exact invOf_crossings_mem key o l rest this

theorem siteTree_invOf_key (o k : ℕ) (bs : List ℕ) (j : ℕ) (h1 : 1 ≤ j) (h2 : j < bs.length) :
    (siteTree o k bs).invOf (o + j) = some true := by
  match bs with
  | [] => simp at h2
  | [_] => simp at h2; omega
  | c :: d :: cs =>
    simp only [siteTree, RTree.invOf]
    have hj : j - 1 < ((d :: cs).zipIdx 1).length := by simp at h2 ⊢; omega
    refine invOf_crossings_mem (o + j) o _ _ ⟨((d :: cs).zipIdx 1)[j - 1], List.getElem_mem hj, ?_⟩
    rw [List.getElem_zipIdx]
    omega

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

theorem entrance_rtrees_eq : (entranceAt C x wt).rtrees = (seedSites x).map fun v =>
    siteTree (siteOffset x v) (C.readout (wt v)) (siteDarts x v) := by
  unfold Record.rtrees
  rw [entrance_vertexTrees, entrance_stretches]
  simp [Function.comp_def]

/-- **The crossings of `D₀` are read inverted.** -/
theorem entrance_inv (r : Record) (hr : r.rtrees = (entranceAt C x wt).rtrees) (v : PublicExteriorSite (seedGraph x))
    (j : ℕ) (h1 : 1 ≤ j) (h2 : j < halfDegree x v) :
    (r.rtrees.map (RTree.invOf (siteOffset x v + j))).reduceOption.headD false = true := by
  rw [hr, entrance_rtrees_eq]
  refine reduceOption_headD_true _ (fun o ho => ?_) ?_
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    cases hi : (siteTree (siteOffset x u) (C.readout (wt u)) (siteDarts x u)).invOf (siteOffset x v + j) with
    | none => exact Or.inl rfl
    | some b => exact Or.inr (by rw [siteTree_invOf _ _ _ _ b hi])
  · refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨v, mem_seedSites x v, rfl⟩, ?_⟩
    exact siteTree_invOf_key _ _ _ j h1 (by rw [length_siteDarts]; exact h2)

/-- **The words of the items of the sector of an unshaded dart** are the letters of its legs after the incidence
leg. -/
theorem dartItems_words (hC : EntranceClassWires C) (r : Record) (hr : r.rtrees = (entranceAt C x wt).rtrees)
    (hp : ∀ p < (entranceAt C x wt).program.length, r.program.word p = (entranceAt C x wt).program.word p)
    (d : Fin (board D x).dartCount) (hd : icol x d = false) :
    (dartItems x d).flatMap r.itemWord = dartT C wt d := by
  have hk := ef_sectorIndex_lt x d hd
  have hm := halfDegree_pos x (ihost x d)
  have lt : ∀ j, j < nodesPerSite (halfDegree x (ihost x d)) →
      siteOffset x (ihost x d) + j < (entranceAt C x wt).program.length := fun j hj =>
    (efWord_of_get C x wt _ _ (efProgram_node C x wt (ihost x d) j hj)).1
  have wc : ∀ j, 1 ≤ j → j ≤ halfDegree x (ihost x d) → r.program.word (siteOffset x (ihost x d) + j) =
      [(C.classWire (shoreSide (ihost x d)) (halfDegree x (ihost x d)) j, false)] := fun j h1 h2 => by
    rw [hp _ (lt j (by unfold nodesPerSite; omega))]; exact efWord_class C x wt _ j h1 h2
  have wo : r.program.word (siteOffset x (ihost x d)) = [(C.readoutWire (wt (ihost x d)), true)] := by
    rw [hp _ (by simpa using lt 0 (by unfold nodesPerSite; omega))]; exact efWord_readout C x wt _
  have inv := fun j h1 h2 => entrance_inv C x wt r hr (ihost x d) j h1 h2
  rw [← ef_dartSite_eq] at hk hm wc wo inv
  unfold dartItems dartT sectorItems sectorT
  rw [← ef_dartSite_eq]
  generalize sectorIndex x d = k at hk ⊢
  generalize dartSite x d = v at hk hm wc wo inv ⊢
  have hcross : ∀ j (h1 : 1 ≤ j) (h2 : j < halfDegree x v) (s : Option Bool),
      r.itemWord ⟨siteOffset x v + j, s, siteOffset x v + j⟩ =
        match s with
        | some false => [(C.classWire (shoreSide v) (halfDegree x v) j, false)]
        | some true => [(C.classWire (shoreSide v) (halfDegree x v) j, true)]
        | none => r.program.word (siteOffset x v + j) := by
    intro j h1 h2 s
    unfold Record.itemWord
    simp only
    rw [inv j h1 h2]
    rcases s with _ | _ | _ <;> simp [crossWord, wc j h1 h2.le, WordNode.dualWord]
  have hread : r.itemWord ⟨siteOffset x v, none, siteOffset x v⟩ = [(C.readoutWire (wt v), true)] := by
    unfold Record.itemWord; exact wo
  by_cases h1 : halfDegree x v = 1
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [if_neg (show ¬ 1 ≤ 0 by omega), if_pos (show 0 + 1 = halfDegree x v by omega),
      if_neg (show ¬ 0 + 1 < halfDegree x v by omega), if_pos h1]
    simp only [List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, Nat.add_zero, hread]
  · rw [if_neg h1]
    by_cases h0 : k = 0
    · subst h0
      rw [if_pos rfl]
      have h2 : 0 + 1 < halfDegree x v := by omega
      rw [if_neg (show ¬ 1 ≤ 0 by omega), if_neg (show ¬ 0 + 1 = halfDegree x v by omega), if_pos h2]
      simp only [List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, Nat.zero_add]
      rw [hcross 1 le_rfl (by omega), hC]
    · rw [if_neg h0]
      by_cases h2 : k + 1 < halfDegree x v
      · rw [if_pos h2, if_pos (show 1 ≤ k by omega), if_neg (show ¬ k + 1 = halfDegree x v by omega), if_pos h2]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
        rw [hcross k (by omega) (by omega), hcross (k + 1) (by omega) h2]
        rfl
      · rw [if_neg h2, if_pos (show 1 ≤ k by omega), if_pos (show k + 1 = halfDegree x v by omega), if_neg h2]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hread]
        rw [hcross k (by omega) (by omega), show k = halfDegree x v - 1 by omega]
        rfl

variable {K : RecordKit}

set_option quotPrecheck false in
local notation "𝒲" => (entranceAt C x wt).program

theorem pairTrees_word (hC : EntranceClassWires C) : ∀ u : List (Fin (board D x).dartCount), RLPairs x u →
    (∀ d ∈ u, icol x d = false) →
    ((pairTrees C x wt u).map fun t => (t.efVal K 𝒲).tgt).flatten = u.flatMap (dartT C wt)
  | dR :: dL :: l, ⟨hR, hL, hl⟩, hc => by
    simp only [pairTrees, List.map_cons, List.flatten_cons, List.flatMap_cons]
    rw [pair_word hC dR dL (hc dR (by simp)) (hc dL (by simp)) hR hL,
      pairTrees_word hC l hl (fun d hd => hc d (by simp [hd]))]
    simp
  | [], _, _ => by simp [pairTrees]
  | [_], h, _ => h.elim

/-- **The output of the content of a face of `D₀`** is the word of the legs of the sectors of its darts, against the
walk. -/
theorem face_word (hC : EntranceClassWires C) (d : Fin (board D x).dartCount) (hd : d ∈ faceStarts x) :
    ((faceTree C x wt d).efVal K 𝒲).tgt = (faceWalk x d).reverse.flatMap (dartT C wt) := by
  obtain ⟨hc, hs⟩ := start_props hd
  have hrl := rlPairs_reverse x d hs
  have hcol : ∀ e ∈ (faceWalk x d).reverse, icol x e = false :=
    fun e he => icol_faceWalk x d hc e (List.mem_reverse.mp he)
  have hne := faceWalk_ne_nil d
  have hw := pairTrees_word (K := K) C x wt hC _ hrl hcol
  unfold faceTree juxtAll
  cases h : pairTrees C x wt (faceWalk x d).reverse with
  | nil =>
    exfalso
    rcases hr : (faceWalk x d).reverse with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact hne (List.reverse_eq_nil_iff.mp hr)
    · rw [hr] at hrl; exact hrl
    · rw [hr] at h; simp [pairTrees] at h
  | cons t ts =>
    rw [h] at hw
    rw [tgt_foldl_juxt, ← hw]
    simp

end Instance

end SymPlGH.Paper.Section14Record
