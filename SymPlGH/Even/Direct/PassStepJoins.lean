module

public import SymPlGH.Even.Direct.PassStepWords

/-!
# The joins of the corner pass

Lemmas 14.8, 14.23 and 14.34. After the corner pass every letter
of a crossed old ribbon `e` is joined to the letter of its renamed copy `σ e` at its place: the bundling junction joins
it to the letter of `B'` at its place in the concatenated word, the strip of the bundled wire joins that letter to the
letter of `B`, and the unbundling junction joins it to the letter of `σ e` (`ReplayTable.passStep_crossJoin`). So the
new region joins what the old one joined (`ReplayTable.passStep_joins`): a strip of a passed leaf joined the letters
of its two `Y` ribbons, and the renamed strip joins their copies; the letters of the bundled wires and of the copies
are joined to their origins, which they have only one of.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **The strips of a chain, renamed**: a strip of a chain reads the two `Y` ribbons of one of its links, and the chain
with renamed `Y` ribbons has the renamed strip. -/
theorem linkNodes_strip_rename (label : ℕ) (σ : ℕ → ℕ) : ∀ (prev : ℕ) (links : List StripLink),
    ∀ v ∈ linkNodes label prev links, ∃ l ∈ links, ∃ legIn legOut, v = stripNode label legIn l.1 l.2.1 legOut ∧
      stripNode label legIn (σ l.1) (σ l.2.1) legOut ∈
        linkNodes label prev (links.map fun l => (σ l.1, σ l.2.1, l.2.2.1, l.2.2.2))
  | _, [], _, hv => absurd hv List.not_mem_nil
  | prev, (y₁, y₂, next, fr) :: rest, v, hv => by
      simp only [linkNodes, List.map_cons, List.mem_cons] at hv ⊢
      rcases hv with rfl | hv
      · refine ⟨(y₁, y₂, next, fr), Or.inl rfl, ?_⟩
        cases fr
        · exact ⟨next, prev, rfl, Or.inl rfl⟩
        · exact ⟨prev, next, rfl, Or.inl rfl⟩
      · obtain ⟨l, hl, legIn, legOut, e, hr⟩ := linkNodes_strip_rename label σ next rest v hv
        exact ⟨l, Or.inr hl, legIn, legOut, e, Or.inr hr⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

section Pass

variable {st st' : MacroState} {s : Bool} {σ : ℕ → ℕ} {fs : List FringeLeaf} {ℓ a b h₀ g B B' e₀ : ℕ}
  {tmp : ℕ → ℕ}

/-- The renamed strips of the passed leaves are new nodes of the pass. -/
theorem passStep_renamedStrip {f : FringeLeaf} (hf : f ∈ fs) {v : MacroVertex}
    (hv : v ∈ linkNodes (T.strip f.shore) f.leg f.links) :
    ∃ l ∈ f.links, ∃ legIn legOut, v = stripNode (T.strip f.shore) legIn l.1 l.2.1 legOut ∧
      ∀ w, stripNode (T.strip f.shore) legIn (σ l.1) (σ l.2.1) legOut ∈
        bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w := by
  obtain ⟨l, hl, legIn, legOut, e, hr⟩ := linkNodes_strip_rename (T.strip f.shore) σ f.leg f.links v hv
  refine ⟨l, hl, legIn, legOut, e, fun w => ?_⟩
  obtain ⟨x, y, hm⟩ := shiftPath_cover h₀ (fs.map (renameLeaf σ)) a (renameLeaf σ f) (List.mem_map_of_mem hf)
  unfold bundlePassNodes
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hm, ?_⟩))
  simp only [FringeLeaf.nodes, renameLeaf, List.mem_cons, List.mem_append, List.mem_singleton]
  exact Or.inr (Or.inl hr)


/-- **The joins at a place of the crossings** (Lemma 14.23): through the new nodes, the bundling
junction joins the letter of
`B'` at the place to the letter of the crossings there, the strip of the bundled wire joins the letters of `B` and `B'`,
and the unbundling junction joins the letter of `B` to the letter of the renamed copy. -/
theorem passStep_placeJoins
    (h : RegionStep st st' (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (crossNodes st.1.address st.1.1.length (pathCrossings fs))
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)))
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (σWord : ∀ e ∈ fs.flatMap leafOld, macroWord st'.1 (σ e) = macroWord st.1 e)
    {i : ℕ} {z : ℕ × ℕ} (hi : (crossPos (fun e => (macroWord st.1 e).length) (pathCrossings fs))[i]? = some z)
    (old : OldPlace T st z) :
    let rel := fun x y => OldPlace T st' x ∧ OldPlace T st' y ∧
      ∃ v ∈ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs)),
        PassesAt T listOne tsrc st' v x y
    Relation.EqvGen rel (B', i) z ∧ Relation.EqvGen rel (B, i) z ∧ Relation.EqvGen rel (σ z.1, z.2) z := by
  intro rel
  obtain ⟨⟨q, hq, hqz⟩, -⟩ := crossPos_mem (List.mem_of_getElem? hi)
  obtain ⟨e, k⟩ := z
  simp only at hqz
  have he : e ∈ fs.flatMap leafOld := hqz ▸ (pathCrossings_perm fs).subset (List.mem_map_of_mem hq)
  obtain ⟨kept, wB, wB'⟩ := T.passStep_bundleWords h BNew B'New
  obtain ⟨-, -, we, -⟩ := kept e he
  have crossKept : ∀ q ∈ pathCrossings fs, macroWord st'.1 q.1 = macroWord st.1 q.1 := fun q hq =>
    (kept q.1 ((pathCrossings_perm fs).subset (List.mem_map_of_mem hq))).2.2.1
  have ww : st'.1.1.word (st.1.crossAt (pathCrossings fs)) = crossWord (macroWord st.1) (pathCrossings fs) := by
    rw [h.drawing]
    exact st.1.word_crossAt h.wf _ (fun x hx => (kept x ((pathCrossings_perm fs).subset hx)).1)
  obtain ⟨a₀, ha₀, hold⟩ := old
  -- the places of the crossings and of their renamed copies in the new drawing
  have cpEq : crossPlaces st' (pathCrossings fs) =
      crossPos (fun e => (macroWord st.1 e).length) (pathCrossings fs) := by
    rw [crossPlaces_eq]
    exact crossPos_congr fun q hq => by rw [crossKept q hq]
  have cpσ : crossPlaces st' ((pathCrossings fs).map fun q => (σ q.1, q.2)) =
      (crossPos (fun e => (macroWord st.1 e).length) (pathCrossings fs)).map fun x => (σ x.1, x.2) := by
    rw [crossPlaces_eq]
    exact crossPos_rename _ _ σ _ fun q hq => by
      rw [σWord q.1 ((pathCrossings_perm fs).subset (List.mem_map_of_mem hq))]
  have lenξ : (crossPlaces st' (pathCrossings fs)).length =
      (st'.1.1.word (st.1.crossAt (pathCrossings fs))).length := by
    rw [cpEq, ww, length_crossPos, length_crossWord]
  have lenσ : (crossPlaces st' ((pathCrossings fs).map fun q => (σ q.1, q.2))).length =
      (st'.1.1.word (st.1.crossAt (pathCrossings fs))).length := by
    rw [cpσ, List.length_map, ww, length_crossPos, length_crossWord]
  have lenB : (macroWord st'.1 B).length = (st'.1.1.word (st.1.crossAt (pathCrossings fs))).length := by rw [wB, ww]
  have lenB' : (macroWord st'.1 B').length = (st'.1.1.word (st.1.crossAt (pathCrossings fs))).length := by
    rw [wB', ww]
  -- the passages through the three nodes
  have pB : PassesAt T listOne tsrc st' (bundleNode e₀ (st.1.crossAt (pathCrossings fs)) B' (pathCrossings fs))
      (B', i) (e, k) :=
    passesAt_bundle T listOne tsrc st' e₀ _ B' _ lenB' lenξ (by rw [cpEq]; exact hi)
  have pU : PassesAt T listOne tsrc st' (unbundleNode e₀ (st.1.crossAt (pathCrossings fs)) B σ (pathCrossings fs))
      (σ e, k) (B, i) :=
    passesAt_unbundle T listOne tsrc st' e₀ _ B σ _ lenB lenσ (by rw [cpσ, List.getElem?_map, hi]; rfl)
  have hiB : i < (macroWord st'.1 B).length := by
    rw [lenB, ← lenξ, cpEq]
    exact (List.getElem?_eq_some_iff.mp hi).1
  have pS : PassesAt T listOne tsrc st' (stripNode (T.strip s) ℓ B B' g) (B, i) (B', i) :=
    passesAt_strip T listOne tsrc st' s ℓ B B' g hiB
  -- the letters on the way are old
  have hfst : ((crossWord (macroWord st.1) (pathCrossings fs))[i]?).map Prod.fst = some a₀.1 := by
    rw [crossWord_fst (macroWord st.1) (pathCrossings fs) i (e, k) hi, ha₀]
    rfl
  obtain ⟨c, hc', hcfst⟩ := Option.map_eq_some_iff.mp hfst
  have oE : OldPlace T st' (e, k) := ⟨a₀, by rw [show (e, k).1 = e from rfl, we]; exact ha₀, hold⟩
  have oσ : OldPlace T st' (σ e, k) := ⟨a₀, by rw [show (σ e, k).1 = σ e from rfl, σWord e he]; exact ha₀, hold⟩
  have oB : OldPlace T st' (B, i) := ⟨c, by rw [show (B, i).1 = B from rfl, wB]; exact hc', hcfst ▸ hold⟩
  have oB' : OldPlace T st' (B', i) := ⟨c, by rw [show (B', i).1 = B' from rfl, wB']; exact hc', hcfst ▸ hold⟩
  -- the three nodes are new nodes of the pass
  have mB : bundleNode e₀ (st.1.crossAt (pathCrossings fs)) B' (pathCrossings fs) ∈
      bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs)) := by
    simp [bundlePassNodes]
  have mS : stripNode (T.strip s) ℓ B B' g ∈
      bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs)) := by
    simp [bundlePassNodes]
  have mU : unbundleNode e₀ (st.1.crossAt (pathCrossings fs)) B σ (pathCrossings fs) ∈
      bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs)) := by
    simp [bundlePassNodes]
  have j₁ : Relation.EqvGen rel (B', i) (e, k) := Relation.EqvGen.rel _ _ ⟨oB', oE, _, mB, pB⟩
  have j₂ : Relation.EqvGen rel (B, i) (e, k) :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨oB, oB', _, mS, pS⟩) j₁
  exact ⟨j₁, j₂, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨oσ, oB, _, mU, pU⟩) j₂⟩

/-- **A letter of a crossed old ribbon is joined to the letter of its renamed copy at its place.** -/
theorem passStep_crossJoin
    (h : RegionStep st st' (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (crossNodes st.1.address st.1.1.length (pathCrossings fs))
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)))
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (σWord : ∀ e ∈ fs.flatMap leafOld, macroWord st'.1 (σ e) = macroWord st.1 e)
    {e k : ℕ} (he : e ∈ fs.flatMap leafOld) (old : OldPlace T st (e, k)) :
    Relation.EqvGen (fun x y => OldPlace T st' x ∧ OldPlace T st' y ∧
      ∃ v ∈ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs)),
        PassesAt T listOne tsrc st' v x y) (e, k) (σ e, k) := by
  have hk : k < (macroWord st.1 e).length := by
    obtain ⟨a₀, ha₀, -⟩ := old
    exact (List.getElem?_eq_some_iff.mp ha₀).1
  obtain ⟨f, hf, he'⟩ := List.mem_flatMap.mp he
  obtain ⟨fl, hc⟩ := leafOld_crossing f e he'
  obtain ⟨i, hi⟩ := crossPos_index (fun e => (macroWord st.1 e).length) (pathCrossings fs) (e, fl)
    (List.mem_flatMap.mpr ⟨f, hf, hc⟩) k hk
  exact Relation.EqvGen.symm _ _ (T.passStep_placeJoins listOne tsrc h BNew B'New σWord hi old).2.2

/-- **No event of the corner pass writes a place of the crossings**: it is a letter of a crossed old ribbon. -/
theorem passStep_placeOff
    (h : RegionStep st st' (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (crossNodes st.1.address st.1.1.length (pathCrossings fs))
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)))
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames) :
    ∀ (i : ℕ) (z : ℕ × ℕ), (crossPos (fun e => (macroWord st.1 e).length) (pathCrossings fs))[i]? = some z →
      ∀ ev ∈ passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B', ∀ iv ∈ ev.outputs, iv.1 ≠ z.1 := by
  intro i z hz
  obtain ⟨⟨q, hq, hqz⟩, -⟩ := crossPos_mem (List.mem_of_getElem? hz)
  exact hqz ▸ ((T.passStep_bundleWords h BNew B'New).1 q.1
    ((pathCrossings_perm fs).subset (List.mem_map_of_mem hq))).2.2.2

/-- **The new region of the corner pass joins what the old one joined** (Section 14): every letter of the new region
is joined to its one origin, the letters of the bundled wires and of the renamed copies through the crossing at their
place, and every strip of a passed leaf joins the letters of its two `Y` ribbons through their renamed copies. -/
theorem passStep_joins
    (h : RegionStep st st' (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (crossNodes st.1.address st.1.1.length (pathCrossings fs))
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)))
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (σWord : ∀ e ∈ fs.flatMap leafOld, macroWord st'.1 (σ e) = macroWord st.1 e)
    (tmpOut : ∀ j, tmp j ∉ st'.1.ribbonNames)
    (outsNodup : (outNames (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')).Nodup) :
    LocalJoins T listOne tsrc st st' (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs)))
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)) := by
  obtain ⟨kept, wB, wB'⟩ := T.passStep_bundleWords h BNew B'New
  have placeOff := T.passStep_placeOff h BNew B'New
  refine localJoins_of_rep T listOne tsrc id (fun x hxR z hz => ?_) (fun a' b' oa ob hab => ?_)
  · obtain ⟨hxD, oX, -⟩ := hxR
    by_cases hw : ∀ ev ∈ passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B', ∀ iv ∈ ev.outputs,
        iv.1 ≠ x.1
    · have e := moveOrigin_unique outsNodup hz (Or.inl ⟨hw, rfl⟩)
      subst e
      exact Relation.EqvGen.refl _
    · push Not at hw
      obtain ⟨ev, hev, iv, hiv, hx1⟩ := hw
      obtain ⟨x₁, x₂⟩ := x
      obtain ⟨e₁, he₁, hj₁⟩ := List.mem_flatMap.mp hxD
      obtain ⟨j₁, hj₁r, hj₁e⟩ := List.mem_map.mp hj₁
      simp only [Prod.mk.injEq] at hj₁e
      obtain ⟨rfl, rfl⟩ := hj₁e
      simp only at hx1
      rcases passEvents_outputs _ _ _ _ _ _ ev hev iv hiv with h1 | h1 | h1 | ⟨j, h1⟩
      · rw [h1] at hx1
        subst hx1
        obtain ⟨z₀, hz₀, oz₀⟩ := bundle_place T wB oX
        have e := moveOrigin_unique outsNodup hz
          (Or.inr ⟨(passEvents_strands_bundle _ tmp σ fs B B' hz₀).1, placeOff j₁ z₀ hz₀⟩)
        subst e
        exact (T.passStep_placeJoins listOne tsrc h BNew B'New σWord hz₀ oz₀).2.1
      · rw [h1] at hx1
        subst hx1
        obtain ⟨z₀, hz₀, oz₀⟩ := bundle_place T wB' oX
        have e := moveOrigin_unique outsNodup hz
          (Or.inr ⟨(passEvents_strands_bundle _ tmp σ fs B B' hz₀).2, placeOff j₁ z₀ hz₀⟩)
        subst e
        exact (T.passStep_placeJoins listOne tsrc h BNew B'New σWord hz₀ oz₀).1
      · obtain ⟨e, he, hσ⟩ := List.mem_map.mp h1
        rw [← hσ] at hx1
        subst hx1
        have hk : j₁ < (macroWord st.1 e).length := by
          rw [← σWord e he]
          exact List.mem_range.mp hj₁r
        have e' := moveOrigin_unique outsNodup hz
          (Or.inr ⟨Relation.TransGen.single (passEvents_strand_renamed _ tmp σ fs B B' he hk),
            (kept e he).2.2.2⟩)
        subst e'
        have oE : OldPlace T st (e, j₁) := by
          obtain ⟨c, hc, hold⟩ := oX
          exact ⟨c, by rw [← σWord e he]; exact hc, hold⟩
        exact Relation.EqvGen.symm _ _ (T.passStep_crossJoin listOne tsrc h BNew B'New σWord he oE)
      · rw [h1] at hx1
        subst hx1
        exact absurd he₁ (tmpOut j)
  · obtain ⟨v, hvR, hp⟩ := hab
    rcases List.mem_cons.mp hvR with rfl | hvR
    · exact absurd hp (not_passesAt_of_unflagged T listOne tsrc rfl (fun q hq => by
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> rfl) a' b')
    obtain ⟨f, hf, hvf⟩ := List.mem_flatMap.mp hvR
    simp only [FringeLeaf.nodes, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at hvf
    rcases hvf with rfl | hvs | rfl
    · exact absurd hp (not_passesAt_of_unflagged T listOne tsrc rfl (fun q hq => by
        simp only [decoderNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl) a' b')
    · obtain ⟨l, hl, legIn, legOut, rfl, hmem⟩ := T.passStep_renamedStrip (s := s) (σ := σ) (ℓ := ℓ) (a := a)
        (b := b) (h₀ := h₀) (g := g) (B := B) (B' := B') (e₀ := e₀) hf hvs
      rcases hp with ⟨recipe, hrec, -⟩ | ⟨yI, yO, k, hvk, rfl, rfl, hk⟩
      · simp [stripNode] at hrec
      rcases hvk with ⟨s₁, lI, lO, hst⟩ | ⟨g', -, -, hg'⟩
      · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
        obtain ⟨-, -, e₃, -, e₅⟩ := hst
        subst e₃
        subst e₅
        have h₁ : l.1 ∈ fs.flatMap leafOld :=
          List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_self⟩)⟩
        have h₂ : l.2.1 ∈ fs.flatMap leafOld := List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)⟩
        have j₁ := T.passStep_crossJoin listOne tsrc h BNew B'New σWord h₁ oa
        have j₂ := T.passStep_crossJoin listOne tsrc h BNew B'New σWord h₂ ob
        have hk' : k < (macroWord st'.1 (σ l.1)).length := by rw [σWord _ h₁]; exact hk
        have oσ₁ : OldPlace T st' (σ l.1, k) := by
          obtain ⟨c, hc, hold⟩ := oa
          exact ⟨c, by rw [show (σ l.1, k).1 = σ l.1 from rfl, σWord _ h₁]; exact hc, hold⟩
        have oσ₂ : OldPlace T st' (σ l.2.1, k) := by
          obtain ⟨c, hc, hold⟩ := ob
          exact ⟨c, by rw [show (σ l.2.1, k).1 = σ l.2.1 from rfl, σWord _ h₂]; exact hc, hold⟩
        exact Relation.EqvGen.trans _ _ _ j₁ (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
          ⟨oσ₁, oσ₂, _, hmem _, passesAt_strip T listOne tsrc st' f.shore legIn (σ l.1) (σ l.2.1) legOut hk'⟩)
          (Relation.EqvGen.symm _ _ j₂))
      · simp [stripNode, hostPassNode] at hg'
    · exact absurd hp (not_passesAt_of_unflagged T listOne tsrc rfl (fun q hq => by
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> rfl) a' b')

end Pass

end ReplayTable

end SymPlGH.Record.Direct
