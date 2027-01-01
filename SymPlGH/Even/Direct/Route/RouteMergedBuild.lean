module

public import SymPlGH.Even.Direct.Route.RouteMergedRails
public import SymPlGH.Even.Direct.Route.RouteMergedRailLifts
public import SymPlGH.Even.Direct.Cut.CutShared
public import SymPlGH.Even.Direct.LetterFitElim

/-!
# The merged values of the route with sharing from the values of the cut graph

Lemmas 14.36 and 14.37 (the positions with sharing read off the values of the cut graph, the
rails put back into the values of the keys), at the typed datum of Section 13 and Lemma 14.37.

The merged values read only some nodes. A stretch of a node read along one path reads only the node and nodes below it
(`refsIn_refTakeM`, `refsIn_refDropM`, `refsIn_refSliceM`), so the value of a rail key whose stretches lie in a program
reads only nodes of the program (`refsIn_mergeKey_rail`); the value of a key without rails is its compact value
(`refsIn_mergeKey_railFree`). The compact values of the positions with sharing read off the cut graph refer only to the
nodes of the slices of the runs (`refsIn_build_turns`, `refsIn_build_inputs`), so, placed after the program of the
replay, the merged values of the route read only the nodes of the program and those nodes
(`refsIn_mergedOracle_build`, `refsIn_mergedInputs_build`), whose letters are letters of the program when the value
word gives them such letters (`readNode_letters`).

So the merged values of the route with sharing are typed (`routeTypedMerged_build`, the instance of
`routeTypedMerged_of_data_on` at the nodes read): at the keys without rails from the typed compact values, at the rail
keys of the turn coordinates by the merged values themselves, their data off the summed letters being those of the
values of the elimination over its own program, whose slots are those of the merged values off the rails
(`railKey_data_of_slots`, `typedSelM_of_offData`), the merged values following the lifts of the turn coordinates
(`mergedLiftsFollow_route`), and at every input from the stretch typing (`hdatI_stretch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The nodes read by the stretches -/

section Stretches

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G)

omit [Group G] in
/-- Reading nodes of a set reads nodes of every larger set. -/
theorem RefsIn.mono {M : Type} {rd rd' : ℕ → Prop} (h : ∀ j, rd j → rd' j) :
    ∀ {σ : DecoSel R₀ M}, RefsIn rd σ → RefsIn rd' σ
  | .lit _, _ => trivial
  | .ref j _ _, hσ => h j hσ
  | .cat _ _, hσ => ⟨RefsIn.mono h hσ.1, RefsIn.mono h hσ.2⟩
  | .dupRef _ _ _ _, _ => trivial

omit [Group G] in
/-- The members play no part in the nodes read. -/
theorem refsIn_map {M M' : Type} (f : M → M') (rd : ℕ → Prop) :
    ∀ σ : DecoSel R₀ M, RefsIn rd (σ.map f) ↔ RefsIn rd σ
  | .lit _ => Iff.rfl
  | .ref _ _ _ => Iff.rfl
  | .cat x y => and_congr (refsIn_map f rd x) (refsIn_map f rd y)
  | .dupRef _ _ _ _ => Iff.rfl

omit [Group G] in
/-- A term moved by `n` reads the nodes it read, moved by `n`. -/
theorem refsIn_shiftRefs {M : Type} (n : ℕ) (rd : ℕ → Prop) :
    ∀ σ : DecoSel R₀ M, RefsIn rd (σ.shiftRefs n) ↔ RefsIn (fun j => rd (j + n)) σ
  | .lit _ => Iff.rfl
  | .ref _ _ _ => Iff.rfl
  | .cat x y => and_congr (refsIn_shiftRefs n rd x) (refsIn_shiftRefs n rd y)
  | .dupRef _ _ _ _ => Iff.rfl

/-- **The value of a key without rails reads the nodes its compact value reads.** -/
theorem refsIn_mergeKey_railFree (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (pieces : List (KeyPiece R₀))
    (rd : ℕ → Prop) (h : pieces.any (pieceHasRail P rail) = false) (hτ : RefsIn rd τ) :
    RefsIn rd (mergeKey P dv rail τ pieces) := by
  rw [mergeKey_of_railFree P dv rail τ pieces fun q hq => by
    rw [List.any_eq_false] at h
    simpa using h q hq]
  exact (refsIn_map dv rd τ).mpr hτ

end Stretches

/-! ## The nodes below a node -/

section Below

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G)

/-- **A child of a node**: an earlier node its expansion reads, as a part of a concatenation, under a dual or under a
decoration. -/
def ChildOf (a c : ℕ) : Prop :=
  c < a ∧ ((∃ r, P.node a = .cat c r) ∨ (∃ l, P.node a = .cat l c) ∨ P.node a = .dual c ∨
    ∃ h, P.node a = .deco h c)

/-- **The nodes below a node**: the node and the children of the nodes below it. -/
def Below (i : ℕ) : ℕ → Prop := Relation.ReflTransGen (ChildOf P) i

omit [Group G] in
/-- Being below an address passes to its children. -/
theorem Below.child {i a c : ℕ} (h : Below P i a) (hc : ChildOf P a c) : Below P i c := Relation.ReflTransGen.tail h hc

omit [Group G] in
/-- Being below `i` means being at most `i`. -/
theorem Below.le {i : ℕ} : ∀ {j : ℕ}, Below P i j → j ≤ i := by
  intro j h
  induction h with
  | refl => exact le_rfl
  | tail _ hc ih => exact le_trans (le_of_lt hc.1) ih

/-- **The first letters of a node along one path are read at nodes below it.** -/
theorem refsIn_refTakeM_below : ∀ (i : ℕ) (x : G) (b : Bool) (n N : ℕ), Below P N i →
    RefsIn (Below P N) (refTakeM (R := R₀) P dv i x b n) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b n N hN
  rw [refTakeM]
  by_cases hle : P.len i ≤ n
  · simp only [hle, ↓reduceIte]
    exact hN
  simp only [hle, ↓reduceIte]
  generalize hnd : P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          have hL := hN.child P ⟨hl, Or.inl ⟨r, hnd⟩⟩
          have hR := hN.child P ⟨hr, Or.inr (Or.inl ⟨l, hnd⟩)⟩
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · exact ih r hr _ _ _ _ hR
            · exact ⟨hR, ih l hl _ _ _ _ hL⟩
          · simp only [↓reduceIte]
            split_ifs
            · exact ih l hl _ _ _ _ hL
            · exact ⟨hL, ih r hr _ _ _ _ hR⟩
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl _ _ _ _ (hN.child P ⟨hl, Or.inl ⟨r, hnd⟩⟩)
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr _ _ _ _ (hN.child P ⟨hr, Or.inr (Or.inl ⟨l, hnd⟩)⟩)
        · simp only [hl, hr, ↓reduceDIte]
          trivial
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj _ _ _ _ (hN.child P ⟨hj, Or.inr (Or.inr (Or.inl hnd))⟩)
      · simp only [hj, ↓reduceDIte]
        trivial
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj _ _ _ _ (hN.child P ⟨hj, Or.inr (Or.inr (Or.inr ⟨h, hnd⟩))⟩)
      · simp only [hj, ↓reduceDIte]
        trivial
  | _ => trivial

/-- **All but the first letters of a node along one path are read at nodes below it.** -/
theorem refsIn_refDropM_below : ∀ (i : ℕ) (x : G) (b : Bool) (n N : ℕ), Below P N i →
    RefsIn (Below P N) (refDropM (R := R₀) P dv i x b n) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b n N hN
  rw [refDropM]
  by_cases h0 : n = 0
  · simp only [h0, ↓reduceIte]
    exact hN
  simp only [h0, ↓reduceIte]
  by_cases hle : P.len i ≤ n
  · simp only [hle, ↓reduceIte]
    trivial
  simp only [hle, ↓reduceIte]
  generalize hnd : P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          have hL := hN.child P ⟨hl, Or.inl ⟨r, hnd⟩⟩
          have hR := hN.child P ⟨hr, Or.inr (Or.inl ⟨l, hnd⟩)⟩
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · exact ih l hl _ _ _ _ hL
            · exact ⟨ih r hr _ _ _ _ hR, hL⟩
          · simp only [↓reduceIte]
            split_ifs
            · exact ih r hr _ _ _ _ hR
            · exact ⟨ih l hl _ _ _ _ hL, hR⟩
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl _ _ _ _ (hN.child P ⟨hl, Or.inl ⟨r, hnd⟩⟩)
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr _ _ _ _ (hN.child P ⟨hr, Or.inr (Or.inl ⟨l, hnd⟩)⟩)
        · simp only [hl, hr, ↓reduceDIte]
          trivial
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj _ _ _ _ (hN.child P ⟨hj, Or.inr (Or.inr (Or.inl hnd))⟩)
      · simp only [hj, ↓reduceDIte]
        trivial
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj _ _ _ _ (hN.child P ⟨hj, Or.inr (Or.inr (Or.inr ⟨h, hnd⟩))⟩)
      · simp only [hj, ↓reduceDIte]
        trivial
  | _ => trivial

/-- **The letters of a node between two places along one path are read at nodes below it.** -/
theorem refsIn_refSliceM_below : ∀ (i : ℕ) (x : G) (b : Bool) (s e N : ℕ), Below P N i →
    RefsIn (Below P N) (refSliceM (R := R₀) P dv i x b s e) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b s e N hN
  rw [refSliceM]
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]
    exact refsIn_refTakeM_below P dv i x b e N hN
  simp only [hs, ↓reduceIte]
  by_cases hle : P.len i ≤ e
  · simp only [hle, ↓reduceIte]
    exact refsIn_refDropM_below P dv i x b s N hN
  simp only [hle, ↓reduceIte]
  generalize hnd : P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          have hL := hN.child P ⟨hl, Or.inl ⟨r, hnd⟩⟩
          have hR := hN.child P ⟨hr, Or.inr (Or.inl ⟨l, hnd⟩)⟩
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · exact ih r hr _ _ _ _ _ hR
            · exact ih l hl _ _ _ _ _ hL
            · exact ⟨refsIn_refDropM_below P dv r x false s N hR, refsIn_refTakeM_below P dv l x false _ N hL⟩
          · simp only [↓reduceIte]
            split_ifs
            · exact ih l hl _ _ _ _ _ hL
            · exact ih r hr _ _ _ _ _ hR
            · exact ⟨refsIn_refDropM_below P dv l x true s N hL, refsIn_refTakeM_below P dv r x true _ N hR⟩
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl _ _ _ _ _ (hN.child P ⟨hl, Or.inl ⟨r, hnd⟩⟩)
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr _ _ _ _ _ (hN.child P ⟨hr, Or.inr (Or.inl ⟨l, hnd⟩)⟩)
        · simp only [hl, hr, ↓reduceDIte]
          trivial
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj _ _ _ _ _ (hN.child P ⟨hj, Or.inr (Or.inr (Or.inl hnd))⟩)
      · simp only [hj, ↓reduceDIte]
        trivial
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj _ _ _ _ _ (hN.child P ⟨hj, Or.inr (Or.inr (Or.inr ⟨h, hnd⟩))⟩)
      · simp only [hj, ↓reduceDIte]
        trivial
  | _ => trivial

omit [Group G] in
/-- The parts of a term reading nodes of a set read nodes of the set. -/
theorem refsIn_of_mem_partsOf {M : Type} {rd : ℕ → Prop} :
    ∀ (τ : DecoSel R₀ M), RefsIn rd τ → ∀ σ ∈ partsOf τ, RefsIn rd σ
  | .cat x y, h, σ, hσ => by
      simp only [partsOf, List.mem_append] at hσ
      rcases hσ with hσ | hσ
      · exact refsIn_of_mem_partsOf x h.1 σ hσ
      · exact refsIn_of_mem_partsOf y h.2 σ hσ
  | .lit _, h, σ, hσ => by simp only [partsOf, List.mem_singleton] at hσ; subst hσ; exact h
  | .ref _ _ _, h, σ, hσ => by simp only [partsOf, List.mem_singleton] at hσ; subst hσ; exact h
  | .dupRef _ _ _ _, h, σ, hσ => by simp only [partsOf, List.mem_singleton] at hσ; subst hσ; exact h

omit [Group G] in
/-- **The node of the reference of a part of a term reading nodes of a set is a node of the set.** -/
theorem leafRef_mem {rd : ℕ → Prop} {τ : DecoSel R₀ ℕ} (h : RefsIn rd τ) {i j m : ℕ} {b : Bool}
    (hl : leafRef τ i = some (j, m, b)) : rd j := by
  unfold leafRef at hl
  split at hl
  · rename_i j' m' b' hp
    simp only [Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, -, -⟩ := hl
    exact refsIn_of_mem_partsOf τ h _ (List.mem_of_getElem? hp)
  · exact absurd hl (by simp)

/-- The concatenation of the terms of pieces reads nodes below the nodes of their stretches and below the references
of the parts of the compact value. -/
theorem refsIn_catTerms_pieceTerm (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (rd : ℕ → Prop)
    (hτ : ∀ i j m b, leafRef τ i = some (j, m, b) → ∀ j', Below P j j' → rd j') :
    ∀ pieces : List (KeyPiece R₀), (∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ pieces →
      ∀ j, Below P w j → rd j) → RefsIn rd (catTerms (pieces.map (pieceTerm P dv rail τ)))
  | [], _ => trivial
  | .inl _ :: rest, hw => ⟨trivial, refsIn_catTerms_pieceTerm rail τ rd hτ rest fun w b s e p hm =>
      hw w b s e p (List.mem_cons_of_mem _ hm)⟩
  | .inr (w, b, s, e, p) :: rest, hw => by
      refine ⟨?_, refsIn_catTerms_pieceTerm rail τ rd hτ rest fun w b s e p hm =>
        hw w b s e p (List.mem_cons_of_mem _ hm)⟩
      have hW : ∀ j, Below P w j → rd j := hw w b s e p List.mem_cons_self
      simp only [pieceTerm]
      induction railBlocks rail (decoWordAt P w b) s e with
      | nil => trivial
      | cons q qs ih =>
          refine ⟨?_, ih⟩
          obtain ⟨f, x, n, k⟩ := q
          cases f with
          | true =>
              simp only [blockTerm]
              exact RefsIn.mono hW (refsIn_refSliceM_below P dv w 1 b x (x + n) w Relation.ReflTransGen.refl)
          | false =>
              simp only [blockTerm]
              cases hp : p.bind (leafRef τ) with
              | none =>
                  simp only
                  exact RefsIn.mono hW (refsIn_refSliceM_below P dv w 1 b x (x + n) w Relation.ReflTransGen.refl)
              | some r =>
                  obtain ⟨j, m, b'⟩ := r
                  simp only
                  obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.mp hp
                  exact RefsIn.mono (hτ i j m b' hi)
                    (refsIn_refSliceM_below P dv j (dv m) b' k (k + n) j Relation.ReflTransGen.refl)

/-- **The value of a rail key reads nodes below the nodes of its stretches and below the references of its parts.** -/
theorem refsIn_mergeKey_rail (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (pieces : List (KeyPiece R₀)) (rd : ℕ → Prop)
    (h : pieces.any (pieceHasRail P rail) = true)
    (hw : ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ pieces → ∀ j, Below P w j → rd j)
    (hτ : ∀ i j m b, leafRef τ i = some (j, m, b) → ∀ j', Below P j j' → rd j') :
    RefsIn rd (mergeKey P dv rail τ pieces) := by
  simp only [mergeKey, h, ↓reduceIte]
  exact refsIn_catTerms_pieceTerm P dv rail τ rd hτ pieces hw

end Below

/-! ## The nodes read by the positions with sharing read off the cut graph -/

section Build

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The nodes of the slices of the runs read**: the node of the slice of a run of a read segment, in its
orientation, among the value word as decorated nodes. -/
def CutGraph.CutReads.RunNode (cr : CutGraph.CutReads R₀) (j : ℕ) : Prop :=
  ∃ st len rev dual g, CutGraph.ReadSeg.run st len rev dual g ∈ cr.segs ∧
    j = CutGraph.runNode (cr.runEntry (st, len)).1 (cr.runEntry (st, len)).2.1 rev dual

/-- A join of terms reading nodes of a set reads nodes of the set. -/
theorem refsIn_joinSels {M : Type} (rd : ℕ → Prop) :
    ∀ l : List (DecoSel R₀ M), (∀ x ∈ l, RefsIn rd x) → RefsIn rd (CutGraph.joinSels l)
  | [], _ => trivial
  | [x], h => h x List.mem_cons_self
  | x :: y :: rest, h => ⟨h x List.mem_cons_self,
      refsIn_joinSels rd (y :: rest) fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

/-- The term of a read segment reads the node of the slice of its run. -/
theorem refsIn_segSel (cr : CutGraph.CutReads R₀) {sg : CutGraph.ReadSeg R₀} (hsg : sg ∈ cr.segs) :
    RefsIn cr.RunNode (cr.segSel sg) := by
  cases sg with
  | lit _ => trivial
  | run st len rev dual g => exact ⟨st, len, rev, dual, g, hsg, rfl⟩

/-- **The compact values of the keys read off the cut graph read only the nodes of the slices of the runs.** -/
theorem refsIn_build_turns (cr : CutGraph.CutReads R₀) (off : ℕ) (σ : DecoSel R₀ ℕ)
    (h : cr.build.turns.lookup off = some σ) : RefsIn cr.RunNode σ := by
  have hl : cr.build.turns.lookup off =
      (cr.keys.lookup off).map fun segs => CutGraph.joinSels (segs.map cr.segSel) := by
    show List.lookup off (cr.keys.map fun t => (t.1, (fun segs => CutGraph.joinSels (segs.map cr.segSel)) t.2)) = _
    exact lookup_map_snd (fun segs => CutGraph.joinSels (segs.map cr.segSel)) off cr.keys
  rw [hl] at h
  obtain ⟨segs, hsegs, rfl⟩ := Option.map_eq_some_iff.mp h
  refine refsIn_joinSels _ _ fun x hx => ?_
  obtain ⟨sg, hsg, rfl⟩ := List.mem_map.mp hx
  exact refsIn_segSel cr (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨(off, segs), CutGraph.mem_of_lookup _ _ _ hsegs, hsg⟩))

/-- **The compact values of the inputs read off the cut graph read only the nodes of the slices of the runs.** -/
theorem refsIn_build_inputs (cr : CutGraph.CutReads R₀) (off : ℕ) (σ : DecoSel R₀ ℕ)
    (h : cr.build.inputs.lookup off = some σ) : RefsIn cr.RunNode σ := by
  have hl : cr.build.inputs.lookup off = (cr.inputs.lookup off).map cr.segSel := by
    show List.lookup off (cr.inputs.map fun t => (t.1, cr.segSel t.2)) = _
    exact lookup_map_snd cr.segSel off cr.inputs
  rw [hl] at h
  obtain ⟨sg, hsg, rfl⟩ := Option.map_eq_some_iff.mp h
  exact refsIn_segSel cr (List.mem_append_right _ (List.mem_map.mpr ⟨(off, sg), CutGraph.mem_of_lookup _ _ _ hsg, rfl⟩))

/-- **The nodes read by the merged values of the route with sharing read off the cut graph**: the nodes of the program
of the replay and, placed after it, the nodes of the slices of the runs and the nodes below them. -/
def ReadNode (cr : CutGraph.CutReads R₀) (P₀ : DecoProgram) (j : ℕ) : Prop :=
  j < P₀.length ∨ ∃ r, P₀.length ≤ r ∧ cr.RunNode (r - P₀.length) ∧ Below (compactProg cr.build P₀) r j

variable {G : Type} [Group G]

/-- **The merged values of the keys of the route read only the nodes of the program and of the slices of the runs**,
when the stretches of the rail keys lie in the program. -/
theorem refsIn_mergedOracle_build (cr : CutGraph.CutReads R₀) (P₀ : DecoProgram) (dv : ℕ → G) (rail : Letter → Bool)
    (origins : ℕ → List (KeyPiece R₀)) (off : ℕ)
    (hw : (origins off).any (pieceHasRail (compactProg cr.build P₀) rail) = true →
      ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ origins off → w < P₀.length) :
    RefsIn (ReadNode cr P₀)
      (mergedOracle (compactProg cr.build P₀) dv rail (compactTurns cr.build P₀.length) origins off) := by
  unfold mergedOracle
  cases hr : (origins off).any (pieceHasRail (compactProg cr.build P₀) rail) with
  | true =>
      refine refsIn_mergeKey_rail _ dv rail _ _ (ReadNode cr P₀) hr
        (fun w b s e p hm j hj => Or.inl (lt_of_le_of_lt (hj.le _) (hw hr w b s e p hm))) ?_
      intro i j m b hl j' hj'
      have hτ : RefsIn (fun j => P₀.length ≤ j ∧ cr.RunNode (j - P₀.length))
          (((compactTurns cr.build P₀.length).lookup off).getD (.lit [])) := by
        rw [lookup_compactTurns]
        cases hσ : cr.build.turns.lookup off with
        | none => trivial
        | some σ =>
            simp only [Option.map_some, Option.getD_some]
            refine (refsIn_shiftRefs P₀.length _ σ).mpr (RefsIn.mono (fun j hj => ⟨by omega, ?_⟩)
              (refsIn_build_turns cr off σ hσ))
            rwa [Nat.add_sub_cancel]
      obtain ⟨hle, hrun⟩ := leafRef_mem hτ hl
      exact Or.inr ⟨j, hle, hrun, hj'⟩
  | false =>
      refine refsIn_mergeKey_railFree _ dv rail _ _ _ hr ?_
      rw [lookup_compactTurns]
      cases hσ : cr.build.turns.lookup off with
      | none => trivial
      | some σ =>
          simp only [Option.map_some, Option.getD_some]
          exact (refsIn_shiftRefs P₀.length _ σ).mpr (RefsIn.mono (fun j hj => Or.inr ⟨j + P₀.length,
            by omega, by rwa [Nat.add_sub_cancel], Relation.ReflTransGen.refl⟩) (refsIn_build_turns cr off σ hσ))

/-- **The merged inputs of the route read only the nodes of the program and of the slices of the runs**, when the
stretches of the rail keys lie in the program. -/
theorem refsIn_mergedInputs_build (cr : CutGraph.CutReads R₀) (P₀ : DecoProgram) (dv : ℕ → G) (rail : Letter → Bool)
    (origins : ℕ → List (KeyPiece R₀)) (off : ℕ)
    (hw : (origins off).any (pieceHasRail (compactProg cr.build P₀) rail) = true →
      ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ origins off → w < P₀.length) :
    RefsIn (ReadNode cr P₀)
      (mergedOracle (compactProg cr.build P₀) dv rail (compactInputs cr.build P₀.length) origins off) := by
  unfold mergedOracle
  cases hr : (origins off).any (pieceHasRail (compactProg cr.build P₀) rail) with
  | true =>
      refine refsIn_mergeKey_rail _ dv rail _ _ (ReadNode cr P₀) hr
        (fun w b s e p hm j hj => Or.inl (lt_of_le_of_lt (hj.le _) (hw hr w b s e p hm))) ?_
      intro i j m b hl j' hj'
      have hτ : RefsIn (fun j => P₀.length ≤ j ∧ cr.RunNode (j - P₀.length))
          (((compactInputs cr.build P₀.length).lookup off).getD (.lit [])) := by
        rw [lookup_compactInputs]
        cases hσ : cr.build.inputs.lookup off with
        | none => trivial
        | some σ =>
            simp only [Option.map_some, Option.getD_some]
            refine (refsIn_shiftRefs P₀.length _ σ).mpr (RefsIn.mono (fun j hj => ⟨by omega, ?_⟩)
              (refsIn_build_inputs cr off σ hσ))
            rwa [Nat.add_sub_cancel]
      obtain ⟨hle, hrun⟩ := leafRef_mem hτ hl
      exact Or.inr ⟨j, hle, hrun, hj'⟩
  | false =>
      refine refsIn_mergeKey_railFree _ dv rail _ _ _ hr ?_
      rw [lookup_compactInputs]
      cases hσ : cr.build.inputs.lookup off with
      | none => trivial
      | some σ =>
          simp only [Option.map_some, Option.getD_some]
          exact (refsIn_shiftRefs P₀.length _ σ).mpr (RefsIn.mono (fun j hj => Or.inr ⟨j + P₀.length,
            by omega, by rwa [Nat.add_sub_cancel], Relation.ReflTransGen.refl⟩) (refsIn_build_inputs cr off σ hσ))

end Build

/-! ## The word nodes at their offsets -/

section Offsets

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A condition at the offsets of the word nodes holds at every word node**: the offset of every word node of an
expression lies between the offset of the expression and its number of word nodes after it. -/
theorem WordNodesFit.and_offsets {Q : H → CExpr R₀.signature → ℕ → Prop} {Ro : ℕ → Prop} :
    ∀ (ρ : H) (c : CExpr R₀.signature) (off : ℕ), WordNodesFit T X ws Q ρ c off →
      (∀ o, off ≤ o → o < off + nWord c → Ro o) → WordNodesFit T X ws (fun ρ J o => Q ρ J o ∧ Ro o) ρ c off
  | ρ, .comp f g, off, hc, hr =>
      ⟨WordNodesFit.and_offsets ρ f off hc.1 fun o h1 h2 => hr o h1 (by simp only [nWord]; omega),
        WordNodesFit.and_offsets ρ g _ hc.2 fun o h1 h2 => hr o (by omega) (by simp only [nWord]; omega)⟩
  | ρ, .tensor f g, off, hc, hr =>
      ⟨WordNodesFit.and_offsets _ f off hc.1 fun o h1 h2 => hr o h1 (by simp only [nWord]; omega),
        WordNodesFit.and_offsets ρ g _ hc.2 fun o h1 h2 => hr o (by omega) (by simp only [nWord]; omega)⟩
  | _, .table _ _ _, off, hc, hr => ⟨hc, hr off le_rfl (by simp only [nWord]; omega)⟩
  | _, .identity _, off, hc, hr => ⟨hc, hr off le_rfl (by simp only [nWord]; omega)⟩
  | _, .cup _, off, hc, hr => ⟨hc, hr off le_rfl (by simp only [nWord]; omega)⟩
  | _, .cap _, off, hc, hr => ⟨hc, hr off le_rfl (by simp only [nWord]; omega)⟩
  | _, .occ _, _, _, _ => trivial
  | _, .read _, _, _, _ => trivial
  | _, .select _, _, _, _ => trivial

/-- **A condition on the word nodes alone at every word node holds at every word node read at any right lift.** -/
theorem wordNodesFit_of_shapesAt {Sh : CExpr R₀.signature → ℕ → Prop} :
    ∀ (ρ : H) (c : CExpr R₀.signature) (off : ℕ), ShapesAt Sh c off → WordNodesFit T X ws (fun _ J o => Sh J o) ρ c off
  | ρ, .comp f g, off, h => ⟨wordNodesFit_of_shapesAt ρ f off h.1, wordNodesFit_of_shapesAt ρ g _ h.2⟩
  | ρ, .tensor f g, off, h => ⟨wordNodesFit_of_shapesAt _ f off h.1, wordNodesFit_of_shapesAt ρ g _ h.2⟩
  | _, .table _ _ _, _, h => h
  | _, .identity _, _, h => h
  | _, .cup _, _, h => h
  | _, .cap _, _, h => h
  | _, .occ _, _, _ => trivial
  | _, .read _, _, _ => trivial
  | _, .select _, _, _ => trivial

end Offsets

/-! ## The merged values of the route -/

section Route

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters}

/-- **A letter carried by the program**: the letter of a letter node of the program up to the dual, with its label. -/
def CarriedBy (P₀ : DecoProgram) (u : DecoLetter) : Prop :=
  ∃ p : Letter × (ℕ × ℕ), DecoNode.letter p ∈ P₀ ∧ (u.1 = p.1 ∨ u.1 = dualLetter p.1) ∧ u.2.1 = p.2

omit [Group H] in
/-- The dual of a carried letter is carried. -/
theorem carriedBy_dual {P₀ : DecoProgram} {u : DecoLetter} (h : CarriedBy P₀ u) : CarriedBy P₀ u.dual := by
  obtain ⟨p, hp, h1, h2⟩ := h
  refine ⟨p, hp, ?_, h2⟩
  have e : u.dual.1 = dualLetter u.1 := rfl
  rcases h1 with h1 | h1
  · exact Or.inr (by rw [e, h1])
  · exact Or.inl (by rw [e, h1, dualLetter_dualLetter])

omit [Group H] in
/-- The letters of a node carried by the program are carried in both orientations. -/
theorem carriedBy_decoWordAt {P₀ P : DecoProgram} {j : ℕ} (h : ∀ t ∈ P.word j, CarriedBy P₀ t) :
    ∀ (b : Bool), ∀ u ∈ decoWordAt P j b, CarriedBy P₀ u := by
  intro b u hu
  cases b
  · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    exact carriedBy_dual (h t ht)
  · simp only [decoWordAt, ↓reduceIte] at hu
    exact h u hu

omit [Group H] in
/-- **The letters of a child of a node whose letters the program carries are carried.** -/
theorem carriedBy_child {P₀ P : DecoProgram} {a c : ℕ} (hc : ChildOf P a c) (h : ∀ t ∈ P.word a, CarriedBy P₀ t) :
    ∀ t ∈ P.word c, CarriedBy P₀ t := by
  intro t ht
  have hw := DecoProgram.word_eq_node P a
  obtain ⟨hlt, hk⟩ := hc
  rcases hk with ⟨r, hn⟩ | ⟨l, hn⟩ | hn | ⟨g, hn⟩
  · rw [hn] at hw
    simp only [DecoNode.read, hlt, ↓reduceIte] at hw
    exact h t (by rw [hw]; exact List.mem_append_left _ ht)
  · rw [hn] at hw
    simp only [DecoNode.read, hlt, ↓reduceIte] at hw
    exact h t (by rw [hw]; exact List.mem_append_right _ ht)
  · rw [hn] at hw
    simp only [DecoNode.read, hlt, ↓reduceIte] at hw
    have := carriedBy_dual (h t.dual (by rw [hw]; exact List.mem_map_of_mem (List.mem_reverse.mpr ht)))
    rwa [DecoLetter.dual_dual] at this
  · rw [hn] at hw
    simp only [DecoNode.read, hlt, ↓reduceIte] at hw
    obtain ⟨p, hp, h1, h2⟩ := h (DecoLetter.decorate g t) (by rw [hw]; exact List.mem_map_of_mem ht)
    exact ⟨p, hp, h1, h2⟩

omit [Group H] in
/-- **The letters of the nodes below a node whose letters the program carries are carried.** -/
theorem carriedBy_below {P₀ P : DecoProgram} {r j : ℕ} (hb : Below P r j) (h : ∀ t ∈ P.word r, CarriedBy P₀ t) :
    ∀ t ∈ P.word j, CarriedBy P₀ t := by
  induction hb with
  | refl => exact h
  | tail _ hc ih => exact carriedBy_child hc ih

omit [Group H] in
/-- **The letters read at the nodes of the program, of the slices of the runs and below them are letters of the
program**: every letter of a node of the program is the letter of a letter node of the program up to the dual, with
its label, and so is every letter of a node below a node of a slice of a run when the value word gives the letters of
the slices such letters. -/
theorem readNode_letters (cr : CutGraph.CutReads R₀) (P₀ : DecoProgram)
    (hreadRun : ∀ (j : ℕ) (b : Bool), cr.RunNode j → ∀ u ∈ decoWordAt cr.build.extra j b,
      ∃ p : Letter × (ℕ × ℕ), DecoNode.letter p ∈ P₀ ∧ (u.1 = p.1 ∨ u.1 = dualLetter p.1) ∧ u.2.1 = p.2) :
    ∀ (j : ℕ) (b : Bool), ReadNode cr P₀ j → ∀ u ∈ decoWordAt (P₀ ++ cr.build.extra.shiftRefs P₀.length) j b,
      ∃ p : Letter × (ℕ × ℕ), DecoNode.letter p ∈ P₀ ∧ (u.1 = p.1 ∨ u.1 = dualLetter p.1) ∧ u.2.1 = p.2 := by
  intro j b hj u hu
  rcases hj with hj | ⟨r, hle, hrun, hbelow⟩
  · have hw : decoWordAt (P₀ ++ cr.build.extra.shiftRefs P₀.length) j b = decoWordAt P₀ j b := by
      unfold decoWordAt
      rw [DecoProgram.word_append P₀ _ hj]
    rw [hw] at hu
    exact exists_letterNode_of_mem_decoWordAt hu
  · have hr : ∀ t ∈ (P₀ ++ cr.build.extra.shiftRefs P₀.length).word r, CarriedBy P₀ t := by
      intro t ht
      have hr' : r = (r - P₀.length) + P₀.length := by omega
      have e : decoWordAt (P₀ ++ cr.build.extra.shiftRefs P₀.length) r true =
          (P₀ ++ cr.build.extra.shiftRefs P₀.length).word r := by simp [decoWordAt]
      rw [← e, hr', decoWordAt_append_shiftRefs] at ht
      exact hreadRun _ true hrun t ht
    exact carriedBy_decoWordAt (carriedBy_below hbelow hr) b u hu

/-- **The merged values of the route with sharing read off the cut graph are typed** (Lemmas 14.36 and 14.37): at the
keys without rails from the typed compact values; at every rail key of the turn coordinates the merged value itself,
its data off the summed letters being those of the value of the elimination, typed over the program of the
elimination, whose slots are those of the merged value off the rails, the merged values following the lifts of the
turn coordinates by the pieces reading the read words; at every input from the stretch typing, the data of the merged
inputs off the summed letters being typed; the start readers at the summed letters of the nodes read reading their
sorts from the letter nodes of the program. -/
theorem routeTypedMerged_build [RT.PrincipalReaders] (hpos : ∀ a, 0 < R₀.readerCount a)
    (X : CompressedExpansion R₀.signature)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (q : Fin RT.letters → Bool)
    (ws : WordProgram) (c : CExpr R₀.signature) (mk : StartMarks) (cr : CutGraph.CutReads R₀) (P₀ PW : DecoProgram)
    (rail : Letter → Bool) (origT origI : ℕ → List (KeyPiece R₀))
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] [])
    (railC : Letter → Bool) (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap railC w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps))
    (hreadRun : ∀ (j : ℕ) (b : Bool), cr.RunNode j → ∀ u ∈ decoWordAt cr.build.extra j b,
      ∃ p : Letter × (ℕ × ℕ), DecoNode.letter p ∈ P₀ ∧ (u.1 = p.1 ∨ u.1 = dualLetter p.1) ∧ u.2.1 = p.2)
    (hαN : ∀ s ∈ mk.1, ∀ p : Letter × (ℕ × ℕ), DecoNode.letter p ∈ P₀ → rail p.1 = true → s.1 ≠ p.2)
    (hrd : ∀ x, rail (dualLetter x) = rail x)
    (hqr : ∀ (m : H) (x : Letter), q (T.lo m (X.letterOf x)) = true → rail x = true)
    (hLL : ∀ l l' : Letter × (ℕ × ℕ), DecoNode.letter l ∈ P₀ → DecoNode.letter l' ∈ P₀ → l.2 = l'.2 →
      l'.1 = l.1 ∨ l'.1 = dualLetter l.1)
    (hpt : ∀ (m : H) (x : Letter), q (T.lo m (X.letterOf x)) = true → ∀ v : H,
      RT.letterSort (T.lo v (X.letterOf x)) = RT.letterSort (T.lo m (X.letterOf x)) ∧
        RT.letterSort (T.lo v (X.letterOf (dualLetter x))) = RT.letterSort (T.lo m (X.letterOf x)))
    (hrs : ∀ (m : H) (x : Letter), rail x = true → q (T.lo m (X.letterOf x)) = true)
    (hwT : ∀ off, (origT off).any (pieceHasRail (compactProg cr.build P₀) rail) = true →
      ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ origT off → w < P₀.length)
    (hwI : ∀ off, (origI off).any (pieceHasRail (compactProg cr.build P₀) rail) = true →
      ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ origI off → w < P₀.length)
    (hfreeT : ∀ off < nWord c, (origT off).any (pieceHasRail (compactProg cr.build P₀) rail) = false →
      ∃ (σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls' : List H),
        TypedSelM hτ pv X.letterOf (compactProg cr.build P₀)
          (routeStart T X ws c mk (labelDefault X (compactProg cr.build P₀))) σ' ls' ∧
        List.Forall₂ (SameDatum hτ (loT := loT))
          ((selDataM hτ pv X.letterOf tl (compactProg cr.build P₀)
            (mergedOracle (compactProg cr.build P₀) pv rail (compactTurns cr.build P₀.length) origT off)
            ((slotLiftsC T X ws (turnCoords X letterCup ws) (EvenProg.outPC T X ws) 1 c).getD off [])).filter
              fun d => !q (d.letter loT))
          ((selDataM hτ pv X.letterOf tl (compactProg cr.build P₀) σ' ls').filter fun d => !q (d.letter loT)))
    (σW : ℕ → DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
    (hWT : ∀ off < nWord c, (origT off).any (pieceHasRail (compactProg cr.build P₀) rail) = true →
      TypedSelM hτ pv X.letterOf PW (routeStart T X ws c mk (labelDefault X (compactProg cr.build P₀))) (σW off)
        ((slotLiftsC T X ws (turnCoords X letterCup ws) (EvenProg.outPC T X ws) 1 c).getD off []))
    (hslotsT : ∀ off < nWord c, (origT off).any (pieceHasRail (compactProg cr.build P₀) rail) = true →
      List.Forall₂ (CutGraph.SameSlotOff hτ X.letterOf rail)
        (CutGraph.slotDataM hτ pv (compactProg cr.build P₀)
          (mergedOracle (compactProg cr.build P₀) pv rail (compactTurns cr.build P₀.length) origT off))
        (CutGraph.slotDataM hτ pv PW (σW off)))
    (hfollowW : ∀ off < nWord c, (origT off).any (pieceHasRail (compactProg cr.build P₀) rail) = true →
      SelLiftsFollow T X.letterOf PW (σW off)
        ((slotLiftsC T X ws (turnCoords X letterCup ws) (EvenProg.outPC T X ws) 1 c).getD off []))
    (hfitW : LettersReadAt X ws PW σW c 0)
    (hshortT : WordNodesFit T X ws
      (fun _ J o => MergedTableShort (X := X) (compactProg cr.build P₀) rail origT J o) 1 c 0)
    (hblkT : ∀ o, MergedBlocks (X := X) (compactProg cr.build P₀) rail (compactTurns cr.build P₀.length) origT o)
    (hputI : ∀ off < nWord c, ∀ d ∈ selDataM hτ pv X.letterOf tl (compactProg cr.build P₀)
        (mergedOracle (compactProg cr.build P₀) pv rail (compactInputs cr.build P₀.length) origI off)
        ((inLiftsC (EvenProg.inPC T X ws) (EvenProg.outPC T X ws) 1 c).getD off []),
      q (d.letter loT) = false →
        DatumTyped T (fun y => y.right) (routeStart T X ws c mk (labelDefault X (compactProg cr.build P₀))) loT d) :
    RouteTypedMerged T hτ pv X ws c mk (labelDefault X (compactProg cr.build P₀)) cr.build P₀
      (turnCoords X letterCup ws) rail origT origI := by
  have hq := routeStart_railSorts_reads T X ws c mk P₀ (cr.build.extra.shiftRefs P₀.length) q rail
    (ReadNode cr P₀) (readNode_letters cr P₀ hreadRun) hαN hrd hqr hLL hpt
  have hfitM : WordNodesFit T X ws
      (fun _ J o => MergedPiecesFit (X := X) (ws := ws) (compactProg cr.build P₀) rail origT J o) 1 c 0 := by
    refine WordNodesFit.mono (fun _ J o h hr E' ps' hE' => ?_) 1 c 0
      (WordNodesFit.and_offsets T X ws 1 c 0 (wordNodesFit_of_shapesAt T X ws 1 c 0 hfitW)
        (Ro := fun o => o < nWord c) fun o _ h2 => by omega)
    obtain ⟨hJ, ho⟩ := h
    rw [← decoSelLetters_mergeKey_rail (compactProg cr.build P₀) pv X.letterOf rail
      (((compactTurns cr.build P₀.length).lookup o).getD (.lit [])) _ hr (hblkT o hr),
      ← hJ E' ps' hE']
    exact decoSelLetters_eq_of_slotsOff hτ pv X.letterOf rail (hslotsT o ho hr)
  have hfollowM := mergedLiftsFollow_slotLifts hτ pv (compactProg cr.build P₀) rail (compactTurns cr.build P₀.length)
    origT letterCup c (mergedLiftsFollow_route hτ pv (compactProg cr.build P₀) rail (compactTurns cr.build P₀.length)
      origT letterCup letterCap railC hcupX hcapX hcup_r hcapR c 1 0 hE hfitM hshortT hblkT)
  refine routeTypedMerged_of_data_on hτ pv hpos X hmate hdual hlo hsd q ws c mk _ cr.build P₀ _ rail origT origI
    (ReadNode cr P₀) hq (fun off _ => refsIn_mergedOracle_build cr P₀ pv rail origT off (hwT off))
    (fun off _ => refsIn_mergedInputs_build cr P₀ pv rail origI off (hwI off)) (fun off hoff => ?_)
    (hdatI_stretch hτ pv _ hpos hlo hmate hdual hsd q cr.build P₀ rail origI _ c (ReadNode cr P₀) hq
      (fun off _ => refsIn_mergedInputs_build cr P₀ pv rail origI off (hwI off)) hputI)
  cases hr : (origT off).any (pieceHasRail (compactProg cr.build P₀) rail) with
  | false => exact hfreeT off hoff hr
  | true =>
      have hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H),
          RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
            RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b) :=
        fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
      refine ⟨_, (slotLiftsC T X ws (turnCoords X letterCup ws) (EvenProg.outPC T X ws) 1 c).getD off [],
        typedSelM_of_offData hτ pv _ hpos hlo hmate hdual hsd q _ (ReadNode cr P₀) hq
        (mergedOracle (compactProg cr.build P₀) pv rail (compactTurns cr.build P₀.length) origT off) _
        (refsIn_mergedOracle_build cr P₀ pv rail origT off (hwT off)) fun d hd hqd => ?_,
        List.forall₂_same.mpr fun d _ => sameDatum_refl hτ d⟩
      have h2 := railKey_data_of_slots hτ pv X.letterOf hlo hmate hdual _ PW _ (σW off) _ rail q hrs
        (hslotsT off hoff hr) (hfollowM off hoff hr) (hfollowW off hoff hr)
      have hdf : d ∈ (selDataM hτ pv X.letterOf tl (compactProg cr.build P₀)
          (mergedOracle (compactProg cr.build P₀) pv rail (compactTurns cr.build P₀.length) origT off)
          ((slotLiftsC T X ws (turnCoords X letterCup ws) (EvenProg.outPC T X ws) 1 c).getD off [])).filter
            fun d => !q (d.letter loT) :=
        List.mem_filter.mpr ⟨hd, by simp [hqd]⟩
      obtain ⟨d', hd', hsame⟩ := exists_mem_of_forall₂ h2 d hdf
      obtain ⟨hd'm, -⟩ := List.mem_filter.mp hd'
      exact (datumTyped_congr hτ (st := _) hpos hsame).mpr
        ((typedSelM_iff_datumTyped hτ pv PW _ hsortR hlo hsd (σW off) _).mp (hWT off hoff hr) d' hd'm)

end Route

end SymPlGH.Record.Direct
