module

public import SymPlGH.Even.Direct.StripJunctionOwnerLabels
public import SymPlGH.Even.Direct.StripLabels

/-!
# The junctions of a clearing are typed by the labels of their ports

Lemmas 14.7 and 14.8 (the clearing bundles the chain of a stem into one strip),
Lemmas 14.23 and 14.34.

The events of a clearing bundle the crossings of the cleared chain, its outer ribbons, into the wire `B` and continue it
onto the middles of the moved chain and its output `B'` (`clearEvents`); these carry the labelled segments of the
crossings, and every other ribbon but the auxiliary ones keeps its segments (`labelsAt_clearEvents`). The bundling
junction reads the crossings and sends `B'`; the unbundling junction reads `B` and sends the inner ribbons of the chain,
which no event writes. A strip passes its strand through letter for letter, so the inner ribbon of every link carries
the labelled word of the outer one (`chain_stripLabels`, from the invariant `StripLabels`), and both junctions carry the
segments their typing asks for (`clearEvents_junctionLabels`, `clearJunctions_ownerLabels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## The labels of a clearing -/

/-- **The labels of a clearing** (Section 14): the bundled wire and the wires continuing it carry the
labelled segments of the crossings of the cleared chain, and every other ribbon but the auxiliary ones keeps its
segments. -/
theorem labelsAt_clearEvents (len tmp : ℕ → ℕ) (inj : Function.Injective tmp) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ) (L : ℕ → LabelledWord)
    (lens : ∀ p ∈ chainCross links, (L p.1).length = len p.1)
    (freshT : ∀ j, L (tmp j) = []) (freshB : L B = []) (freshO : ∀ w ∈ chainMiddles ts ++ [B'], L w = [])
    (ndO : (chainMiddles ts ++ [B']).Nodup) (BO : B ∉ chainMiddles ts ++ [B'])
    (tmpNe : ∀ j, tmp j ≠ B ∧ (∀ p ∈ chainCross links, tmp j ≠ p.1) ∧ ∀ w ∈ chainMiddles ts ++ [B'], tmp j ≠ w)
    (Bξ : ∀ p ∈ chainCross links, B ≠ p.1) :
    labelsAt (replayRecord L (clearEvents len tmp links ts B B')) (B, false) =
        (chainCross links).flatMap (labelsAt L) ∧
      (∀ w ∈ chainMiddles ts ++ [B'], labelsAt (replayRecord L (clearEvents len tmp links ts B B')) (w, false) =
        (chainCross links).flatMap (labelsAt L)) ∧
      ∀ x, x ≠ B → x ∉ chainMiddles ts ++ [B'] → (∀ j, x ≠ tmp j) → ∀ b,
        labelsAt (replayRecord L (clearEvents len tmp links ts B B')) (x, b) = labelsAt L (x, b) := by
  obtain ⟨bw, bo⟩ := replay_bundleEvents_labels len tmp B inj (chainCross links) L lens freshT freshB
    (fun j => ⟨(tmpNe j).1, (tmpNe j).2.1⟩) Bξ
  set L₁ := replayRecord L (bundleEvents len tmp B (chainCross links)) with hL₁
  have lenB : (L₁ B).length ≤ crossLength len (chainCross links) := by
    rw [bw, List.length_flatMap]
    unfold crossLength
    refine le_of_eq (congrArg List.sum (List.map_congr_left fun p hp => ?_))
    rw [length_crossLabelled, lens p hp]
  obtain ⟨cw, co⟩ := replay_contEvents B (crossLength len (chainCross links)) (chainMiddles ts ++ [B']) L₁ lenB BO
    ndO (fun w hw => by
      rw [bo w (by rintro rfl; exact BO hw) (fun j h => (tmpNe j).2.2 w hw h.symm)]
      exact freshO w hw)
  have rr : replayRecord L (clearEvents len tmp links ts B B') =
      replayRecord L₁ (contEvents B (crossLength len (chainCross links)) (chainMiddles ts ++ [B'])) := by
    simp only [clearEvents, replayRecord_append, hL₁]
  have toLabels : ∀ y, replayRecord L (clearEvents len tmp links ts B B') y =
      (chainCross links).flatMap (crossLabelled L) →
      labelsAt (replayRecord L (clearEvents len tmp links ts B B')) (y, false) =
        (chainCross links).flatMap (labelsAt L) := fun y hy => by
    show (replayRecord L (clearEvents len tmp links ts B B') y).map segOfLabelled = _
    rw [hy, List.map_flatMap]
    exact List.flatMap_congr fun p _ => map_segOfLabelled_crossLabelled L p
  refine ⟨toLabels B (by rw [rr, co B BO, bw]), fun w hw => toLabels w (by rw [rr, cw w hw, bw]),
    fun x hx hO hj b => ?_⟩
  have h : replayRecord L (clearEvents len tmp links ts B B') x = L x := by
    rw [rr, co x hO, bo x hx hj]
  unfold labelsAt
  simp only [h]

/-- **The junctions of a clearing carry the segments their typing asks for** (Lemmas 14.7 and 14.23): the
crossings of the cleared chain, read by the bundling junction, carry the duals of the segments of the wire `B'` it
sends, and the wire `B` read by the unbundling junction carries the segments of the inner ribbons it sends, when the
two ribbons of every link of the chain carry one labelled word. -/
theorem clearEvents_junctionLabels (len tmp : ℕ → ℕ) (inj : Function.Injective tmp) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ) (L : ℕ → LabelledWord)
    (lens : ∀ p ∈ chainCross links, (L p.1).length = len p.1)
    (freshT : ∀ j, L (tmp j) = []) (freshB : L B = []) (freshO : ∀ w ∈ chainMiddles ts ++ [B'], L w = [])
    (ndO : (chainMiddles ts ++ [B']).Nodup) (BO : B ∉ chainMiddles ts ++ [B'])
    (tmpNe : ∀ j, tmp j ≠ B ∧ (∀ p ∈ chainCross links, tmp j ≠ p.1) ∧ ∀ w ∈ chainMiddles ts ++ [B'], tmp j ≠ w)
    (Bξ : ∀ p ∈ chainCross links, B ≠ p.1) (ndOuter : (links.map linkOuter).Nodup)
    (strips : ∀ l ∈ links, L (linkInner l) = L (linkOuter l))
    (outerNe : ∀ l ∈ links, linkOuter l ∉ chainMiddles ts ++ [B'])
    (innerNe : ∀ l ∈ links, linkInner l ≠ B ∧ linkInner l ∉ chainMiddles ts ++ [B'] ∧ ∀ j, linkInner l ≠ tmp j) :
    ((chainCross links).reverse.map fun q => (q.1, !q.2)).flatMap
        (labelsAt (replayRecord L (clearEvents len tmp links ts B B'))) =
      dualLabels (labelsAt (replayRecord L (clearEvents len tmp links ts B B')) (B', false)) ∧
    labelsAt (replayRecord L (clearEvents len tmp links ts B B')) (B, false) =
      ((chainCross links).map fun q => (chainPartner links q.1, q.2)).flatMap
        (labelsAt (replayRecord L (clearEvents len tmp links ts B B'))) := by
  obtain ⟨hB, hO, hx⟩ := labelsAt_clearEvents len tmp inj links ts B B' L lens freshT freshB freshO ndO BO tmpNe Bξ
  have crossOf : ∀ p ∈ chainCross links, ∃ l ∈ links, p = (linkOuter l, !l.2.2.2) := fun p hp => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    exact ⟨l, hl, rfl⟩
  have keepOuter : ∀ p ∈ chainCross links, ∀ b,
      labelsAt (replayRecord L (clearEvents len tmp links ts B B')) (p.1, b) = labelsAt L (p.1, b) := fun p hp b => by
    obtain ⟨l, hl, rfl⟩ := crossOf p hp
    exact hx _ (Bξ _ hp).symm (outerNe l hl) (fun j h => (tmpNe j).2.1 _ hp h.symm) b
  refine ⟨?_, ?_⟩
  · rw [hO B' (List.mem_append_right _ List.mem_cons_self), ← flatMap_labelsAt_flip L]
    refine List.flatMap_congr fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact keepOuter p (List.mem_reverse.mp hp) _
  · rw [hB, List.flatMap_map]
    refine List.flatMap_congr fun p hp => ?_
    obtain ⟨l, hl, rfl⟩ := crossOf p hp
    show labelsAt L (linkOuter l, !l.2.2.2) =
      labelsAt (replayRecord L (clearEvents len tmp links ts B B')) (chainPartner links (linkOuter l), !l.2.2.2)
    rw [chainPartner_outer links ndOuter l hl, hx _ (innerNe l hl).1 (innerNe l hl).2.1 (innerNe l hl).2.2]
    unfold labelsAt
    simp only [strips l hl]

/-! ## The strips of a chain -/

/-- **The two ribbons of every link of a chain carry one replayed word** when the strips of the state do
(`StripLabels`): the strip of a link `(y₁, y₂, next, fromRoot)` joins `y₁` to `y₂` in both orientations. -/
theorem chain_stripLabels {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {p : MacroState}
    (I3 : StripLabels T p) (sh : Bool) : ∀ (prev : ℕ) (links : List StripLink),
      (∀ v ∈ linkNodes (T.strip sh) prev links, v ∈ p.1.2.2) →
      ∀ l ∈ links, replayRecord (startsLabelled p.strands) p.wiring (linkInner l) =
        replayRecord (startsLabelled p.strands) p.wiring (linkOuter l)
  | _, [], _ => fun _ h => absurd h List.not_mem_nil
  | prev, (y₁, y₂, next, fr) :: rest, sub => fun l hl => by
      rcases List.mem_cons.mp hl with rfl | hl
      · have hv := sub _ List.mem_cons_self
        have h : replayRecord (startsLabelled p.strands) p.wiring y₁ =
            replayRecord (startsLabelled p.strands) p.wiring y₂ := by
          cases fr
          · exact I3 _ hv sh next y₁ y₂ prev rfl
          · exact I3 _ hv sh prev y₁ y₂ next rfl
        cases fr
        · simp only [linkInner, linkOuter, Bool.false_eq_true, ↓reduceIte]
          exact h.symm
        · simp only [linkInner, linkOuter, ↓reduceIte]
          exact h
      · exact chain_stripLabels T I3 sh next rest (fun v hv => sub v (List.mem_cons_of_mem _ hv)) l hl

/-! ## The junctions of a clearing -/

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The junctions of a clearing are typed by the labels of their ports** (Lemmas 14.7 and 14.23):
the events of the clearing bundle the crossings of the cleared chain into the wire `B` and continue it onto the wire
`B'` that the bundling junction sends; the unbundling junction reads `B` and sends the inner ribbons of the chain, which
carry the labelled words of the outer ones since the strips of the state do (`StripLabels`). -/
theorem clearJunctions_ownerLabels {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (s : MacroState)
    (d' : Macro) (tmp : ℕ → ℕ) (inj : Function.Injective tmp) (sh : Bool) (root : ℕ) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ w : ℕ) (empty : d'.1.word e₀ = [])
    (hw : (d'.1.word w).length = (crossWord (macroWord s.1) (chainCross links)).length)
    (I3 : StripLabels T s) (chain : ∀ v ∈ linkNodes (T.strip sh) root links, v ∈ s.1.2.2)
    (lens : ∀ p ∈ chainCross links,
      (replayRecord (startsLabelled s.strands) s.wiring p.1).length = (macroWord s.1 p.1).length)
    (freshT : ∀ j, replayRecord (startsLabelled s.strands) s.wiring (tmp j) = [])
    (freshB : replayRecord (startsLabelled s.strands) s.wiring B = [])
    (freshO : ∀ x ∈ chainMiddles ts ++ [B'], replayRecord (startsLabelled s.strands) s.wiring x = [])
    (ndO : (chainMiddles ts ++ [B']).Nodup) (BO : B ∉ chainMiddles ts ++ [B'])
    (tmpNe : ∀ j, tmp j ≠ B ∧ (∀ p ∈ chainCross links, tmp j ≠ p.1) ∧ ∀ x ∈ chainMiddles ts ++ [B'], tmp j ≠ x)
    (Bξ : ∀ p ∈ chainCross links, B ≠ p.1) (ndOuter : (links.map linkOuter).Nodup)
    (outerNe : ∀ l ∈ links, linkOuter l ∉ chainMiddles ts ++ [B'])
    (innerNe : ∀ l ∈ links, linkInner l ≠ B ∧ linkInner l ∉ chainMiddles ts ++ [B'] ∧ ∀ j, linkInner l ≠ tmp j) :
    ∀ v ∈ [bundleNode e₀ w B' (chainCross links), unbundleNode e₀ w B (chainPartner links) (chainCross links)],
      ∀ recipe, v.1 = .inr recipe → OwnerTyped d'.1 listOne tsrc recipe (v.2.flatMap (portLabels (s.afterMove d'
        (clearEvents (fun e => (macroWord s.1 e).length) tmp links ts B B')))) := by
  have hp : portLabels (s.afterMove d' (clearEvents (fun e => (macroWord s.1 e).length) tmp links ts B B')) =
      labelsAt (replayRecord (replayRecord (startsLabelled s.strands) s.wiring)
        (clearEvents (fun e => (macroWord s.1 e).length) tmp links ts B B')) := funext fun q => by
    rw [portLabels_eq_labelsAt]
    show labelsAt (replayRecord (startsLabelled s.strands)
      (s.wiring ++ clearEvents (fun e => (macroWord s.1 e).length) tmp links ts B B')) q = _
    rw [replayRecord_append]
  obtain ⟨hB, hO, -⟩ := labelsAt_clearEvents (fun e => (macroWord s.1 e).length) tmp inj links ts B B'
    (replayRecord (startsLabelled s.strands) s.wiring) lens freshT freshB freshO ndO BO tmpNe Bξ
  obtain ⟨hdual, hunb⟩ := clearEvents_junctionLabels (fun e => (macroWord s.1 e).length) tmp inj links ts B B'
    (replayRecord (startsLabelled s.strands) s.wiring) lens freshT freshB freshO ndO BO tmpNe Bξ ndOuter
    (chain_stripLabels T I3 sh root links chain) outerNe innerNe
  have crossLen :
      ((chainCross links).flatMap (labelsAt (replayRecord (startsLabelled s.strands) s.wiring))).length =
        (d'.1.word w).length := by
    rw [hw, crossWord, List.length_flatMap, List.length_flatMap]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    rw [length_labelsAt, lens p hp]
    unfold portWord
    split_ifs <;> simp [WordNode.dualWord]
  intro v hv recipe hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · obtain rfl := Sum.inr.inj hr
    refine ownerTyped_of_exists listOne tsrc ?_
    refine bundleNode_ownerLabels
      (s.afterMove d' (clearEvents (fun e => (macroWord s.1 e).length) tmp links ts B B')) listOne tsrc empty ?_ ?_
    · rw [hp, hO B' (List.mem_append_right _ List.mem_cons_self)]
      exact crossLen
    · rw [hp]
      exact hdual
  · obtain rfl := Sum.inr.inj hr
    refine ownerTyped_of_exists listOne tsrc ?_
    refine unbundleNode_ownerLabels
      (s.afterMove d' (clearEvents (fun e => (macroWord s.1 e).length) tmp links ts B B')) listOne tsrc empty ?_ ?_
    · rw [hp, ← hunb, hB]
      exact crossLen
    · rw [hp]
      exact hunb

end SymPlGH.Record.Direct
