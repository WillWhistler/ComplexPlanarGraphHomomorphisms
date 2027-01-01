module

public import SymPlGH.Even.Direct.RegionStepJoins
public import SymPlGH.Even.Direct.Bigon.BigonEventsOut
public import SymPlGH.Even.Direct.JunctionReplayLabels
public import SymPlGH.Even.Direct.RegionStepComponents

/-!
# The strands through a bundled wire

See Section 14 (an event carries the `i`-th letter of its inputs to the `i`-th letter of its outputs, a join
concatenates, a turn reverses; a grouping junction is the genuine cup of the concatenated word of its
crossings). A bundled wire `B` on the crossings `ξ` carries the letters of the crossings in
the order of the concatenated word (`crossPlaces`, `crossPos`):

* the events of the wire carry the `k`-th letter of the crossings to the `k`-th letter of `B`
  (`strands_bundleEvents`): a turn reverses a crossing read as its dual, a join appends the next piece;
* the bundling junction on `B` and `ξ` joins the `k`-th letter of `B` with the `k`-th letter of the crossings, and the
  unbundling junction joins the `k`-th letter of the renamed crossings with the `k`-th letter of `B`
  (`passesAt_bundle`, `passesAt_unbundle`), from the places of their ports (`bundleNode_places`,
  `unbundleNode_places`);
* events writing distinct ribbons write every letter once (`writesOnce_of_outNames`), and give every letter one
  origin (`moveOrigin_unique`);
* the labelled letters of the crossings read along their places carry the labels of their letters
  (`crossLabelled_crossPos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## Writing once -/

/-- The output letters of events writing distinct ribbons are distinct. -/
theorem outPositions_nodup {E : List WiringEvent} (h : (outNames E).Nodup) :
    (E.flatMap WiringEvent.outPositions).Nodup := by
  have e : E.flatMap WiringEvent.outPositions = (E.flatMap WiringEvent.outputs).flatMap WiringInterval.positions := by
    rw [List.flatMap_assoc]
    rfl
  have hn : ((E.flatMap WiringEvent.outputs).map Prod.fst).Nodup := by
    rw [List.map_flatMap]
    exact h
  rw [e, List.nodup_flatMap]
  refine ⟨fun iv _ => ?_, ?_⟩
  · unfold WiringInterval.positions
    exact List.nodup_range.map fun a b hab => by simpa using hab
  · refine (List.pairwise_map.mp hn).imp fun {a b} hab => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x hxa hxb
    unfold WiringInterval.positions at hxa hxb
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hxa
    obtain ⟨j, -, hj⟩ := List.mem_map.mp hxb
    exact hab (congrArg Prod.fst hj).symm

/-- **Events writing distinct ribbons write every letter once.** -/
theorem writesOnce_of_outNames {E : List WiringEvent} (h : (outNames E).Nodup) : WritesOnce E := by
  unfold WritesOnce
  exact outPositions_nodup (h.sublist (List.filter_sublist.flatMap _))

/-! ## One origin -/

/-- **A letter written once has one predecessor.** -/
theorem strandStep_pred_unique {E : List WiringEvent} (h : (E.flatMap WiringEvent.outPositions).Nodup)
    {b b' x : ℕ × ℕ} (hb : StrandStep E b x) (hb' : StrandStep E b' x) : b = b' := by
  obtain ⟨ev, hev, i, hi, ho⟩ := hb
  obtain ⟨ev', hev', i', hi', ho'⟩ := hb'
  obtain ⟨hnd, hpw⟩ := List.nodup_flatMap.mp h
  have : Std.Symm (Function.onFun List.Disjoint WiringEvent.outPositions) :=
    ⟨fun _ _ hd => List.Disjoint.symm hd⟩
  have same : ev = ev' := by
    by_contra hne
    exact (hpw.forall hev hev' hne) (List.mem_of_getElem? ho) (List.mem_of_getElem? ho')
  subst same
  have hii : i = i' := ((hnd ev hev).getElem?_inj (List.getElem?_eq_some_iff.mp ho).1).mp (ho.trans ho'.symm)
  subst hii
  exact Option.some.inj (hi.symm.trans hi')

/-- The last step of a chain of steps. -/
alias transGen_last_step := SymPlGH.Record.Direct.transGen_last

/-- **A letter written once has one origin**: two chains of steps into one letter from letters that no event writes
start at one letter. -/
theorem moveOrigin_unique {E : List WiringEvent} (h : (outNames E).Nodup) {x z z' : ℕ × ℕ}
    (hz : MoveOrigin E x z) (hz' : MoveOrigin E x z') : z = z' := by
  have hnd := outPositions_nodup h
  have noPred : ∀ c d, (∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ d.1) → ¬ StrandStep E c d := by
    rintro c d hd ⟨ev, hev, i, -, ho⟩
    have hd' := List.mem_of_getElem? ho
    unfold WiringEvent.outPositions at hd'
    obtain ⟨iv, hiv, hp⟩ := List.mem_flatMap.mp hd'
    unfold WiringInterval.positions at hp
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
    exact hd ev hev iv hiv rfl
  have key : ∀ a y, Relation.TransGen (StrandStep E) a y → ∀ a', Relation.TransGen (StrandStep E) a' y →
      (∀ c, ¬ StrandStep E c a) → (∀ c, ¬ StrandStep E c a') → a = a' := by
    intro a y hay
    induction hay with
    | single hab =>
        intro a' ha' na na'
        cases ha' with
        | single hab' => exact strandStep_pred_unique hnd hab hab'
        | tail hab'' hbc =>
            have e := strandStep_pred_unique hnd hab hbc
            subst e
            obtain ⟨c, hc⟩ := transGen_last_step hab''
            exact absurd hc (na c)
    | tail hab hbc ih =>
        intro a' ha' na na'
        cases ha' with
        | single hab' =>
            have e := strandStep_pred_unique hnd hbc hab'
            subst e
            obtain ⟨c, hc⟩ := transGen_last_step hab
            exact absurd hc (na' c)
        | tail hab'' hbc' =>
            have e := strandStep_pred_unique hnd hbc hbc'
            subst e
            exact ih a' hab'' na na'
  rcases hz with ⟨hx, rfl⟩ | ⟨tg, hzu⟩ <;> rcases hz' with ⟨hx', rfl⟩ | ⟨tg', hzu'⟩
  · rfl
  · obtain ⟨c, hc⟩ := transGen_last_step tg'
    exact absurd hc (noPred c z hx)
  · obtain ⟨c, hc⟩ := transGen_last_step tg
    exact absurd hc (noPred c z' hx')
  · exact key z x tg z' tg' (fun c => noPred c z hzu) (fun c => noPred c z' hzu')

/-! ## The places of the crossings -/

/-- The places of the letters of the crossings of a bundle, in the order of their concatenated word. -/
def crossPlaces (p : MacroState) (ξ : List (ℕ × Bool)) : List (ℕ × ℕ) := ξ.flatMap (portPlaces p)

/-- The places of the letters of the crossings, from the lengths of their words. -/
def crossPos (len : ℕ → ℕ) (ξ : List (ℕ × Bool)) : List (ℕ × ℕ) :=
  ξ.flatMap fun q => if q.2 then ((List.range (len q.1)).map fun j => (q.1, j)).reverse
    else (List.range (len q.1)).map fun j => (q.1, j)

/-- The crossing places are the crossing positions for the word lengths. -/
theorem crossPlaces_eq (p : MacroState) (ξ : List (ℕ × Bool)) :
    crossPlaces p ξ = crossPos (fun e => (macroWord p.1 e).length) ξ := rfl

/-- The number of crossing positions is the crossing length. -/
theorem length_crossPos (len : ℕ → ℕ) (ξ : List (ℕ × Bool)) : (crossPos len ξ).length = crossLength len ξ := by
  induction ξ with
  | nil => rfl
  | cons q ξ ih =>
      simp only [crossPos, List.flatMap_cons, List.length_append] at ih ⊢
      rw [ih]
      simp only [crossLength, List.map_cons, List.sum_cons]
      split <;> simp

/-- Every letter of a crossing has a place among the places of the crossings. -/
theorem crossPos_index (len : ℕ → ℕ) : ∀ (ξ : List (ℕ × Bool)), ∀ q ∈ ξ, ∀ k < len q.1,
    ∃ i : ℕ, (crossPos len ξ)[i]? = some (q.1, k)
  | [], _, hq, _, _ => absurd hq List.not_mem_nil
  | p :: ξ, q, hq, k, hk => by
      have hl : (if p.2 then ((List.range (len p.1)).map fun j => (p.1, j)).reverse
          else (List.range (len p.1)).map fun j => (p.1, j)).length = len p.1 := by
        split <;> simp
      rcases List.mem_cons.mp hq with rfl | hq
      · rcases hb : q.2
        · refine ⟨k, ?_⟩
          simp only [crossPos, List.flatMap_cons]
          rw [List.getElem?_append_left (by rw [hl]; exact hk)]
          simp only [hb, Bool.false_eq_true, ↓reduceIte, List.getElem?_map, List.getElem?_range hk]
          rfl
        · refine ⟨len q.1 - 1 - k, ?_⟩
          simp only [crossPos, List.flatMap_cons]
          rw [List.getElem?_append_left (by rw [hl]; omega)]
          simp only [hb, ↓reduceIte]
          rw [List.getElem?_reverse' (j := k) (by simp; omega), List.getElem?_map, List.getElem?_range hk]
          rfl
      · obtain ⟨i, hi⟩ := crossPos_index len ξ q hq k hk
        refine ⟨len p.1 + i, ?_⟩
        simp only [crossPos, List.flatMap_cons] at hi ⊢
        rw [List.getElem?_append_right (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]
        exact hi

/-- A place of the crossings is a letter of a crossing. -/
theorem crossPos_mem {len : ℕ → ℕ} {ξ : List (ℕ × Bool)} {x : ℕ × ℕ} (hx : x ∈ crossPos len ξ) :
    (∃ q ∈ ξ, q.1 = x.1) ∧ x.2 < len x.1 := by
  obtain ⟨q, hq, hx'⟩ := List.mem_flatMap.mp hx
  split at hx'
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx')
    exact ⟨⟨q, hq, rfl⟩, List.mem_range.mp hj⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx'
    exact ⟨⟨q, hq, rfl⟩, List.mem_range.mp hj⟩

/-- The places of renamed crossings are the renamed places. -/
theorem crossPos_rename (len len' σ : ℕ → ℕ) : ∀ (ξ : List (ℕ × Bool)), (∀ q ∈ ξ, len' (σ q.1) = len q.1) →
    crossPos len' (ξ.map fun q => (σ q.1, q.2)) = (crossPos len ξ).map fun x => (σ x.1, x.2)
  | [], _ => rfl
  | q :: ξ, h => by
      have ih := crossPos_rename len len' σ ξ fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
      simp only [crossPos, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
      rw [ih, h q List.mem_cons_self]
      congr 1
      split <;> simp [List.map_reverse]

/-- A crossing read from the other side reads its letters in the other order. -/
theorem portPlaces_flip (p : MacroState) (e : ℕ) (b : Bool) : portPlaces p (e, !b) = (portPlaces p (e, b)).reverse := by
  cases b <;> simp [portPlaces]

/-- **The places of the bundling junction**: the bundle, then the crossings backwards. -/
theorem bundleNode_places (p : MacroState) (e₀ w B : ℕ) (ξ : List (ℕ × Bool)) :
    (bundleNode e₀ w B ξ).2.flatMap (portPlaces p) = portPlaces p (B, false) ++ (crossPlaces p ξ).reverse := by
  have hf : ∀ q : ℕ × Bool, portPlaces p (q.1, !q.2) = (portPlaces p q).reverse := fun q => portPlaces_flip p q.1 q.2
  simp only [bundleNode, List.flatMap_cons, crossPlaces, List.reverse_flatMap, List.flatMap_map, hf]
  rfl

/-- **The places of the unbundling junction**: the renamed crossings, then the bundle backwards. -/
theorem unbundleNode_places (p : MacroState) (e₀ w B : ℕ) (σ : ℕ → ℕ) (ξ : List (ℕ × Bool)) :
    (unbundleNode e₀ w B σ ξ).2.flatMap (portPlaces p) =
      crossPlaces p (ξ.map fun q => (σ q.1, q.2)) ++ (portPlaces p (B, false)).reverse := by
  simp only [unbundleNode, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, crossPlaces]
  congr 1

/-- The `i`-th place of a bundle. -/
theorem portPlaces_get (p : MacroState) (B : ℕ) {i : ℕ} (hi : i < (macroWord p.1 B).length) :
    (portPlaces p (B, false))[i]? = some (B, i) := by
  simp only [portPlaces, Bool.false_eq_true, ↓reduceIte]
  rw [List.getElem?_map, List.getElem?_range hi]
  rfl

/-- The port places of a ribbon are as many as the letters of its word. -/
theorem length_portPlaces (p : MacroState) (q : ℕ × Bool) : (portPlaces p q).length = (macroWord p.1 q.1).length := by
  unfold portPlaces
  split <;> simp

section Junctions

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The bundling junction joins the `i`-th letter of the bundle with the `i`-th letter of the crossings.** -/
theorem passesAt_bundle (p : MacroState) (e₀ w B : ℕ) (ξ : List (ℕ × Bool)) {i : ℕ} {x : ℕ × ℕ}
    (hB : (macroWord p.1 B).length = (p.1.1.word w).length)
    (hξ : (crossPlaces p ξ).length = (p.1.1.word w).length) (hx : (crossPlaces p ξ)[i]? = some x) :
    PassesAt T listOne tsrc p (bundleNode e₀ w B ξ) (B, i) x := by
  have hi : i < (p.1.1.word w).length := by
    rw [← hξ]
    exact (List.getElem?_eq_some_iff.mp hx).1
  have hl : (portPlaces p (B, false)).length = (p.1.1.word w).length := by rw [length_portPlaces]; exact hB
  refine Or.inl ⟨junctionRecipe e₀ w, rfl, i, 2 * (p.1.1.word w).length - 1 - i, ?_, ?_, ?_⟩
  · rw [bundleNode_places, List.getElem?_append_left (by rw [hl]; exact hi)]
    exact portPlaces_get p B (by rw [hB]; exact hi)
  · rw [bundleNode_places, List.getElem?_append_right (by rw [hl]; omega), hl,
      List.getElem?_reverse' (j := i) (by rw [hξ]; omega)]
    exact hx
  · exact (Expr.conn_junctionRecipe e₀ w i _).mpr (Or.inr (by omega))

/-- **The unbundling junction joins the `i`-th letter of the renamed crossings with the `i`-th letter of the
bundle.** -/
theorem passesAt_unbundle (p : MacroState) (e₀ w B : ℕ) (σ : ℕ → ℕ) (ξ : List (ℕ × Bool)) {i : ℕ} {x : ℕ × ℕ}
    (hB : (macroWord p.1 B).length = (p.1.1.word w).length)
    (hξ : (crossPlaces p (ξ.map fun q => (σ q.1, q.2))).length = (p.1.1.word w).length)
    (hx : (crossPlaces p (ξ.map fun q => (σ q.1, q.2)))[i]? = some x) :
    PassesAt T listOne tsrc p (unbundleNode e₀ w B σ ξ) x (B, i) := by
  have hi : i < (p.1.1.word w).length := by
    rw [← hξ]
    exact (List.getElem?_eq_some_iff.mp hx).1
  have hl : (portPlaces p (B, false)).length = (p.1.1.word w).length := by rw [length_portPlaces]; exact hB
  refine Or.inl ⟨junctionRecipe e₀ w, rfl, i, 2 * (p.1.1.word w).length - 1 - i, ?_, ?_, ?_⟩
  · rw [unbundleNode_places, List.getElem?_append_left (by rw [hξ]; exact hi)]
    exact hx
  · rw [unbundleNode_places, List.getElem?_append_right (by rw [hξ]; omega), hξ,
      List.getElem?_reverse' (j := i) (by rw [hl]; omega)]
    exact portPlaces_get p B (by rw [hB]; exact hi)
  · exact (Expr.conn_junctionRecipe e₀ w i _).mpr (Or.inr (by omega))

end Junctions

/-! ## The steps of the events of a bundle -/

/-- The input letters of a turn, in the order in which they reach the output. -/
theorem inPositions_turn (e t n : ℕ) :
    WiringEvent.inPositions (WiringEvent.turn, [(e, 0, n), (t, 0, n)]) =
      ((List.range n).map fun i => (e, i)).reverse := by
  simp [WiringEvent.inPositions, WiringEvent.inputCount, WiringEvent.turn, WiringEvent.join,
    WiringInterval.positions]

/-- The output positions of a whole turn are all positions of the target interval. -/
theorem outPositions_turn (e t n : ℕ) :
    WiringEvent.outPositions (WiringEvent.turn, [(e, 0, n), (t, 0, n)]) = (List.range n).map fun i => (t, i) := by
  simp [WiringEvent.outPositions, WiringEvent.outputs, WiringEvent.inputCount, WiringEvent.turn, WiringEvent.join,
    WiringInterval.positions]

/-- **One step through a turn**: the letters of the input, read backwards, go to the letters of the output. -/
theorem step_turn {e t n j : ℕ} (hj : j < n) :
    WiringEvent.Step (WiringEvent.turn, [(e, 0, n), (t, 0, n)]) (e, n - 1 - j) (t, j) := by
  refine ⟨j, ?_, ?_⟩
  · rw [inPositions_turn, List.getElem?_reverse' (j := n - 1 - j) (by simp; omega), List.getElem?_map,
      List.getElem?_range (by omega)]
    rfl
  · rw [outPositions_turn, List.getElem?_map, List.getElem?_range hj]
    rfl

/-- The input positions of a whole join are the positions of its two inputs. -/
theorem inPositions_join (a b t c m : ℕ) :
    WiringEvent.inPositions (WiringEvent.join, [(a, 0, c), (b, 0, m), (t, 0, c + m)]) =
      (List.range c).map (fun i => (a, i)) ++ (List.range m).map fun i => (b, i) := by
  simp [WiringEvent.inPositions, WiringEvent.inputCount, WiringEvent.turn, WiringEvent.join,
    WiringInterval.positions]

/-- The output positions of a whole join are all positions of the target interval. -/
theorem outPositions_join (a b t c m : ℕ) :
    WiringEvent.outPositions (WiringEvent.join, [(a, 0, c), (b, 0, m), (t, 0, c + m)]) =
      (List.range (c + m)).map fun i => (t, i) := by
  simp [WiringEvent.outPositions, WiringEvent.outputs, WiringEvent.inputCount, WiringEvent.join,
    WiringInterval.positions]

/-- **One step through a join, from its first input.** -/
theorem step_join_left {a b t c m j : ℕ} (hj : j < c) :
    WiringEvent.Step (WiringEvent.join, [(a, 0, c), (b, 0, m), (t, 0, c + m)]) (a, j) (t, j) := by
  refine ⟨j, ?_, ?_⟩
  · rw [inPositions_join, List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_range hj]
    rfl
  · rw [outPositions_join, List.getElem?_map, List.getElem?_range (by omega)]
    rfl

/-- **One step through a join, from its second input.** -/
theorem step_join_right {a b t c m j : ℕ} (hj : j < m) :
    WiringEvent.Step (WiringEvent.join, [(a, 0, c), (b, 0, m), (t, 0, c + m)]) (b, j) (t, c + j) := by
  refine ⟨c + j, ?_, ?_⟩
  · rw [inPositions_join, List.getElem?_append_right (by simp), List.getElem?_map]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
    rw [List.getElem?_range hj]
    rfl
  · rw [outPositions_join, List.getElem?_map, List.getElem?_range (by omega)]
    rfl

/-- Strands through some events are strands through any events containing them. -/
theorem transGen_strandStep_mono {E E' : List WiringEvent} (sub : ∀ ev ∈ E, ev ∈ E') {a b : ℕ × ℕ}
    (h : Relation.TransGen (StrandStep E) a b) : Relation.TransGen (StrandStep E') a b := by
  have lift : ∀ x y, StrandStep E x y → StrandStep E' x y := fun _ _ ⟨ev, hev, st⟩ => ⟨ev, sub ev hev, st⟩
  induction h with
  | single hab => exact Relation.TransGen.single (lift _ _ hab)
  | tail _ hbc ih => exact ih.tail (lift _ _ hbc)

/-- The places of the head crossing. -/
theorem crossPos_head (len : ℕ → ℕ) (q : ℕ × Bool) (ξ : List (ℕ × Bool)) {k : ℕ} {x : ℕ × ℕ}
    (hx : (crossPos len (q :: ξ))[k]? = some x) :
    (k < len q.1 ∧ (q.2 = false ∧ x = (q.1, k) ∨ q.2 = true ∧ x = (q.1, len q.1 - 1 - k))) ∨
      (len q.1 ≤ k ∧ (crossPos len ξ)[k - len q.1]? = some x) := by
  have hl : (if q.2 then ((List.range (len q.1)).map fun j => (q.1, j)).reverse
      else (List.range (len q.1)).map fun j => (q.1, j)).length = len q.1 := by
    split <;> simp
  simp only [crossPos, List.flatMap_cons] at hx
  by_cases hk : k < len q.1
  · refine Or.inl ⟨hk, ?_⟩
    rw [List.getElem?_append_left (by rw [hl]; exact hk)] at hx
    rcases hq : q.2
    · rw [hq] at hx
      simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_map, List.getElem?_range hk] at hx
      exact Or.inl ⟨rfl, (Option.some.inj hx).symm⟩
    · rw [hq] at hx
      simp only [↓reduceIte] at hx
      rw [List.getElem?_reverse' (j := len q.1 - 1 - k) (by simp; omega), List.getElem?_map,
        List.getElem?_range (by omega)] at hx
      exact Or.inr ⟨rfl, (Option.some.inj hx).symm⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [List.getElem?_append_right (by rw [hl]; omega), hl] at hx
    exact hx

/-- **The strands through the join chain of a bundle**: the letters of the accumulator and of the crossings reach the
wire at their places in the accumulated word. -/
theorem strands_crossSteps (len tmp : ℕ → ℕ) (B : ℕ) : ∀ (ξ : List (ℕ × Bool)) (i acc c : ℕ),
    (∀ j < c, Relation.TransGen (StrandStep (crossSteps len tmp B i acc c ξ)) (acc, j) (B, j)) ∧
      ∀ k x, (crossPos len ξ)[k]? = some x →
        Relation.TransGen (StrandStep (crossSteps len tmp B i acc c ξ)) x (B, c + k)
  | [], i, acc, c => by
      refine ⟨fun j hj => Relation.TransGen.single ⟨_, List.mem_singleton_self _,
        step_continuation.mpr ⟨j, hj, rfl, rfl⟩⟩, fun k x hx => ?_⟩
      simp [crossPos] at hx
  | q :: ξ, i, acc, c => by
      obtain ⟨ih₁, ih₂⟩ := strands_crossSteps len tmp B ξ (i+1) (tmp (2 * i + 1)) (c + len q.1)
      have sub₂ : ∀ ev ∈ crossSteps len tmp B (i+1) (tmp (2 * i + 1)) (c + len q.1) ξ,
          ev ∈ crossSteps len tmp B i acc c (q :: ξ) := fun ev hev => by
        simp only [crossSteps, List.mem_append]
        exact Or.inr hev
      have joinMem : (WiringEvent.join, [(acc, 0, c), (crossPiece tmp i q, 0, len q.1),
          (tmp (2 * i + 1), 0, c + len q.1)]) ∈ crossSteps len tmp B i acc c (q :: ξ) :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
      refine ⟨fun j hj => ?_, fun k x hx => ?_⟩
      · exact Relation.TransGen.head ⟨_, joinMem, step_join_left hj⟩
          (transGen_strandStep_mono sub₂ (ih₁ j (by omega)))
      · rcases crossPos_head len q ξ hx with ⟨hk, ⟨hq, rfl⟩ | ⟨hq, rfl⟩⟩ | ⟨hk, hx'⟩
        · have hp : crossPiece tmp i q = q.1 := by simp [crossPiece, hq]
          refine Relation.TransGen.head ⟨_, joinMem, ?_⟩ (transGen_strandStep_mono sub₂ (ih₁ (c + k) (by omega)))
          rw [hp]
          exact step_join_right hk
        · have hp : crossPiece tmp i q = tmp (2 * i) := by simp [crossPiece, hq]
          have turnMem : (WiringEvent.turn, [(q.1, 0, len q.1), (tmp (2 * i), 0, len q.1)]) ∈
              crossSteps len tmp B i acc c (q :: ξ) := by
            simp [crossSteps, turnPart, hq]
          refine Relation.TransGen.head ⟨_, turnMem, step_turn hk⟩ (Relation.TransGen.head ⟨_, joinMem, ?_⟩
            (transGen_strandStep_mono sub₂ (ih₁ (c + k) (by omega))))
          rw [hp]
          exact step_join_right hk
        · have := transGen_strandStep_mono sub₂ (ih₂ (k - len q.1) x hx')
          rwa [show c + len q.1 + (k - len q.1) = c + k by omega] at this

/-- **The strands through the events of a bundled wire**: the `k`-th letter of the crossings reaches the `k`-th letter
of the wire. -/
theorem strands_bundleEvents (len tmp : ℕ → ℕ) (B : ℕ) (ξ : List (ℕ × Bool)) :
    ∀ k x, (crossPos len ξ)[k]? = some x → Relation.TransGen (StrandStep (bundleEvents len tmp B ξ)) x (B, k) := by
  intro k x hx
  rcases ξ with _ | ⟨q, ξ⟩
  · simp [crossPos] at hx
  obtain ⟨h₁, h₂⟩ := strands_crossSteps len tmp B ξ 1 (crossPiece tmp 0 q) (len q.1)
  have sub₂ : ∀ ev ∈ crossSteps len tmp B 1 (crossPiece tmp 0 q) (len q.1) ξ, ev ∈ bundleEvents len tmp B (q :: ξ) :=
    fun ev hev => by
      simp only [bundleEvents, List.mem_append]
      exact Or.inr hev
  rcases crossPos_head len q ξ hx with ⟨hk, ⟨hq, rfl⟩ | ⟨hq, rfl⟩⟩ | ⟨hk, hx'⟩
  · have hp : crossPiece tmp 0 q = q.1 := by simp [crossPiece, hq]
    have := transGen_strandStep_mono sub₂ (h₁ k hk)
    rwa [hp] at this
  · have hp : crossPiece tmp 0 q = tmp (2 * 0) := by simp [crossPiece, hq]
    have turnMem : (WiringEvent.turn, [(q.1, 0, len q.1), (tmp (2 * 0), 0, len q.1)]) ∈
        bundleEvents len tmp B (q :: ξ) := by
      simp [bundleEvents, turnPart, hq]
    refine Relation.TransGen.head ⟨_, turnMem, step_turn hk⟩ ?_
    have := transGen_strandStep_mono sub₂ (h₁ k hk)
    rwa [hp] at this
  · have := transGen_strandStep_mono sub₂ (h₂ (k - len q.1) x hx')
    rwa [show len q.1 + (k - len q.1) = k by omega] at this

/-! ## The labels along the crossings -/

/-- **The labelled letters of the crossings carry the labels of their letters**, place by place: the labelled word of
a bundled wire (`replay_bundleEvents_labels`) read at the `k`-th place. -/
theorem crossLabelled_crossPos (L : ℕ → LabelledWord) (len : ℕ → ℕ) : ∀ (ξ : List (ℕ × Bool)),
    (∀ p ∈ ξ, (L p.1).length = len p.1) → ∀ (k : ℕ) (x : ℕ × ℕ), (crossPos len ξ)[k]? = some x →
      ((ξ.flatMap (crossLabelled L))[k]?).map Prod.snd = ((L x.1)[x.2]?).map Prod.snd
  | [], _, k, x, hx => by simp [crossPos] at hx
  | q :: ξ, lens, k, x, hx => by
      have lq := lens q List.mem_cons_self
      have hl : (crossLabelled L q).length = len q.1 := by rw [length_crossLabelled, lq]
      rw [List.flatMap_cons]
      rcases crossPos_head len q ξ hx with ⟨hk, ⟨hq, rfl⟩ | ⟨hq, rfl⟩⟩ | ⟨hk, hx'⟩
      · rw [List.getElem?_append_left (by rw [hl]; exact hk)]
        simp only [crossLabelled, hq, Bool.false_eq_true, ↓reduceIte]
      · rw [List.getElem?_append_left (by rw [hl]; exact hk)]
        simp only [crossLabelled, hq, ↓reduceIte]
        rw [List.getElem?_map, List.getElem?_reverse' (j := len q.1 - 1 - k) (by rw [lq]; omega), Option.map_map]
        rfl
      · rw [List.getElem?_append_right (by rw [hl]; exact hk), hl]
        exact crossLabelled_crossPos L len ξ (fun p hp => lens p (List.mem_cons_of_mem _ hp)) _ x hx'

end SymPlGH.Record.Direct
