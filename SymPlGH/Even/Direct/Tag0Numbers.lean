module

public import SymPlGH.Even.Direct.Tag1StateNumbers
public import SymPlGH.Even.Direct.Tag0WhiteLegs

/-!
# The numbers of the state after the degree-two move

Lemma 14.23 (the count). The entries of the nesting record a move writes are darts
of its drawing, so below `B` when the ports of its nodes are (`Macro.nestingOf_numbers`); a move to a subdrawing
(`MacroState.NumbersBelow.withSubdrawing`) and a move with new events (`MacroState.NumbersBelow.afterMove`) keep the
numbers below `B` when the new drawing, its ports and the new events are below `B`. The moves of cases B and C append
the empty word and contract two stems, merging their ribbons into ribbons of the state, and case C renames the corner of
`x` by the names of the corner of `x'` (`MacroState.NumbersBelow.tag0WriteB`, `…tag0WriteC`, `…tag0StateB`,
`…tag0StateC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The nesting record a move writes has its entries below `B`** when the ports of the nodes of the drawing are: its
entries are darts of the drawing. -/
theorem Macro.nestingOf_numbers {B : ℕ} {d : Macro} (hports : (d.2.2.map fun v => v.2.length).sum ≤ B) :
    ∀ ne ∈ d.nestingOf, ne.1 ≤ B ∧ ∀ p, ne.2 = some p → p.1 ≤ B ∧ p.2 ≤ B := by
  intro ne hne
  unfold Macro.nestingOf at hne
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hne
  have hc : d.toMap.dartCount ≤ B := by
    rw [← Macro.length_portList]
    simp only [Macro.portList, List.length_flatMap]
    exact hports
  exact ⟨(Nat.lt_of_lt_of_le c.isLt hc).le, fun p hp => by simp at hp⟩

/-- A leaf renamed by a renaming that keeps the names below `B` keeps its names below `B`. -/
theorem renameAll_leafNamesLe {B : ℕ} {ρ : ℕ → ℕ} {f : FringeLeaf} (hf : LeafNamesLe B f)
    (hρ : ∀ e ≤ B, ρ e ≤ B) : LeafNamesLe B (f.renameAll ρ) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hf
  refine ⟨hρ _ h₁, hρ _ h₂, hρ _ h₃, hρ _ h₄, fun l hl => ?_⟩
  simp only [FringeLeaf.renameAll, List.mem_map] at hl
  obtain ⟨l', hl', rfl⟩ := hl
  exact ⟨hρ _ (h₅ l' hl').1, hρ _ (h₅ l' hl').2.1, hρ _ (h₅ l' hl').2.2⟩

/-- The merge of ribbons keeps a name below `B` when the ribbons it merges into are below `B`. -/
theorem mergeRename_le {B : ℕ} {pairs : List (ℕ × ℕ)} (hp : ∀ p ∈ pairs, p.1 ≤ B) {e : ℕ} (he : e ≤ B) :
    mergeRename pairs e ≤ B := by
  rcases mergeRename_mem pairs e with h | ⟨p, hp', -, h⟩
  · rw [h]
    exact he
  · rw [h]
    exact hp p hp'

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A clearing appends at least one word per crossing of its chain to the word program (none for an empty chain). -/
theorem le_length_clearOpt_all (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (B B' e₀ : ℕ) : m.1.length + (chainCross links).length ≤ (T.clearOpt m s root links ts B B' e₀).1.length := by
  by_cases hl : links = []
  · subst hl
    simp [chainCross, ReplayTable.clearOpt]
  · exact T.le_length_clearOpt m s root hl ts B B' e₀

/-- A corner pass appends at least one word per crossing of its path to the word program (none for an empty path). -/
theorem le_length_passOpt_all (m : Macro) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h g B B' e₀ : ℕ) :
    m.1.length + (pathCrossings fs).length ≤ (T.passOpt m s σ fs ℓ a b h g B B' e₀).1.length := by
  by_cases hfs : fs = []
  · subst hfs
    simp [pathCrossings, ReplayTable.passOpt]
  · exact T.le_length_passOpt m s σ hfs ℓ a b h g B B' e₀

/-- **The programs of the move of case A**: the pass appends the empty word and at least one word per crossing of the
path, and the two clearings at least one word per crossing of the stems of `x` and `x'`. -/
theorem tag0WriteASwept_programs (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    m.1.length + 1 + (pathCrossings (tag0PathA M hostIn stem fringe d)).length ≤
        (T.tag0PassA M hostIn legs root stem fringe d b m).1.length ∧
      (T.tag0PassA M hostIn legs root stem fringe d b m).1.length +
        (chainCross (passLinks (tag0PathA M hostIn stem fringe d) (stem (M.pair (M.rot (M.degreeTwoBlack d))))
          (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))).length +
        (chainCross (stem (M.face (M.degreeTwoBlack d)))).length ≤
        (T.tag0WriteASwept M hostIn legs root stem fringe d b m).1.length := by
  have e₁ : ∀ (x : Macro) (σ : ℕ → ℕ), (x.rename σ).1 = x.1 := fun _ _ => rfl
  have e₂ : ∀ (x : Macro) (R R' : List MacroVertex) (I : List ℕ) (f : List (ℕ × ℕ)),
      (x.replaceRegion R R' I f).1 = x.1 := fun _ _ _ _ _ => rfl
  constructor
  · unfold ReplayTable.tag0PassA
    dsimp only
    refine le_trans (le_of_eq ?_) (T.le_length_passOpt_all _ _ _ _ _ _ _ _ _ _ _ _)
    simp only [Macro.mergeRegion, e₂, Macro.extendWords, List.length_append, List.length_singleton]
  · unfold ReplayTable.tag0WriteASwept ReplayTable.tag0WriteA ReplayTable.degreeTwoWrite ReplayTable.connectWrite
      ReplayTable.clearFuse
    dsimp only
    rw [e₁, ReplayTable.permCopy_prog, e₂]
    refine le_trans ?_ (T.le_length_clearOpt_all _ _ _ _ _ _ _ _)
    exact Nat.add_le_add_right (T.le_length_clearOpt_all _ _ _ _ _ _ _ _) _

/-- **The events of the move of case A** have kinds at most `4`, starts `0` and lengths at most two to the word
program after the move: each reads at most two to the program before its step and its crossings, which the step
appends. -/
theorem tag0EventsA_eventShape (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    EventShape (2 ^ (T.tag0WriteASwept M hostIn legs root stem fringe d b m).1.length)
      (T.tag0EventsA M hostIn legs root stem fringe d b m) := by
  obtain ⟨h₁, h₂⟩ := T.tag0WriteASwept_programs M hostIn legs root stem fringe d b m
  have pow : ∀ {a a' : ℕ}, a ≤ a' → 2 ^ a ≤ 2 ^ a' := fun h => Nat.pow_le_pow_right (by norm_num) h
  unfold ReplayTable.tag0EventsA
  dsimp only
  refine EventShape.append (EventShape.append ?_ ?_) ?_
  · split_ifs
    · exact EventShape.nil _
    · exact (passEvents_eventShape m _ _ _ _ _).mono (pow (by omega))
  · exact (clearStepEvents_eventShape _ _ _ _ _).mono (pow (by omega))
  · exact (clearStepEvents_eventShape _ _ _ _ _).mono (pow (by omega))

/-- **The names of the events of the move of case A** are below every bound of the passed old ribbons, of the stems of
`x` and `x'` and of the slots of the move. -/
theorem names_tag0EventsA_le (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {X : ℕ}
    (hold : ∀ e ∈ (tag0PathA M hostIn stem fringe d).flatMap leafOld, e ≤ X)
    (hstem : ∀ i ∈ [M.pair (M.rot (M.degreeTwoBlack d)), M.face (M.degreeTwoBlack d)], ∀ l ∈ stem i,
      l.1 ≤ X ∧ l.2.1 ≤ X)
    (hs : ∀ k ≤ 3, ∀ j ≤ 2 * tag0ASlots M hostIn legs root stem fringe d + 6, sweepName b k j ≤ X) :
    ∀ e ∈ recordNames (T.tag0EventsA M hostIn legs root stem fringe d b m), e ≤ X := by
  have hN : tag0ASlots M hostIn legs root stem fringe d =
      ((tag0PathA M hostIn stem fringe d).flatMap leafOld).length +
        (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot
          (M.degreeTwoBlack d)))))).tail.length +
        (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail.length +
        (stem (M.pair (M.rot (M.degreeTwoBlack d)))).length + (stem (M.face (M.degreeTwoBlack d))).length := rfl
  have hL := length_passLinks_le (tag0PathA M hostIn stem fringe d) (stem (M.pair (M.rot (M.degreeTwoBlack d))))
    (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
  have hc := length_pathCrossings (tag0PathA M hostIn stem fringe d)
  have ho := length_flatMap_leafOld (tag0PathA M hostIn stem fringe d)
  unfold ReplayTable.tag0EventsA
  dsimp only
  refine names_le_append (names_le_append ?_ ?_) ?_
  · split_ifs
    · exact names_le_nil
    · refine passEvents_names_le _ _ _ _ _ _ (hs 0 (by omega) 1 (by omega)) (hs 0 (by omega) 2 (by omega))
        (fun e he => ⟨hold e he, ?_⟩) (fun j hj => hs 1 (by omega) _ (by omega))
      have := oldIndex_lt he
      exact hs 0 (by omega) _ (by omega)
  · refine clearStepEvents_names_le _ _ _ _ _ (fun l hl => ?_) (fun j hj => hs 2 (by omega) j (by omega))
    unfold passLinks at hl
    split_ifs at hl
    · exact hstem _ (by simp) l hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact hstem _ (by simp) l hl
      · rw [List.mem_singleton.mp hl]
        exact ⟨hs 0 (by omega) 1 (by omega), hs 0 (by omega) 2 (by omega)⟩
  · exact clearStepEvents_names_le _ _ _ _ _ (fun l hl => hstem _ (by simp) l hl)
      (fun j hj => hs 3 (by omega) j (by omega))

end ReplayTable

namespace MacroState.NumbersBelow

variable {B : ℕ} {s : MacroState}

/-- **A move to a subdrawing keeps the numbers below `B`** when the new drawing and its ports are below `B`. -/
theorem withSubdrawing {d : Macro} (h : MacroState.NumbersBelow B (d, s.2))
    (hports : (d.2.2.map fun v => v.2.length).sum ≤ B) : (s.withSubdrawing d).NumbersBelow B := by
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, -⟩ := h
  exact ⟨w₁, w₂, w₃, w₄, w₅, w₆, Macro.nestingOf_numbers hports⟩

/-- **A move with new events keeps the numbers below `B`** when the new drawing, its ports and the new events are
below `B`. -/
theorem afterMove {d : Macro} {E : List WiringEvent} (h : MacroState.NumbersBelow B (d, s.2))
    (hE : ∀ ev ∈ E, ev.1 ≤ B ∧ ∀ iv ∈ ev.2, iv.1 ≤ B ∧ iv.2.1 ≤ B ∧ iv.2.2 ≤ B)
    (hports : (d.2.2.map fun v => v.2.length).sum ≤ B) : (s.afterMove d E).NumbersBelow B := by
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, -⟩ := h
  refine ⟨w₁, w₂, w₃, fun ev hev => ?_, w₅, w₆, Macro.nestingOf_numbers hports⟩
  rcases List.mem_append.mp hev with h' | h'
  · exact w₄ ev h'
  · exact hE ev h'

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The pairs of the contraction of the stem of a black dart merge into ribbons below `B`. -/
theorem stemPairs_le {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (NB : NamesBelow M B ⟨s.1, hostIn, legs, root, stem, fringe, [], fun _ => 0⟩) {i : ℕ} (hi : i ∈ M.blackDarts) :
    ∀ p ∈ stemPairs (hostIn i) (hostName (M.name i)) (stem i), p.1 ≤ B := by
  intro p hp
  simp only [stemPairs, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨l, hl, rfl⟩
  · exact NB.hostIn i hi
  · exact (NB.stem i hi l hl).1

/-- **The move of case B keeps the numbers of the drawing below `B`**: the empty word and two contracted stems, merged
into ribbons of the state. -/
theorem tag0WriteB (h : s.NumbersBelow B) {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (z : M.DegreeTwoAt d) :
    MacroState.NumbersBelow B (T.tag0WriteB M hostIn root stem d s.1, s.2) := by
  have hm : ∀ e ∈ s.1.2.1.map Prod.fst, e ≤ B := fun e he => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    exact (h.2.1 r hr).1
  have NB : NamesBelow M B ⟨s.1, hostIn, legs, root, stem, fringe, [], fun _ => 0⟩ :=
    W.namesBelow hm _ hm rfl rfl rfl rfl rfl
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨dzB, dxB, -⟩ := D
  dsimp only [ReplayTable.tag0WriteB, ReplayTable.degreeTwoWriteLeaf]
  exact ((h.extendWords fun nd hnd => by
    rw [List.mem_singleton.mp hnd]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩).mergeRegion (stemPairs_le NB dzB)).mergeRegion
    (stemPairs_le NB dxB)

/-- **The move of case C keeps the numbers of the drawing below `B`**: the empty word and two contracted stems, merged
into ribbons of the state, and the names of the corner of `x` swapped with those of `x'`. -/
theorem tag0WriteC (h : s.NumbersBelow B) {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (z : M.DegreeTwoAt d) :
    MacroState.NumbersBelow B (T.tag0WriteC M hostIn root stem d s.1, s.2) := by
  have hm : ∀ e ∈ s.1.2.1.map Prod.fst, e ≤ B := fun e he => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    exact (h.2.1 r hr).1
  have NB : NamesBelow M B ⟨s.1, hostIn, legs, root, stem, fringe, [], fun _ => 0⟩ :=
    W.namesBelow hm _ hm rfl rfl rfl rfl rfl
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨dzB, dxB, dx'B, -⟩ := D
  dsimp only [ReplayTable.tag0WriteC, ReplayTable.degreeTwoWriteLeaf]
  refine (((h.extendWords fun nd hnd => by
    rw [List.mem_singleton.mp hnd]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩).mergeRegion (stemPairs_le NB dx'B)).mergeRegion
    (stemPairs_le NB dzB)).rename fun e he => ?_
  rw [Equiv.trans_apply]
  exact swap_le (NB.names _ dxB).2 (NB.names _ dx'B).2 (swap_le (NB.names _ dxB).1 (NB.names _ dx'B).1 he)

/-- **The move of case B keeps the numbers of the state below `B`** when the ports after it are below `B`. -/
theorem tag0StateB (h : s.NumbersBelow B) {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (z : M.DegreeTwoAt d)
    (hports : ((T.tag0WriteB M hostIn root stem d s.1).2.2.map fun v => v.2.length).sum ≤ B) :
    (T.tag0StateB M hostIn root stem d s).NumbersBelow B :=
  (h.tag0WriteB T W z).withSubdrawing hports

/-- **The move of case C keeps the numbers of the state below `B`** when the ports after it are below `B`. -/
theorem tag0StateC (h : s.NumbersBelow B) {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (z : M.DegreeTwoAt d)
    (hports : ((T.tag0WriteC M hostIn root stem d s.1).2.2.map fun v => v.2.length).sum ≤ B) :
    (T.tag0StateC M hostIn root stem d s).NumbersBelow B :=
  (h.tag0WriteC T W z).withSubdrawing hports

/-- **The clearing of the stems of `x` and `x'` and their fusion keep the numbers below `B`** when the names they read
and write, the chains of the moved strips and the program after the fusion are below `B`. -/
theorem clearFuse (h : s.NumbersBelow B) (h5 : 5 ≤ B)
    (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B) {t : Bool} {rx : ℕ} {Ox : List ℕ}
    {Lx : List StripLink} {cin bx rx' : ℕ} {Ox' : List ℕ} {Lx' : List StripLink} {hx' : ℕ}
    {tx : List (ℕ × ℕ × ℕ)} {Bx Bx' : ℕ} {tx' : List (ℕ × ℕ × ℕ)} {By By' e₀ : ℕ}
    (hn : ∀ x ∈ [rx, cin, rx', hx', Bx, Bx', By, By', e₀], x ≤ B) (hO : ∀ o ∈ Ox ++ Ox', o ≤ B)
    (hl : LinksBelow B Lx) (hl' : LinksBelow B Lx') (ht : TriplesBelow B tx) (ht' : TriplesBelow B tx')
    (hW : (T.clearFuse s.1 t rx Ox Lx cin bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀).1.length ≤ B) :
    MacroState.NumbersBelow B (T.clearFuse s.1 t rx Ox Lx cin bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀, s.2) := by
  have hrx := hn rx (by simp)
  have hcin := hn cin (by simp)
  have hrx' := hn rx' (by simp)
  have hhx' := hn hx' (by simp)
  have hend : linkEnd rx Lx ≤ B := linkEnd_le _ _ hrx fun l hl₀ => (hl l hl₀).2.2
  have hend' : linkEnd rx' Lx' ≤ B := linkEnd_le _ _ hrx' fun l hl₀ => (hl' l hl₀).2.2
  have hcl : ∀ (L : List StripLink) (O : List ℕ) (ts : List (ℕ × ℕ × ℕ)), (∀ o ∈ O, o ≤ B) → TriplesBelow B ts →
      ∀ x ∈ clearOthers L O ts, x ≤ B := fun L O ts hO' hts x hx => by
    unfold clearOthers at hx
    split_ifs at hx
    · exact hO' x hx
    · obtain ⟨t', ht'', rfl⟩ := List.mem_map.mp hx
      exact (hts t' ht'').2.1
  have c₁ := hcl Lx Ox tx (fun o ho => hO o (List.mem_append_left _ ho)) ht
  have c₂ := hcl Lx' Ox' tx' (fun o ho => hO o (List.mem_append_right _ ho)) ht'
  -- the program after each clearing is a prefix of the program after the fusion
  have w₃ : (T.clearOpt (T.clearOpt s.1 t rx Lx tx Bx Bx' e₀) t rx' Lx' tx' By By' e₀).1.length ≤ B := hW
  have w₂ := (T.progExtends_clearOpt _ _ _ _ _ _ _ _).length_le.trans w₃
  have n₂ := h.clearOpt T h5 hlab.1 (hlab.2 t).1 (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hrx
    · exact hn _ (by simp)
    · exact hn _ (by simp)
    · exact hn _ (by simp)) hl ht w₂
  have n₃ := n₂.clearOpt T h5 hlab.1 (hlab.2 t).1 (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hrx'
    · exact hn _ (by simp)
    · exact hn _ (by simp)
    · exact hn _ (by simp)) hl' ht' w₃
  unfold ReplayTable.clearFuse
  refine ((n₃.replaceRegion (fun v hv => ?_) (fun p hp => ?_)).permCopy T hlab.1 (fun x hx => ?_)).rename
    fun e he => swap_le hend hend' he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · refine copyNode_numbersBelow hlab.1 fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hend
      · rcases List.mem_append.mp hx with hx | hx
        · exact c₁ x hx
        · exact c₂ x hx
    · exact cornerNode_numbersBelow (hlab.2 t).2 hend hcin hhx'
  · rw [List.mem_singleton.mp hp]
    exact ⟨hend, n₃.address_le _⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hend
    · rcases List.mem_append.mp hx with hx | hx
      · exact c₂ x hx
      · exact c₁ x hx

/-- **The connection of `x` and `x'` keeps the numbers below `B`**: the pass of the corner of `x` over the path, then
the clearings and the fusion. -/
theorem connectWrite (h : s.NumbersBelow B) (h5 : 5 ≤ B)
    (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B) {t : Bool} {rx : ℕ} {Ox : List ℕ}
    {Lx : List StripLink} {ax hx : ℕ} {fs : List FringeLeaf} {bx rx' : ℕ} {Ox' : List ℕ} {Lx' : List StripLink}
    {hx' : ℕ} {σ : ℕ → ℕ} {g B₁ B₂ : ℕ} {tx : List (ℕ × ℕ × ℕ)} {Bx Bx' : ℕ} {tx' : List (ℕ × ℕ × ℕ)}
    {By By' e₀ : ℕ}
    (hn : ∀ x ∈ [rx, ax, hx, bx, rx', hx', g, B₁, B₂, Bx, Bx', By, By', e₀], x ≤ B) (hO : ∀ o ∈ Ox ++ Ox', o ≤ B)
    (hl : LinksBelow B Lx) (hl' : LinksBelow B Lx') (ht : TriplesBelow B tx) (ht' : TriplesBelow B tx')
    (hfs : ∀ f ∈ fs, LeafNamesLe B f ∧ f.decoder ≤ B) (hσ : ∀ e ∈ fs.flatMap leafOld, σ e ≤ B)
    (hW : (T.connectWrite s.1 t rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B₁ B₂ tx Bx Bx' tx' By By' e₀).1.length ≤
      B) :
    MacroState.NumbersBelow B
      (T.connectWrite s.1 t rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B₁ B₂ tx Bx Bx' tx' By By' e₀, s.2) := by
  have hv : ∀ x ∈ [rx, ax, hx, bx, rx', hx', g, B₁, B₂, Bx, Bx', By, By', e₀], x ≤ B := hn
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨hrx, hax, hhx, hbx, hrx', hhx', hg, hB₁, hB₂, hBx, hBx', hBy, hBy', he₀⟩ := hv
  have hend : linkEnd rx Lx ≤ B := linkEnd_le _ _ hrx fun l hl₀ => (hl l hl₀).2.2
  unfold ReplayTable.connectWrite at hW ⊢
  -- the program after the pass is a prefix of the program after the fusion
  have w₃ : (T.clearOpt (T.clearOpt (T.passOpt s.1 t σ fs (linkEnd rx Lx) ax bx hx g B₁ B₂ e₀) t rx
      (passLinks fs Lx g B₁ B₂) tx Bx Bx' e₀) t rx' Lx' tx' By By' e₀).1.length ≤ B := hW
  have wP := ((T.progExtends_clearOpt _ _ _ _ _ _ _ _).trans
    (T.progExtends_clearOpt _ _ _ _ _ _ _ _)).length_le.trans w₃
  have nP := h.passOpt_on T h5 hlab (fun x hx₀ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₀
    rcases hx₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) hfs hσ wP
  refine nP.clearFuse T h5 hlab (fun x hx₀ => ?_) hO ?_ hl' ht ht' hW
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₀
    rcases hx₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hrx
    · unfold passIn
      split_ifs
      · exact hax
      · exact hhx
    all_goals assumption
  · intro l hl₀
    unfold passLinks at hl₀
    split_ifs at hl₀
    · exact hl l hl₀
    · rcases List.mem_append.mp hl₀ with hl₀ | hl₀
      · exact hl l hl₀
      · rw [List.mem_singleton.mp hl₀]
        exact ⟨hB₁, hB₂, hg⟩

/-- **The degree-two move when both neighbours keep other edges keeps the numbers below `B`**: the contraction of the
stem of `z`, merged into ribbons below `B`, then the connection. -/
theorem degreeTwoWrite (h : s.NumbersBelow B) (h5 : 5 ≤ B)
    (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B) {t : Bool} {rz : ℕ} {Lz : List StripLink}
    {az bz rx : ℕ} {Ox : List ℕ} {Lx : List StripLink} {ax hx : ℕ} {fx fz : List FringeLeaf} {bx rx' : ℕ}
    {Ox' : List ℕ} {Lx' : List StripLink} {hx' : ℕ} {σ : ℕ → ℕ} {g B₁ B₂ : ℕ} {tx : List (ℕ × ℕ × ℕ)}
    {Bx Bx' : ℕ} {tx' : List (ℕ × ℕ × ℕ)} {By By' e₀ : ℕ} (hpairs : ∀ p ∈ stemPairs az bz Lz, p.1 ≤ B)
    (hn : ∀ x ∈ [rx, ax, hx, bx, rx', hx', g, B₁, B₂, Bx, Bx', By, By', e₀], x ≤ B) (hO : ∀ o ∈ Ox ++ Ox', o ≤ B)
    (hl : LinksBelow B Lx) (hl' : LinksBelow B Lx') (ht : TriplesBelow B tx) (ht' : TriplesBelow B tx')
    (hfx : ∀ f ∈ fx, LeafNamesLe B f ∧ f.decoder ≤ B) (hfz : ∀ f ∈ fz, LeafNamesLe B f ∧ f.decoder ≤ B)
    (hσ : ∀ e ∈ (fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz)))).flatMap leafOld, σ e ≤ B)
    (hW : (T.degreeTwoWrite s.1 t rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ g B₁ B₂ tx Bx Bx' tx' By By'
      e₀).1.length ≤ B) :
    MacroState.NumbersBelow B (T.degreeTwoWrite s.1 t rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ g B₁ B₂
      tx Bx Bx' tx' By By' e₀, s.2) := by
  have hρ : ∀ e ≤ B, mergeRename (stemPairs az bz Lz) e ≤ B := fun e he => mergeRename_le hpairs he
  unfold ReplayTable.degreeTwoWrite at hW ⊢
  refine (h.mergeRegion hpairs).connectWrite T h5 hlab (fun x hx₀ => ?_) hO hl hl' ht ht' (fun f hf => ?_) hσ hW
  · have hb := hn bx (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₀
    rcases hx₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hn _ (by simp)
    · exact hn _ (by simp)
    · exact hn _ (by simp)
    · exact hρ _ hb
    all_goals exact hn _ (by simp)
  · rcases List.mem_append.mp hf with hf | hf
    · exact hfx f hf
    · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
      exact ⟨renameAll_leafNamesLe (hfz f' hf').1 hρ, (hfz f' hf').2⟩


/-- **The move of case A keeps the numbers of the drawing below `B`** (for Lemma 14.13) when `B` is above the labels and
the decoders of the table, the slots of the move and the word program after it: the empty word, the COPY nodes at `x`
and `x'` with the corner leg first, the contracted stem of `z`, the pass of the corner of `x` (its passed old ribbons
renamed into slots), the clearings of the stems of `x` and `x'` and their fusion. -/
theorem tag0WriteASwept (h : s.NumbersBelow B) (h5 : 5 ≤ B)
    (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B) (hdec : ∀ t, ∀ l ∈ T.decoders t, l ≤ B)
    {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (z : M.DegreeTwoAt d)
    (hs : ∀ k ≤ 3, ∀ j ≤ 2 * tag0ASlots M hostIn legs root stem fringe d + 6, sweepName s.freshBase k j ≤ B)
    (hW : (T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1).1.length ≤ B) :
    MacroState.NumbersBelow B (T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1, s.2) := by
  have hm : ∀ e ∈ s.1.2.1.map Prod.fst, e ≤ B := fun e he => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    exact (h.2.1 r hr).1
  have NB : NamesBelow M B ⟨s.1, hostIn, legs, root, stem, fringe, [], fun _ => 0⟩ :=
    W.namesBelow hm _ hm rfl rfl rfl rfl rfl
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨dzB, dxB, dx'B, -⟩ := D
  have he₀ : s.1.1.length ≤ B :=
    (tag0WriteASwept_words_prefix T M hostIn legs root stem fringe d s.freshBase s.1).length_le.trans hW
  have hO : ∀ i ∈ M.blackDarts, ∀ o ∈ (rotateAt (root i) (legs (M.vertex i))).tail, o ≤ B := fun i hi o ho =>
    NB.legs i hi o ((rotateAt_perm _ _).subset (List.mem_of_mem_tail ho))
  have hcopy : ∀ i ∈ M.blackDarts, ∀ v ∈ [copyNode T.L (root i :: (rotateAt (root i) (legs (M.vertex i))).tail)],
      v.NumbersBelow B := fun i hi v hv => by
    rw [List.mem_singleton.mp hv]
    refine copyNode_numbersBelow hlab.1 fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact NB.root i hi
    · exact hO i hi x hx
  have hfr : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, LeafNamesLe B f ∧ f.decoder ≤ B := fun i hi f hf =>
    ⟨NB.fringe i hi f hf, hdec _ _ (W.leaves i hi f hf).1⟩
  have hN : tag0ASlots M hostIn legs root stem fringe d =
      ((tag0PathA M hostIn stem fringe d).flatMap leafOld).length +
        (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot
          (M.degreeTwoBlack d)))))).tail.length +
        (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail.length +
        (stem (M.pair (M.rot (M.degreeTwoBlack d)))).length + (stem (M.face (M.degreeTwoBlack d))).length := rfl
  unfold ReplayTable.tag0WriteASwept ReplayTable.tag0WriteA at hW ⊢
  dsimp only at hW ⊢
  refine (((h.extendWords fun nd hnd => by
    rw [List.mem_singleton.mp hnd]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩).replaceRegion (hcopy _ dxB)
      (fun p hp => absurd hp List.not_mem_nil)).replaceRegion (hcopy _ dx'B)
      (fun p hp => absurd hp List.not_mem_nil)).degreeTwoWrite T h5 hlab (stemPairs_le NB dzB) (fun x hx => ?_)
    (fun o ho => ?_) (fun l hl => NB.stem _ dxB l hl) (fun l hl => NB.stem _ dx'B l hl)
    (clearChain_triplesBelow (fun o ho => hO _ dxB o ho) (fun j hj => hs 2 (by omega) j hj) (by omega))
    (clearChain_triplesBelow (fun o ho => hO _ dx'B o ho) (fun j hj => hs 3 (by omega) j hj) (by omega))
    (hfr _ dxB) (hfr _ dzB) (fun e he => ?_) hW
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact NB.root _ dxB
    · exact NB.hostIn _ dxB
    · exact (NB.names _ dxB).2
    · exact NB.hostIn _ dx'B
    · exact NB.root _ dx'B
    · exact (NB.names _ dx'B).2
    · exact hs 0 (by omega) 0 (by omega)
    · exact hs 0 (by omega) 1 (by omega)
    · exact hs 0 (by omega) 2 (by omega)
    · exact hs 2 (by omega) 0 (by omega)
    · exact chainOut_le_of (hs 2 (by omega) 0 (by omega))
        (clearChain_triplesBelow (fun o ho => hO _ dxB o ho) (fun j hj => hs 2 (by omega) j hj) (by omega))
    · exact hs 3 (by omega) 0 (by omega)
    · exact chainOut_le_of (hs 3 (by omega) 0 (by omega))
        (clearChain_triplesBelow (fun o ho => hO _ dx'B o ho) (fun j hj => hs 3 (by omega) j hj) (by omega))
    · exact he₀
  · rcases List.mem_append.mp ho with ho | ho
    · exact hO _ dxB o ho
    · exact hO _ dx'B o ho
  · have he' : e ∈ (tag0PathA M hostIn stem fringe d).flatMap leafOld := he
    have := oldIndex_lt he'
    exact hs 0 (by omega) _ (by omega)

/-- **The move of case A keeps the numbers of the state below `B`** (Lemma 14.23) when `B` is above the labels and the
decoders of the table, the slots of the move, two to the word program after the move and the ports after the move. -/
theorem tag0StateA (h : s.NumbersBelow B) (h5 : 5 ≤ B)
    (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B) (hdec : ∀ t, ∀ l ∈ T.decoders t, l ≤ B)
    {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (z : M.DegreeTwoAt d)
    (hs : ∀ k ≤ 3, ∀ j ≤ 2 * tag0ASlots M hostIn legs root stem fringe d + 6, sweepName s.freshBase k j ≤ B)
    (hP : 2 ^ (T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1).1.length ≤ B)
    (hports : ((T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1).2.2.map
      fun v => v.2.length).sum ≤ B) :
    (T.tag0StateA M hostIn legs root stem fringe d s).NumbersBelow B := by
  have hm : ∀ e ∈ s.1.2.1.map Prod.fst, e ≤ B := fun e he => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    exact (h.2.1 r hr).1
  have NB : NamesBelow M B ⟨s.1, hostIn, legs, root, stem, fringe, [], fun _ => 0⟩ :=
    W.namesBelow hm _ hm rfl rfl rfl rfl rfl
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨dzB, dxB, dx'B, -⟩ := D
  have hW : (T.tag0WriteASwept M hostIn legs root stem fringe d s.freshBase s.1).1.length ≤ B :=
    Nat.lt_two_pow_self.le.trans hP
  have hn := T.names_tag0EventsA_le M hostIn legs root stem fringe d s.freshBase s.1 (fun e he => by
      rw [tag0PathA_leafOld T M s.1 hostIn legs physical old root stem fringe W d z] at he
      obtain ⟨f, hf, he'⟩ := List.mem_flatMap.mp he
      rcases List.mem_append.mp hf with hf | hf
      · exact leafOld_le (NB.fringe _ dxB f hf) e he'
      · exact leafOld_le (NB.fringe _ dzB f hf) e he')
    (fun i hi l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨(NB.stem _ dxB l hl).1, (NB.stem _ dxB l hl).2.1⟩
      · exact ⟨(NB.stem _ dx'B l hl).1, (NB.stem _ dx'B l hl).2.1⟩) hs
  exact (h.tag0WriteASwept T h5 hlab hdec W z hs hW).afterMove
    ((T.tag0EventsA_eventShape M hostIn legs root stem fringe d s.freshBase s.1).numbers_below (by omega) hP hn) hports

end MacroState.NumbersBelow

end SymPlGH.Record.Direct
