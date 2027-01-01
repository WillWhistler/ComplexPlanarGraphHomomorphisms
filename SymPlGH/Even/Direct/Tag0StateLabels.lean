module

public import SymPlGH.Even.Direct.MergeRegionLabels
public import SymPlGH.Even.Direct.Degree.DegreeTwoShapeC
public import SymPlGH.Even.Direct.ShapeLabelReplay

/-!
# The labels through the degree-two moves of cases B and C

Lemmas 14.8, 14.23 and 14.34. The moves of cases B and C
append the empty word (`extendWords_carries`), contract the stems of two neighbours (`mergeStem_carriesOwners`, twice:
`DegreeTwoLeafHyps.carriesOwners`), and in case C give the corner of `x` the names of the corner of `x'`, a renaming of
ribbons without old letters (`renamePhysical_carriesOwners`). So on a written shape they carry the label invariants on
states whose strips carry equal replays, and the owner labels (`tag0StateB_carriesOwners`, `tag0StateC_carriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- A move to a subdrawing is the move to that drawing without events. -/
theorem MacroState.afterMove_nil (s : MacroState) (d : Macro) : s.afterMove d [] = s.withSubdrawing d := by
  simp [MacroState.afterMove, MacroState.withSubdrawing, MacroState.wiring]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A renaming that moves only ribbons without old letters carries the labels and the owner
labels** (for Lemma 14.13): every moved ribbon of a well-formed drawing carries a nonempty word
without old letters. Only
coupons read such a ribbon, no strip reads it as a `Y` ribbon and no owner reads it. -/
theorem renamePhysical_carriesOwners (st : MacroState) (σ : ℕ ≃ ℕ) (wf : st.1.WellFormed) {Lw : ℕ → LabelledWord}
    (lr : LabelReplay T st Lw)
    (moved : ∀ e ∈ st.1.ribbonNames, σ e ≠ e → macroWord st.1 e ≠ [] ∧ ∀ a ∈ macroWord st.1 e, a.1 ∉ T.oldLetters) :
    CarriesLabels T listOne tsrc st (st.afterMove (st.1.rename σ) []) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (st.1.rename σ) []) := by
  have hw : (st.afterMove (st.1.rename σ) []).wiring = st.wiring := by
    rw [MacroState.wiring_afterMove, List.append_nil]
  have notAll : ∀ e ∈ st.1.ribbonNames, σ e ≠ e → ¬ ∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters := by
    intro e he hmv hall
    obtain ⟨hne, phys⟩ := moved e he hmv
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    exact phys a ha (hall a ha)
  have portRib : ∀ v ∈ st.1.2.2, ∀ q ∈ v.2, q.1 ∈ st.1.ribbonNames := fun v hv q hq => wf.ports v hv q hq
  -- the moved names read by the drawing are ribbons without old letters, read by coupons only
  have moved' : ∀ e, σ e ≠ e → (e ∈ st.1.ribbonNames ∨ ∃ v ∈ st.1.2.2, ∃ q ∈ v.2, q.1 = e) →
      (∀ a ∈ macroWord st.1 e, a.1 ∉ T.oldLetters) ∧ ∀ v ∈ st.1.2.2, ∀ q ∈ v.2, q.1 = e → ∃ l, v.1 = .inl l := by
    intro e hmv hread
    have he : e ∈ st.1.ribbonNames := by
      rcases hread with he | ⟨v, hv, q, hq, rfl⟩
      · exact he
      · exact portRib v hv q hq
    exact ⟨(moved e he hmv).2, (lr.readers (notAll e he hmv)).1⟩
  obtain ⟨o, j, n⟩ := T.renameStep_labels_of_read listOne tsrc st (st.afterMove (st.1.rename σ) []) σ rfl rfl hw moved'
  -- the strips and the owners read no moved ribbon
  have fixed : ∀ v ∈ st.1.2.2, ∀ q ∈ v.2, (∀ a ∈ macroWord st.1 q.1, a.1 ∈ T.oldLetters) → σ q.1 = q.1 :=
    fun v hv q hq hall => by
      by_contra hmv
      exact notAll q.1 (portRib v hv q hq) hmv hall
  have fixY : ∀ v ∈ st.1.2.2, ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
      v = stripNode (T.strip sh) legIn yIn yOut legOut → σ yIn = yIn ∧ σ yOut = yOut := by
    intro v hv sh legIn yIn yOut legOut hvs
    obtain ⟨o₁, o₂⟩ := lr.strip_ys v hv sh legIn yIn yOut legOut hvs
    exact ⟨fixed v hv (yIn, false) (by rw [hvs]; simp [stripNode]) o₁,
      fixed v hv (yOut, true) (by rw [hvs]; simp [stripNode]) o₂⟩
  refine ⟨CarriesLabels.of_moves ⟨o, j, n, stripLabels_rename T σ rfl rfl hw fixY⟩, fun _ hs => ?_⟩
  refine ownerLabels_of_rename σ hs rfl rfl hw (fun v hv => ?_) fun u hu recipe hr q hq =>
    fixed u hu q hq (lr.owners u hu recipe hr q hq)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  exact ⟨u, hu, rfl⟩

variable {T}

/-- **The two contractions of the degree-two move when a neighbour has degree two carry the labels on states whose
strips carry equal replays, keep the replay facts and carry the owner labels** (for Lemma 14.13):
the stem of `z`, then the
stem of the neighbour `y`. -/
theorem DegreeTwoLeafHyps.carriesOwners {st : MacroState} {s : Bool} {rz : ℕ} {Lz : List StripLink} {az bz ry : ℕ}
    {Ly : List StripLink} {ay hy : ℕ} {X₀ : List MacroVertex}
    (h : T.DegreeTwoLeafHyps st.1 s rz Lz az bz ry Ly ay hy X₀)
    (wf : st.1.WellFormed) {Lw : ℕ → LabelledWord} (lr : LabelReplay T st Lw) :
    (CarriesLabelsOn T listOne tsrc st (st.afterMove (T.degreeTwoWriteLeaf st.1 s rz Lz az bz ry Ly ay hy) []) ∧
      LabelReplay T (st.afterMove (T.degreeTwoWriteLeaf st.1 s rz Lz az bz ry Ly ay hy) []) Lw) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.degreeTwoWriteLeaf st.1 s rz Lz az bz ry Ly ay hy) []) := by
  obtain ⟨-, wf₁, hn₁, cwy₁, way₁, why₁⟩ := h.mid wf
  have c₁ := T.mergeStem_carriesOwners listOne tsrc st wf (!s) rz az bz Lz _ h.nodes h.ndz h.cwz h.waz h.wbz lr
  have c₂ := T.mergeStem_carriesOwners listOne tsrc
    (st.afterMove (st.1.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz)) [])
    wf₁ s ry ay hy Ly _ hn₁ h.ndy cwy₁ way₁ why₁ c₁.1.2
  have e : (st.afterMove (st.1.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz))
      []).afterMove ((st.1.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz)
        (stemPairs az bz Lz)).mergeRegion (T.stemRegion s ry ay hy Ly) (linkLegs ry Ly) (stemPairs ay hy Ly)) [] =
      st.afterMove (T.degreeTwoWriteLeaf st.1 s rz Lz az bz ry Ly ay hy) [] := by
    rw [MacroState.afterMove_afterMove]
    rfl
  exact ⟨⟨(c₁.1.1.trans c₂.1.1).of_eq e, e ▸ c₂.1.2⟩, (CarriesOwners.trans_on c₁.1.1 c₁.2 c₂.2).of_eq e⟩

/-- **The degree-two move of case B carries the labels on states whose strips carry equal replays, and the owner
labels** (for Lemma 14.13): on a written shape whose neighbour `x` before `z` has one leg. -/
theorem tag0StateB_carriesOwners (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1) :
    CarriesLabelsOn T listOne tsrc s (T.tag0StateB M hostIn root stem d s) ∧
      CarriesOwners T listOne tsrc s (T.tag0StateB M hostIn root stem d s) := by
  obtain ⟨Wh, -, -, lr, -⟩ := shape.labelReplay
  obtain ⟨c₁, lr₁⟩ := T.extendWords_carries listOne tsrc s [.empty] shape.wiring W.wf lr
  have o₁ : CarriesOwners T listOne tsrc s (s.afterMove (s.1.extendWords [.empty]) []) := fun _ hs =>
    T.extendWords_owners listOne tsrc s [.empty] shape.wiring W.wf hs
  obtain ⟨X₀, h⟩ := T.tag0WriteB_leafHyps M s.1 hostIn legs physical old root stem fringe W d z one
  have c₂ := DegreeTwoLeafHyps.carriesOwners listOne tsrc (st := s.afterMove (s.1.extendWords [.empty]) []) h
    (s.1.wellFormed_extendWords W.wf _) lr₁
  have e : (s.afterMove (s.1.extendWords [.empty]) []).afterMove (T.degreeTwoWriteLeaf (s.1.extendWords [.empty])
      (M.shore (M.pair (M.rot (M.degreeTwoBlack d)))) (root (M.degreeTwoBlack d)) (stem (M.degreeTwoBlack d))
      (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
      (root (M.pair (M.rot (M.degreeTwoBlack d)))) (stem (M.pair (M.rot (M.degreeTwoBlack d))))
      (hostIn (M.pair (M.rot (M.degreeTwoBlack d)))) (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))))) [] =
      T.tag0StateB M hostIn root stem d s := by
    rw [MacroState.afterMove_afterMove, List.append_nil, MacroState.afterMove_nil]
    rfl
  exact ⟨(c₁.on.trans c₂.1.1).of_eq e, (CarriesOwners.trans_on c₁.on o₁ c₂.2).of_eq e⟩

/-- **The degree-two move of case C carries the labels on states whose strips carry equal replays, and the owner
labels** (for Lemma 14.13): on a written shape whose neighbour `x'` after `z` has one leg. The corner of
`x` takes the names of the corner of `x'`, which the contraction of the stem of `x'` frees: a renaming of the leg and
the host ribbon of `x`, which carry no old letter. -/
theorem tag0StateC_carriesOwners (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1) :
    CarriesLabelsOn T listOne tsrc s (T.tag0StateC M hostIn root stem d s) ∧
      CarriesOwners T listOne tsrc s (T.tag0StateC M hostIn root stem d s) := by
  obtain ⟨Wh, -, -, lr, -⟩ := shape.labelReplay
  obtain ⟨c₁, lr₁⟩ := T.extendWords_carries listOne tsrc s [.empty] shape.wiring W.wf lr
  have o₁ : CarriesOwners T listOne tsrc s (s.afterMove (s.1.extendWords [.empty]) []) := fun _ hs =>
    T.extendWords_owners listOne tsrc s [.empty] shape.wiring W.wf hs
  obtain ⟨X₀, h⟩ := T.tag0WriteC_leafHyps M s.1 hostIn legs physical old root stem fringe W d z one
  have wf₀ := s.1.wellFormed_extendWords W.wf [.empty]
  have c₂ := DegreeTwoLeafHyps.carriesOwners listOne tsrc (st := s.afterMove (s.1.extendWords [.empty]) []) h wf₀ lr₁
  set m₂ := T.degreeTwoWriteLeaf (s.1.extendWords [.empty]) (M.shore (M.degreeTwoBlack d))
    (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d))) (hostIn (M.face (M.degreeTwoBlack d)))
    (hostName (M.name (M.face (M.degreeTwoBlack d)))) (root (M.degreeTwoBlack d)) (stem (M.degreeTwoBlack d))
    (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d))) with hm₂
  set s₂ := (s.afterMove (s.1.extendWords [.empty]) []).afterMove m₂ [] with hs₂
  have wf₂ : s₂.1.WellFormed := (T.degreeTwoLeaf_spec _ wf₀ _ _ _ _ _ _ _ _ _ X₀ h.nodes h.ndz h.cwz h.waz h.wbz h.ndy
    h.cwy h.way h.why h.fixed).2.1
  -- the renamed ribbons: the leg and the host ribbon of `x`, and the freed names of `x'`
  have col := W.coloured
  obtain ⟨dzlt, dzb, -, -, dxb, dx'b, -, -, dx'lt⟩ := z.facts col
  have dxlt : M.pair (M.rot (M.degreeTwoBlack d)) < M.count := col.pairLt _ (col.rotLt _ dzlt)
  have dxB : M.pair (M.rot (M.degreeTwoBlack d)) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨dxlt, dxb⟩
  have dx'B : M.face (M.degreeTwoBlack d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨dx'lt, dx'b⟩
  obtain ⟨-, -, keptN⟩ := keptC_of_written T M s.1 hostIn legs physical old root stem fringe W d z one
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-, -, -, vzx, -, vxx', -⟩ := D
  obtain ⟨kLeg, kHost, -⟩ := keptN _ dxB (fun e => vzx (congrArg M.vertex e).symm)
    (fun e => vxx' (congrArg M.vertex e))
  have wordKept : ∀ e, KeptC M hostIn root stem d e → macroWord s₂.1 e = macroWord s.1 e := fun e k => by
    show macroWord m₂ e = macroWord s.1 e
    rw [hm₂, macroWord_degreeTwoWriteLeaf T _ _ _ _ _ _ _ _ _ _ e k.2.2.1 k.2.2.2 k.1 k.2.1,
      macroWord_extendEmpty s.1 W.wf e]
  have legWord : macroWord s.1 (legName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))) =
      [(T.L.strand (M.shore (M.pair (M.rot (M.degreeTwoBlack d)))),false)] := by
    rw [← W.ends _ dxB]
    exact (W.chains _ dxB).1 _ (linkEnd_mem _ _)
  -- the freed names are no ribbons after the contractions
  have freed : ∀ e ∈ [legName (M.name (M.face (M.degreeTwoBlack d))), hostName (M.name (M.face (M.degreeTwoBlack d)))],
      e ∉ s₂.1.ribbonNames := by
    intro e he hmem
    have hm₁ := ((Macro.mem_names_mergeRegion _ _ _ _ e).mp hmem).1
    have hI := (Macro.mem_names_mergeRegion _ _ _ _ e).mp hm₁
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hI.2.1 (by rw [← W.ends _ dx'B]; exact linkEnd_mem _ _)
    · exact hI.2.2 (List.mem_map_of_mem (f := Prod.snd) (List.mem_cons_self (a := (hostIn (M.face (M.degreeTwoBlack d)),
        hostName (M.name (M.face (M.degreeTwoBlack d)))))))
  have c₃ := T.renamePhysical_carriesOwners listOne tsrc s₂ (swapC M d) wf₂ c₂.1.2 fun e he hmv => by
    have hcases : e = legName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))) ∨
        e = legName (M.name (M.face (M.degreeTwoBlack d))) ∨ e = hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))
        ∨ e = hostName (M.name (M.face (M.degreeTwoBlack d))) := by
      by_contra hno
      simp only [not_or] at hno
      apply hmv
      simp only [swapC, Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hno.1 hno.2.1, Equiv.swap_apply_of_ne_of_ne hno.2.2.1 hno.2.2.2]
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [wordKept _ kLeg, legWord]
      exact ⟨List.cons_ne_nil _ _, fun a ha => by
        rw [List.mem_singleton] at ha
        rw [ha]
        exact T.strand_not_old _⟩
    · exact absurd he (freed _ List.mem_cons_self)
    · rw [wordKept _ kHost, W.hostWord _ dxB]
      exact ⟨List.cons_ne_nil _ _, fun a ha => by
        rw [List.mem_singleton] at ha
        rw [ha]
        exact T.host_not_old⟩
    · exact absurd he (freed _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have e : s₂.afterMove (s₂.1.rename (swapC M d)) [] = T.tag0StateC M hostIn root stem d s := by
    rw [hs₂, MacroState.afterMove_afterMove, MacroState.afterMove_afterMove, List.append_nil, List.append_nil,
      MacroState.afterMove_nil]
    rfl
  exact ⟨((c₁.on.trans c₂.1.1).trans c₃.1.on).of_eq e,
    (CarriesOwners.trans_on (c₁.on.trans c₂.1.1) (CarriesOwners.trans_on c₁.on o₁ c₂.2) c₃.2).of_eq e⟩

end ReplayTable

end SymPlGH.Record.Direct
