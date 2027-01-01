module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsForced
public import SymPlGH.Even.Direct.Route.RouteShapeIslands

/-!
# The closure, local and leaf entries of the island table of `D⁺` at the kit (Section 14.10, Lemma 14.37)

The labels of the island cores of `D⁺` at the kit are those of the route (`routeCoreOf`): the closure of the chart of
the vacuum of a bank wire has a closure label (`kitCloseLabel_closeL`, the chart being a chart of its side,
`kitChart_mem`), and the transport label is no label of an island core (`plusTrLabel_coreOf`). An entry of the island
table of the probes is a closure of a bank wire or an entry of the route at a label of an island core other than a
closure (`kitIslandTableI_cases`). Hence:

* the closure and local entries are finitely many (`plusIslandI_locals`, `plusIslandI_locals_mem`), with outputs of at
  most `coreK` letters (`plusIslandI_hout`);
* the leaf entries on the strings of the wires of the listed readouts are finitely many (`plusIslandI_Zs`,
  `plusIslandI_leafEntries`, `plusIslandI_leafEntries_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

/-! ## The labels -/

/-- **The chart of the vacuum of a bank wire is a chart of its side.** -/
theorem kitChart_mem (s : Bool) {b : ℕ} (hb : b ∈ V.banks s) : (routeIslands X s).chart (V.vacOf b) ∈ (𝕋).charts s :=
  (routeIslands X s).chartMem _ (V.bankVac s b hb)

/-- **The closure of the chart of the vacuum of a bank wire has a closure label.** -/
theorem kitCloseLabel_coreOf (s : Bool) {b : ℕ} (hb : b ∈ V.banks s) :
    (𝐤) (kitCloseLabel X B V s b) = some (.cl s ((routeIslands X s).chart (V.vacOf b))) := by
  have hk : CoreKind.cl s ((routeIslands X s).chart (V.vacOf b)) ∈ coreKinds (𝕋) := by
    unfold coreKinds
    refine List.mem_flatMap.mpr ⟨s, by cases s <;> simp, List.mem_append_right _ ?_⟩
    exact List.mem_map.mpr ⟨_, kitChart_mem X B V s hb, rfl⟩
  exact routeCoreOf_coreLabel (routeCoreNodup X 𝐑) hk

/-- **The closure of the chart of the vacuum of a bank wire has a closure label.** -/
theorem kitCloseLabel_closeL (s : Bool) {b : ℕ} (hb : b ∈ V.banks s) :
    coreCloseL (𝐤) (kitCloseLabel X B V s b) = true := by
  unfold coreCloseL
  rw [kitCloseLabel_coreOf X B V s hb]

/-- **The transport label is no label of an island core.** -/
theorem plusTrLabel_coreOf : (𝐤) (plusTrLabel X 𝐑) = none := by
  cases h : (𝐤) (plusTrLabel X 𝐑) with
  | none => rfl
  | some k =>
      obtain ⟨-, sh, hsh⟩ := routeCoreOf_some X h
      exact absurd hsh.symm ((𝕋).islandLabel_apart sh).2.2.2.2.1

theorem ne_plusTrLabel_of_coreOf {l : ℕ} {k : CoreKind} (h : (𝐤) l = some k) : l ≠ plusTrLabel X 𝐑 := by
  rintro rfl
  rw [plusTrLabel_coreOf] at h
  cases h

/-! ## The entries -/

/-- The enlarged strips of the island cores of the route. -/
abbrev kitSlAt := slAtOf (routeDatumAt X 𝐑) 𝐟 𝐜 (routeNames_nodup X 𝐑) (𝕋) (routeRotIdx X 𝐑) (route_rot_in X 𝐑)
  (route_rot_out X 𝐑) (routeLine X 𝐑) ((routeDatumAt X 𝐑).lo ((𝕋).L.host, false))

/-- The enlarged leaves of the island cores of the route. -/
abbrev kitDlAt := dlAtOf (routeDatumAt X 𝐑) 𝐟 𝐜 (𝕋) (routeRotIdx X 𝐑) (route_rot_in X 𝐑) (route_rot_out X 𝐑)

/-- The entries of the island cores of the route at their kinds. -/
abbrev kitCoreAt (k : CoreKind) (u v : Word) :
    Option (OExpr ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature (u.map (routeDatumAt X 𝐑).lo)
      (v.map (routeDatumAt X 𝐑).lo)) :=
  (routeCouponsAt X 𝐑).coreAt 𝐟 𝐜 (routeNames_nodup X 𝐑) (kitSlAt X) (kitDlAt X)
    ((routeCouponsAt X 𝐑).clAtOf 𝐟 𝐜 (𝕋).islandLabel) k u v

/-- **An entry of the core table of the kit is an entry of the route at a kind of island core other than a
closure.** -/
theorem kitCoreTable_coreAt {l : ℕ} {u v : Word}
    {e₀ : OExpr ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature (u.map (routeDatumAt X 𝐑).lo) (v.map (routeDatumAt X 𝐑).lo)}
    (h : kitCoreTable X l u v = some e₀) :
    ∃ k, (𝐤) l = some k ∧ (∀ s ch, k ≠ .cl s ch) ∧ kitCoreAt X k u v = some e₀ := by
  by_cases hcl : ∀ k, (𝐤) l = some k → ∃ s ch, k = .cl s ch
  · rw [kitCoreTable_eq_none X hcl] at h
    cases h
  · push Not at hcl
    obtain ⟨k, hk, hnot⟩ := hcl
    refine ⟨k, hk, hnot, ?_⟩
    rw [kitCoreTable_of_core X hk (fun s ch e => hnot s ch e), routeTableSide_table,
      RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at h
    exact h

/-- **An entry of the island table of the probes** is the closure of a bank wire at its label and its words, or an
entry of the route at a kind of island core other than a closure, read in `D⁺`. -/
theorem kitIslandTableI_cases {l : ℕ} {u v : Word}
    {e' : OExpr (plusRD X 𝐑 𝐱).signature (u.map (plusLo X 𝐑 𝐱)) (v.map (plusLo X 𝐑 𝐱))}
    (h : kitIslandTableI X B V l u v = some e') :
    (∃ s, ∃ b ∈ V.banks s, l = kitCloseLabel X B V s b ∧
        (u, v) = (B.wl b, [colourAt X 𝐑 s true, colourAt X 𝐑 s false])) ∨
      ∃ k e₀, (𝐤) l = some k ∧ (∀ s ch, k ≠ .cl s ch) ∧ kitCoreAt X k u v = some e₀ ∧
        e' = castSource (congrArg (List.map · u) (routeLo_eq_plusLo X 𝐑 𝐱))
          (castTarget (congrArg (List.map · v) (routeLo_eq_plusLo X 𝐑 𝐱)) (plusOldExpr X 𝐑 𝐱 e₀)) := by
  unfold kitIslandTableI at h
  cases hc : kitCloseTableI X B V l u v with
  | some e₀ =>
      left
      obtain ⟨p, hp, hpe⟩ := List.exists_of_findSome?_eq_some hc
      split_ifs at hpe with hpl
      obtain ⟨k, -, hkey, -⟩ := plusCouponAt_eq_some X 𝐑 𝐱 hpe
      simp only [kitCloseKeysI, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      obtain ⟨s, -, b, hb, rfl⟩ := hp
      unfold keyAt at hkey
      split_ifs at hkey with hmem
      exact ⟨s, b, hb, hpl.symm, hmem.2.symm⟩
  | none =>
      right
      rw [hc] at h
      simp only [Option.orElse_none] at h
      cases hk : kitCoreTable X l u v with
      | none =>
          rw [plusIslandOf_of_none X 𝐑 𝐱 hk] at h
          cases h
      | some e₀ =>
          have he' := Option.some.inj ((plusIslandOf_of_some X 𝐑 𝐱 hk).symm.trans h)
          obtain ⟨k, hkl, hnot, hat⟩ := kitCoreTable_coreAt X hk
          exact ⟨k, e₀, hkl, hnot, hat, he'.symm⟩

/-- **An entry of the table of the island data at a label of an island core is an entry of the island table of the
probes.** -/
theorem plusIslandTableI_core {l : ℕ} {k : CoreKind} (hk : (𝐤) l = some k) (u v : Word) :
    plusIslandTableI X B V l u v = kitIslandTableI X B V l u v :=
  plusEvalTableT_ne X 𝐑 𝐱 _ (ne_plusTrLabel_of_coreOf X hk) u v

theorem coreOf_some_of_closeLocal {l : ℕ} (hl : (coreCloseL (𝐤) l || coreLocalL (𝐤) l) = true) :
    ∃ k, (𝐤) l = some k := by
  unfold coreCloseL coreLocalL at hl
  cases h : (𝐤) l with
  | none => rw [h] at hl; simp at hl
  | some k => exact ⟨k, rfl⟩

theorem coreOf_some_of_leaf {l : ℕ} (hl : coreLeafL (𝐤) l = true) : ∃ k, (𝐤) l = some k := by
  unfold coreLeafL at hl
  cases h : (𝐤) l with
  | none => rw [h] at hl; simp at hl
  | some k => exact ⟨k, rfl⟩

/-! ## The closure and local entries -/

/-- **The closure and local entries of the island data of `D⁺`**: the closures of the bank wires, and the closure,
unit and split entries of the route. -/
def plusIslandI_locals : List (ℕ × Word × Word) :=
  ([false, true].flatMap fun s => (V.banks s).map fun b =>
    (kitCloseLabel X B V s b, B.wl b, [colourAt X 𝐑 s true, colourAt X 𝐑 s false])) ++
  coreLocals (𝕋) (routeKeyData X 𝐑) (𝕋).islandLabel

/-- **Every closure and local entry of the island data of `D⁺` is listed.** -/
theorem plusIslandI_locals_mem : ∀ (l : ℕ) (us vs : Word)
    (e' : OExpr (plusRD X 𝐑 𝐱).signature (us.map (plusLo X 𝐑 𝐱)) (vs.map (plusLo X 𝐑 𝐱))),
    (coreCloseL (𝐤) l || coreLocalL (𝐤) l) = true → plusIslandTableI X B V l us vs = some e' →
      (l, us, vs) ∈ plusIslandI_locals X B V := by
  intro l us vs e' hl he
  obtain ⟨k₀, hk₀⟩ := coreOf_some_of_closeLocal X hl
  rw [plusIslandTableI_core X B V hk₀] at he
  rcases kitIslandTableI_cases X B V he with ⟨s, b, hb, rfl, hw⟩ | ⟨k, e₀, hk, -, hat, -⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, by cases s <;> simp, List.mem_map.mpr ⟨b, hb, rfl⟩⟩)
  · refine List.mem_append_right _ (mem_coreLocals (routeCouponsAt X 𝐑) 𝐟 𝐜 (routeNames_nodup X 𝐑) (kitSlAt X)
      (kitDlAt X) (𝕋).islandLabel l us vs e₀ hl fun k' hk' => ?_)
    rw [hk] at hk'
    cases hk'
    exact hat

/-- **The outputs of the closure and local entries of the island data of `D⁺` have at most `coreK Zs` letters**, for
every list of words `Zs`. -/
theorem plusIslandI_hout (Zs : List Word) : ∀ (l : ℕ) (us vs : Word)
    (e' : OExpr (plusRD X 𝐑 𝐱).signature (us.map (plusLo X 𝐑 𝐱)) (vs.map (plusLo X 𝐑 𝐱))),
    (coreCloseL (𝐤) l || coreLocalL (𝐤) l) = true → plusIslandTableI X B V l us vs = some e' →
      vs.length ≤ coreK Zs := by
  intro l us vs e' hl he
  obtain ⟨k₀, hk₀⟩ := coreOf_some_of_closeLocal X hl
  rw [plusIslandTableI_core X B V hk₀] at he
  rcases kitIslandTableI_cases X B V he with ⟨s, b, hb, rfl, hw⟩ | ⟨k, e₀, hk, -, hat, -⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    show 2 ≤ coreK Zs
    unfold coreK
    omega
  · exact coreK_out (routeCouponsAt X 𝐑) 𝐟 𝐜 (routeNames_nodup X 𝐑) (kitSlAt X) (kitDlAt X) (𝕋).islandLabel Zs l us vs e₀ hl
      fun k' hk' => by
        rw [hk] at hk'
        cases hk'
        exact hat

/-! ## The leaf entries -/

/-- **The words of the leaves read off a list of keys**: the word `W.take n` of every readout key `.flip l W n`. -/
def plusLeafWordsOf (ks : List PlusKey) : List Word :=
  ks.filterMap fun k => match k with
    | .flip _ W n => some (W.take n)
    | _ => none

theorem mem_plusLeafWordsOf {ks : List PlusKey} {l : ℕ} {W : Word} {n : ℕ} (h : PlusKey.flip l W n ∈ ks) :
    W.take n ∈ plusLeafWordsOf ks :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

theorem plusLeafWordsOf_mono {ks ks' : List PlusKey} (h : ∀ k ∈ ks, k ∈ ks') {Z : Word}
    (hZ : Z ∈ plusLeafWordsOf ks) : Z ∈ plusLeafWordsOf ks' := by
  obtain ⟨k, hk, hk'⟩ := List.mem_filterMap.mp hZ
  exact List.mem_filterMap.mpr ⟨k, h k hk, hk'⟩

/-- **The words of the leaves of the island data of `D⁺`**: the strings of the wires of the blocks of the listed
readouts, read off the readout keys. -/
def plusIslandI_Zs : List Word := plusLeafWordsOf (readoutKeys X B)

/-- **The leaf entries of the island data of `D⁺`** on the words of the leaves. -/
def plusIslandI_leafEntries : List (ℕ × Word × Word) :=
  coreLeafEntries (𝕋) (𝕋).islandLabel (plusIslandI_Zs X B)

/-- **The string of the wire of the block of a listed readout is a word of the leaves.** -/
theorem kitDecZ_mem (s : Bool) {d : ℕ} (hd : d ∈ B.decs s) : B.wl (B.block s d) ∈ plusIslandI_Zs X B := by
  have h : readoutKey X B s d ∈ readoutKeys X B :=
    List.mem_flatMap.mpr ⟨s, by cases s <;> simp, List.mem_map.mpr ⟨d, hd, rfl⟩⟩
  have h' := mem_plusLeafWordsOf h
  unfold plusIslandI_Zs
  rwa [List.take_left] at h'

/-- **The words of the leaves of the island data of `D⁺` are read off the further keys of the kit.** -/
theorem plusIslandI_Zs_sub {Z : Word} (hZ : Z ∈ plusIslandI_Zs X B) : Z ∈ plusLeafWordsOf (kitExtra X B V) :=
  plusLeafWordsOf_mono (fun k hk => by
    unfold kitExtra
    exact List.mem_append_right _ (List.mem_append_right _ hk)) hZ

/-- **Every leaf entry of the island data of `D⁺` on the strings of the wires is listed.** -/
theorem plusIslandI_leafEntries_mem : ∀ (l : ℕ) (us vs : Word)
    (e' : OExpr (plusRD X 𝐑 𝐱).signature (us.map (plusLo X 𝐑 𝐱)) (vs.map (plusLo X 𝐑 𝐱))),
    coreLeafL (𝐤) l = true → plusIslandTableI X B V l us vs = some e' → vs ∈ plusIslandI_Zs X B →
      (l, us, vs) ∈ plusIslandI_leafEntries X B := by
  intro l us vs e' hl he hZ
  obtain ⟨k₀, hk₀⟩ := coreOf_some_of_leaf X hl
  rw [plusIslandTableI_core X B V hk₀] at he
  rcases kitIslandTableI_cases X B V he with ⟨s, b, hb, rfl, -⟩ | ⟨k, e₀, hk, -, hat, -⟩
  · unfold coreLeafL at hl
    rw [kitCloseLabel_coreOf X B V s hb] at hl
    cases hl
  · exact mem_coreLeafEntries (routeCouponsAt X 𝐑) 𝐟 𝐜 (routeNames_nodup X 𝐑) (kitSlAt X) (kitDlAt X)
      (𝕋).islandLabel _ l us vs e₀ hl
      fun k' hk' => by
        rw [hk] at hk'
        cases hk'
        exact hat
      hZ

end Kit

end SymPlGH.Paper.Section14Record
