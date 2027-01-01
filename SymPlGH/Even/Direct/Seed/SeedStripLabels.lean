module

public import SymPlGH.Even.Direct.Seed.SeedOwnerReplay
public import SymPlGH.Even.Direct.StripLabels

/-!
# The strips of the owner seed carry equal replays

Lemma 14.23 (the strips of the seed sit on the stems of the black darts after the
first of their vertex; a strip passes the strand through the old word letter for
letter).

The strips of the seed are those of its tails (`SeedPlan.nodes_strip`): the strip on the stem of a dart `e` after the
first joins its input `nm 2 e` to its output `nm 0 e`. The record continues the output from the input
(`SeedPlan.stripSource_output`) and the input from itself (`SeedPlan.stripSource_input`), and the two ribbons carry one
word, so the two `Y` ribbons of every strip of the owner seed replay one labelled word
(`SeedPlan.ownerState_stripLabels`, the invariant `StripLabels` at the seed).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

section Tails

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') {Fld : Type} [Field Fld] {ι : Fld →+* K'}
  {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld} (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ)

/-- **The strips of a tail sit on the stems of its darts**: a strip among the nodes of the tail after `d` joins `nm 2 e`
to `nm 0 e` for a dart `e` of the tail. -/
theorem tailNodes_strips (s : Bool) : ∀ (g d : ℕ) (rest : List ℕ) {l legIn yIn yOut legOut : ℕ},
    stripNode l legIn yIn yOut legOut ∈ tailNodes T E s nm g d rest → ∃ e ∈ rest, yIn = nm 2 e ∧ yOut = nm 0 e
  | _, _, [], _, _, _, _, _, h => absurd h List.not_mem_nil
  | _, _, e :: rest, _, _, _, _, _, h => by
      simp only [tailNodes, List.mem_cons] at h
      rcases h with h | h | h
      · simp [stripNode, junctionNode] at h
      · simp [stripNode] at h
        exact ⟨e, List.mem_cons_self, h.2.2.1, h.2.2.2.2⟩
      · obtain ⟨e', he', h'⟩ := tailNodes_strips s _ e rest h
        exact ⟨e', List.mem_cons_of_mem _ he', h'⟩

/-- **The strips of the seed are the strips of its tails** (for Lemma 14.13): a strip of the seed
joins `nm 2 e` to `nm 0 e` for
a dart `e` after the first of a vertex. -/
theorem SeedPlan.nodes_strip (S : SeedPlan) {l legIn yIn yOut legOut : ℕ} (hl : ∃ b, l = T.strip b)
    (h : stripNode l legIn yIn yOut legOut ∈ S.nodes T E nm) :
    ∃ v ∈ S.verts, ∃ e ∈ v.rest, yIn = nm 2 e ∧ yOut = nm 0 e := by
  obtain ⟨b, rfl⟩ := hl
  simp only [SeedPlan.nodes, SeedPlan.gadgets, SeedPlan.others, SeedPlan.edgeNodes, List.mem_append,
    List.mem_flatMap, List.mem_map] at h
  rcases h with ⟨v, hv, hn⟩ | ⟨_, -, _, -, hn⟩ | ⟨_, -, hn⟩
  · simp only [gadgetNodes, List.mem_cons] at hn
    rcases hn with hn | hn | hn | hn | hn | hn
    · have := congrArg (fun x : MacroVertex => x.2.length) hn
      simp [stripNode, cornerNode] at this
    · have := congrArg (fun x : MacroVertex => x.2.length) hn
      simp [stripNode, cornerNode] at this
    · have := congrArg (fun x : MacroVertex => x.2.length) hn
      simp [stripNode, decoderNode] at this
    · simp [stripNode, vstateNode] at hn
    · have := congrArg Prod.fst hn
      simp only [stripNode, copyNode, Sum.inl.injEq] at this
      exact absurd this (T.stripDistinct.2 b).1
    · obtain ⟨e, he, h⟩ := tailNodes_strips T E nm v.shore _ v.first v.rest hn
      exact ⟨v, hv, e, he, h⟩
  · have := congrArg (fun x : MacroVertex => x.2.length) hn
    simp [stripNode, SeedPlan.otherCorner, cornerNode] at this
  · simp [stripNode, SeedPlan.edgeNode] at hn

/-- The output of the strip on the stem of a dart after the first continues the input of the strip. -/
theorem SeedPlan.stripSource_output (S : SeedPlan) (inj : NamesInj nm) {v : SeedVertex} (hv : v ∈ S.verts) {e : ℕ}
    (he : e ∈ v.rest) : S.stripSource nm (nm 0 e) = nm 2 e := by
  rcases S.stripSource_cases nm (nm 0 e) with h | ⟨-, -, d, -, h₁, h₂⟩
  · exfalso
    unfold SeedPlan.stripSource at h
    cases hl : (S.stripPairs nm).lookup (nm 0 e) with
    | none =>
      have := List.lookup_eq_none_iff.mp hl _ ((S.mem_stripPairs nm).mpr ⟨v, hv, e, he, rfl⟩)
      simp at this
    | some x =>
      rw [hl, Option.getD_some] at h
      obtain ⟨l₁, l₂, hl', -⟩ := List.lookup_eq_some_iff.mp hl
      have hmem : (nm 0 e, x) ∈ S.stripPairs nm := by rw [hl']; simp
      obtain ⟨-, -, d, -, hp⟩ := (S.mem_stripPairs nm).mp hmem
      simp only [Prod.mk.injEq] at hp
      rw [h] at hp
      exact absurd (inj 0 e 2 d (by omega) (by omega) hp.2).1 (by omega)
  · rw [h₂, (inj 0 e 0 d (by omega) (by omega) h₁).2]

/-- The input of a strip of the seed continues itself. -/
theorem SeedPlan.stripSource_input (S : SeedPlan) (inj : NamesInj nm) (e : ℕ) :
    S.stripSource nm (nm 2 e) = nm 2 e := by
  rcases S.stripSource_cases nm (nm 2 e) with h | ⟨-, -, d, -, h₁, -⟩
  · exact h
  · exact absurd (inj 2 e 0 d (by omega) (by omega) h₁).1 (by omega)

end Tails

section Seed

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') {Fld : Type} [Field Fld] {ι : Fld →+* K'}
  {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld} (E : EntranceCoupons T ι block field) (S : SeedPlan)

/-- **The two `Y` ribbons of every strip of the owner seed carry one labelled word** (I3 at the seed, Lemma 14.23): the
strips of the seed are those of its tails, and the record continues the output of each from its input. -/
theorem SeedPlan.ownerState_stripLabels (inj : NamesInj seedName)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) :
    StripLabels T (S.ownerState T E seedName) := by
  intro v hv b legIn yIn yOut legOut hvs
  rw [S.ownerState_nodes T E seedName] at hv
  obtain ⟨k, hk, hkv⟩ := List.mem_mapIdx.mp hv
  have hu : (S.nodes T E seedName)[k] = stripNode (T.strip b) legIn yIn yOut legOut := by
    rw [hvs] at hkv
    generalize (S.nodes T E seedName)[k] = u at hkv ⊢
    obtain ⟨u₁, ports⟩ := u
    cases u₁ with
    | inl l => simpa using hkv
    | inr r => simp [ownerAt, stripNode] at hkv
  obtain ⟨w, hw, e, he, rfl, rfl⟩ :=
    S.nodes_strip T E seedName ⟨b, rfl⟩ (by rw [← hu]; exact List.getElem_mem hk)
  obtain ⟨W, h₀, h₂⟩ := S.stripPairs_words T E seedName ((S.mem_stripPairs seedName).mpr ⟨w, hw, e, he, rfl⟩)
  have n₀ : seedName 0 e ∈ (S.ownerState T E seedName).1.ribbonNames := by
    rw [S.ownerState_names]
    exact List.mem_map_of_mem h₀
  have n₂ : seedName 2 e ∈ (S.ownerState T E seedName).1.ribbonNames := by
    rw [S.ownerState_names]
    exact List.mem_map_of_mem h₂
  rw [S.ownerState_replay_ribbon T E inj darts states n₂, S.ownerState_replay_ribbon T E inj darts states n₀,
    S.stripSource_input seedName inj e, S.stripSource_output seedName inj hw he,
    S.ownerState_macroWord T E inj darts states n₂, S.ownerState_macroWord T E inj darts states n₀]
  -- the two ribbons carry one word
  have nd := S.ribbons_nodup T E seedName inj darts
  have l₀ : lookupWord (S.ribbonWords T E seedName) (seedName 0 e) = W := lookupWord_of_mem _ nd _ h₀
  have l₂ : lookupWord (S.ribbonWords T E seedName) (seedName 2 e) = W := lookupWord_of_mem _ nd _ h₂
  rw [l₀, l₂]

end Seed

end SymPlGH.Record.Direct
