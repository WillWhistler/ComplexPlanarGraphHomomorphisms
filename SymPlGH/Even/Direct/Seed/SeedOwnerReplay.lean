module

public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.Seed.SeedOwners

/-!
# The replay and the owners of the owner seed

Lemma 14.23 (the strands of the seed), Lemmas 14.22 and 14.23 (the completed owners),
Lemma 14.34.

The owner seed starts a strand at every letter of every ribbon; its record continues every ribbon onto itself, and
the input of every strip of a tail onto the output of the strip (`SeedPlan.ownerState_wiring`,
`SeedPlan.ownerState_strands`). So the replay of its record gives every ribbon the labelled starts of its source
(`SeedPlan.ownerState_replay`, `SeedPlan.ownerState_replay_ribbon`): every letter is labelled by the position of its
source (`SeedPlan.ownerState_positionLabel`), the letters of a strand through a strip carry one label. The input of a
strip comes before its output, so the first letter carrying a label is the label (`SeedPlan.ownerState_labelPos`), and
the representative starts are the starts that are their own sources (`SeedPlan.ownerState_labelStarts`). The letters of
its ribbons in the decorated replay program are their words (`SeedPlan.ownerState_ribbonLetters`), read by the port
segments of its nodes (`SeedPlan.ownerState_portSegs`). Its owners are the recipes of the entrance on their blocks
(`SeedPlan.ownerState_owner`), completed owners on distinct words when the entrance lays its recipes out so, with the
words of their typing (`SeedPlan.ownerState_completed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The replay of the seed -/

section SeedReplay

/-- The positions below `n` split at `m < n`. -/
theorem range_split {m n : ℕ} (h : m < n) :
    List.range n = List.range m ++ m :: List.range' (m + 1) (n - (m + 1)) := by
  rw [List.range_eq_range', List.range_eq_range']
  have h1 : n = m + ((n - (m + 1)) + 1) := by omega
  conv_lhs => rw [h1]
  rw [← List.range'_append_1, Nat.zero_add, List.range'_succ]

end SeedReplay

/-! ## The starts of the owner seed -/

section SeedStarts

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') {Fld : Type} [Field Fld] {ι : Fld →+* K'}
  {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld} (E : EntranceCoupons T ι block field) (S : SeedPlan)

/-- The ribbons of the owner seed are the ribbons of the plan. -/
theorem SeedPlan.ownerState_names :
    (S.ownerState T E seedName).1.ribbonNames = (S.ribbonWords T E seedName).map Prod.fst :=
  S.ribbonNames_eq T E seedName

/-- The strands of the owner seed are the seed starts. -/
theorem SeedPlan.ownerState_strands (nm : ℕ → ℕ → ℕ) :
    (S.ownerState T E nm).strands = seedStarts (S.ribbonWords T E nm) := rfl

/-- The words of the ribbons of the owner seed are the words they are written with. -/
theorem SeedPlan.ownerState_macroWord (inj : NamesInj seedName) (darts : (S.verts.flatMap SeedVertex.darts).Nodup)
    (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) {e : ℕ}
    (he : e ∈ (S.ownerState T E seedName).1.ribbonNames) :
    macroWord (S.ownerState T E seedName).1 e = lookupWord (S.ribbonWords T E seedName) e := by
  have hW : macroWord (S.ownerState T E seedName).1 = macroWord (S.state T E seedName).1 :=
    macroWord_ownerize rfl S.ribbons_le
  have hn := S.ribbonNames_eq T E seedName
  have he' : e ∈ (S.ribbonWords T E seedName).map Prod.fst := by
    rw [← hn]
    exact he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he'
  rw [hW, lookupWord_of_mem _ (S.ribbons_nodup T E seedName inj darts) q hq]
  exact S.word_of_mem T E seedName inj darts states hq

/-- The labelled starts of a ribbon of the owner seed: a start at every position, labelled by itself. -/
theorem SeedPlan.ownerState_startsLabelled (inj : NamesInj seedName)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore)
    {e : ℕ} (he : e ∈ (S.ownerState T E seedName).1.ribbonNames) :
    startsLabelled (S.ownerState T E seedName).strands e =
      (List.range (macroWord (S.ownerState T E seedName).1 e).length).map fun j => (((0 : ℕ), false), (e, j)) := by
  rw [S.ownerState_strands]
  unfold startsLabelled
  rw [seedStarts_filter _ (S.ribbons_nodup T E seedName inj darts) e, S.ownerState_macroWord T E inj darts states he,
    List.map_map]
  rfl

/-- **The replay of the starts of the owner seed**: every ribbon receives the labelled starts of its source, the input
of a strip of a tail those of the strip's input. -/
theorem SeedPlan.ownerState_replay (inj : NamesInj seedName)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) :
    ∀ e, replayRecord (startsLabelled (S.ownerState T E seedName).strands) (S.ownerState T E seedName).wiring e =
      if e ∈ (S.ribbonWords T E seedName).map Prod.fst then
        startsLabelled (S.ownerState T E seedName).strands (S.stripSource seedName e)
      else startsLabelled (S.ownerState T E seedName).strands e := by
  have hW : macroWord (S.ownerState T E seedName).1 = macroWord (S.macro T E seedName) :=
    macroWord_ownerize rfl S.ribbons_le
  refine S.replay_state T E seedName inj darts states _ fun r hr => ?_
  rw [S.ownerState_startsLabelled T E inj darts states (by rw [S.ownerState_names]; exact hr), List.length_map,
    List.length_range, hW]

/-- **The replay of a ribbon of the owner seed** is its positions in order, labelled by the positions of its source,
with no turn: the input of a strip of a tail labels its output. -/
theorem SeedPlan.ownerState_replay_ribbon (inj : NamesInj seedName)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore)
    {e : ℕ} (he : e ∈ (S.ownerState T E seedName).1.ribbonNames) :
    replayRecord (startsLabelled (S.ownerState T E seedName).strands) (S.ownerState T E seedName).wiring e =
      (List.range (macroWord (S.ownerState T E seedName).1 e).length).map fun j =>
        (((0 : ℕ), false), (S.stripSource seedName e, j)) := by
  have he' : e ∈ (S.ribbonWords T E seedName).map Prod.fst := by rw [← S.ownerState_names]; exact he
  obtain ⟨hs, hsw⟩ := S.stripSource_ribbon T E seedName inj darts states he'
  have hW : macroWord (S.ownerState T E seedName).1 = macroWord (S.macro T E seedName) :=
    macroWord_ownerize rfl S.ribbons_le
  rw [S.ownerState_replay T E inj darts states e]
  simp only [he', ↓reduceIte]
  rw [S.ownerState_startsLabelled T E inj darts states (by rw [S.ownerState_names]; exact hs), hW, hsw]

/-- **Every letter position of the owner seed is labelled by the position of its source**: by itself, or, on the
output of a strip of a tail, by the position of the strip's input. -/
theorem SeedPlan.ownerState_positionLabel (inj : NamesInj seedName)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) :
    ∀ s ∈ drawingStarts (S.ownerState T E seedName),
      positionLabel (S.ownerState T E seedName) s = some (S.stripSource seedName s.1, s.2) := by
  intro s hs
  obtain ⟨he, hj⟩ := mem_drawingStarts.mp hs
  unfold positionLabel
  rw [S.ownerState_replay_ribbon T E inj darts states he]
  simp [hj]

end SeedStarts

/-! ## The fixed recipes of the entrance -/

section Fixed

variable {K' : Type} [Field K'] [StarRing K'] {T : ReplayTable K'} {Fld : Type} [Field Fld] {ι : Fld →+* K'}
  {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld} (E : EntranceCoupons T ι block field)

/-- **A fixed recipe of the entrance** (for Lemma 14.13): a completed vertex state, a completed junction of a
grade, or the edge coupon. -/
def EntranceCoupons.FixedRecipe (r : Expr) : Prop :=
  (∃ s n, n < E.fieldCount s ∧ r = E.vnode s n) ∨ (∃ s j, 1 ≤ j ∧ j ≤ E.N ∧ r = E.jn s j) ∨ r = E.edge

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (carries : Fin R.signature.coupons → Bool) (stripL : ℕ → Bool)
  (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)

/-- **The fixed recipes do not share their words** (Lemma 14.34: one segment list for every recipe word): every fixed
recipe is a completed owner whose coupon input word is the vacuum word read by its cap, with distinct addresses for the
two vacuum words, the output word of the coupon, the vacuum word and the port word. -/
def EntranceCoupons.FixedLayout : Prop :=
  ∀ r, E.FixedRecipe r → ∃ lb la lc e₀ xB xA xc w xV : ℕ,
    r = completedOwner lb la lc e₀ xB xA xc w xV w ∧ [xB, xA, xc, w, xV].Nodup

end Fixed

/-! ## The owners of the seed are fixed recipes -/

section SeedRecipes

variable {K' : Type} [Field K'] [StarRing K'] {T : ReplayTable K'} {Fld : Type} [Field Fld] {ι : Fld →+* K'}
  {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld} {E : EntranceCoupons T ι block field} {nm : ℕ → ℕ → ℕ}

/-- **The junctions of a tail are completed junctions of grades between `1` and `N`.** -/
theorem tailNodes_fixedRecipe (s : Bool) : ∀ (g d : ℕ) (ds : List ℕ), 1 ≤ g → g ≤ E.N →
    ∀ v ∈ tailNodes T E s nm g d ds, ∀ r, v.1 = .inr r → E.FixedRecipe r
  | _, _, [] => by simp [tailNodes]
  | g, d, e :: rest => by
      intro hg1 hgN v hv r hr
      simp only [tailNodes, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      · simp only [junctionNode, Sum.inr.injEq] at hr
        exact Or.inr (Or.inl ⟨s, g, hg1, hgN, hr.symm⟩)
      · simp [stripNode] at hr
      · exact tailNodes_fixedRecipe s _ e rest (predGrade_pos _ _ E.N_pos hg1) (predGrade_le _ _ hgN) v hv r hr

/-- **The recipes of the seed are fixed recipes of the entrance**, with their states and grades in range. -/
theorem SeedPlan.nodes_fixedRecipe (S : SeedPlan) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) :
    ∀ v ∈ S.nodes T E nm, ∀ r, v.1 = .inr r → E.FixedRecipe r := by
  intro v hv r hr
  simp only [SeedPlan.nodes, SeedPlan.gadgets, SeedPlan.others, SeedPlan.edgeNodes, List.mem_append,
    List.mem_flatMap, List.mem_map] at hv
  rcases hv with ⟨u, hu, hv⟩ | ⟨u, -, c, -, rfl⟩ | ⟨e, -, rfl⟩
  · simp only [gadgetNodes, List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | hv
    · simp [cornerNode] at hr
    · simp [cornerNode] at hr
    · simp [decoderNode] at hr
    · simp only [vstateNode, Sum.inr.injEq] at hr
      exact Or.inl ⟨_, _, states u hu, hr.symm⟩
    · simp [copyNode] at hr
    · exact tailNodes_fixedRecipe u.shore _ _ _ (gradeOf_pos _ _) (gradeOf_le _ _ E.N_pos) v hv r hr
  · simp [SeedPlan.otherCorner, cornerNode] at hr
  · simp only [SeedPlan.edgeNode, Sum.inr.injEq] at hr
    exact Or.inr (Or.inr hr.symm)

end SeedRecipes

/-! ## The owners of the owner seed -/

section SeedOwnersAt

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') {Fld : Type} [Field Fld] {ι : Fld →+* K'}
  {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld} (E : EntranceCoupons T ι block field) (S : SeedPlan)
  (nm : ℕ → ℕ → ℕ)

/-- The nodes of the owner seed are the nodes placed on their own blocks. -/
theorem SeedPlan.ownerState_nodes :
    (S.ownerState T E nm).1.2.2 = (S.nodes T E nm).mapIdx (ownerAt (seedProgram T E).length E.fixedWords.length) :=
  rfl

/-- **The owners of the owner seed are the recipes of the seed on their blocks.** -/
theorem SeedPlan.ownerState_owner {v : MacroVertex} (hv : v ∈ (S.ownerState T E nm).1.2.2) {r' : Expr}
    (hr' : v.1 = .inr r') : ∃ (k : ℕ) (hk : k < (S.nodes T E nm).length) (r : Expr),
      (S.nodes T E nm)[k].1 = .inr r ∧ r' = r.shiftWords (copyBase (seedProgram T E).length E.fixedWords.length k) ∧
      v = ownerAt (seedProgram T E).length E.fixedWords.length k (S.nodes T E nm)[k] := by
  rw [S.ownerState_nodes T E nm] at hv
  obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.mp hv
  rcases hn : (S.nodes T E nm)[k].1 with l | r
  · simp [ownerAt, hn] at hr'
  · refine ⟨k, hk, r, hn, ?_, rfl⟩
    simp only [ownerAt, hn, Sum.map_inr, Sum.inr.injEq] at hr'
    exact hr'.symm

/-- **The owners of the owner seed are completed owners** (for Lemma 14.13) on distinct words, with the words of their
typing: the vacua read the empty word, the vacuum word is the two vacuum words, the output word of the coupon is the
port word followed by the dual of the vacuum word, and the port word is the word at the ports. -/
theorem SeedPlan.ownerState_completed (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore)
    (layout : E.FixedLayout) (ty : EntranceTyped T E) (good : S.Good T E nm (macroWord (S.macro T E nm)))
    (pairing : S.Pairing) {v : MacroVertex} (hv : v ∈ (S.ownerState T E nm).1.2.2) {r' : Expr}
    (hr' : v.1 = .inr r') :
    ∃ lb la lc e₀ xB xA xc w xV : ℕ, r' = completedOwner lb la lc e₀ xB xA xc w xV w ∧
      [xB, xA, xc, w, xV].Nodup ∧ (S.ownerState T E nm).1.1.word e₀ = [] ∧
      (S.ownerState T E nm).1.1.word w = (S.ownerState T E nm).1.1.word xB ++ (S.ownerState T E nm).1.1.word xA ∧
      (S.ownerState T E nm).1.1.word xc =
        (S.ownerState T E nm).1.1.word xV ++ WordNode.dualWord ((S.ownerState T E nm).1.1.word w) ∧
      (S.ownerState T E nm).1.1.word xV = v.2.flatMap (portWord (macroWord (S.ownerState T E nm).1)) := by
  have htyped := S.owner_ownersTyped ty good pairing v hv r' hr'
  obtain ⟨k, hk, r, hn, rfl, -⟩ := S.ownerState_owner T E nm hv hr'
  obtain ⟨lb, la, lc, e₀, xB, xA, xc, w, xV, rfl, hnd⟩ :=
    layout r (S.nodes_fixedRecipe states _ (List.getElem_mem hk) r hn)
  set c := copyBase (seedProgram T E).length E.fixedWords.length k
  have hshift : (completedOwner lb la lc e₀ xB xA xc w xV w).shiftWords c =
      completedOwner lb la lc (e₀ + c) (xB + c) (xA + c) (xc + c) (w + c) (xV + c) (w + c) := rfl
  rw [hshift] at htyped
  obtain ⟨h0, h1, h2, h3⟩ := completedOwner_typed htyped
  refine ⟨lb, la, lc, e₀ + c, xB + c, xA + c, xc + c, w + c, xV + c, hshift, ?_, h0, h1, ?_, h3⟩
  · exact List.Nodup.map (add_left_injective c) hnd
  · rw [← List.append_assoc] at h2
    exact List.append_cancel_right h2

end SeedOwnersAt

/-! ## The ribbons of the owner seed -/

section SeedRibbons

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') {Fld : Type} [Field Fld] {ι : Fld →+* K'}
  {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld} (E : EntranceCoupons T ι block field) (S : SeedPlan)

/-- **The owner seed is a closed network** (for Lemma 14.13): its drawing is well formed. -/
theorem SeedPlan.ownerState_wellFormed (inj : NamesInj seedName) (darts : (S.verts.flatMap SeedVertex.darts).Nodup)
    (nx : ℕ → ℕ) (cyc : S.Cycles seedName nx) (pairing : S.Pairing)
    (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) : (S.ownerState T E seedName).1.WellFormed :=
  wellFormed_ownerize rfl (S.macro_wellFormed T E seedName inj darts nx cyc pairing states) S.nodes_within

end SeedRibbons


end SymPlGH.Record.Direct
