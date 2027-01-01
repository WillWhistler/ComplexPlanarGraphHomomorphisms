module

public import SymPlGH.Even.Direct.Cut.CutGraphInit
public import SymPlGH.Even.Direct.Cut.CutKeySegs
public import SymPlGH.Even.Direct.Core.CoreRayProgram

/-!
# The keys of the inputs of the transports

Lemmas 14.23 and 14.37 (the input oracle of the transports) and Lemma 14.23 (the snake of the elimination).
The elimination run on the inputs of the transports moves every input with the key of its word node, as the tracking
elimination moves that key: the steps of the two runs shift, append and rotate the keys alike, and the keys they add
are the cups and caps of the rotations and the caps of the ribbons, of no word node. So every key of the tracking
elimination whose origin is a word node with an input is a key of the run on the inputs (`keyCover_final`), and the
keys of the inputs of a state are the keys of the tracking elimination at the word nodes with an input
(`map_fst_inputsOf`). A word node has an input exactly when it has a segment at the input
(`inputOrigin_eq_isSome`), the inputs of the transports of a recipe sitting at the keys of their segments
(`keys_passInputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## Lookups -/

/-- A key of a table has a value. -/
theorem lookup_isSome_of_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {b : β}, (k, b) ∈ l → (l.lookup k).isSome
  | [], _, _, h => absurd h List.not_mem_nil
  | (k', b') :: l, k, b, h => by
      by_cases hk : k = k'
      · subst hk
        simp
      · rw [List.lookup_cons, show (k == k') = false from beq_eq_false_iff_ne.mpr hk]
        rcases List.mem_cons.mp h with h | h
        · exact absurd (Prod.mk.inj h).1 hk
        · exact lookup_isSome_of_mem h

/-! ## The keys of the tracking elimination covered by the run on the inputs -/

section Cover

variable {L : ExactFieldPresentation} {R : RecordDatum L} (good : KeyOrigin → Bool)

/-- **The good keys of a tracked node are keys of an instrumented node**: the two nodes on one expression, and the key
of every good origin of the tracked node the key of a turn of the instrumented node. -/
def KeyCover (xI : NodeW R) (xK : NodeKt R) : Prop :=
  xI.1 = xK.1 ∧ ∀ tK ∈ xK.2.2.1, good tK.2 = true → ∃ tI ∈ xI.2.2.1, tI.1 = tK.1

/-- An origin predicate of word nodes: false at the cups and caps of the rotations and at the caps of the ribbons, and
blind to the shift of the variables. -/
structure WordGood : Prop where
  rotCup : ∀ q P, good (.rotCup q P) = false
  rotCap : ∀ q P, good (.rotCap q P) = false
  ribCap : ∀ q₀ P₀ q₁ P₁, good (.ribCap q₀ P₀ q₁ P₁) = false
  shift : ∀ n o, good (o.shift n) = good o

/-- The good keys of the tracked projection of a node of the three runs are keys of its input projection. -/
def CoverC (c : List (ℕ × Bool) × NodeC R) : Prop := KeyCover good c.2.2.1 c.2.2.2

variable {good} (hg : WordGood good) (segs : ℕ → List (ℕ × Bool)) (ent : ℕ × Bool → List Bool) (e0 : ℕ)
  (addr : ℕ → ℕ)

include hg

/-- Rotating a node keeps the key cover. -/
theorem keyCover_rotNode (q : ℕ × Bool) (row : List (ℕ × Bool)) {xI : NodeW R} {xK : NodeKt R}
    (h : KeyCover good xI xK) : KeyCover good (rotNodeW segs e0 addr q row xI) (rotNodeKt e0 addr q row xK) := by
  refine ⟨by simp only [rotNodeW, rotNodeKt, h.1], ?_⟩
  intro tK htK hgood
  simp only [rotNodeKt, List.mem_append, List.mem_singleton, List.mem_map] at htK
  rcases htK with (rfl | ⟨t, ht, rfl⟩) | rfl
  · exact absurd hgood (by rw [hg.rotCup]; decide)
  · obtain ⟨tI, htI, he⟩ := h.2 t ht hgood
    refine ⟨(tI.1 + 2, tI.2.map (AccTerm.shift 0)), ?_, by simp only [he]⟩
    simp only [rotNodeW, shiftTurns, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨tI, htI, rfl⟩)
  · exact absurd hgood (by rw [hg.rotCap]; decide)

/-- Iterated rotation keeps the key cover. -/
theorem keyCover_rotK : ∀ (k : ℕ) (row : List (ℕ × Bool)) {xI : NodeW R} {xK : NodeKt R}, KeyCover good xI xK →
    KeyCover good (rotKW segs e0 addr k (row, xI)).2 (rotKKt e0 addr k (row, xK)).2
  | 0, _, _, _, h => h
  | _ + 1, [], _, _, h => h
  | k + 1, q :: row, _, _, h => keyCover_rotK k (row ++ [q]) (keyCover_rotNode hg segs e0 addr q row h)

/-- The tensor of two covered nodes is covered. -/
theorem keyCover_tensor {x y : NodeW R} {x' y' : NodeKt R} (hx : KeyCover good x x') (hy : KeyCover good y y') :
    KeyCover good (tensorW x y) (tensorKt x' y') := by
  refine ⟨by simp only [tensorW, tensorKt, hx.1, hy.1], ?_⟩
  intro tK htK hgood
  simp only [tensorKt, List.mem_append, List.mem_map] at htK
  rcases htK with htK | ⟨t, ht, rfl⟩
  · obtain ⟨tI, htI, he⟩ := hx.2 tK htK hgood
    exact ⟨tI, List.mem_append_left _ htI, he⟩
  · rw [hg.shift] at hgood
    obtain ⟨tI, htI, he⟩ := hy.2 t ht hgood
    refine ⟨(tI.1 + wordCount x.1, tI.2.map (AccTerm.shift (CExpr.varKinds x.1).length)), ?_,
      by simp only [he, hx.1]⟩
    simp only [tensorW, shiftTurns, List.mem_append, List.mem_map]
    exact Or.inr ⟨tI, htI, rfl⟩

/-- Capping a node keeps the key cover. -/
theorem keyCover_capNode (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState) (p' : ℕ × Bool)
    (row : List (ℕ × Bool)) {xI : NodeW R} {xK : NodeKt R} (h : KeyCover good xI xK) :
    KeyCover good (capNodeW segs e0 addr ent p' row xI) (capNodeKt NT Dd p e0 addr p' row xK) := by
  refine ⟨by simp only [capNodeW, capNodeKt, substW, h.1], ?_⟩
  intro tK htK hgood
  simp only [capNodeKt, List.mem_append, List.mem_singleton] at htK
  rcases htK with htK | rfl
  · obtain ⟨tI, htI, he⟩ := h.2 tK htK hgood
    refine ⟨(tI.1, tI.2.map (capSubst (capPairs ent p' xI))), ?_, he⟩
    simp only [capNodeW, substW, List.mem_append, List.mem_map]
    exact Or.inl ⟨tI, htI, rfl⟩
  · exact absurd hgood (by rw [hg.ribCap]; decide)

/-- Fusing two covered nodes keeps the key cover. -/
theorem keyCover_fuse (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState) (e : ℕ) (b : Bool)
    (row₁ row₂ : List (ℕ × Bool)) {xI yI : NodeW R} {xK yK : NodeKt R} (hx : KeyCover good xI xK)
    (hy : KeyCover good yI yK) :
    KeyCover good (fuseNodesW segs e0 addr ent e b (row₁, xI) (row₂, yI)).2
      (fuseNodesKt NT Dd p e0 addr e b (row₁, xK) (row₂, yK)).2 := by
  have h1 := keyCover_rotK hg segs e0 addr (row₁.idxOf (e, b) + 1) row₁ hx
  have h2 := keyCover_rotK hg segs e0 addr (row₂.idxOf (e, !b)) row₂ hy
  have r1 : (rotKW segs e0 addr (row₁.idxOf (e, b) + 1) (row₁, xI)).1 =
      (rotKKt e0 addr (row₁.idxOf (e, b) + 1) (row₁, xK)).1 := by rw [rotKW_fst, rotKKt_fst]
  have r2 : (rotKW segs e0 addr (row₂.idxOf (e, !b)) (row₂, yI)).1 =
      (rotKKt e0 addr (row₂.idxOf (e, !b)) (row₂, yK)).1 := by rw [rotKW_fst, rotKKt_fst]
  have h3 := keyCover_rotK hg segs e0 addr ((rotKW segs e0 addr (row₁.idxOf (e, b) + 1) (row₁, xI)).1.length - 1)
    ((rotKW segs e0 addr (row₁.idxOf (e, b) + 1) (row₁, xI)).1 ++
      (rotKW segs e0 addr (row₂.idxOf (e, !b)) (row₂, yI)).1) (keyCover_tensor hg h1 h2)
  have r3 : (rotKW segs e0 addr ((rotKW segs e0 addr (row₁.idxOf (e, b) + 1) (row₁, xI)).1.length - 1)
      ((rotKW segs e0 addr (row₁.idxOf (e, b) + 1) (row₁, xI)).1 ++
        (rotKW segs e0 addr (row₂.idxOf (e, !b)) (row₂, yI)).1,
        tensorW (rotKW segs e0 addr (row₁.idxOf (e, b) + 1) (row₁, xI)).2
          (rotKW segs e0 addr (row₂.idxOf (e, !b)) (row₂, yI)).2)).1 =
      (rotKKt e0 addr ((rotKKt e0 addr (row₁.idxOf (e, b) + 1) (row₁, xK)).1.length - 1)
      ((rotKKt e0 addr (row₁.idxOf (e, b) + 1) (row₁, xK)).1 ++ (rotKKt e0 addr (row₂.idxOf (e, !b)) (row₂, yK)).1,
        tensorKt (rotKKt e0 addr (row₁.idxOf (e, b) + 1) (row₁, xK)).2
          (rotKKt e0 addr (row₂.idxOf (e, !b)) (row₂, yK)).2)).1 := by
    rw [rotKW_fst, rotKKt_fst, r1, r2]
  have h4 := keyCover_capNode hg segs ent e0 addr NT Dd p (e, !b)
    ((rotKW segs e0 addr ((rotKW segs e0 addr (row₁.idxOf (e, b) + 1) (row₁, xI)).1.length - 1)
      ((rotKW segs e0 addr (row₁.idxOf (e, b) + 1) (row₁, xI)).1 ++
        (rotKW segs e0 addr (row₂.idxOf (e, !b)) (row₂, yI)).1,
        tensorW (rotKW segs e0 addr (row₁.idxOf (e, b) + 1) (row₁, xI)).2
          (rotKW segs e0 addr (row₂.idxOf (e, !b)) (row₂, yI)).2)).1.drop 2) h3
  simp only [fuseNodesW, fuseNodesKt]
  rw [← r3, ← r1, ← r2]
  exact h4

/-- Capping a loop keeps the key cover. -/
theorem keyCover_capLoop (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState) (e : ℕ) (b : Bool)
    (row : List (ℕ × Bool)) {xI : NodeW R} {xK : NodeKt R} (hx : KeyCover good xI xK) :
    KeyCover good (capLoopW segs e0 addr ent e b (row, xI)).2 (capLoopKt NT Dd p e0 addr e b (row, xK)).2 := by
  have h1 := keyCover_rotK hg segs e0 addr (row.idxOf (e, b)) row hx
  have r1 : (rotKW segs e0 addr (row.idxOf (e, b)) (row, xI)).1 = (rotKKt e0 addr (row.idxOf (e, b)) (row, xK)).1 := by
    rw [rotKW_fst, rotKKt_fst]
  have h2 := keyCover_capNode hg segs ent e0 addr NT Dd p (e, !b)
    ((rotKW segs e0 addr (row.idxOf (e, b)) (row, xI)).1.drop 2) h1
  simp only [capLoopW, capLoopKt]
  rw [← r1]
  exact h2

/-- The combined fusion keeps the cover. -/
theorem coverC_fuseC (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState) (e : ℕ) (b : Bool)
    {x y : List (ℕ × Bool) × NodeC R} (hx : CoverC good x) (hy : CoverC good y) :
    CoverC good (fuseC NT Dd p segs ent e0 addr e b x y) :=
  keyCover_fuse hg segs ent e0 addr NT Dd p e b x.1 y.1 hx hy

/-- The combined elimination step keeps the cover. -/
theorem coverC_elimStep (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState)
    {nodes : List (List (ℕ × Bool) × NodeC R)} (h : ∀ c ∈ nodes, CoverC good c) :
    ∀ c ∈ elimStepC NT Dd p segs ent e0 addr nodes, CoverC good c := by
  intro c hc
  unfold elimStepC at hc
  rcases hf : fuseSplit nodes with _ | ⟨q, x, y, rest⟩
  · rw [hf] at hc
    dsimp only at hc
    rcases hcs : capSplit nodes with _ | ⟨q, x, rest⟩
    · rw [hcs] at hc
      exact h c hc
    · rw [hcs] at hc
      obtain ⟨hperm, -, -⟩ := capSplit_spec hcs
      have hmem : ∀ z ∈ x :: rest, z ∈ nodes := fun z hz => hperm.symm.subset hz
      rcases List.mem_cons.mp hc with rfl | hc
      · exact keyCover_capLoop hg segs ent e0 addr NT Dd p q.1 q.2 x.1 (h x (hmem x List.mem_cons_self))
      · exact h c (hmem c (List.mem_cons_of_mem _ hc))
  · rw [hf] at hc
    obtain ⟨hperm, -, -⟩ := fuseSplit_spec hf
    have hmem : ∀ z ∈ x :: y :: rest, z ∈ nodes := fun z hz => hperm.symm.subset hz
    rcases List.mem_cons.mp hc with rfl | hc
    · exact coverC_fuseC hg segs ent e0 addr NT Dd p q.1 q.2 (h x (hmem x List.mem_cons_self))
        (h y (hmem y (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h c (hmem c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))

/-- The combined elimination keeps the cover. -/
theorem coverC_eliminate (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeC R)), (∀ c ∈ nodes, CoverC good c) →
      ∀ c ∈ eliminateC NT Dd p segs ent e0 addr k nodes, CoverC good c
  | 0, _, h => h
  | k + 1, _, h => coverC_eliminate NT Dd p k _ (coverC_elimStep hg segs ent e0 addr NT Dd p h)

/-- Closing covered nodes gives a key cover of the closed nodes. -/
theorem keyCover_close : ∀ nodes : List (List (ℕ × Bool) × NodeC R), (∀ c ∈ nodes, CoverC good c) →
    KeyCover good (closeNodesW e0 (nodes.map projI)) (closeNodesKt e0 (nodes.map projK))
  | [], _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | c :: rest, h => keyCover_tensor hg (h c List.mem_cons_self)
      (keyCover_close rest fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

end Cover

/-! ## The inputs of a state -/

section Inputs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState)

/-- The origins with an input are word nodes. -/
theorem wordGood_inputOrigin : WordGood (inputOrigin NT Dd transportLabel p) where
  rotCup _ _ := rfl
  rotCap _ _ := rfl
  ribCap _ _ _ _ := rfl
  shift n o := by cases o <;> rfl

/-- The starting nodes are covered. -/
theorem coverC_initFrom : ∀ (base i : ℕ) (vs : List MacroVertex),
    (∀ j < vs.length, vertexAt p (i + j) = vs.getD j (.inl 0, [])) →
    ∀ c ∈ initFrom X NT T Dd hpos transportLabel coreOf rail p base i vs,
      CoverC (inputOrigin NT Dd transportLabel p) c
  | _, _, [], _ => fun _ h => absurd h List.not_mem_nil
  | base, i, v :: vs, hv => by
      intro c hc
      rw [initFrom] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · refine ⟨rfl, ?_⟩
        intro tK htK hgood
        simp only [kNodeOf, List.mem_map] at htK
        obtain ⟨t, ht, rfl⟩ := htK
        have h0 : vertexAt p i = v := by simpa using hv 0 (by simp)
        have hs : ((decoInputsOf NT Dd transportLabel p v).lookup t.1).isSome := by
          simpa only [inputOrigin, h0] using hgood
        obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hs
        refine ⟨(t.1, σ.map (AccTerm.shiftFrame base)), ?_, rfl⟩
        simp only [wNodeOf, List.mem_map]
        exact ⟨(t.1, σ), CoreProg.mem_of_lookup_eq_some hσ, rfl⟩
      · refine coverC_initFrom _ (i + 1) vs (fun j hj => ?_) c hc
        have := hv (j + 1) (by simp; omega)
        rw [show i + 1 + j = i + (j + 1) by omega, this, List.getD_cons_succ]

/-- **Every key of the tracking elimination at a word node with an input is a key of the run on the inputs.** -/
theorem keyCover_final :
    KeyCover (inputOrigin NT Dd transportLabel p) (inputsW X NT T Dd transportLabel p)
      (finalKt X NT T Dd hpos transportLabel coreOf rail p) := by
  rw [inputsW_eq X NT T Dd hpos transportLabel coreOf rail p, finalKt_eq X NT T Dd hpos transportLabel coreOf rail p]
  refine keyCover_close (wordGood_inputOrigin NT Dd transportLabel p) _ _ ?_
  refine coverC_eliminate (wordGood_inputOrigin NT Dd transportLabel p) _ _ _ _ NT Dd p _ _ ?_
  exact coverC_initFrom X NT T Dd hpos transportLabel coreOf rail p 0 0 p.1.2.2 fun j _ => by
    simp only [Nat.zero_add]
    rfl

/-- **The keys of the inputs of a state are the keys of the tracking elimination at the word nodes with an input**
(Lemmas 14.34 and 14.37). -/
theorem map_fst_inputsOf :
    (inputsOf X NT T Dd hpos transportLabel coreOf rail p).map Prod.fst =
      (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.filterMap fun t =>
        if inputOrigin NT Dd transportLabel p t.2 then some t.1 else none := by
  have hc := keyCover_final X NT T Dd hpos transportLabel coreOf rail p
  unfold inputsOf
  rw [List.map_filterMap]
  refine List.filterMap_congr rfl fun t ht => ?_
  by_cases ho : inputOrigin NT Dd transportLabel p t.2 = true
  · obtain ⟨tI, htI, he⟩ := hc.2 t ht ho
    have hs := lookup_isSome_of_mem (k := t.1) (b := tI.2) (by rw [← he]; exact htI)
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hs
    simp [ho, hσ]
  · simp [ho]

end Inputs

/-! ## The word nodes with an input -/

section Origins

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (transportLabel : ℕ) (rail : Letter → Bool) (p : MacroState)

/-- A lookup succeeds exactly when the key is in the table. -/
theorem isSome_lookup_iff {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} :
    (l.lookup k).isSome = true ↔ k ∈ l.map Prod.fst := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
    exact List.mem_map.mpr ⟨(k, b), CoreProg.mem_of_lookup_eq_some hb, rfl⟩
  · intro h
    obtain ⟨⟨k', b⟩, hm, he⟩ := List.mem_map.mp h
    dsimp only at he
    subst he
    exact lookup_isSome_of_mem hm

/-- **The inputs of the transports of a recipe sit at the keys of the segments at their inputs.** -/
theorem keys_passInputs (cw cv : ℕ → List AccTerm) (vi : ℕ) (r : Recipe) :
    ∀ (e : Recipe) (offW offV : ℕ) (ms : List AccTerm),
      (passInputs NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv transportLabel e offW offV ms).map
          Prod.fst = (passInputSegs NT Dd transportLabel rail p vi r e offW).map Prod.fst
  | .coupon l s t, offW, _, _ => by
      simp only [passInputs, passInputSegs]
      split_ifs <;> rfl
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap _, _, _, _ => rfl
  | .comp f g, offW, offV, ms => by
      simp only [passInputs, passInputSegs, List.map_append, keys_passInputs cw cv vi r f,
        keys_passInputs cw cv vi r g]
  | .tensor f g, offW, offV, ms => by
      simp only [passInputs, passInputSegs, List.map_append, keys_passInputs cw cv vi r f,
        keys_passInputs cw cv vi r g]

/-- **An origin has an input exactly when it has a segment at the input.** -/
theorem inputOrigin_eq_isSome (o : KeyOrigin) :
    inputOrigin NT Dd transportLabel p o = (inputSegOf (R := R) NT Dd transportLabel rail p o).isSome := by
  cases o with
  | word v k =>
      simp only [inputOrigin, inputSegOf, decoInputsOf]
      cases hv : (vertexAt p v).1 with
      | inl l => rfl
      | inr r =>
          apply Bool.eq_iff_iff.mpr
          rw [isSome_lookup_iff, isSome_lookup_iff, keys_passInputs NT Dd transportLabel rail p _ _ v r]
  | rotCup _ _ => rfl
  | rotCap _ _ => rfl
  | ribCap _ _ _ _ => rfl

end Origins

end CutGraph

end SymPlGH.Record.Direct
