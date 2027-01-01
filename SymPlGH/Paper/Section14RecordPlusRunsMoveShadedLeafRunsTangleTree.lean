module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleCrossNode

/-!
# The map of a detached tree is a tangle (Lemma 14.40, Lemma 14.22)

The map of a detached tree from its root leg (`PlusCatalogue.treeMap`) carries, at its target, the strings of the
items of the tree in the order of the map: a crossing puts its string, the map of its subtree and the dual string; an
equality tensor puts the maps of its further legs, the last first; a readout leaf with absorbed crossings puts the
dual string of the last one, the readout with one crossing fewer and its string. The places of the target are paired
as the crossings and the absorbed crossings pair the letters of their strings (`RTree.bPart`, of `RTree.bLen` places),
and a letter of a listed readout goes to a marker. This file gives the lengths and the pairing (`readoutLen`,
`readoutPart`) and the tangle of a readout leaf (`tangle_readoutMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Spec

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The number of letters of the datum of the string of a node, at the target of a tree map. -/
def PlusCatalogue.bLam (p : ℕ) : ℕ := (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, false)).length

/-- **The places of a listed readout with `d` absorbed crossings** on the node `p`. -/
def readoutLen : ℕ → ℕ → ℕ
  | 0, p => Cat.bLam ws p
  | d + 1, p => match readoutSplit ws p with
    | some (x, z) => Cat.bLam ws x + readoutLen d z + Cat.bLam ws x
    | none => 0

/-- **The partner of a place of a listed readout with absorbed crossings**: the letter `k` of the dual string of the
last absorbed crossing with the letter `L - 1 - k` of its string, the places of the readout with one crossing fewer as
before; `none` for a letter of the listed readout itself. -/
def readoutPart : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | d + 1, p, k => match readoutSplit ws p with
    | some (x, z) =>
      if k < Cat.bLam ws x then some (2 * Cat.bLam ws x + readoutLen Cat ws d z - 1 - k)
      else if k < Cat.bLam ws x + readoutLen Cat ws d z then
        (readoutPart d z (k - Cat.bLam ws x)).map (· + Cat.bLam ws x)
      else some (2 * Cat.bLam ws x + readoutLen Cat ws d z - 1 - k)
    | none => none

/-- The readouts of a listed readout leaf are those of the catalogue on the strings of their innermost nodes. -/
def MapReadoutOK (s : Bool) (k : ℕ) : ℕ → ℕ → Prop
  | 0, p => (Cat.wl (Cat.readoutWire s k)).length = Cat.bLam ws p ∧ (Cat.readout s k).isSome
  | d + 1, p => ∃ x z, readoutSplit ws p = some (x, z) ∧ x < ws.length ∧ MapReadoutOK s k d z

end Spec

section Readout

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem bLam_dual {p : ℕ} (b : Bool) :
    (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, b)).length = Cat.bLam ws p := by
  cases b
  · rfl
  · simp [PlusCatalogue.bLam, portWordAt, WordNode.dualWord]

theorem flatAddr_lt_n1' {p : ℕ} (hp : p < ws.length) : Cat.flatAddr ws p < Cat.n1 ws := by
  have := Cat.flatAddr_lt ws p hp
  simp only [PlusCatalogue.n1, PlusCatalogue.n0]; omega

/-- The sources and the targets of a local tensor with its markers. -/
theorem wrapOcc_lengths (i j : ℕ) (k : Fin P.R.signature.coupons) (u v : Word) (hu : ∀ a ∈ u, a ∈ Cat.letters)
    (hv : ∀ a ∈ v, a ∈ Cat.letters) (o : ℕ) :
    (runSrc (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o).length = u.length ∧
    (runTgt (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o).length = v.length := by
  obtain ⟨-, a2, -, -, -, -⟩ := readsAt_legTag_facts Cat ws i j u 0 o hu
  obtain ⟨-, -, b3, -, -, -⟩ := readsAt_legTag_facts Cat ws i j v u.length
    (o + leafCount (Cat.readsAt ws (Cat.legTag ws i j) 0 u) + leafCount (CExpr.occ (S := P.R.signature) k)) hv
  refine ⟨?_, ?_⟩
  · show (runSrc _ (Cat.readsAt ws (Cat.legTag ws i j) 0 u) o).length = _
    rw [a2]; simp
  · show (runTgt _ (Cat.readsAt ws (Cat.legTag ws i j) u.length v)
      (o + leafCount (Cat.readsAt ws (Cat.legTag ws i j) 0 u) + leafCount (CExpr.occ (S := P.R.signature) k))).length = _
    rw [b3]; simp

/-- **The map of a listed readout with absorbed crossings is a tangle**, its places paired by `readoutPart`, the
letters of the listed readout going to markers. -/
theorem tangle_readoutMap (i : ℕ) (s : Bool) (k : ℕ) (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters) :
    ∀ (d p j : ℕ) (e : CExpr P.R.signature), Cat.readoutMap ws (Cat.legTag ws) i s k d p j = some e →
      MapReadoutOK Cat ws s k d p → ∀ o, ∃ π, Tangle (Cat.plusProgram ws) e o π ∧
        (runSrc (Cat.plusProgram ws) e o).length = 1 ∧
        (runTgt (Cat.plusProgram ws) e o).length = readoutLen Cat ws d p ∧ (∃ x, π (.s 0) = .e x) ∧
        ∀ kk, kk < readoutLen Cat ws d p → (match readoutPart Cat ws d p kk with
          | some k' => π (.t kk) = .t k'
          | none => ∃ x, π (.t kk) = .e x)
  | 0, p, j, e, he, hok, o => by
    obtain ⟨hlen, hsome⟩ := hok
    obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.mp hsome
    simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt, hkk, Option.map_some,
      Option.some.injEq] at he
    subst he
    have hw := Cat.readout_words s k kk hkk
    have hu : ∀ a ∈ [Cat.colourLetter s false], a ∈ Cat.letters := by simp [hcol false]
    have hv : ∀ a ∈ Cat.wl (Cat.readoutWire s k), a ∈ Cat.letters := Cat.wl_listed _
    have hin : (P.R.signature.input kk).length = [Cat.colourLetter s false].length := by rw [hw.1]; rfl
    have hout : (P.R.signature.output kk).length = (Cat.wl (Cat.readoutWire s k)).length := by rw [hw.2]; simp
    obtain ⟨hl1, hl2⟩ := wrapOcc_lengths (Cat := Cat) (ws := ws) i j kk _ _ hu hv o
    refine ⟨_, tangle_wrapOcc Cat ws i j kk _ _ hu hv hin hout o, hl1, by rw [hl2, hlen]; rfl,
      ⟨_, rfl⟩, fun kk' _ => ⟨_, rfl⟩⟩
  | d + 1, p, j, e, he, hok, o => by
    obtain ⟨x, z, hxz, hx, hok'⟩ := hok
    simp only [PlusCatalogue.readoutMap, hxz, Option.bind_some, Option.map_eq_some_iff] at he
    obtain ⟨inner, hinner, rfl⟩ := he
    have hcp := colourPort_length (Cat := Cat) (ws := ws) (hcol false)
    obtain ⟨πc, hc, hcs, hct, -, hc0, hci⟩ := tangle_crossRight_one (Cat := Cat) (ws := ws)
      (Y := (Cat.flatAddr ws x, true)) (flatAddr_lt_n1' hx) (hcol false) (o + 2)
    obtain ⟨πi, hi, his, hit, hi0, hip⟩ := tangle_readoutMap i s k hcol d z j inner hinner hok'
      (o + 2 + leafCount (Cat.crossRight ws s false [(Cat.flatAddr ws x, true)]) + 1 + 1)
    have hYd : (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws x, false)).length =
        (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws x, true)).length := by
      rw [bLam_dual, bLam_dual]
    obtain ⟨π, hE, hEs, hEt, hE0, hEa, hEb, hEc⟩ := tangle_crossShape (ws := Cat.plusProgram ws)
      (Cat.colourPort ws s false) (Cat.flatAddr ws x, true) (Cat.flatAddr ws x, false)
      (Cat.crossRight ws s false [(Cat.flatAddr ws x, true)]) inner o hcp hYd hc hcs hct hc0 hci hi his hi0
    rw [bLam_dual, hit] at hEt hEa hEb hEc
    have hlen : readoutLen Cat ws (d + 1) p = Cat.bLam ws x + readoutLen Cat ws d z + Cat.bLam ws x := by
      simp only [readoutLen, hxz]
    refine ⟨π, hE, hEs, by rw [hlen]; exact hEt, by rw [hE0]; exact hi0, fun kk hkk => ?_⟩
    rw [hlen] at hkk
    by_cases h1 : kk < Cat.bLam ws x
    · have hr : readoutPart Cat ws (d + 1) p kk = some (2 * Cat.bLam ws x + readoutLen Cat ws d z - 1 - kk) := by
        simp only [readoutPart, hxz, h1, ↓reduceIte]
      simp only [hr]
      exact hEa kk h1
    · by_cases h2 : kk < Cat.bLam ws x + readoutLen Cat ws d z
      · have hr : readoutPart Cat ws (d + 1) p kk = (readoutPart Cat ws d z (kk - Cat.bLam ws x)).map (· + Cat.bLam ws x) := by
          simp only [readoutPart, hxz, h1, h2, ↓reduceIte]
        rw [hr]
        have hk' : kk - Cat.bLam ws x < readoutLen Cat ws d z := by omega
        have e1 := hEb (kk - Cat.bLam ws x) hk'
        rw [show Cat.bLam ws x + (kk - Cat.bLam ws x) = kk by omega] at e1
        have h3 := hip (kk - Cat.bLam ws x) hk'
        revert h3
        cases readoutPart Cat ws d z (kk - Cat.bLam ws x) with
        | none =>
          intro h3
          obtain ⟨y, hy⟩ := h3
          exact ⟨y, by rw [e1, hy]; rfl⟩
        | some k'' =>
          intro h3
          simp only [Option.map_some]
          rw [e1, h3]; rfl
      · have hr : readoutPart Cat ws (d + 1) p kk = some (2 * Cat.bLam ws x + readoutLen Cat ws d z - 1 - kk) := by
          simp only [readoutPart, hxz, h1, h2, ↓reduceIte]
        simp only [hr]
        have := hEc (kk - (Cat.bLam ws x + readoutLen Cat ws d z)) (by omega)
        rw [show Cat.bLam ws x + readoutLen Cat ws d z + (kk - (Cat.bLam ws x + readoutLen Cat ws d z)) = kk by omega] at this
        rw [this]; congr 1; omega

end Readout

section Tree

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The pairing of the places of a crossing** of `L` letters over an inner map of `n` places paired by `part`. -/
def crossPart (L n : ℕ) (part : ℕ → Option ℕ) (k : ℕ) : Option ℕ :=
  if k < L then some (2 * L + n - 1 - k) else if k < L + n then (part (k - L)).map (· + L)
  else some (2 * L + n - 1 - k)

mutual
/-- **The places of the target of the map of a tree.** -/
def mapTreeLen : RTree → ℕ
  | .equality cs => mapForestLen cs
  | .crossing _ p _ c => Cat.bLam ws p + mapTreeLen c + Cat.bLam ws p
  | .readout _ _ p d => readoutLen Cat ws d p
  | .corner _ => 0

/-- The places of the target of the map of a forest: those of the later legs first. -/
def mapForestLen : RForest → ℕ
  | .nil => 0
  | .cons t rest => mapForestLen rest + mapTreeLen t
end

mutual
/-- **The partner of a place of the target of the map of a tree** (`none` for a letter of a listed readout). -/
def mapTreePart : RTree → ℕ → Option ℕ
  | .equality cs, k => mapForestPart cs k
  | .crossing _ p _ c, k => crossPart (Cat.bLam ws p) (mapTreeLen Cat ws c) (mapTreePart c) k
  | .readout _ _ p d, k => readoutPart Cat ws d p k
  | .corner _, _ => none

/-- The partner of a place of the target of the map of a forest. -/
def mapForestPart : RForest → ℕ → Option ℕ
  | .nil, _ => none
  | .cons t rest, k => if k < mapForestLen Cat ws rest then mapForestPart rest k
      else (mapTreePart t (k - mapForestLen Cat ws rest)).map (· + mapForestLen Cat ws rest)
end

mutual
/-- **The nodes of the crossings of a tree lie on the program, and its listed readouts are those of the catalogue.** -/
def TreeOK (s : Bool) : RTree → Prop
  | .equality cs => ForestOK s cs
  | .crossing _ p _ c => p < ws.length ∧ TreeOK s c
  | .readout _ k p d => MapReadoutOK Cat ws s k d p
  | .corner _ => True

/-- The trees of a forest are well placed. -/
def ForestOK (s : Bool) : RForest → Prop
  | .nil => True
  | .cons t rest => TreeOK s t ∧ ForestOK s rest
end

/-- The specification of the map of a tree on its boundary (see the head of the file). -/
def MapSpec (e : CExpr P.R.signature) (o len : ℕ) (part : ℕ → Option ℕ) : Prop :=
  ∃ π, Tangle (Cat.plusProgram ws) e o π ∧ (runSrc (Cat.plusProgram ws) e o).length = 1 ∧
    (runTgt (Cat.plusProgram ws) e o).length = len ∧ (∃ x, π (.s 0) = .e x) ∧
    ∀ k, k < len → (match part k with
      | some k' => π (.t k) = .t k'
      | none => ∃ x, π (.t k) = .e x)

variable {Cat ws}

/-- **A crossing over a map that meets its specification meets the specification of the crossing.** -/
theorem mapSpec_cross (s : Bool) (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters) {p : ℕ} (hp : p < ws.length)
    (b : Bool) (inner : CExpr P.R.signature) (n : ℕ) (part : ℕ → Option ℕ)
    (hin : ∀ o', MapSpec Cat ws inner o' n part) (o : ℕ) :
    MapSpec Cat ws (crossShapeE (Cat.colourPort ws s false) (Cat.flatAddr ws p, b) (Cat.flatAddr ws p, !b)
      (Cat.crossRight ws s false [(Cat.flatAddr ws p, b)]) inner) o
      (Cat.bLam ws p + n + Cat.bLam ws p) (crossPart (Cat.bLam ws p) n part) := by
  have hcp := colourPort_length (Cat := Cat) (ws := ws) (hcol false)
  obtain ⟨πc, hc, hcs, hct, -, hc0, hci⟩ := tangle_crossRight_one (Cat := Cat) (ws := ws)
    (Y := (Cat.flatAddr ws p, b)) (flatAddr_lt_n1' hp) (hcol false) (o + 2)
  obtain ⟨πi, hi, his, hit, hi0, hip⟩ :=
    hin (o + 2 + leafCount (Cat.crossRight ws s false [(Cat.flatAddr ws p, b)]) + 1 + 1)
  have hYd : (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !b)).length =
      (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, b)).length := by
    rw [bLam_dual, bLam_dual]
  obtain ⟨π, hE, hEs, hEt, hE0, hEa, hEb, hEc⟩ := tangle_crossShape (ws := Cat.plusProgram ws)
    (Cat.colourPort ws s false) (Cat.flatAddr ws p, b) (Cat.flatAddr ws p, !b)
    (Cat.crossRight ws s false [(Cat.flatAddr ws p, b)]) inner o hcp hYd hc hcs hct hc0 hci hi his hi0
  rw [bLam_dual, hit] at hEt hEa hEb hEc
  refine ⟨π, hE, hEs, hEt, by rw [hE0]; exact hi0, fun kk hkk => ?_⟩
  by_cases h1 : kk < Cat.bLam ws p
  · have hr : crossPart (Cat.bLam ws p) n part kk = some (2 * Cat.bLam ws p + n - 1 - kk) := by
      simp only [crossPart, h1, ↓reduceIte]
    simp only [hr]
    exact hEa kk h1
  · by_cases h2 : kk < Cat.bLam ws p + n
    · have hr : crossPart (Cat.bLam ws p) n part kk = (part (kk - Cat.bLam ws p)).map (· + Cat.bLam ws p) := by
        simp only [crossPart, h1, h2, ↓reduceIte]
      rw [hr]
      have hk' : kk - Cat.bLam ws p < n := by omega
      have e1 := hEb (kk - Cat.bLam ws p) hk'
      rw [show Cat.bLam ws p + (kk - Cat.bLam ws p) = kk by omega] at e1
      have h3 := hip (kk - Cat.bLam ws p) hk'
      revert h3
      cases part (kk - Cat.bLam ws p) with
      | none =>
        intro h3
        obtain ⟨y, hy⟩ := h3
        exact ⟨y, by rw [e1, hy]; rfl⟩
      | some k'' =>
        intro h3
        simp only [Option.map_some]
        rw [e1, h3]; rfl
    · have hr : crossPart (Cat.bLam ws p) n part kk = some (2 * Cat.bLam ws p + n - 1 - kk) := by
        simp only [crossPart, h1, h2, ↓reduceIte]
      simp only [hr]
      have := hEc (kk - (Cat.bLam ws p + n)) (by omega)
      rw [show Cat.bLam ws p + n + (kk - (Cat.bLam ws p + n)) = kk by omega] at this
      rw [this]; congr 1; omega

/-- **An equality tensor of three legs above two maps that meet their specifications meets the specification of
the forest.** -/
theorem mapSpec_forest (i j : ℕ) (s : Bool) (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters)
    (kd : Fin P.R.signature.coupons) (hkd : Cat.eqDup s = some kd) (R T : CExpr P.R.signature) (nr nt : ℕ)
    (pr pt : ℕ → Option ℕ) (hR : ∀ o', MapSpec Cat ws R o' nr pr) (hT : ∀ o', MapSpec Cat ws T o' nt pt) (o : ℕ) :
    MapSpec Cat ws (.comp (Cat.wrapOcc ws (Cat.legTag ws i j) kd [Cat.colourLetter s false]
        [Cat.colourLetter s false, Cat.colourLetter s false]) (.tensor R T)) o (nr + nt)
      (fun k => if k < nr then pr k else (pt (k - nr)).map (· + nr)) := by
  set dup := Cat.wrapOcc ws (Cat.legTag ws i j) kd [Cat.colourLetter s false]
    [Cat.colourLetter s false, Cat.colourLetter s false]
  have hw := Cat.eqDup_words s kd hkd
  have hu : ∀ a ∈ [Cat.colourLetter s false], a ∈ Cat.letters := by simp [hcol false]
  have hv : ∀ a ∈ [Cat.colourLetter s false, Cat.colourLetter s false], a ∈ Cat.letters := by simp [hcol false]
  have hin : (P.R.signature.input kd).length = [Cat.colourLetter s false].length := by rw [hw.1]; rfl
  have hout : (P.R.signature.output kd).length = [Cat.colourLetter s false, Cat.colourLetter s false].length := by
    rw [hw.2]; rfl
  have hd := tangle_wrapOcc Cat ws i j kd _ _ hu hv hin hout o
  obtain ⟨hl1, hl2⟩ := wrapOcc_lengths (Cat := Cat) (ws := ws) i j kd _ _ hu hv o
  obtain ⟨πr, hr, hrs, hrt, hr0, hrp⟩ := hR (o + leafCount dup)
  obtain ⟨πt, ht, hts, htt, ht0, htp⟩ := hT (o + leafCount dup + leafCount R)
  obtain ⟨π, hE, hEs, hEt, hE0, hEa, hEb⟩ := tangle_forestShape (ws := Cat.plusProgram ws) dup R T o hd hl1 hl2
    ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ hr hrs hr0 ht hts ht0
  rw [hrt, htt] at hEt
  rw [hrt] at hEa hEb
  rw [htt] at hEb
  refine ⟨π, hE, hEs, hEt, hE0, fun k hk => ?_⟩
  by_cases h1 : k < nr
  · simp only [h1, ↓reduceIte]
    have := hrp k h1
    revert this
    cases pr k with
    | none => intro h; obtain ⟨y, hy⟩ := h; exact ⟨y, by rw [hEa k h1, hy]⟩
    | some k' => intro h; rw [hEa k h1, h]
  · simp only [h1, ↓reduceIte]
    have hk' : k - nr < nt := by omega
    have e1 := hEb (k - nr) hk'
    rw [show nr + (k - nr) = k by omega] at e1
    have := htp (k - nr) hk'
    revert this
    cases pt (k - nr) with
    | none => intro h; obtain ⟨y, hy⟩ := h; exact ⟨y, by rw [e1, hy]; rfl⟩
    | some k'' => intro h; simp only [Option.map_some]; rw [e1, h]; rfl

theorem MapSpec.congr {e : CExpr P.R.signature} {o len len' : ℕ} {part part' : ℕ → Option ℕ}
    (h : MapSpec Cat ws e o len part) (hl : len = len') (hp : ∀ k, k < len → part k = part' k) :
    MapSpec Cat ws e o len' part' := by
  obtain ⟨π, h1, h2, h3, h4, h5⟩ := h
  refine ⟨π, h1, h2, h3.trans hl, h4, fun k hk => ?_⟩
  have hk' : k < len := hl ▸ hk
  rw [← hp k hk']
  exact h5 k hk'

mutual
/-- **The map of a detached tree meets its specification**: a tangle from the colour letter of its root to the
strings of its items, the places paired by `mapTreePart`. -/
theorem mapSpec_treeMap (i : ℕ) (s : Bool) (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters) :
    ∀ (t : RTree) (j : ℕ) (e : CExpr P.R.signature) (j' : ℕ),
      Cat.treeMap ws (Cat.legTag ws) i s t j = some (e, j') → TreeOK Cat ws s t → ∀ o,
        MapSpec Cat ws e o (mapTreeLen Cat ws t) (mapTreePart Cat ws t)
  | .equality cs, j, e, j', h, hok, o => mapSpec_forestMap i s hcol cs j e j' h hok o
  | .crossing _ p inv c, j, e, j', h, hok, o => by
    obtain ⟨hp, hok'⟩ := hok
    simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨cj, hcj, he, -⟩ := h
    subst he
    have hin := fun o' => mapSpec_treeMap i s hcol c j cj.1 cj.2 hcj hok' o'
    cases inv
    · exact mapSpec_cross s hcol hp true cj.1 _ _ hin o
    · exact mapSpec_cross s hcol hp false cj.1 _ _ hin o
  | .readout _ k p d, j, e, j', h, hok, o => by
    simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e0, he0, he, -⟩ := h
    subst he
    exact tangle_readoutMap i s k hcol d p j e0 he0 hok o
  | .corner _, j, e, j', h, _, o => by simp [PlusCatalogue.treeMap] at h

/-- **The map of a forest of a detached tree meets its specification.** -/
theorem mapSpec_forestMap (i : ℕ) (s : Bool) (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters) :
    ∀ (cs : RForest) (j : ℕ) (e : CExpr P.R.signature) (j' : ℕ),
      Cat.forestMap ws (Cat.legTag ws) i s cs j = some (e, j') → ForestOK Cat ws s cs → ∀ o,
        MapSpec Cat ws e o (mapForestLen Cat ws cs) (mapForestPart Cat ws cs)
  | .nil, j, e, j', h, _, o => by simp [PlusCatalogue.forestMap] at h
  | .cons t .nil, j, e, j', h, hok, o => by
    have h' : Cat.treeMap ws (Cat.legTag ws) i s t j = some (e, j') := h
    refine (mapSpec_treeMap i s hcol t j e j' h' hok.1 o).congr (by simp [mapForestLen]) fun k _ => ?_
    simp [mapForestPart, mapForestLen]
  | .cons t (.cons t' r'), j, e, j', h, hok, o => by
    simp only [PlusCatalogue.forestMap, PlusCatalogue.occAt, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Prod.mk.injEq] at h
    obtain ⟨dup, ⟨kd, hkd, rfl⟩, tj, htj, rj, hrj, he, -⟩ := h
    subst he
    have hR := fun o' => mapSpec_forestMap i s hcol (.cons t' r') tj.2 rj.1 rj.2 hrj hok.2 o'
    have hT := fun o' => mapSpec_treeMap i s hcol t (j + 1) tj.1 tj.2 htj hok.1 o'
    exact (mapSpec_forest i j s hcol kd hkd rj.1 tj.1 _ _ _ _ hR hT o).congr rfl fun k _ => rfl
end

end Tree

end SymPlGH.Paper.Section14Record
