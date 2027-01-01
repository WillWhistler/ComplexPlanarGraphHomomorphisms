module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksDown

/-!
# The occurrences of the map of a tree stand at its target, port by port (Lemma 14.40, (R3); Lemma 14.22)

The target of the map of a detached tree is read by ports (`mapTreePorts`): a crossing by the passage of the string
`Y` gives `Y`, the ports of its subtree and `Y^∨`; a listed readout with absorbed crossings gives the dual of the
string `X` of its last crossing, the ports of the readout with the other crossings and `X`; a listed readout with
none gives the leaves of the letters of its wire; a forest gives the ports of its later legs first.

An occurrence with a letter at the target **stands at a port of the target** (`TgtTied`) when it stands, letter by
letter, at the place of the target of one of its occurrences in one port. This holds for identities, passes through
juxtapositions and to composites from their second arm (`TgtTied.tensor`, `TgtTied.comp_right`), and holds for the
map of a tree (`tgtTied_treeMap`). With every occurrence chained to one with a letter at the target
(`reach_treeMap`), every occurrence of the map of a tree is chained to one standing at its target
(`freshRepX_treeMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

variable (Cat ws) in
/-- **An occurrence with a letter at the target stands at a port of the target** (see the head of the file). -/
def TgtTied (e : CExpr P.R.signature) (W : List (ℕ × Bool)) (Q : ℕ) : Prop :=
  ∀ (B : OccBlock) (p k : ℕ), OccAtO Cat ws e 0 Q B → p < Cat.qLen ws Q →
    (tgtL (Cat.plusProgram ws) e 0)[k]? = some (blockLetter (Cat.plusProgram ws) Q B p) →
    ∃ L w R kd, TgtBlockAt (Cat := Cat) (ws := ws) e W Q B L w R kd

theorem TgtTied.dead {e : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} (h : ∀ B, ¬ OccAtO Cat ws e 0 Q B) :
    TgtTied Cat ws e W Q := fun B _ _ hB => (h B hB).elim

theorem shiftL_inj {o : ℕ} {x y : ℕ × ℕ} (h : shiftL o x = shiftL o y) : x = y := by
  simp only [shiftL, Prod.mk.injEq] at h; ext <;> omega

/-- A letter of the target of the second arm, moved, is that of an occurrence of the second arm. -/
theorem tgt_second_arm {f g : CExpr P.R.signature} {Q : ℕ} {B : OccBlock} {p k : ℕ}
    (hB : OccAtO Cat ws g (0 + leafCount f) Q B)
    (hk : ((tgtL (Cat.plusProgram ws) g 0).map (shiftL (leafCount f)))[k]? =
      some (blockLetter (Cat.plusProgram ws) Q B p)) :
    ∃ B₀, OccAtO Cat ws g 0 Q B₀ ∧ B = shiftB (leafCount f) B₀ ∧
      (tgtL (Cat.plusProgram ws) g 0)[k]? = some (blockLetter (Cat.plusProgram ws) Q B₀ p) := by
  obtain ⟨B₀, h₀, rfl⟩ := occ_unshift hB
  rw [List.getElem?_map] at hk
  obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hk
  refine ⟨B₀, h₀, rfl, ?_⟩
  rw [hx]; congr 1; apply shiftL_inj (o := leafCount f); rw [hxe]; rfl

theorem TgtTied.comp_right {f g : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} (h : TgtTied Cat ws g W Q) :
    TgtTied Cat ws (.comp f g) W Q := by
  intro B p k hB hp hk
  rw [tgtL_comp, Nat.zero_add, tgtL_offset Cat ws g] at hk
  rcases hB.of_comp with h0 | h0
  · exfalso
    have h1 := (occ_leaf_range h0).2
    rw [List.getElem?_map] at hk
    obtain ⟨x, -, hxe⟩ := Option.map_eq_some_iff.mp hk
    have : B.leaf = x.1 + leafCount f := by
      have := congrArg Prod.fst hxe; simp only [shiftL] at this; rw [this]; rfl
    omega
  · obtain ⟨B₀, h₀, rfl, hx⟩ := tgt_second_arm h0 hk
    obtain ⟨L, w, R, kd, ht⟩ := h B₀ p k h₀ hp hx
    exact ⟨L, w, R, kd, ht.comp_right⟩

theorem TgtTied.tensor {f g : CExpr P.R.signature} {W₁ W₂ : List (ℕ × Bool)} {Q : ℕ}
    (hl : (tgtL (Cat.plusProgram ws) f 0).length = Cat.pLen ws W₁)
    (h₁ : TgtTied Cat ws f W₁ Q) (h₂ : TgtTied Cat ws g W₂ Q) : TgtTied Cat ws (.tensor f g) (W₁ ++ W₂) Q := by
  intro B p k hB hp hk
  rw [tgtL_tensor] at hk
  by_cases hkl : k < (tgtL (Cat.plusProgram ws) f 0).length
  · rw [List.getElem?_append_left hkl] at hk
    have hlt := (tgtL_lt Cat ws f (List.mem_of_getElem? hk)).2
    rcases hB.of_tensor with h0 | h0
    · obtain ⟨L, w, R, kd, ht⟩ := h₁ B p k h0 hp hk
      exact ⟨L, w, R ++ W₂, kd, ht.tensor_left⟩
    · exfalso
      have := (occ_leaf_range h0).1
      rw [tangleBlockLetter_fst] at hlt; omega
  · rw [List.getElem?_append_right (by omega), Nat.zero_add, tgtL_offset Cat ws g] at hk
    rcases hB.of_tensor with h0 | h0
    · exfalso
      have h1 := (occ_leaf_range h0).2
      rw [List.getElem?_map] at hk
      obtain ⟨x, -, hxe⟩ := Option.map_eq_some_iff.mp hk
      have : B.leaf = x.1 + leafCount f := by
        have := congrArg Prod.fst hxe; simp only [shiftL] at this; rw [this]; rfl
      omega
    · obtain ⟨B₀, h₀, rfl, hx⟩ := tgt_second_arm h0 hk
      obtain ⟨L, w, R, kd, ht⟩ := h₂ B₀ p _ h₀ hp hx
      exact ⟨W₁ ++ L, w, R, kd, ht.tensor_right hl⟩

theorem TgtTied.identity (w : ℕ × Bool) {Q : ℕ} : TgtTied Cat ws (.identity w) [w] Q := by
  intro B p k hB hp hk
  obtain ⟨hkd, hBe⟩ := OccAtO.of_leaf (d := CExpr.identity w) rfl rfl hB
  have ht := tgtBlock_runs (Cat := Cat) (ws := ws) (c := .identity w) (W := [w]) (Rs := [(0, w, false)]) (Q := Q)
    (by rw [tgtL_identity']; simp [PlusCatalogue.runsLetters, PlusCatalogue.runLetters])
    rfl (fun R hR => by
      simp only [List.mem_singleton] at hR; subst hR
      exact ⟨.identity w, by simp [leavesFrom], rfl⟩) (i := 0) rfl hkd
  rw [← hBe] at ht
  exact ⟨_, _, _, _, ht⟩

theorem length_tgtL_identity'' (w : ℕ × Bool) :
    (tgtL (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) w) 0).length = Cat.pLen ws [w] := by
  rw [tgtL_identity', length_lts]; simp [PlusCatalogue.pLen]

/-- **Every occurrence chained to one standing at the target**, from occurrences with a letter at the target. -/
theorem freshRepX_of_tied {e : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} (hQ : 0 < Cat.qLen ws Q)
    (hT : TgtTied Cat ws e W Q)
    (hr : ∀ B, OccAtO Cat ws e 0 Q B → ∃ (k : ℕ) (B' : OccBlock), OccAtO Cat ws e 0 Q B' ∧
      (tgtL (Cat.plusProgram ws) e 0)[k]? = some (blockLetter (Cat.plusProgram ws) Q B' 0) ∧
      ChainX Cat ws e 0 Q B B') :
    FreshRepX Cat ws e W Q := fun B hB => by
  obtain ⟨k, B', hB', hk, hc⟩ := hr B hB
  obtain ⟨L, w, R, kd, ht⟩ := hT B' 0 k hB' hQ hk
  exact ⟨L, w, R, kd, B', ht, hc⟩

/-! ## The ports of the target of the map of a tree -/

/-- The ports of a listed readout with `d` absorbed crossings on the node `p`. -/
def readoutPorts (Cat : PlusCatalogue P) (ws : WordProgram) (s : Bool) (k : ℕ) : ℕ → ℕ → List (ℕ × Bool)
  | 0, _ => (Cat.wl (Cat.readoutWire s k)).map fun a => (Cat.leafAddr ws a, false)
  | d + 1, p => match readoutSplit ws p with
    | some (x, z) => (Cat.flatAddr ws x, true) :: (readoutPorts Cat ws s k d z ++ [(Cat.flatAddr ws x, false)])
    | none => []

mutual
/-- **The ports of the target of the map of a tree** (see the head of the file). -/
def mapTreePorts (Cat : PlusCatalogue P) (ws : WordProgram) (s : Bool) : RTree → List (ℕ × Bool)
  | .equality cs => mapForestPorts Cat ws s cs
  | .crossing _ p inv c => (if inv then (Cat.flatAddr ws p, false) else (Cat.flatAddr ws p, true)) ::
      (mapTreePorts Cat ws s c ++ [if inv then (Cat.flatAddr ws p, true) else (Cat.flatAddr ws p, false)])
  | .readout _ k p d => readoutPorts Cat ws s k d p
  | .corner _ => []

/-- The ports of the target of the map of a forest: those of the later legs first. -/
def mapForestPorts (Cat : PlusCatalogue P) (ws : WordProgram) (s : Bool) : RForest → List (ℕ × Bool)
  | .nil => []
  | .cons t .nil => mapTreePorts Cat ws s t
  | .cons t rest => mapForestPorts Cat ws s rest ++ mapTreePorts Cat ws s t
end

theorem plen_flat_bLam (p : ℕ) (b : Bool) : Cat.plen ws (Cat.flatAddr ws p, b) = Cat.bLam ws p := bLam_dual b

theorem pLen_leafPorts : ∀ (v : Word), (∀ a ∈ v, a ∈ Cat.letters) →
    Cat.pLen ws (v.map fun a => (Cat.leafAddr ws a, false)) = v.length
  | [], _ => rfl
  | a :: v, hv => by
    rw [List.map_cons, pLen_cons, pLen_leafPorts v (fun b hb => hv b (List.mem_cons_of_mem _ hb)), plen_eq,
      Cat.word_leafAddr ws a (hv a List.mem_cons_self)]
    simp; omega

theorem pLen_readoutPorts (s : Bool) (k : ℕ) : ∀ (d p : ℕ), MapReadoutOK Cat ws s k d p →
    Cat.pLen ws (readoutPorts Cat ws s k d p) = readoutLen Cat ws d p
  | 0, p, hok => by
    simp only [readoutPorts, readoutLen]
    rw [pLen_leafPorts _ (Cat.wl_listed _), hok.1]
  | d + 1, p, hok => by
    obtain ⟨x, z, hxz, -, hok'⟩ := hok
    simp only [readoutPorts, readoutLen, hxz]
    rw [pLen_cons, pLen_append, pLen_readoutPorts s k d z hok', pLen_cons, plen_flat_bLam, plen_flat_bLam]
    simp [PlusCatalogue.pLen]; omega

mutual
theorem pLen_mapTreePorts (s : Bool) : ∀ (t : RTree), TreeOK Cat ws s t →
    Cat.pLen ws (mapTreePorts Cat ws s t) = mapTreeLen Cat ws t
  | .equality cs, hok => pLen_mapForestPorts s cs hok
  | .crossing _ p inv c, hok => by
    simp only [mapTreePorts, mapTreeLen]
    rw [pLen_cons, pLen_append, pLen_mapTreePorts s c hok.2, pLen_cons]
    cases inv <;> simp [plen_flat_bLam, PlusCatalogue.pLen] <;> omega
  | .readout _ k p d, hok => pLen_readoutPorts s k d p hok
  | .corner _, _ => rfl

theorem pLen_mapForestPorts (s : Bool) : ∀ (cs : RForest), ForestOK Cat ws s cs →
    Cat.pLen ws (mapForestPorts Cat ws s cs) = mapForestLen Cat ws cs
  | .nil, _ => rfl
  | .cons t .nil, hok => by
    simp only [mapForestPorts, mapForestLen]; rw [pLen_mapTreePorts s t hok.1]; omega
  | .cons t (.cons t' r'), hok => by
    simp only [mapForestPorts]
    rw [pLen_append, pLen_mapForestPorts s (.cons t' r') hok.2, pLen_mapTreePorts s t hok.1]
    rfl
end

/-! ## The occurrences of the map of a tree at its target -/

variable {Q : ℕ} (hQ : Q < Cat.n0 ws)
include hQ

omit hQ in
/-- The shape of a crossing stands at its ports, when its inner map does. -/
theorem tgtTied_crossShapeE {cp Y Yd : ℕ × Bool} {CR inner : CExpr P.R.signature} {Wi : List (ℕ × Bool)}
    (hi : TgtTied Cat ws inner Wi Q) (hl : (tgtL (Cat.plusProgram ws) inner 0).length = Cat.pLen ws Wi) :
    TgtTied Cat ws (crossShapeE cp Y Yd CR inner) (Y :: (Wi ++ [Yd])) Q :=
  TgtTied.comp_right (TgtTied.comp_right
    ((TgtTied.identity Y).tensor (length_tgtL_identity'' Y) (hi.tensor hl (TgtTied.identity Yd))))

theorem tgtTied_readoutMap (i : ℕ) (s : Bool) (k : ℕ) (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters) :
    ∀ (d p j : ℕ) (e : CExpr P.R.signature), Cat.readoutMap ws (Cat.legTag ws) i s k d p j = some e →
      MapReadoutOK Cat ws s k d p → TgtTied Cat ws e (readoutPorts Cat ws s k d p) Q
  | 0, p, j, e, he, hok => by
    obtain ⟨-, hsome⟩ := hok
    obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.mp hsome
    simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt, hkk, Option.map_some,
      Option.some.injEq] at he
    subst he
    have hu : ∀ a ∈ [Cat.colourLetter s false], a ∈ Cat.letters := by simp [Cat.colourLetter_mem s false]
    have hv : ∀ a ∈ Cat.wl (Cat.readoutWire s k), a ∈ Cat.letters := Cat.wl_listed _
    exact TgtTied.dead (wrapOcc_dead hQ i j kk _ _ hu hv 0)
  | d + 1, p, j, e, he, hok => by
    obtain ⟨x, z, hxz, hx, hok'⟩ := hok
    have hok'' : MapReadoutOK Cat ws s k d z := hok'
    simp only [PlusCatalogue.readoutMap, hxz, Option.bind_some, Option.map_eq_some_iff] at he
    obtain ⟨inner, hinner, rfl⟩ := he
    have ih := tgtTied_readoutMap i s k hcol d z j inner hinner hok''
    have hl : (tgtL (Cat.plusProgram ws) inner 0).length = Cat.pLen ws (readoutPorts Cat ws s k d z) := by
      obtain ⟨π, -, -, hlen, -⟩ := tangle_readoutMap i s k hcol d z j inner hinner hok'' 0
      rw [length_tgtL, hlen, pLen_readoutPorts s k d z hok'']
    simp only [readoutPorts, hxz]
    exact tgtTied_crossShapeE ih hl

mutual
/-- **The occurrences of the map of a tree with a letter at its target stand at its ports.** -/
theorem tgtTied_treeMap (i : ℕ) (s : Bool) (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters) :
    ∀ (t : RTree) (j : ℕ) (e : CExpr P.R.signature) (j' : ℕ),
      Cat.treeMap ws (Cat.legTag ws) i s t j = some (e, j') → TreeOK Cat ws s t →
        TgtTied Cat ws e (mapTreePorts Cat ws s t) Q
  | .equality cs, j, e, j', h, hok => tgtTied_forestMap i s hcol cs j e j' h hok
  | .crossing _ p inv c, j, e, j', h, hok => by
    obtain ⟨hp, hok'⟩ := hok
    simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨cj, hcj, he, -⟩ := h
    subst he
    have ih := tgtTied_treeMap i s hcol c j cj.1 cj.2 hcj hok'
    have hl : (tgtL (Cat.plusProgram ws) cj.1 0).length = Cat.pLen ws (mapTreePorts Cat ws s c) := by
      obtain ⟨π, -, -, hlen, -⟩ := mapSpec_treeMap i s hcol c j cj.1 cj.2 hcj hok' 0
      rw [length_tgtL, hlen, pLen_mapTreePorts s c hok']
    simp only [mapTreePorts]
    exact tgtTied_crossShapeE ih hl
  | .readout _ k p d, j, e, j', h, hok => by
    simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e0, he0, he, -⟩ := h
    subst he
    exact tgtTied_readoutMap hQ i s k hcol d p j e0 he0 hok
  | .corner _, j, e, j', h, _ => by simp [PlusCatalogue.treeMap] at h

/-- **The occurrences of the map of a forest with a letter at its target stand at its ports.** -/
theorem tgtTied_forestMap (i : ℕ) (s : Bool) (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters) :
    ∀ (cs : RForest) (j : ℕ) (e : CExpr P.R.signature) (j' : ℕ),
      Cat.forestMap ws (Cat.legTag ws) i s cs j = some (e, j') → ForestOK Cat ws s cs →
        TgtTied Cat ws e (mapForestPorts Cat ws s cs) Q
  | .nil, j, e, j', h, _ => by simp [PlusCatalogue.forestMap] at h
  | .cons t .nil, j, e, j', h, hok => tgtTied_treeMap i s hcol t j e j' h hok.1
  | .cons t (.cons t' r'), j, e, j', h, hok => by
    simp only [PlusCatalogue.forestMap, PlusCatalogue.occAt, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Prod.mk.injEq] at h
    obtain ⟨dup, ⟨kd, hkd, rfl⟩, tj, htj, rj, hrj, he, -⟩ := h
    subst he
    have hR := tgtTied_forestMap i s hcol (.cons t' r') tj.2 rj.1 rj.2 hrj hok.2
    have hT := tgtTied_treeMap i s hcol t (j + 1) tj.1 tj.2 htj hok.1
    have hl : (tgtL (Cat.plusProgram ws) rj.1 0).length = Cat.pLen ws (mapForestPorts Cat ws s (.cons t' r')) := by
      obtain ⟨π, -, -, hlen, -⟩ := mapSpec_forestMap i s hcol (.cons t' r') tj.2 rj.1 rj.2 hrj hok.2 0
      rw [length_tgtL, hlen, pLen_mapForestPorts s (.cons t' r') hok.2]
    simp only [mapForestPorts]
    exact TgtTied.comp_right (hR.tensor hl hT)
end

/-- **Every occurrence of the map of a tree is chained to one standing at its target**, port by port. -/
theorem freshRepX_treeMap (hQl : 0 < Cat.qLen ws Q) {i : ℕ} {s : Bool}
    (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters) {t : RTree} {j : ℕ} {e : CExpr P.R.signature} {j' : ℕ}
    (htm : Cat.treeMap ws (Cat.legTag ws) i s t j = some (e, j')) (hok : TreeOK Cat ws s t)
    {Q' : ℕ → ℕ → Word → Word → Prop} (hblk : Blk Cat ws Q' e) :
    FreshRepX Cat ws e (mapTreePorts Cat ws s t) Q :=
  freshRepX_of_tied hQl (tgtTied_treeMap hQ i s hcol t j e j' htm hok) fun B hB => by
    obtain ⟨k, -, B', h1, h2, h3⟩ := reach_treeMap hQ hcol htm hok hblk 0 hB hQl
    exact ⟨k, B', h1, h2, h3⟩

end SymPlGH.Paper.Section14Record
