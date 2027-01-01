module

public import SymPlGH.Even.Direct.EnclosedCount
public import SymPlGH.Even.Direct.Cut.CutVirtStarts
public import SymPlGH.Even.Direct.RotateAt
public import SymPlGH.Even.Direct.CompactBase

/-!
# The letters keyed by their own copies start enclosed strands

Lemma 14.37 (a segment refers to an interval of a ribbon or starts a fresh letter) and Lemma 14.23 (every strand has
one start).

The key of a letter of an owner recipe (`letterKey`) is the node of the first port place of its strand inside the owner,
a leaf of the ribbon program, or else the copy of the first letter of its strand in the copies of the recipe words. The
copies are written after the ribbon program (`ribbonProgram_le_chainOccs`), one tree per recipe word, each in its own
range of nodes, so distinct letters of recipe words have distinct copies (`chainOccs_node_inj`). So a letter whose key
is its own copy lies on a strand meeting no port and is the first letter of its strand: at an owner, whose source is
empty, it is an enclosed start of the recipe (`mem_enclosedStarts_of_ownKey`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## The ranges of the copies of the trees -/

section Copies

open SymPlGH.Record.Direct.CutGraph

/-- **The leaves of the copy of the tree of an address written from `b`** lie in the range of the nodes of the copy. -/
theorem copyOccs_range (ws : WordProgram) (a : ℕ) :
    ∀ b, ∀ z ∈ copyOccs ws a b, b ≤ z.1 ∧ z.1 < b + treeSize ws a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b z hz
  rw [copyOccs_eq] at hz
  cases hnode : ws.getD a .empty with
  | empty =>
      rw [hnode] at hz
      exact absurd hz List.not_mem_nil
  | letter x d =>
      rw [hnode] at hz
      rw [List.mem_singleton.mp hz, treeSize_letter hnode]
      exact ⟨le_rfl, by omega⟩
  | cat l r =>
      rw [hnode] at hz
      rw [treeSize_cat hnode]
      dsimp only at hz
      rcases List.mem_append.mp hz with hz | hz
      · by_cases hl : l < a
        · simp only [hl, ↓reduceIte] at hz
          obtain ⟨h1, h2⟩ := ih l hl b z hz
          simp only [hl, ↓reduceIte]
          exact ⟨h1, by omega⟩
        · simp only [hl, ↓reduceIte] at hz
          exact absurd hz List.not_mem_nil
      · by_cases hr : r < a
        · simp only [hr, ↓reduceIte] at hz
          obtain ⟨h1, h2⟩ := ih r hr _ z hz
          by_cases hl : l < a
          · simp only [hl, hr, ↓reduceIte] at h1 h2 ⊢
            exact ⟨by omega, by omega⟩
          · simp only [hl, hr, ↓reduceIte] at h1 h2 ⊢
            exact ⟨h1, by omega⟩
        · simp only [hr, ↓reduceIte] at hz
          exact absurd hz List.not_mem_nil
  | dual x =>
      rw [hnode] at hz
      rw [treeSize_dual hnode]
      dsimp only at hz
      by_cases hx : x < a
      · simp only [hx, ↓reduceIte, List.mem_map, List.mem_reverse] at hz ⊢
        obtain ⟨z', hz', rfl⟩ := hz
        obtain ⟨h1, h2⟩ := ih x hx b z' hz'
        exact ⟨h1, by omega⟩
      · simp only [hx, ↓reduceIte] at hz
        exact absurd hz List.not_mem_nil

/-- **The leaves of the copy of a tree are distinct nodes.** -/
theorem nodup_copyOccs_fst (ws : WordProgram) (a : ℕ) : ∀ b, ((copyOccs ws a b).map Prod.fst).Nodup := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b
  rw [copyOccs_eq]
  cases hnode : ws.getD a .empty with
  | empty => exact List.nodup_nil
  | letter x d => exact List.nodup_singleton _
  | cat l r =>
      dsimp only
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · by_cases hl : l < a
        · simp only [hl, ↓reduceIte]
          exact ih l hl b
        · simp only [hl, ↓reduceIte, List.map_nil]
          exact List.nodup_nil
      · by_cases hr : r < a
        · simp only [hr, ↓reduceIte]
          exact ih r hr _
        · simp only [hr, ↓reduceIte, List.map_nil]
          exact List.nodup_nil
      · intro u hu u' hu' e
        by_cases hl : l < a
        · by_cases hr : r < a
          · simp only [hl, hr, ↓reduceIte, List.mem_map] at hu hu'
            obtain ⟨z, hz, rfl⟩ := hu
            obtain ⟨z', hz', rfl⟩ := hu'
            have hl' := (copyOccs_range ws l b z hz).2
            have hr' := (copyOccs_range ws r (b + treeSize ws l) z' hz').1
            omega
          · simp only [hr, ↓reduceIte, List.map_nil] at hu'
            exact absurd hu' List.not_mem_nil
        · simp only [hl, ↓reduceIte, List.map_nil] at hu
          exact absurd hu List.not_mem_nil
  | dual x =>
      dsimp only
      by_cases hx : x < a
      · simp only [hx, ↓reduceIte, List.map_map, List.map_reverse]
        refine List.nodup_reverse.mpr ?_
        have e : ((copyOccs ws x b).map ((fun z : ℕ × Bool => z.1) ∘ fun z => (z.1, !z.2))) =
            (copyOccs ws x b).map Prod.fst := by
          congr 1
        rw [e]
        exact ih x hx b
      · simp only [hx, ↓reduceIte, List.map_nil]
        exact List.nodup_nil

end Copies

/-! ## The copies of the recipe words -/

/-- **The copies of two members of a list of distinct addresses written one after the other** do not overlap. -/
theorem sum_take_idxOf_add_le {l : List ℕ} (f : ℕ → ℕ) {w w' : ℕ} (hw : w ∈ l)
    (hlt : l.idxOf w < l.idxOf w') :
    ((l.take (l.idxOf w)).map f).sum + f w ≤ ((l.take (l.idxOf w')).map f).sum := by
  have hi : l.idxOf w < l.length := List.idxOf_lt_length_of_mem hw
  have e1 : l.take (l.idxOf w + 1) = l.take (l.idxOf w) ++ [w] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getElem_idxOf]
    rfl
  have e2 : l.take (l.idxOf w') = l.take (l.idxOf w + 1) ++ (l.drop (l.idxOf w + 1)).take
      (l.idxOf w' - (l.idxOf w + 1)) := by
    rw [← List.take_add, show l.idxOf w + 1 + (l.idxOf w' - (l.idxOf w + 1)) = l.idxOf w' by omega]
  rw [e2, e1, List.map_append, List.map_append, List.sum_append, List.sum_append]
  simp

/-- **The first node of the copy of a recipe word**: after the ribbon program and the copies of the recipe words before
it. -/
theorem chainSkeleton_base (p : MacroState) {w : ℕ} (hw : w ∈ recipeAddrs p) :
    (chainSkeleton p).2 w + 1 - treeSize p.1.1 w =
      (ribbonProgram p).length + (((recipeAddrs p).take ((recipeAddrs p).idxOf w)).map (treeSize p.1.1)).sum := by
  have h := (foldl_copyChains p.1.1 (fun w => (p.1.1.word w).map fun _ => ((0 : ℕ), (0 : ℕ))) (recipeAddrs p)
    ((ribbonProgram p).map (DecoNode.mapLetter eraseLabel), fun _ => 0) (List.nodup_dedup _)).2 w
  have h1 := one_le_treeSize p.1.1 w
  unfold chainSkeleton copyChains
  rw [h, List.length_map, takeWhile_ne_eq_take w]
  simp only [hw, ↓reduceIte]
  omega

/-- **The copy of a letter of a recipe word** lies in the range of the copy of its word. -/
theorem chainOccs_range (p : MacroState) {w : ℕ} (hw : w ∈ recipeAddrs p) {z : ℕ × Bool} (hz : z ∈ chainOccs p w) :
    (ribbonProgram p).length + (((recipeAddrs p).take ((recipeAddrs p).idxOf w)).map (treeSize p.1.1)).sum ≤ z.1 ∧
      z.1 < (ribbonProgram p).length + (((recipeAddrs p).take ((recipeAddrs p).idxOf w)).map (treeSize p.1.1)).sum +
        treeSize p.1.1 w := by
  rw [CutGraph.chainOccs_eq p hw] at hz
  have h := copyOccs_range p.1.1 w _ z hz
  rw [chainSkeleton_base p hw] at h
  exact h

/-- **The copies of the letters of the recipe words lie after the ribbon program.** -/
theorem ribbonProgram_le_chainOccs (p : MacroState) {w : ℕ} (hw : w ∈ recipeAddrs p) {z : ℕ × Bool}
    (hz : z ∈ chainOccs p w) : (ribbonProgram p).length ≤ z.1 := by
  have := (chainOccs_range p hw hz).1
  omega

/-- **Distinct letters of the recipe words have distinct copies.** -/
theorem chainOccs_node_inj (p : MacroState) {w w' : ℕ} (hw : w ∈ recipeAddrs p) (hw' : w' ∈ recipeAddrs p)
    {i i' : ℕ} (hi : i < (chainOccs p w).length) (hi' : i' < (chainOccs p w').length)
    (e : ((chainOccs p w)[i]).1 = ((chainOccs p w')[i']).1) : w = w' ∧ i = i' := by
  have r := chainOccs_range p hw (List.getElem_mem hi)
  have r' := chainOccs_range p hw' (List.getElem_mem hi')
  have hww : w = w' := by
    by_contra hne
    have hidx : (recipeAddrs p).idxOf w ≠ (recipeAddrs p).idxOf w' := fun h =>
      hne ((List.idxOf_inj hw).mp h)
    rcases Nat.lt_or_gt_of_ne hidx with hlt | hlt
    · have := sum_take_idxOf_add_le (treeSize p.1.1) hw hlt
      omega
    · have := sum_take_idxOf_add_le (treeSize p.1.1) hw' hlt
      omega
  subst hww
  refine ⟨rfl, ?_⟩
  have hnd := nodup_copyOccs_fst p.1.1 w ((chainSkeleton p).2 w + 1 - treeSize p.1.1 w)
  rw [← CutGraph.chainOccs_eq p hw] at hnd
  have hi₂ : i < ((chainOccs p w).map Prod.fst).length := by rw [List.length_map]; exact hi
  have hi₂' : i' < ((chainOccs p w).map Prod.fst).length := by rw [List.length_map]; exact hi'
  exact (List.Nodup.getElem_inj_iff hnd (i := i) (j := i') (hi := hi₂) (hj := hi₂')).mp (by simpa using e)

/-- **The node of a port segment is a leaf of the ribbon program**, and so is the empty word off the segments. -/
theorem portSegsZero_node_lt (p : MacroState) (v : MacroVertex) (k : ℕ) :
    ((portSegsZero p v).getD k (0, false, false, 0)).1 < (ribbonProgram p).length := by
  have h0 : 0 < (ribbonProgram p).length := by
    have := wrapperAddr_lt p 0
    omega
  rw [List.getD_eq_getElem?_getD]
  cases hk : (portSegsZero p v)[k]? with
  | none => exact h0
  | some s =>
      obtain ⟨q, -, x, hx, e⟩ := mem_portSegsZero (List.mem_of_getElem? hk)
      rw [Option.getD_some, e]
      have h1 := (DecoProgram.occs_letter (ribbonProgram p) (wrapperAddr p q.1) x hx).1
      have h2 := wrapperAddr_lt p q.1
      omega

/-! ## The letters keyed by their own copies -/

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A letter of an owner keyed by its own copy is an enclosed start of the recipe** (Lemmas 14.23 and 14.37): its key
is no port node, so its strand meets no port, and its key is the copy of the first letter of its strand, so it is that
letter; the source of the recipe of an owner is empty. -/
theorem mem_enclosedStarts_of_ownKey {p : MacroState} {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {e : SymPlGH.Record.Direct.Expr} (he : v.1 = .inr e) (hnd : e.addresses.Nodup) (hsrc : Expr.srcPos p.1.1 e = [])
    {x : ℕ × ℕ} (hx : x ∈ Expr.positions p.1.1 e)
    (hkey : ((letterKey listOne tsrc p v e x).1, (letterKey listOne tsrc p v e x).2.1) =
      (chainOccs p x.1).getD x.2 (0, false)) :
    x ∈ Expr.enclosedStarts p.1.1 listOne tsrc e := by
  classical
  obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
  obtain ⟨rfl, hxlt⟩ := (Expr.mem_posWord p.1.1).mp hxa
  have hrec : x.1 ∈ recipeAddrs p := recipeAddrs_of_owner hv he ha
  have hlenx : x.2 < (chainOccs p x.1).length := by rw [KeyRuns.length_chainOccs p hrec]; exact hxlt
  have hfst := congrArg Prod.fst hkey
  rw [List.getD_eq_getElem _ _ hlenx] at hfst
  have hge := ribbonProgram_le_chainOccs p hrec (List.getElem_mem hlenx)
  rcases hpi : portIndex listOne tsrc p.1.1 e x with _ | k
  · -- the strand meets no port: the key is the copy of the first letter of the strand
    simp only [letterKey, hpi] at hfst
    -- the first letter of the strand
    have hfind : ∃ y, (Expr.positions p.1.1 e).find? (fun y => decide (Expr.Linked p.1.1 listOne tsrc e x y)) =
        some y := by
      refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨x, hx, ?_⟩)
      exact decide_eq_true (Relation.EqvGen.refl _)
    obtain ⟨y, hy⟩ := hfind
    have hrep : strandRep listOne tsrc p.1.1 e x = y := by
      unfold strandRep
      rw [show e.addresses.flatMap (Expr.posWord p.1.1) = Expr.positions p.1.1 e from rfl, hy]
      rfl
    obtain ⟨hyp, hyl, hymin⟩ := (find?_eq_some_iff_idxOf (Expr.nodup_positions p.1.1 hnd)).mp hy
    obtain ⟨b', hb', hyb⟩ := List.mem_flatMap.mp hyp
    obtain ⟨rfl, hylt⟩ := (Expr.mem_posWord p.1.1).mp hyb
    have hyrec : y.1 ∈ recipeAddrs p := recipeAddrs_of_owner hv he hb'
    have hleny : y.2 < (chainOccs p y.1).length := by rw [KeyRuns.length_chainOccs p hyrec]; exact hylt
    rw [hrep, List.getD_eq_getElem _ _ hleny] at hfst
    obtain ⟨e1, e2⟩ := chainOccs_node_inj p hyrec hrec hleny hlenx hfst
    have hyx : y = x := Prod.ext e1 e2
    subst hyx
    refine (Expr.mem_enclosedStarts p.1.1 listOne tsrc).mpr ⟨hx, fun z hxz b => ⟨fun hs => ?_, fun ht => ?_⟩,
      fun z hz hxz => ?_⟩
    · rw [Expr.srcEnds, hsrc] at hs
      exact absurd hs List.not_mem_nil
    · -- a target place on the strand would be a first port place
      obtain ⟨xb, hxb, exb⟩ := List.mem_map.mp ht
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hxb
      have hjlt : j < (Expr.tgtPos p.1.1 e).length := (List.getElem?_eq_some_iff.mp hj).1
      have hsome : (portIndex listOne tsrc p.1.1 e y).isSome := by
        unfold portIndex
        refine List.find?_isSome.mpr ⟨j, List.mem_range.mpr hjlt, decide_eq_true ⟨xb.1, xb.2, ?_, ?_⟩⟩
        · rw [hj]
        · have : xb.1 = z := congrArg Prod.fst exb
          rw [this]
          exact hxz
      rw [hpi] at hsome
      exact Bool.noConfusion hsome
    · by_contra hlt
      have := hymin z hz (by omega)
      exact absurd hxz (by simpa using this)
  · -- the strand meets a port: the key is a port node, which no copy is
    simp only [letterKey, hpi] at hfst
    have := portSegsZero_node_lt p v k
    omega

end SymPlGH.Record.Direct
