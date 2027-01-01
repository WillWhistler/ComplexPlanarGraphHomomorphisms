module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksShape
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTree

/-!
# The map of a detached tree carries the occurrences (Lemma 14.40, (R3); Lemma 14.22)

A local tensor with its legs carries no occurrence of a node of the flattened prefix (`wrapOcc_dead`). The map of a
detached tree (`PlusCatalogue.treeMap`) carries the occurrences of such a node along its joins, and its source is one
letter at a leaf carrying none (`blocks_treeMap`, by induction on the tree, through the shape of a crossing
(`goodE_crossShapeE`), the equality tensors of three legs and the listed readouts).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

variable (Cat ws) in
/-- **The source of an expression is one letter at a leaf carrying no occurrence of `Q`.** -/
def OneSrcDead (e : CExpr P.R.signature) (o Q : ℕ) : Prop :=
  ∃ x d, srcLs (Cat.plusProgram ws) e o = [x] ∧ (x.1, d) ∈ leavesFrom e o ∧
    ∀ bp ∈ leafPorts (Cat.plusProgram ws) d, portOccs (Cat.plusProgram ws) Q bp.2 = []

variable {Q : ℕ} (hQ : Q < Cat.n0 ws)
include hQ

theorem portOccs_emptyAddr_nil : portOccs (Cat.plusProgram ws) Q (Cat.emptyAddr ws, false) = [] := by
  have he : (Cat.plusProgram ws).getD (Cat.emptyAddr ws) .empty = .empty := by
    unfold PlusCatalogue.plusProgram PlusCatalogue.plusProgram0 PlusCatalogue.emptyAddr PlusCatalogue.n0
    simp [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right]
  have hne : Cat.emptyAddr ws ≠ Q := by unfold PlusCatalogue.emptyAddr; omega
  simp only [portOccs, Bool.false_eq_true, ↓reduceIte, List.map_id']
  rw [subOcc, he]
  simp [hne]

/-- The legs of a word carry no occurrence. -/
theorem readsAt_dead (i j : ℕ) : ∀ (u : Word) (off o : ℕ), (∀ a ∈ u, a ∈ Cat.letters) →
    ∀ B, ¬ OccAtO Cat ws (Cat.readsAt ws (Cat.legTag ws i j) off u) o Q B
  | [], off, o, _, B, ⟨e, he, _, bp, hbp, _, hk⟩ => by
    simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_singleton] at he
    subst he
    simp only [leafPorts, List.mem_singleton] at hbp
    subst hbp
    rw [portOccs_emptyAddr_nil hQ] at hk; simp at hk
  | a :: u, off, o, hu, B, hB => by
    rcases hB.of_tensor with h | h
    · obtain ⟨e, he, -, bp, hbp, -, hk⟩ := h
      simp only [PlusCatalogue.legTag, leavesFrom, List.mem_singleton] at he
      subst he
      simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
      rcases hbp with rfl | rfl <;>
        rw [portOccs_leaf_plus (hu a List.mem_cons_self) hQ] at hk <;> simp at hk
    · exact readsAt_dead i j u (off + 1) _ (fun b hb => hu b (List.mem_cons_of_mem _ hb)) B h

/-- **A local tensor with its legs carries no occurrence.** -/
theorem wrapOcc_dead (i j : ℕ) (k : Fin P.R.signature.coupons) (u v : Word) (hu : ∀ a ∈ u, a ∈ Cat.letters)
    (hv : ∀ a ∈ v, a ∈ Cat.letters) (o : ℕ) (B : OccBlock) :
    ¬ OccAtO Cat ws (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) o Q B := by
  intro hB
  rcases hB.of_comp with h | h
  · exact readsAt_dead hQ i j u 0 o hu B h
  · rcases h.of_comp with h | h
    · obtain ⟨e, he, -, bp, hbp, -⟩ := h
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      simp [leafPorts] at hbp
    · exact readsAt_dead hQ i j v _ _ hv B h

/-- **The source of a local tensor with one input is its leg**, which carries no occurrence. -/
theorem wrapOcc_src (i j : ℕ) (k : Fin P.R.signature.coupons) (a : Letter) (ha : a ∈ Cat.letters) (v : Word) (o : ℕ) :
    OneSrcDead Cat ws (Cat.wrapOcc ws (Cat.legTag ws i j) k [a] v) o Q := by
  have hl : (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1 := by
    simp [portWordAt, Cat.word_leafAddr ws a ha, WordNode.dualWord]
  have h0 : (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).length = 0 :=
    portWordAt_emptyAddr_length_t Cat ws
  refine ⟨(o, 0), Cat.legTag ws i j 0 a, ?_, ?_, fun bp hbp => ?_⟩
  · simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, PlusCatalogue.legTag, srcLs, runSrc, lettersAt, hl, h0]
  · simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, leavesFrom, PlusCatalogue.legTag]
  · simp only [PlusCatalogue.legTag, leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
    rcases hbp with rfl | rfl <;> exact portOccs_leaf_plus ha hQ true

/-- **The shape of a crossing has one source letter carrying no occurrence.** -/
theorem crossShapeE_src (Y : ℕ × Bool) (sc : Bool) (inner : CExpr P.R.signature) (o : ℕ) :
    OneSrcDead Cat ws (crossShapeE (Cat.colourPort ws sc false) Y (dualP Y) (Cat.crossRight ws sc false [Y]) inner) o Q := by
  have hcp : (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws sc false)).length = 1 :=
    colourPort_length (Cat.colourLetter_mem sc false)
  refine ⟨(o, 0), .identity (Cat.colourPort ws sc false), ?_, ?_, fun bp hbp => ?_⟩
  · simp [crossShapeE, srcLs, runSrc, lettersAt, hcp]
  · simp [crossShapeE, leavesFrom]
  · simp only [leafPorts, List.mem_singleton] at hbp
    subst hbp
    exact portOccs_leaf_plus (Cat.colourLetter_mem sc false) hQ false

omit hQ in
/-- A letter of the first arm of a composite whose first arm has no occurrence carries none. -/
theorem blockless_dead_left {f g : CExpr P.R.signature} {o : ℕ} (hf : ∀ B, ¬ OccAtO Cat ws f o Q B) {x : ℕ × ℕ}
    (hx : o ≤ x.1 ∧ x.1 < o + leafCount f) : Blockless Cat ws (.comp f g) o Q x := by
  intro B p hB _ hBx
  have hl : B.leaf = x.1 := by rw [← hBx]; rfl
  rcases hB.of_comp with h | h
  · exact hf B h
  · have := (occ_leaf_range h).1; omega

omit hQ in
theorem oneSrcDead_lift {e c : CExpr P.R.signature} {o o' : ℕ} (h : OneSrcDead Cat ws e o' Q)
    (hl : ∀ x ∈ leavesFrom e o', x ∈ leavesFrom c o) {y : ℕ × ℕ} (hy : y ∈ srcLs (Cat.plusProgram ws) e o') :
    Blockless Cat ws c o Q y := by
  obtain ⟨x, d, hx, hxd, hxp⟩ := h
  rw [hx, List.mem_singleton] at hy
  subst hy
  exact blockless_of_leaf (hl _ hxd) hxp

/-- **A listed readout with absorbed crossings carries the occurrences**, and its source is one letter carrying
none. -/
theorem blocks_readoutMap (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (e : CExpr P.R.signature), Cat.readoutMap ws (Cat.legTag ws) i s k d p j = some e →
      MapReadoutOK Cat ws s k d p → ∀ o, GoodE Cat ws e o Q ∧ OneSrcDead Cat ws e o Q
  | 0, p, j, e, he, hok, o => by
    obtain ⟨-, hsome⟩ := hok
    obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.mp hsome
    simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt, hkk, Option.map_some,
      Option.some.injEq] at he
    subst he
    have hu : ∀ a ∈ [Cat.colourLetter s false], a ∈ Cat.letters := by simp [Cat.colourLetter_mem s false]
    have hv : ∀ a ∈ Cat.wl (Cat.readoutWire s k), a ∈ Cat.letters := Cat.wl_listed _
    exact ⟨goodE_dead (wrapOcc_dead hQ i j kk _ _ hu hv o),
      wrapOcc_src hQ i j kk _ (Cat.colourLetter_mem s false) _ o⟩
  | d + 1, p, j, e, he, hok, o => by
    obtain ⟨x, z, hxz, hx, hok'⟩ := hok
    simp only [PlusCatalogue.readoutMap, hxz, Option.bind_some, Option.map_eq_some_iff] at he
    obtain ⟨inner, hinner, rfl⟩ := he
    have ih := fun o' => blocks_readoutMap i s k d z j inner hinner hok' o'
    have hY : (Cat.flatAddr ws x, true).1 < Cat.n1 ws := flatAddr_lt_n1' hx
    exact ⟨goodE_crossShapeE hQ hY s inner o (ih (o + 16)).1 (ih (o + 16)).2,
      crossShapeE_src hQ (Cat.flatAddr ws x, true) s inner o⟩

mutual
/-- **The map of a detached tree carries the occurrences**, and its source is one letter carrying none. -/
theorem blocks_treeMap (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (e : CExpr P.R.signature) (j' : ℕ),
      Cat.treeMap ws (Cat.legTag ws) i s t j = some (e, j') → TreeOK Cat ws s t → ∀ o,
        GoodE Cat ws e o Q ∧ OneSrcDead Cat ws e o Q
  | .equality cs, j, e, j', h, hok, o => blocks_forestMap i s cs j e j' h hok o
  | .crossing _ p inv c, j, e, j', h, hok, o => by
    obtain ⟨hp, hok'⟩ := hok
    simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨cj, hcj, he, -⟩ := h
    subst he
    have ih := fun o' => blocks_treeMap i s c j cj.1 cj.2 hcj hok' o'
    cases inv
    · exact ⟨goodE_crossShapeE hQ (Y := (Cat.flatAddr ws p, true)) (flatAddr_lt_n1' hp) s cj.1 o
        (ih (o + 16)).1 (ih (o + 16)).2, crossShapeE_src hQ (Cat.flatAddr ws p, true) s cj.1 o⟩
    · exact ⟨goodE_crossShapeE hQ (Y := (Cat.flatAddr ws p, false)) (flatAddr_lt_n1' hp) s cj.1 o
        (ih (o + 16)).1 (ih (o + 16)).2, crossShapeE_src hQ (Cat.flatAddr ws p, false) s cj.1 o⟩
  | .readout _ k p d, j, e, j', h, hok, o => by
    simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e0, he0, he, -⟩ := h
    subst he
    exact blocks_readoutMap hQ i s k d p j e0 he0 hok o
  | .corner _, j, e, j', h, _, o => by simp [PlusCatalogue.treeMap] at h

/-- **The map of a forest of a detached tree carries the occurrences**, and its source is one letter carrying
none. -/
theorem blocks_forestMap (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (e : CExpr P.R.signature) (j' : ℕ),
      Cat.forestMap ws (Cat.legTag ws) i s cs j = some (e, j') → ForestOK Cat ws s cs → ∀ o,
        GoodE Cat ws e o Q ∧ OneSrcDead Cat ws e o Q
  | .nil, j, e, j', h, _, o => by simp [PlusCatalogue.forestMap] at h
  | .cons t .nil, j, e, j', h, hok, o => blocks_treeMap i s t j e j' h hok.1 o
  | .cons t (.cons t' r'), j, e, j', h, hok, o => by
    simp only [PlusCatalogue.forestMap, PlusCatalogue.occAt, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Prod.mk.injEq] at h
    obtain ⟨dup, ⟨kd, hkd, rfl⟩, tj, htj, rj, hrj, he, -⟩ := h
    subst he
    have hu : ∀ a ∈ [Cat.colourLetter s false], a ∈ Cat.letters := by simp [Cat.colourLetter_mem s false]
    have hv : ∀ a ∈ [Cat.colourLetter s false, Cat.colourLetter s false], a ∈ Cat.letters := by
      simp [Cat.colourLetter_mem s false]
    set D := Cat.wrapOcc ws (Cat.legTag ws i j) kd [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false]
    have hD := wrapOcc_dead hQ i j kd _ _ hu hv o
    have hR := blocks_forestMap i s (.cons t' r') tj.2 rj.1 rj.2 hrj hok.2 (o + leafCount D)
    have hT := blocks_treeMap i s t (j + 1) tj.1 tj.2 htj hok.1 (o + leafCount D + leafCount rj.1)
    refine ⟨GoodE.comp (goodE_dead hD) (hR.1.tensor hT.1) (ifaceOn_dead (fun x hx => ?_) (fun y hy => ?_)), ?_⟩
    · exact blockless_dead_left hD (tgtL_lt Cat ws D hx)
    · rw [srcLs_tensor, List.mem_append] at hy
      rcases hy with hy | hy
      · exact oneSrcDead_lift hR.2 (fun x hx => by
          simp only [leavesFrom, List.mem_append]; exact .inr (.inl hx)) hy
      · exact oneSrcDead_lift hT.2 (fun x hx => by
          simp only [leavesFrom, List.mem_append]; exact .inr (.inr hx)) hy
    · obtain ⟨x, d, hx, hxd, hxp⟩ := wrapOcc_src hQ i j kd _ (Cat.colourLetter_mem s false)
        [Cat.colourLetter s false, Cat.colourLetter s false] o
      exact ⟨x, d, hx, by simp only [leavesFrom, List.mem_append]; exact .inl hxd, hxp⟩
end

end SymPlGH.Paper.Section14Record
