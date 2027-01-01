module

public import SymPlGH.Paper.Section14RecordMoveM2DenotesFringes

/-!
# The readout leaves of the record after the contraction (Lemma 14.8)

Every readout leaf of a tree of the record after the contraction reads the string of its node
(`M2Run.next_readoutWords`):

* the readout leaves of the trees kept, moved or re-rooted are old readout leaves (`RTree.readoutLeaves_rerootIn_sub`),
  on the same nodes, and their names are the old ones or the old ones renamed to `yf`, which carry the same letters
  (`ltr_renameTo_m2d`);
* the one new readout leaf of the merged tree absorbs the crossing by the string `Y` of the moved interval into a
  readout leaf at the root of the tree of `x`: its names are the strip legs `ys` reversed, the names of that readout
  leaf and the old legs of the interval, and its node reads `Y^∨ Z Y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Readout leaves of the operations -/

theorem RForest.readoutLeaves_ofTrees_d : ∀ L : List RTree,
    (RForest.ofTrees L).readoutLeaves = L.flatMap RTree.readoutLeaves
  | [] => rfl
  | t :: L => by simp [RForest.ofTrees, RForest.readoutLeaves, RForest.readoutLeaves_ofTrees_d L]

theorem RForest.readoutLeaves_trees : ∀ cs : RForest, cs.trees.flatMap RTree.readoutLeaves = cs.readoutLeaves
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.readoutLeaves, RForest.readoutLeaves_trees rest]

theorem RForest.mem_readoutLeaves_of_trees {cs : RForest} {u : RTree} {o : ℕ × ℕ × ℕ × ℕ} (hu : u ∈ cs.trees)
    (ho : o ∈ u.readoutLeaves) : o ∈ cs.readoutLeaves := by
  rw [← RForest.readoutLeaves_trees]; exact List.mem_flatMap.mpr ⟨u, hu, ho⟩

theorem RTree.readoutLeaves_spliceOne (t : RTree) : t.spliceOne.flatMap RTree.readoutLeaves = t.readoutLeaves := by
  cases t with
  | equality cs => simp [RTree.spliceOne, RTree.readoutLeaves, RForest.readoutLeaves_trees]
  | _ => simp [RTree.spliceOne]

theorem RTree.readoutLeaves_collapse_m2d (L : List RTree) : (RTree.collapse L).readoutLeaves = L.flatMap RTree.readoutLeaves := by
  match L with
  | [] => rfl
  | [t] => simp [RTree.collapse]
  | t :: u :: ts => simp only [RTree.collapse, RTree.readoutLeaves, RForest.readoutLeaves_ofTrees_d]

mutual
theorem RTree.readoutLeaves_rerootIn_sub (b k : ℕ) : ∀ (t H : RTree), ∀ o ∈ (t.rerootIn b k H).readoutLeaves,
    o ∈ t.readoutLeaves ∨ o ∈ H.readoutLeaves
  | .equality cs, H, o, h => by
    rcases RForest.readoutLeaves_rerootIn_sub b k cs H [] o h with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · simp at h
  | .crossing key p inv c, H, o, h => by
    rcases RTree.readoutLeaves_rerootIn_sub b k c _ o h with h | h
    · exact Or.inl h
    · exact Or.inr h
  | .readout _ _ _ _, H, o, h => Or.inr h
  | .corner _, H, o, h => Or.inr h

theorem RForest.readoutLeaves_rerootIn_sub (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    ∀ o ∈ (RForest.rerootIn b k cs H pre).readoutLeaves,
    o ∈ cs.readoutLeaves ∨ o ∈ H.readoutLeaves ∨ o ∈ pre.flatMap RTree.readoutLeaves
  | .nil, H, pre, o, h => Or.inr (Or.inl h)
  | .cons t rest, H, pre, o, h => by
    simp only [RForest.rerootIn] at h
    split at h
    · rcases RTree.readoutLeaves_rerootIn_sub b k t _ o h with h' | h'
      · left
        simp only [RForest.readoutLeaves, List.mem_append]
        exact Or.inl h'
      · simp only [RTree.readoutLeaves, RForest.readoutLeaves_ofTrees_d, List.mem_flatMap, List.mem_append,
          List.mem_cons, List.mem_reverse] at h'
        obtain ⟨u, hu, ho⟩ := h'
        rcases hu with hu | rfl | hu
        · left
          simp only [RForest.readoutLeaves, List.mem_append]
          exact Or.inr (RForest.mem_readoutLeaves_of_trees hu ho)
        · exact Or.inr (Or.inl ho)
        · exact Or.inr (Or.inr (List.mem_flatMap.mpr ⟨u, hu, ho⟩))
    · rcases RForest.readoutLeaves_rerootIn_sub b k rest H (t :: pre) o h with h' | h' | h'
      · left
        simp only [RForest.readoutLeaves, List.mem_append]
        exact Or.inr h'
      · exact Or.inr (Or.inl h')
      · simp only [List.flatMap_cons, List.mem_append] at h'
        rcases h' with h' | h'
        · left
          simp only [RForest.readoutLeaves, List.mem_append]
          exact Or.inl h'
        · exact Or.inr (Or.inr h')
end

mutual
theorem RTree.readoutLeaves_spec_m2d {b : ℕ} : ∀ t : RTree, t.NodesBelow b →
    ∀ o ∈ t.readoutLeaves, o.1 ∈ t.keys ∧ o.2.2.1 < b
  | .equality cs, h, o, ho => RForest.readoutLeaves_spec_m2d cs h o ho
  | .crossing key p _ c, h, o, ho => by
    obtain ⟨h₁, h₂⟩ := RTree.readoutLeaves_spec_m2d c h.2 o ho
    exact ⟨List.mem_cons_of_mem _ h₁, h₂⟩
  | .readout key k p dd, h, o, ho => by
    simp only [RTree.readoutLeaves, List.mem_singleton] at ho
    subst ho
    exact ⟨by simp [RTree.keys], h⟩
  | .corner _, _, o, ho => by simp [RTree.readoutLeaves] at ho

theorem RForest.readoutLeaves_spec_m2d {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b →
    ∀ o ∈ cs.readoutLeaves, o.1 ∈ cs.keys ∧ o.2.2.1 < b
  | .nil, _, o, ho => by simp [RForest.readoutLeaves] at ho
  | .cons t rest, h, o, ho => by
    simp only [RForest.readoutLeaves, List.mem_append] at ho
    rcases ho with ho | ho
    · obtain ⟨h₁, h₂⟩ := RTree.readoutLeaves_spec_m2d t h.1 o ho
      exact ⟨List.mem_append_left _ h₁, h₂⟩
    · obtain ⟨h₁, h₂⟩ := RForest.readoutLeaves_spec_m2d rest h.2 o ho
      exact ⟨List.mem_append_right _ h₁, h₂⟩
end

/-! ## Letters of renamed legs -/

/-- **A renamed leg carries the letter of the leg**, when the old and the new legs carry the same letters. -/
theorem ltr_renameTo_m2d {ltr : ℕ → Letter} : ∀ {y y' : List ℕ}, y.map ltr = y'.map ltr → ∀ n, ltr (renameTo y y' n) = ltr n
  | [], y', _, n => by simp [renameTo]
  | a :: y, [], h, _ => by simp at h
  | a :: y, b :: y', h, n => by
    simp only [List.map_cons, List.cons.injEq] at h
    unfold renameTo
    simp only [List.zip_cons_cons, List.lookup_cons]
    by_cases e : n = a
    · subst e; simp [h.1]
    · have : (n == a) = false := by simpa using e
      rw [this]
      exact ltr_renameTo_m2d h.2 n

theorem RTree.norm_vertexNormal {t : RTree} (h : t.VertexNormal) (s : WordProgram × ℕ) : t.norm s = (t, s, []) := by
  rcases h with h | h
  · exact RTree.norm_of_normal t s h
  · subst h; simp [RTree.norm, RForest.norm, RTree.collapse]

theorem RTree.readoutLeaves_crossOn (key p : ℕ) (inv : Bool) (t : RTree) (s : WordProgram × ℕ) :
    ∀ o ∈ (RTree.crossOn key p inv t s).1.readoutLeaves, o ∈ t.readoutLeaves ∨
      ∃ kr k z dd, t = .readout kr k z dd ∧ o = (s.2, k, s.1.length + 2, dd + 1) := by
  intro o ho
  match t with
  | .equality .nil => simp [RTree.crossOn, RTree.readoutLeaves, RForest.readoutLeaves] at ho
  | .equality (.cons u rest) => exact Or.inl (by simpa [RTree.crossOn, RTree.readoutLeaves] using ho)
  | .corner c => simp [RTree.crossOn, RTree.readoutLeaves] at ho
  | .crossing k₂ p₂ inv₂ c₂ => exact Or.inl (by simpa [RTree.crossOn, RTree.readoutLeaves] using ho)
  | .readout kr k z dd =>
    right
    simp only [RTree.crossOn, RTree.readoutLeaves, List.mem_singleton] at ho
    exact ⟨kr, k, z, dd, rfl, ho⟩

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r r' : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- The re-rooted tree of the first neighbour is in normal form or a leg that ends nowhere. -/
theorem M2Run.tx_vertexNormal (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) :
    (r.rerootAt r.keyBound (r.graph.m2ra (r.m2z d))).VertexNormal := by
  obtain ⟨hx, -, -⟩ := R.record_facts hu
  have hvn := hI.normal.1 _ (treeAt_mem_d hx)
  unfold Record.rerootAt
  split
  · exact hvn
  · rename_i hne
    have hk := R.corner_in_ra hu hne
    rcases hvn with hn | hn
    · exact Or.inl (RTree.normal_rerootIn_corner _ _ _ _ hn hk)
    · rw [hn] at hk; simp [RTree.cornerNames, RForest.cornerNames] at hk

/-- The re-rooted tree of the second neighbour is in normal form or a leg that ends nowhere. -/
theorem M2Run.tx'_vertexNormal (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) :
    (r.rerootAt r.keyBound (r.graph.R (r.graph.L (r.m2z d)))).VertexNormal := by
  obtain ⟨-, hx', -⟩ := R.record_facts hu
  have hvn := hI.normal.1 _ (treeAt_mem_d hx')
  unfold Record.rerootAt
  split
  · exact hvn
  · rename_i hne
    have hk := R.corner_in_rc hu hne
    rcases hvn with hn | hn
    · exact Or.inl (RTree.normal_rerootIn_corner _ _ _ _ hn hk)
    · rw [hn] at hk; simp [RTree.cornerNames, RForest.cornerNames] at hk

/-- The readout leaves of a re-rooted tree are readout leaves of the tree at the dart. -/
theorem rerootAt_readoutLeaves (r : Record) (B j : ℕ) :
    ∀ o ∈ (r.rerootAt B j).readoutLeaves, o ∈ (r.treeAt j).2.readoutLeaves := by
  intro o ho
  unfold Record.rerootAt at ho
  split at ho
  · exact ho
  · rcases RTree.readoutLeaves_rerootIn_sub _ _ _ _ o ho with h | h
    · exact h
    · simp [RTree.readoutLeaves] at h

/-- **The readout leaves of the merged tree**: those of the trees of the two neighbours, or, when the tree of `x` is
a readout leaf and there is a string, the readout leaf absorbing the crossing by it. -/
theorem M2Run.nf_readoutLeaves (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁) :
    ∀ o ∈ (r₁.m2dNf d).1.readoutLeaves,
      o ∈ (r₁.treeAt (r₁.graph.m2ra (r₁.m2z d))).2.readoutLeaves ∨
      o ∈ (r₁.treeAt (r₁.graph.R (r₁.graph.L (r₁.m2z d)))).2.readoutLeaves ∨
      ∃ kr k z dd, r₁.m2dPs d ≠ [] ∧ r₁.rerootAt r₁.keyBound (r₁.graph.m2ra (r₁.m2z d)) = .readout kr k z dd ∧
        o = (2 * r₁.keyBound + 1, k, (r₁.m2dWy d).1.length + 2, dd + 1) ∧
        (r₁.m2dNf d).2.1.1 = (r₁.m2dWy d).1 ++ absorbNodes (r₁.m2dWy d).1 (r₁.m2dWy d).2 z false ∧
        (r₁.m2dNf d).2.2 = [.absorb (2 * r₁.keyBound + 1) (2 * r₁.keyBound) kr
          (crossWord (r₁.m2dWy d).1 (r₁.m2dWy d).2 false).length ((r₁.m2dWy d).1.word z).length
          ((r₁.m2dWy d).1.length + 2)] := by
  have hvn := R.tx_vertexNormal hu hI
  have hvn' := R.tx'_vertexNormal hu hI
  rw [← hA.m2z d, ← hA.graph, ← hA.keyBound, ← hA.rerootAt] at hvn hvn'
  have htx := RTree.norm_vertexNormal hvn
  have htx' := RTree.norm_vertexNormal hvn'
  intro o ho
  have hra := rerootAt_readoutLeaves r₁ r₁.keyBound (r₁.graph.m2ra (r₁.m2z d))
  have hrc := rerootAt_readoutLeaves r₁ r₁.keyBound (r₁.graph.R (r₁.graph.L (r₁.m2z d)))
  unfold Record.m2dNf Record.m2dMerge m2Merge at *
  split at ho
  · rename_i hp
    simp only [RTree.norm, RForest.norm, htx, htx', List.append_nil] at ho
    rw [RTree.readoutLeaves_collapse_m2d, List.flatMap_append, List.mem_append, RTree.readoutLeaves_spliceOne,
      RTree.readoutLeaves_spliceOne] at ho
    rcases ho with ho | ho
    · exact Or.inl (hra o ho)
    · exact Or.inr (Or.inl (hrc o ho))
  · rename_i hp
    simp only [m2Raw, RTree.norm, RForest.norm, htx, htx', List.append_nil, List.nil_append] at ho ⊢
    rw [RTree.readoutLeaves_collapse_m2d, List.flatMap_append, List.mem_append, RTree.readoutLeaves_spliceOne,
      RTree.readoutLeaves_spliceOne] at ho
    rcases ho with ho | ho
    · rcases RTree.readoutLeaves_crossOn _ _ _ _ _ o ho with ho | ⟨kr, k, z, dd, e, rfl⟩
      · exact Or.inl (hra o ho)
      · right; right
        refine ⟨kr, k, z, dd, hp, e, rfl, ?_, ?_⟩
        · simp only [if_neg hp, m2Raw, RTree.norm, RForest.norm, htx', e, RTree.crossOn, List.append_nil,
            List.nil_append]
        · simp only [if_neg hp, m2Raw, RTree.norm, RForest.norm, htx', e, RTree.crossOn, List.append_nil,
            List.nil_append]
    · exact Or.inr (Or.inl (hrc o ho))

/-- **The old legs of the moved interval carry the letters of the renamed legs.** -/
theorem M2Run.oldLegs_letters (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) :
    (r.m2OldLegs nm d).map st.ltr = intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) ∧
      R.yf.map st.ltr = intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) := by
  obtain ⟨u, hu₁, hF, hM, hroot⟩ := R.z_tree hu
  obtain ⟨-, -, hz'⟩ := R.record_facts hu
  have hzr : (r.treeAt (r.m2z d)).2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem (treeAt_mem_d hz'))
  refine ⟨?_, R.fresh.letters_f⟩
  rw [m2OldLegs_eq_intervalLegs (K := K) R.e R.hR R.hL R.hFr hI.fit d R.hx u.tree hM.1.legs (hI.fit _ hzr), ← hF]
  rw [hF]
  have hok := hu.tree_ok u hu₁
  rw [hroot] at hok
  simp only [intervalLegs, intervalWord, List.flatMap_append, List.map_append, List.map_flatMap, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  have hfr : ∀ x, ((st.fringes x).flatMap fun f => f.2.legs.map st.ltr) =
      (st.fringes x).flatMap fun f => f.2.word (Kt.strand f.1) := fun x =>
    List.flatMap_congr fun f hf => ((hu.fringe_ok x f hf).2.2.1).symm
  rw [hfr, hfr, hok.2.1]
  rfl

/-- The string of pieces below a program is read alike in a longer program. -/
theorem piecesWord_append_d (ws more : WordProgram) (ps : List (ℕ × Bool)) (hb : ∀ x ∈ ps, x.1 < ws.length) :
    piecesWord (ws ++ more) ps = piecesWord ws ps := by
  unfold piecesWord
  refine List.flatMap_congr fun x hx => ?_
  simp only [pieceWord, crossWord, WordProgram.word_append _ _ (hb x hx)]

/-- The pieces of the moved interval lie on the program. -/
theorem m2dPs_below_d {K : RecordKit} {r : Record} {d : ℕ} (hI : RunInvCore K r)
    (hz : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2z d) = true) : ∀ x ∈ r.m2dPs d, x.1 < r.program.length := by
  intro x hx
  simp only [Record.m2dPs, intervalPieces, List.mem_flatMap] at hx
  obtain ⟨t, ht, hx⟩ := hx
  exact RTree.pieces_below_d t.2 (hI.treesBelow _ (interval_mem_d hz ht)) x hx

/-- **Every readout leaf of a tree of the record after the contraction reads the string of its node.** -/
theorem M2Run.next_readoutWords (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h : m2Core r₁ d = some r') :
    ∀ t ∈ r'.rtrees, ∀ o ∈ t.readoutLeaves,
      (names (r₁.m2Naming nm d R.yf R.ys) o.1 readSide 0 (r'.program.word o.2.2.1).length).map st.ltr =
        r'.program.word o.2.2.1 := by
  obtain ⟨hx₀, hx₀', hz₀⟩ := R.record_facts hu
  obtain ⟨hx, hx', hz'⟩ := hA.vertex_facts d hx₀ hx₀' hz₀
  obtain ⟨more₀, hm₀⟩ := hA.program
  -- the readout leaves of the trees read the strings of their nodes, in the program of `r₁`
  have hro₁ : ∀ t ∈ r₁.rtrees, ∀ o ∈ t.readoutLeaves,
      (names nm o.1 readSide 0 (r₁.program.word o.2.2.1).length).map st.ltr = r₁.program.word o.2.2.1 := by
    intro t ht o ho
    rw [hA.rtrees] at ht
    obtain ⟨-, hb⟩ := RTree.readoutLeaves_spec_m2d t (hI.treesBelow t ht) o ho
    rw [hm₀, WordProgram.word_append _ _ hb]
    exact hD.readoutWords t ht o ho
  have hOL₁ : (r₁.m2OldLegs nm d).map st.ltr = intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) := by
    rw [hA.m2OldLegs hI.toCore nm d hz₀]; exact (R.oldLegs_letters hD hu hI).1
  obtain ⟨more, hm⟩ := m2Core_program_ext hI₁ h hx hx' hz' Kt
  have hOL := hOL₁
  have hyf := (R.oldLegs_letters hD hu hI).2
  have hOy : (r₁.m2OldLegs nm d).map st.ltr = R.yf.map st.ltr := hOL.trans hyf.symm
  -- the base naming keeps the letters below the bound
  have hLb : ∀ κ < r₁.keyBound, ∀ s i, st.ltr (m2BaseNaming nm r₁.keyBound (r₁.m2IK d) (r₁.m2OldLegs nm d) R.yf R.ys κ s i)
      = st.ltr (nm κ s i) := by
    intro κ hκ s i
    by_cases hI' : κ ∈ r₁.m2IK d
    · rw [m2BaseNaming_interval nm _ _ _ _ _ (by omega) hI']; exact ltr_renameTo_m2d hOy _
    · rw [m2BaseNaming_lt nm _ _ _ _ hκ hI']
  have hL : ∀ κ < r₁.keyBound, ∀ s i, st.ltr (r₁.m2Naming nm d R.yf R.ys κ s i) = st.ltr (nm κ s i) := by
    intro κ hκ s i
    rw [m2Naming_low hI₁ hx hx' hz' Kt nm R.yf R.ys (by omega)]
    exact hLb κ hκ s i
  have hnames : ∀ (nm₁ nm₂ : Naming) κ, (∀ s i, st.ltr (nm₁ κ s i) = st.ltr (nm₂ κ s i)) → ∀ n,
      (names nm₁ κ readSide 0 n).map st.ltr = (names nm₂ κ readSide 0 n).map st.ltr := by
    intro nm₁ nm₂ κ hκ n
    simp only [names, List.map_map]
    exact List.map_congr_left fun i _ => hκ _ _
  -- an old readout leaf
  have hold : ∀ t ∈ r₁.rtrees, ∀ o ∈ t.readoutLeaves,
      (names (r₁.m2Naming nm d R.yf R.ys) o.1 readSide 0 (r'.program.word o.2.2.1).length).map st.ltr =
        r'.program.word o.2.2.1 := by
    intro t ht o ho
    obtain ⟨hk, hb⟩ := RTree.readoutLeaves_spec_m2d t (hI₁.treesBelow t ht) o ho
    rw [hm, WordProgram.word_append _ _ hb, hnames _ _ _ (hL _ (lt_keyBound_d r₁ ht hk)) _]
    exact hro₁ t ht o ho
  intro t ht o ho
  simp only [Record.rtrees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨w, hw, rfl⟩ | ⟨s, hs, g, hg, rfl⟩
  · rw [m2Core_vertexTrees_d h, List.mem_cons] at hw
    rcases hw with rfl | hw
    · -- the merged tree
      simp only at ho
      rcases R.nf_readoutLeaves hu hI hA o ho with ho' | ho' | ⟨kr, k, z, dd, hp, htx, rfl, hprog, hsteps⟩
      · exact hold _ (List.mem_append_left _ (List.mem_map_of_mem (treeAt_mem_d hx))) o ho'
      · exact hold _ (List.mem_append_left _ (List.mem_map_of_mem (treeAt_mem_d hx'))) o ho'
      · -- the absorbed readout leaf
        have hkr : (kr, k, z, dd) ∈ (r₁.treeAt (r₁.graph.m2ra (r₁.m2z d))).2.readoutLeaves :=
          rerootAt_readoutLeaves r₁ _ _ _ (by rw [htx]; simp [RTree.readoutLeaves])
        have htr : (r₁.treeAt (r₁.graph.m2ra (r₁.m2z d))).2 ∈ r₁.rtrees :=
          List.mem_append_left _ (List.mem_map_of_mem (treeAt_mem_d hx))
        obtain ⟨hkk, hzb⟩ := RTree.readoutLeaves_spec_m2d _ (hI₁.treesBelow _ htr) _ hkr
        have hrz := hro₁ _ htr _ hkr
        simp only at hkk hzb hrz
        obtain ⟨⟨m₁, hm₁⟩, -, hwy⟩ := m2dWrite_facts (d := d) hI₁ hz'
        obtain ⟨hY, hYw⟩ := hwy hp
        have hzl : z < (r₁.m2dWy d).1.length := by rw [hm₁, List.length_append]; omega
        have hwz : (r₁.m2dWy d).1.word z = r₁.program.word z := by rw [hm₁, WordProgram.word_append _ _ hzb]
        have hYI : (r₁.m2dWy d).1.word (r₁.m2dWy d).2 = intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) := by
          have hp₀ : r.m2dPs d ≠ [] := by
            have e : r₁.m2dPs d = r.m2dPs d := by unfold Record.m2dPs; rw [hA.m2Interval, hA.m2z]
            rwa [e] at hp
          have hIW := R.intervalWord_eq hD hu hI hp₀
          obtain ⟨-, -, hwy₀⟩ := m2dWrite_facts (d := d) hI.toCore hz₀
          have e₀ : (m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).1.word
              (m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).2 = piecesWord r.program (r.m2dPs d) :=
            (hwy₀ hp₀).2
          rw [hIW, e₀, hYw, hm₀]
          unfold Record.m2dPs
          rw [hA.m2Interval, hA.m2z]
          exact piecesWord_append_d _ _ _ fun x hx => (m2dPs_below_d hI.toCore hz₀) x hx
        have hprog' : r'.program = (r₁.m2dWy d).1 ++ absorbNodes (r₁.m2dWy d).1 (r₁.m2dWy d).2 z false := by
          rw [m2Core_program_d h, hprog]
        simp only
        rw [hprog', word_absorbNodes _ _ _ _ hY hzl]
        have hnm : r₁.m2Naming nm d R.yf R.ys = (NormStep.absorb (2 * r₁.keyBound + 1) (2 * r₁.keyBound) kr
            (crossWord (r₁.m2dWy d).1 (r₁.m2dWy d).2 false).length ((r₁.m2dWy d).1.word z).length
            ((r₁.m2dWy d).1.length + 2)).naming
            (m2BaseNaming nm r₁.keyBound (r₁.m2IK d) (r₁.m2OldLegs nm d) R.yf R.ys) := by
          show normNaming (r₁.m2dNf d).2.2 _ = _
          rw [hsteps]; rfl
        rw [hnm]
        simp only [NormStep.naming]
        have hlen : (WordNode.dualWord (crossWord (r₁.m2dWy d).1 (r₁.m2dWy d).2 false) ++
            (r₁.m2dWy d).1.word z ++ crossWord (r₁.m2dWy d).1 (r₁.m2dWy d).2 false).length =
            (crossWord (r₁.m2dWy d).1 (r₁.m2dWy d).2 false).length + ((r₁.m2dWy d).1.word z).length +
              (crossWord (r₁.m2dWy d).1 (r₁.m2dWy d).2 false).length := by
          simp only [List.length_append, length_dualWord_m2d]
        rw [hlen, names_absorbNaming]
        have hcw : crossWord (r₁.m2dWy d).1 (r₁.m2dWy d).2 false = intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) := by
          rw [← hYI]; rfl
        have hys : R.ys.length = (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)).length := by
          have := congrArg List.length R.fresh.letters_s
          simpa using this
        have hol : (r₁.m2OldLegs nm d).length = (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)).length := by
          have := congrArg List.length hOL
          simpa using this
        have hN : names (m2BaseNaming nm r₁.keyBound (r₁.m2IK d) (r₁.m2OldLegs nm d) R.yf R.ys) (2 * r₁.keyBound)
            nearSide 0 (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)).length = R.ys.reverse := by
          rw [← hys]; exact names_m2BaseNaming_near nm _ _ _ _ _
        have hF : names (m2BaseNaming nm r₁.keyBound (r₁.m2IK d) (r₁.m2OldLegs nm d) R.yf R.ys) (2 * r₁.keyBound)
            farSide 0 (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)).length = r₁.m2OldLegs nm d := by
          rw [← hol]; exact names_m2BaseNaming_far nm _ _ _ _ _
        have hK : (names (m2BaseNaming nm r₁.keyBound (r₁.m2IK d) (r₁.m2OldLegs nm d) R.yf R.ys) kr readSide 0
            ((r₁.m2dWy d).1.word z).length).map st.ltr = (r₁.m2dWy d).1.word z := by
          rw [hnames _ nm kr (hLb kr (lt_keyBound_d r₁ htr hkk)), hwz]
          exact hrz
        have hls : R.ys.map st.ltr =
            (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)).map flipLetter := R.fresh.letters_s
        rw [hcw, List.map_append, List.map_append, hN, hF, hK, hOL, List.map_reverse, hls,
          dualWord_eq_map_flip]
    · -- a kept vertex tree
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      exact hold _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_mem_filter hw'))) o ho
  · rw [m2Core_stretches_d h] at hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    simp only [List.mem_append] at hg
    rcases hg with hg | hg
    · exact hold _ (stretch_mem_rtrees_d hg) o ho
    · split at hg
      · exact hold _ (interval_mem_d hz' hg) o ho
      · simp at hg

end SymPlGH.Paper.Section14Record
