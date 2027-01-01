module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapIStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsCupsSplit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsLeftForms
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBlock
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStretch

/-!
# The cups of the trees of the left side (Lemma 14.40)

The cups of the strings of the trees of the left side are placed on the first content one tree after the other, each
nested in the middle of those before it, with the crossing of the tree taken between the two faces across the
bigon. The record between two of these steps (`Record.LeftState`) holds: the first face reads the items moved so far,
then the new crossings and the rest of its old items; the second face reads its old items, the near sides of the new
crossings and the items of the shaded trees so far, then the items of the trees still to come; the first content is
the content after the cups so far, with its expansion; the keys, the nodes and the words of the items are as at the
start of the row away from the new crossings, and the nodes of the strings still to come are unused.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The keys `b, b + 1, …, b + n - 1`. -/
def leftKeysAt (b n : ℕ) : List ℕ := (List.range n).map (b + ·)

theorem leftKeysAt_succ (b n : ℕ) : leftKeysAt b (n + 1) = b :: leftKeysAt (b + 1) n := by
  unfold leftKeysAt
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]; omega

section Left

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

variable (Cat) in
/-- **The record while the cups of the trees of the left side are placed**: the trees `fs` are still to come, on the
program `ws` after the strings so far, `k` keys are taken, and the pieces `Prev` have their cups. -/
structure Record.LeftState (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen) (ta₁ : List Item)
    (x₀ : CExpr P.R.signature) (s : Record) (fs : List (Bool × RTree)) (ws : WordProgram) (k : ℕ)
    (Prev : List ℕ) (A₁ B₁ N₂ : List RItem) (CrD : List (ℕ × RTree)) : Prop where
  wf : Record.WrapFacts Cat K s
  shape : s = { r.sbRrE d ops with vertexTrees := s.vertexTrees, faces := s.faces }
  vtrees : s.vertexTrees = r.sbRrTrees d ++ CrD
  flen : s.faces.length = r.faces.length
  ext : ∃ more, s.program = (leftNodes ws fs).2 ++ more
  endProg : (leftNodes ws fs).2 = (r.sbParts d).sL.2
  wsExt : ∃ more, ws = r.program ++ more
  wsB : Backward ws
  noOcc : Record.NoOcc Cat K s ws.length (r.sbF d ops).program.length
  rd₁ : Record.faceReading (s.faces.getD (r.sbI₁ d) ([], [], 0)) = A₁ ++ B₁
  rd₂ : Record.faceReading (s.faces.getD (r.sbI₂ d) ([], [], 0)) =
    N₂ ++ (stretchItemsOf fs).map (relabel r.sbKeyBound (r.sbRrKeys d))
  con₁ : Record.faceContent s (r.sbI₁ d) =
    (Record.sbCupsP 0 (r.sbPr₂ d ops).program Prev 0 (r.sbPr₂ d ops)).contentOf 0
  con₂ : Record.faceContent s (r.sbI₂ d) = (r.sbPr₄ d ops).contentOf 1
  exp₁ : Record.ExpAt Cat K (r.sbF d ops) (Record.faceContent s (r.sbI₁ d))
    (Cat.chainE (r.sbF d ops).program x₀ (Cat.cupDatas (r.sbF d ops).program ([], ta₁) Prev Prev.length))
    ([] ++ fwdItems Prev ++ dualRevItems Prev ++ ta₁)
  slotsA : Cat.pLen s.program (Cat.ports s.program (fwdItems Prev)) = (Record.itemSlots Cat s A₁).length
  wordsA : itemsWord s.program (fwdItems Prev) = A₁.flatMap s.itemWord
  wordsB : itemsWord s.program (dualRevItems Prev ++ ta₁) = B₁.flatMap s.itemWord
  prevLt : ∀ q ∈ Prev, q < ws.length
  ta₁In : ∀ it ∈ ta₁, it.InProgram r.program
  pieces : Prev ++ leftPieces ws fs = r.sbLeftPieces d
  keysI : ∀ it ∈ s.allItems, it.key < 2 * r.sbKeyBound + 1 + k
  keysC : ∀ x ∈ Record.crossingItems s, x.1 < 2 * r.sbKeyBound + 1 + k
  keysR : ∀ x ∈ Record.readoutItems s, x.1 < 2 * r.sbKeyBound
  key : ∀ {κ q q' : ℕ}, ((κ, q) ∈ Record.crossingItems s ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s) →
    ((κ, q') ∈ Record.crossingItems s ∨ ∃ e, (κ, q', e) ∈ Record.readoutItems s) → q = q'
  crN : ∀ x ∈ Record.crossingItems s, x.2 < ws.length
  rdN : ∀ x ∈ Record.readoutItems s, x.2.1 < r.program.length
  crossOld : ∀ x ∈ Record.crossingItems (r.sbRr d ops), x ∈ Record.crossingItems s
  readEq : Record.readoutItems s = Record.readoutItems (r.sbRr d ops)
  sdOld : ∀ κ < 2 * r.sbKeyBound, ∀ c, Record.sideDual s κ c = Record.sideDual (r.sbRr d ops) κ c
  iwOld : ∀ it : RItem, it.key < 2 * r.sbKeyBound → s.itemWord it = (r.sbRr d ops).itemWord it
  fsSub : ∀ f ∈ fs, f ∈ r.sbJI d
  others : ∀ f, f ≠ r.sbI₁ d → f ≠ r.sbI₂ d →
    s.faces.getD f ([], [], 0) = (r.sbRrE d ops).faces.getD f ([], [], 0)
  darts₁ : (s.faces.getD (r.sbI₁ d) ([], [], 0)).1 = (r.faces.getD (r.sbI₁ d) ([], [], 0)).1
  darts₂ : (s.faces.getD (r.sbI₂ d) ([], [], 0)).1 = (r.faces.getD (r.sbI₂ d) ([], [], 0)).1

variable (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

theorem Record.LeftState.prog {ta₁ : List Item} {x₀ : CExpr P.R.signature} {s : Record}
    {fs : List (Bool × RTree)} {ws : WordProgram} {k : ℕ} {Prev : List ℕ} {A₁ B₁ N₂ : List RItem}
    {CrD : List (ℕ × RTree)} (st : Record.LeftState Cat r d ops ta₁ x₀ s fs ws k Prev A₁ B₁ N₂ CrD) :
    s.program = (r.sbF d ops).program := by
  rw [st.shape]; rfl

theorem Record.LeftState.exprs {ta₁ : List Item} {x₀ : CExpr P.R.signature} {s : Record}
    {fs : List (Bool × RTree)} {ws : WordProgram} {k : ℕ} {Prev : List ℕ} {A₁ B₁ N₂ : List RItem}
    {CrD : List (ℕ × RTree)} (st : Record.LeftState Cat r d ops ta₁ x₀ s fs ws k Prev A₁ B₁ N₂ CrD) :
    s.exprs = (r.sbF d ops).exprs := by
  rw [st.shape]; rfl

theorem Record.LeftState.stretches {ta₁ : List Item} {x₀ : CExpr P.R.signature} {s : Record}
    {fs : List (Bool × RTree)} {ws : WordProgram} {k : ℕ} {Prev : List ℕ} {A₁ B₁ N₂ : List RItem}
    {CrD : List (ℕ × RTree)} (st : Record.LeftState Cat r d ops ta₁ x₀ s fs ws k Prev A₁ B₁ N₂ CrD) :
    s.stretches = r.stretches := by
  rw [st.shape]; rfl

/-- **A shaded tree** has no string: its items stay in the second face. -/
theorem Record.LeftState.shaded {ta₁ : List Item} {x₀ : CExpr P.R.signature} {s : Record} {f : Bool × RTree}
    {fs : List (Bool × RTree)} {ws : WordProgram} {k : ℕ} {Prev : List ℕ} {A₁ B₁ N₂ : List RItem}
    {CrD : List (ℕ × RTree)} (st : Record.LeftState Cat r d ops ta₁ x₀ s (f :: fs) ws k Prev A₁ B₁ N₂ CrD)
    (hf : f.1 = true) :
    Record.LeftState Cat r d ops ta₁ x₀ s fs ws k Prev A₁ B₁
      (N₂ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))) CrD := by
  have hln : leftNodes ws (f :: fs) = leftNodes ws fs := by simp [leftNodes, hf]
  refine { st with
    ext := ?_, endProg := ?_, rd₂ := ?_, pieces := ?_,
    fsSub := fun g hg => st.fsSub g (List.mem_cons_of_mem _ hg) }
  · rw [← hln]; exact st.ext
  · rw [← hln]; exact st.endProg
  · rw [st.rd₂]; simp [stretchItemsOf, List.flatMap_cons]
  · rw [← leftPieces_cons_shaded ws f fs hf]; exact st.pieces

/-- **A tree of the left side without a string** takes its key and changes nothing else. -/
theorem Record.LeftState.empty {ta₁ : List Item} {x₀ : CExpr P.R.signature} {s : Record} {f : Bool × RTree}
    {fs : List (Bool × RTree)} {ws : WordProgram} {k : ℕ} {Prev : List ℕ} {A₁ B₁ N₂ : List RItem}
    {CrD : List (ℕ × RTree)} (st : Record.LeftState Cat r d ops ta₁ x₀ s (f :: fs) ws k Prev A₁ B₁ N₂ CrD)
    (hf : f.1 = false) (hnone : (pushAll ws f.2.contour).1 = none) :
    Record.LeftState Cat r d ops ta₁ x₀ s fs ws (k + 1) Prev A₁ B₁ N₂ CrD := by
  have hc : f.2.contour = [] := pushAll_none_iff ws _ hnone
  have hri : f.2.ritems = [] := by
    have h1 := RTree.zitems_fst f.2
    have h2 := RTree.zitems_snd f.2
    rw [hc] at h2
    have : f.2.zitems = [] := List.map_eq_nil_iff.mp h2
    rw [this] at h1; exact h1.symm
  have hws : (pushAll ws f.2.contour).2 = ws := by rw [hc]; rfl
  have hln : leftNodes ws (f :: fs) = ((stringNode ws f.2.contour).1 :: (leftNodes ws fs).1,
      (leftNodes ws fs).2) := by
    simp only [leftNodes, hf, Bool.false_eq_true, ↓reduceIte]
    rw [show stringNode ws f.2.contour = pushAll ws f.2.contour from rfl, hws]
  refine { st with
    ext := ?_, endProg := ?_, rd₂ := ?_, pieces := ?_,
    fsSub := fun g hg => st.fsSub g (List.mem_cons_of_mem _ hg),
    keysI := fun it hit => by have := st.keysI it hit; omega,
    keysC := fun x hx => by have := st.keysC x hx; omega }
  · obtain ⟨m, hm⟩ := st.ext; rw [hln] at hm; exact ⟨m, hm⟩
  · have e := st.endProg; rw [hln] at e; exact e
  · rw [st.rd₂]; simp [stretchItemsOf, List.flatMap_cons, hri]
  · rw [← st.pieces, leftPieces_cons_left ws f fs hf, hws, hc]; simp [pushAllPieces]

/-- **The cup of a tree of the left side** with a string: the cups of its pieces nested in the middle of those so
far, with its crossing taken between the faces, keep the runs of the diagram and the record between two steps. -/
theorem Record.LeftState.cup (hI : RunInv K r) (h : SBShape r d) (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hF : Cat.FlatCat) (hK : K.DetachedLocal) (hRF : RunInv K (r.sbF d ops))
    (hWL : Cat.WordsListed (r.sbF d ops).program) (hOW : Cat.OldWords (r.sbF d ops).program)
    {ta₁ : List Item} {x₀ : CExpr P.R.signature} {s : Record} {f : Bool × RTree}
    {fs : List (Bool × RTree)} {ws : WordProgram} {k : ℕ} {Prev : List ℕ} {A₁ B₁ N₂ : List RItem}
    {CrD : List (ℕ × RTree)} (st : Record.LeftState Cat r d ops ta₁ x₀ s (f :: fs) ws k Prev A₁ B₁ N₂ CrD)
    (hf : f.1 = false) {Y : ℕ} (hY : (pushAll ws f.2.contour).1 = some Y) :
    ∃ s₃ : Record, Record.RunLink Cat K s s₃ ∧
      Record.LeftState Cat r d ops ta₁ x₀ s₃ fs (pushAll ws f.2.contour).2 (k + 1)
        (Prev ++ pushAllPieces ws f.2.contour) (A₁ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)))
        (⟨(2 * r.sbKeyBound + 1 + k), some false, Y⟩ :: B₁) (N₂ ++ [⟨(2 * r.sbKeyBound + 1 + k), some true, Y⟩])
        (CrD ++ [(0, .crossing (2 * r.sbKeyBound + 1 + k) Y false (.equality .nil))]) := by
  have hRI := Record.sbRr_rerootItems hI h ops
  have hp := st.prog
  have he := st.exprs
  have hst := st.stretches
  have hBs : Backward s.program := st.wf.backward
  have hWLs : Cat.WordsListed s.program := hp ▸ hWL
  have hOWs : Cat.OldWords s.program := hp ▸ hOW
  set c := f.2.contour with hcdef
  -- the tree
  have hfJI := st.fsSub f List.mem_cons_self
  have hft : f.2 ∈ r.trees := by
    rcases List.mem_append.mp hfJI with h' | h'
    · exact r.mem_trees_lookup _ f h'
    · exact r.mem_trees_lookup _ f h'
  have hndt : f.2.keys.Nodup := (List.nodup_flatMap.mp hI.keysNodup).1 _ hft
  obtain ⟨mws, hmws⟩ := st.wsExt
  have hwsR : r.program.length ≤ ws.length := by rw [hmws, List.length_append]; omega
  have hlb : ∀ x ∈ c, x.1 < ws.length := fun x hx => by
    have := RTree.contour_below f.2 (Record.fine_tree hI hft).1 x hx
    omega
  -- the program
  have hln : leftNodes ws (f :: fs) = ((pushAll ws c).1 :: (leftNodes (pushAll ws c).2 fs).1,
      (leftNodes (pushAll ws c).2 fs).2) := by
    simp only [leftNodes, hf, Bool.false_eq_true, ↓reduceIte]; rfl
  obtain ⟨more, hmore⟩ := st.ext
  rw [hln] at hmore
  obtain ⟨m₂, hm₂⟩ := leftNodes_prefix (pushAll ws c).2 fs
  have hext : ∃ more, s.program = (pushAll ws c).2 ++ more := ⟨m₂ ++ more, by rw [hmore, hm₂, List.append_assoc]⟩
  obtain ⟨⟨mw, hmw⟩, hBw', hacc, hwY, -⟩ := pushAll_spec st.wsB c hlb
  have hlohi : ws.length ≤ (pushAll ws c).2.length := by rw [hmw, List.length_append]; omega
  have hsl : (pushAll ws c).2.length ≤ s.program.length := by
    obtain ⟨m, hm⟩ := hext; rw [hm, List.length_append]; omega
  obtain ⟨C, off, I⟩ := pushAll_strInv hF hBs st.wsB c hlb hext Y hY
  obtain ⟨-, hspec⟩ := pushAllPieces_spec st.wsB c hlb
  -- the items of the tree with the entries of its contour
  have hkB : ∀ κ, κ < r.sbKeyBound → rerootKey r.sbKeyBound (r.sbRrKeys d) κ < 2 * r.sbKeyBound := by
    intro κ hκ; unfold rerootKey; split <;> omega
  have hz : ∀ z ∈ f.2.zitems, z.1.node = z.2.1 ∧ z.1.key < r.sbKeyBound ∧
      Record.sideDual s ((relabel r.sbKeyBound (r.sbRrKeys d)) z.1).key ((relabel r.sbKeyBound (r.sbRrKeys d)) z.1).sideCode = z.2.2 ∧
      (∀ b, z.1.side = some b → (z.1.key, z.1.node) ∈ Record.crossingItems r) ∧
      (z.1.side = none → ∃ e, (z.1.key, z.1.node, e) ∈ Record.readoutItems r) ∧
      s.itemWord ((relabel r.sbKeyBound (r.sbRrKeys d)) z.1) = crossWord s.program z.2.1 z.2.2 := by
    intro z hzf
    obtain ⟨hnode, -⟩ := RTree.zitems_inv f.2 hndt z hzf
    have hsd : Record.sideDual r z.1.key z.1.sideCode = z.2.2 := Record.sideDual_zitems hI.keysNodup hft hzf
    have hritem : z.1 ∈ f.2.ritems := by rw [← RTree.zitems_fst]; exact List.mem_map_of_mem hzf
    obtain ⟨k₁, k₂⟩ := RTree.ritems_kn f.2 z.1 hritem
    have hc' : ∀ b, z.1.side = some b → (z.1.key, z.1.node) ∈ Record.crossingItems r :=
      fun b hb => List.mem_flatMap.mpr ⟨f.2, hft, k₁ b hb⟩
    have hr' : z.1.side = none → ∃ e, (z.1.key, z.1.node, e) ∈ Record.readoutItems r := fun hb => by
      obtain ⟨e, he'⟩ := k₂ hb; exact ⟨e, List.mem_flatMap.mpr ⟨f.2, hft, he'⟩⟩
    have hkey' : z.1.key < r.sbKeyBound := by
      cases hs : z.1.side with
      | none => obtain ⟨e, he'⟩ := hr' hs; exact hRI.readKeys _ he'
      | some b => exact hRI.crossKeys _ (hc' b hs)
    have hk2 : ((relabel r.sbKeyBound (r.sbRrKeys d)) z.1).key < 2 * r.sbKeyBound := by rw [relabel_key_eq]; exact hkB _ hkey'
    have hall : z.1 ∈ r.allItems := Record.sbJI_items_mem hI hFS hR.1 hR.2 z.1
      (List.mem_flatMap.mpr ⟨f, hfJI, hritem⟩)
    have hzl : z.2.1 < r.program.length := by rw [← hnode]; exact Record.item_node_lt hI hall
    refine ⟨hnode, hkey', ?_, hc', hr', ?_⟩
    · rw [st.sdOld _ hk2, relabel_key_eq, sideCode_relabel, hRI.sideDual hkey']
      exact hsd
    · obtain ⟨mR, hmR⟩ : ∃ m, s.program = r.program ++ m := by
        obtain ⟨m, hm⟩ := hext; exact ⟨mws ++ mw ++ m, by rw [hm, hmw, hmws]; simp⟩
      rw [st.iwOld _ hk2, Record.sbRr_itemWord hI h ops hall, Record.zitems_itemWord hI.keysNodup hft z hzf]
      unfold crossWord
      rw [hmR, word_prefix _ _ _ hzl]
  -- the lengths of the programs
  obtain ⟨-, -, -, -, hn₀, -, -, -, hn₂, hF₂₀, -, hfl₂, -, -, -, -, -, -, -, -, -, -, E₂, E₃, -⟩ :=
    Record.sbPipe_stages (Cat := Cat) ops hI hfs hFS
  obtain ⟨hn₀', -⟩ : (∀ h ∈ (r.sbScratch d).forms, h.node < (r.sbScratch d).exprs.length) ∧ True :=
    ⟨(Record.sbPipe_stages (Cat := Cat) ops hI hfs hFS).1, trivial⟩
  have l₁ : (r.sbScratch d).program.length ≤ (r.sbPr₁ d ops).program.length :=
    (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 ((r.sbRot₁ d).map r.itemOf) hn₀').ext.programLength_le
  have l₂ : (r.sbPr₁ d ops).program.length ≤ (r.sbPr₂ d ops).program.length :=
    (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 1 ((r.sbRot₂ d).map r.itemOf) hn₀).ext.programLength_le
  have l₀ : (r.sbParts d).sL.2.length ≤ (r.sbScratch d).program.length := by
    show _ ≤ (r.sb d).program.length
    obtain ⟨mL, hmL⟩ := Record.sb_program_grow_sLL hI d
    obtain ⟨-, -, -, ⟨mI, hmI⟩⟩ := Record.sb_sLL_spec hI d
    rw [hmL, hmI, List.length_append, List.length_append]; omega
  have hwL : (pushAll ws c).2.length ≤ (r.sbParts d).sL.2.length := by
    have e := st.endProg; rw [hln] at e; rw [← e, hm₂, List.length_append]; omega
  obtain ⟨m₂F, hm₂F⟩ := E₂.program
  have hW : ∀ q, q < (pushAll ws c).2.length → (r.sbF d ops).program.word q = (r.sbPr₂ d ops).program.word q ∧
      q < (r.sbF d ops).program.length ∧ (r.sbPr₂ d ops).program.word q ≠ [] := by
    intro q hq
    have hq₂ : q < (r.sbPr₂ d ops).program.length := by omega
    have hwe : (r.sbF d ops).program.word q = (r.sbPr₂ d ops).program.word q := by
      rw [hm₂F]; exact word_prefix _ _ _ hq₂
    have hqF : q < (r.sbF d ops).program.length := by rw [hm₂F, List.length_append]; omega
    exact ⟨hwe, hqF, hwe ▸ hRF.wordsNonempty q hqF⟩
  -- the cups so far, and those of the tree
  set W := (r.sbPr₂ d ops).program with hWdef
  set pn := pushAllPieces ws c with hpn
  set pr := Record.sbCupsP 0 W Prev 0 (r.sbPr₂ d ops) with hpr
  have SP := Record.FaceStepE.sbCupsP (Cat := Cat) (K := K) 0 W Prev 0 hn₂
  have KP := Record.FaceKeep.sbCupsP (Cat := Cat) (K := K) 0 W Prev 0 hn₂ (by omega)
  have hFpr : pr.Found 0 := KP.found hF₂₀
  have hfpr : 0 < pr.faces.length := by rw [SP.faces]; omega
  have hc'eq : Record.sbCupsP 0 W (Prev ++ pn) 0 (r.sbPr₂ d ops) =
      Record.sbCupsP 0 W pn (Prev.flatMap W.word).length pr := by
    rw [Record.sbCupsP_append, Nat.zero_add]
  have hcne : c ≠ [] := by intro e; rw [e] at hY; simp [pushAll] at hY
  have hsLL : (r.sbParts d).sLL.1 ≠ none := by
    intro hnone
    have hsLLd : (r.sbParts d).sLL = pushAll (r.sbParts d).sL.2
        (((r.sbParts d).sL.1.filterMap id).map fun p => (p, false)) := rfl
    rw [hsLLd] at hnone
    have h1 : (r.sbParts d).sL.1.filterMap id = [] := by
      simpa using pushAll_none_iff _ _ hnone
    have h2 := leftNodes_none (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I) h1
    have h3 := length_sbLeftPieces r d
    rw [h2, ← st.pieces, leftPieces_cons_left ws f fs hf] at h3
    simp only [List.length_append, List.length_nil, length_pushAllPieces] at h3
    exact hcne (List.length_eq_zero_iff.mp (by rw [hcdef]; omega))
  obtain ⟨P₃, hP₃⟩ := Option.ne_none_iff_exists'.mp hsLL
  have e3 : r.sbPr₃ d ops = Record.rotItems ops 0 [.node P₃ false]
      (Record.sbCupsP 0 W (r.sbLeftPieces d) 0 (r.sbPr₂ d ops)) := by
    unfold Record.sbPr₃; rw [hP₃]; rfl
  rw [e3, ← st.pieces, leftPieces_cons_left ws f fs hf, ← List.append_assoc, Record.sbCupsP_append, hc'eq] at E₃
  have Spn := Record.FaceStepE.sbCupsP (Cat := Cat) (K := K) 0 W pn (Prev.flatMap W.word).length SP.nodes
  have Srest := Record.FaceStepE.sbCupsP (Cat := Cat) (K := K) 0 W (leftPieces (pushAll ws c).2 fs)
    (0 + ((Prev ++ pn).flatMap W.word).length) Spn.nodes
  have hRext : (Record.sbCupsP 0 W pn (Prev.flatMap W.word).length pr).Extends (r.sbF d ops) :=
    Srest.ext.trans_mg ((Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 _ Srest.nodes).ext.trans_mg E₃)
  have hpos : (itemsWord (r.sbF d ops).program (fwdItems Prev)).length = (Prev.flatMap W.word).length := by
    rw [itemsWord_fwdItems']
    congr 1
    simp only [List.flatMap]
    congr 1
    exact List.map_congr_left fun q hq => (hW q (by have := st.prevLt q hq; omega)).1
  have hx : Record.ExpAt Cat K (r.sbF d ops) (pr.contentOf 0)
      (Cat.chainE (r.sbF d ops).program x₀ (Cat.cupDatas (r.sbF d ops).program ([], ta₁) Prev Prev.length))
      ((fwdItems Prev, dualRevItems Prev ++ ta₁).1 ++ (fwdItems Prev, dualRevItems Prev ++ ta₁).2) := by
    have := st.exp₁; rw [st.con₁] at this; simpa [List.append_assoc] using this
  have hne₁ : ∀ it ∈ (fwdItems Prev, dualRevItems Prev ++ ta₁).1, it.word (r.sbF d ops).program ≠ [] := by
    intro it hit
    simp only [fwdItems, List.mem_map] at hit
    obtain ⟨q, hq, rfl⟩ := hit
    have := st.prevLt q hq
    have hq' := hW q (by omega)
    show (r.sbF d ops).program.word q ≠ []
    rw [hq'.1]; exact hq'.2.2
  have hwpn : ∀ y ∈ pn, (r.sbF d ops).program.word y = W.word y ∧ y < (r.sbF d ops).program.length ∧
      W.word y ≠ [] := fun y hy => hW y (I.dLt y hy)
  rw [← hpos] at hRext
  have hXn := Record.sbCupsP_expAt (Cat := Cat) (K := K) hRF.typed pn (fwdItems Prev, dualRevItems Prev ++ ta₁)
    hne₁ SP.nodes hFpr hfpr hRext hwpn hx
  rw [hpos, ← hc'eq] at hXn
  set c' := (Record.sbCupsP 0 W (Prev ++ pn) 0 (r.sbPr₂ d ops)).contentOf 0 with hc'
  -- the items of the tree, with the entries of its contour
  have hzl : f.2.zitems.length = c.length := by rw [hcdef, ← RTree.zitems_snd, List.length_map]
  have hMvl : (f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))).length = c.length := by
    rw [List.length_map, ← RTree.zitems_fst, List.length_map, hzl]
  have hpnl : pn.length = c.length := length_pushAllPieces ws c
  have hZ : ∀ j (hj : j < c.length),
      (f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)))[j]'(by rw [hMvl]; exact hj) = (relabel r.sbKeyBound (r.sbRrKeys d)) (f.2.zitems[j]'(by rw [hzl]; exact hj)).1 ∧
      c.getD j (0, false) = (f.2.zitems[j]'(by rw [hzl]; exact hj)).2 := by
    intro j hj
    refine ⟨?_, ?_⟩
    · rw [List.getElem_map]
      congr 1
      rw [List.getElem_of_eq (RTree.zitems_fst f.2).symm, List.getElem_map]
    · rw [List.getD_eq_getElem _ _ hj, List.getElem_of_eq (RTree.zitems_snd f.2).symm, List.getElem_map]
  have hMvmem : ∀ it ∈ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)), ∃ z ∈ f.2.zitems, it = (relabel r.sbKeyBound (r.sbRrKeys d)) z.1 := by
    intro it hit
    rw [← RTree.zitems_fst, List.map_map] at hit
    obtain ⟨z, hzm, rfl⟩ := List.mem_map.mp hit
    exact ⟨z, hzm, rfl⟩
  have hcz : ∀ z ∈ f.2.zitems, z.2 ∈ c := fun z hzm => by
    rw [hcdef, ← RTree.zitems_snd]; exact List.mem_map_of_mem hzm
  -- the words of the moved items
  obtain ⟨hpw, -⟩ := flatMap_word_of_forall₂ (pushAllPieces_forall₂ st.wsB c hlb hext)
  have hMvw : (f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap s.itemWord = itemsString s.program c := by
    rw [← RTree.zitems_fst, List.map_map, List.flatMap_map, hcdef, ← RTree.zitems_snd]
    unfold itemsString
    rw [List.flatMap_map]
    exact List.flatMap_congr fun z hzm => (hz z hzm).2.2.2.2.2
  have hpnw : itemsWord s.program (fwdItems pn) = (f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap s.itemWord := by
    rw [itemsWord_fwdItems', hMvw, ← hpw]; simp [List.flatMap]; rfl
  have hYw : s.program.word Y = (f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap s.itemWord := by
    obtain ⟨m, hm⟩ := hext
    have hYl : Y < (pushAll ws c).2.length := hacc Y hY
    have h1 : (pushAll ws c).2.word Y = itemsString ws c := by rw [← hwY, hY]; rfl
    have h2 : itemsString ws c = itemsString s.program c := by
      unfold itemsString
      refine List.flatMap_congr fun x hx => ?_
      unfold crossWord
      rw [hm, hmw, List.append_assoc, word_prefix _ _ _ (hlb x hx)]
    calc s.program.word Y = (pushAll ws c).2.word Y := by rw [hm]; exact word_prefix _ _ _ hYl
      _ = itemsString ws c := h1
      _ = itemsString s.program c := h2
      _ = _ := hMvw.symm
  -- the hypotheses of the placed cup
  have hfa : r.sbI₁ d < s.faces.length := by rw [st.flen]; exact hFS.i₁_lt
  have hfW : r.sbI₂ d < s.faces.length := by rw [st.flen]; exact hFS.i₂_lt
  have keysEq : (Record.crossingInvs s).map Prod.fst = (Record.crossingItems s).map Prod.fst := by
    unfold Record.crossingInvs Record.crossingItems
    rw [List.map_flatMap, List.map_flatMap]
    congr 1; funext t; exact RTree.crossingsKI_map_fst t
  have Hy : Record.CupWrapHyps Cat K s (r.sbI₁ d) (r.sbI₂ d) A₁ B₁ N₂ (f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)))
      ((stretchItemsOf fs).map (relabel r.sbKeyBound (r.sbRrKeys d))) c' (2 * r.sbKeyBound + 1 + k) Y (fwdItems Prev, dualRevItems Prev ++ ta₁) pn
      (strDelay ws.length (pushAll ws c).2.length s.program.length) := by
    refine Record.cupString_hyps (lo := ws.length) (hi := (pushAll ws c).2.length) (w' := (pushAll ws c).2)
      (ws₀ := ws) st.wf hF hFS.ne hfa hfW st.rd₁ ?_ ?_ st.slotsA ?_
      (fun q hm => absurd (st.keysC _ hm) (lt_irrefl _))
      (fun q e hm => by have := st.keysR _ hm; simp only at this; omega)
      (fun it hit => (st.keysI it hit).ne) ?_ hext rfl hlohi I (by rw [hpnl, hMvl]) ?_ ?_ ?_ ?_
      st.key ?_ ?_ ?_ st.crN (fun x hx => by have := st.rdN x hx; omega) rfl ?_
    · rw [st.rd₂]; simp [stretchItemsOf, List.flatMap_cons, List.append_assoc]
    · rw [exprLegs_congr hp he, st.exp₁.2]; simp
    · rw [nodeTagged_congr hp he, hp, nodeTagged_eq_of_plusAt hXn.1, nodeTagged_eq_of_plusAt st.exp₁.1]
    · intro hm
      obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hm
      have hx' : x.1 ∈ (Record.crossingItems s).map Prod.fst := by rw [← keysEq]; exact List.mem_map_of_mem hx
      obtain ⟨y, hy, hy1⟩ := List.mem_map.mp hx'
      have := st.keysC y hy
      omega
    · intro j hj
      have hjl : j < c.length := by rw [← hMvl]; exact hj
      obtain ⟨e₁, e₂⟩ := hZ j hjl
      have hzm : f.2.zitems[j]'(by rw [hzl]; exact hjl) ∈ f.2.zitems := List.getElem_mem _
      obtain ⟨hnode, -, hsd, -, -, -⟩ := hz _ hzm
      have hzl' := hlb _ (hcz _ hzm)
      obtain ⟨hsf, hstr, -, -⟩ := hspec j hjl
      rw [e₂] at hsf hstr
      have hpj : j < pn.length := by rw [hpnl]; exact hjl
      have epn : pn[j]'hpj = pn.getD j 0 := (List.getD_eq_getElem _ _ hpj).symm
      simp only [e₁, epn, relabel_node, hsd, hnode]
      cases hb : (f.2.zitems[j]'(by rw [hzl]; exact hjl)).2.2 with
      | false => exact .inl ⟨hsf hb, rfl⟩
      | true =>
        obtain ⟨h₁, h₂, h₃⟩ := hstr hb
        obtain ⟨m, hm⟩ := hext
        refine .inr ⟨by omega, by rw [hm, List.length_append]; omega, ?_, rfl⟩
        rw [getD_of_ext' hm h₂]; exact h₃
    · intro j hj hne
      have hjl : j < c.length := by rw [← hMvl]; exact hj
      obtain ⟨e₁, e₂⟩ := hZ j hjl
      have hzm : f.2.zitems[j]'(by rw [hzl]; exact hjl) ∈ f.2.zitems := List.getElem_mem _
      obtain ⟨hnode, -, -, -, -, -⟩ := hz _ hzm
      obtain ⟨hsf, hstr, -, -⟩ := hspec j hjl
      rw [e₂] at hsf hstr
      have hpj : j < pn.length := by rw [hpnl]; exact hjl
      have epn : pn[j]'hpj = pn.getD j 0 := (List.getD_eq_getElem _ _ hpj).symm
      simp only [e₁, epn, relabel_node, hnode] at hne ⊢
      cases hb : (f.2.zitems[j]'(by rw [hzl]; exact hjl)).2.2 with
      | false => exact absurd (hsf hb) hne
      | true => obtain ⟨h₁, h₂, -⟩ := hstr hb; exact ⟨h₁, h₂⟩
    · intro it hit
      obtain ⟨z, hzm, rfl⟩ := hMvmem it hit
      rw [relabel_node, (hz z hzm).1]
      exact hlb _ (hcz z hzm)
    · intro it hit
      obtain ⟨z, hzm, rfl⟩ := hMvmem it hit
      obtain ⟨-, hkz, -, hcz', hrz, -⟩ := hz z hzm
      refine ⟨fun b hb => ?_, fun hb => ?_⟩
      · obtain ⟨b', hb'⟩ := relabel_side_some _ _ z.1 hb
        rw [relabel_key_eq, relabel_node]
        exact st.crossOld _ (hRI.cross_of (hcz' b' hb'))
      · obtain ⟨e, he'⟩ := hrz ((relabel_side_none _ _ z.1).mp hb)
        refine ⟨e, ?_⟩
        rw [relabel_key_eq, relabel_node, st.readEq]
        exact hRI.read_of he'
    · intro q hq
      rcases pushAll_reach_back st.wsB c hlb hext Y hY hq with h' | ⟨x, hx, hr⟩
      · exact .inl h'
      · rw [hcdef, ← RTree.zitems_snd] at hx
        obtain ⟨z, hzm, rfl⟩ := List.mem_map.mp hx
        refine .inr ⟨(relabel r.sbKeyBound (r.sbRrKeys d)) z.1, ?_, ?_⟩
        · rw [← RTree.zitems_fst, List.map_map]; exact List.mem_map_of_mem hzm
        · rw [relabel_node, (hz z hzm).1]; exact hr
    · intro q h₁ h₂ c₀ o
      obtain ⟨m, hm⟩ := hext
      rw [getD_of_ext' hm h₂]
      exact pushAll_noLetterS ws c q h₁ h₂ c₀ o
    · exact fun q h₁ h₂ hpos Bk => st.noOcc q h₁ (by rw [← hp]; omega) hpos Bk
    · intro it hit
      rcases List.mem_append.mp hit with hit | hit
      · simp only [fwdItems, List.mem_map] at hit
        obtain ⟨q, hq, rfl⟩ := hit
        exact st.prevLt q hq
      · rcases List.mem_append.mp hit with hit | hit
        · simp only [dualRevItems, List.mem_map, List.mem_reverse] at hit
          obtain ⟨q, hq, rfl⟩ := hit
          exact st.prevLt q hq
        · rw [hmws]; exact (st.ta₁In it hit).append _
  -- the step
  obtain ⟨H, Cc⟩ := Record.cupWrap_data st.wf hK hWLs hOWs Hy
  have hL := Record.cupWrap_link st.wf hK hWLs hOWs Hy
  have hlegs' : s.exprLegs K c' = some ([], (fwdItems Prev, dualRevItems Prev ++ ta₁).1 ++ fwdItems pn ++
      dualRevItems pn ++ (fwdItems Prev, dualRevItems Prev ++ ta₁).2) := by
    rw [exprLegs_congr hp he]; exact hXn.2
  have F₃ := Record.cupWrap_facts st.wf hK hWLs hOWs Hy hlegs' st.wordsA st.wordsB hpnw hYw
  set s₃ := s.cupWrap (r.sbI₁ d) (r.sbI₂ d) (A₁ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ [⟨(2 * r.sbKeyBound + 1 + k), some false, Y⟩] ++ B₁)
    (N₂ ++ [⟨(2 * r.sbKeyBound + 1 + k), some true, Y⟩] ++ (stretchItemsOf fs).map (relabel r.sbKeyBound (r.sbRrKeys d))) c' (2 * r.sbKeyBound + 1 + k) Y with hs₃
  have hno₃ : Record.NoOcc Cat K s₃ (pushAll ws c).2.length (r.sbF d ops).program.length :=
    Record.NoOcc.cupSub H Cc (le_of_eq (by rw [hp]))
      (fun q h₁ h₂ => strDelay_out (by rw [hp]; exact h₂) (fun hm => by omega))
      (fun q h₁ h₂ hpos Bk => st.noOcc q (by omega) h₂ hpos Bk)
  have hallK : ∀ it ∈ s.allItems, it.key ≠ (2 * r.sbKeyBound + 1 + k) := fun it hit => (st.keysI it hit).ne
  have hreadA : ∀ it ∈ A₁ ++ B₁, it ∈ s.allItems := by
    intro it hit
    rw [← st.rd₁] at hit
    unfold Record.allItems
    exact List.mem_flatMap.mpr ⟨_, by rw [List.getD_eq_getElem _ _ hfa]; exact List.getElem_mem _,
      (faceReading_mem_iff _ _).mp hit⟩
  have hMvK : ∀ it ∈ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)), it.key < 2 * r.sbKeyBound := by
    intro it hit
    obtain ⟨z, hzm, rfl⟩ := hMvmem it hit
    rw [relabel_key_eq]; exact hkB _ (hz z hzm).2.1
  have hiw₃ : ∀ it : RItem, it.key ≠ (2 * r.sbKeyBound + 1 + k) → s₃.itemWord it = s.itemWord it :=
    fun it h' => cupWrap_itemWord_ne s _ _ _ _ _ _ _ h'
  have hinv₃ : ∀ t ∈ s.rtrees, RTree.invOf (2 * r.sbKeyBound + 1 + k) t = none := by
    intro t ht
    cases hio : RTree.invOf (2 * r.sbKeyBound + 1 + k) t with
    | none => rfl
    | some v =>
      exfalso
      have hk : (2 * r.sbKeyBound + 1 + k) ∈ t.crossingKeys := RTree.invOf_some_mem _ _ hio
      rw [← RTree.crossingKeys_map] at hk
      obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hk
      have hxs : x ∈ Record.crossingItems s := List.mem_flatMap.mpr ⟨t, ht, hx⟩
      have := st.keysC x hxs
      omega
  have hK₀w : s₃.itemWord ⟨(2 * r.sbKeyBound + 1 + k), some false, Y⟩ = WordNode.dualWord (s.program.word Y) := by
    unfold Record.itemWord
    rw [cupWrap_invOf_self s _ _ _ _ _ _ _ hinv₃]
    rfl
  refine ⟨s₃, hL, ?_⟩
  have hrW' : Record.faceReading (s.faces.getD (r.sbI₂ d) ([], [], 0)) =
      N₂ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ (stretchItemsOf fs).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
    rw [st.rd₂]; simp [stretchItemsOf, List.flatMap_cons, List.append_assoc]
  have hB₁ : B₁.flatMap s₃.itemWord = B₁.flatMap s.itemWord :=
    List.flatMap_congr fun it hit => hiw₃ it (hallK it (hreadA it (List.mem_append_right _ hit)))
  have hback : ∀ {κ q : ℕ}, ((κ, q) ∈ Record.crossingItems s₃ ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s₃) →
      (κ = (2 * r.sbKeyBound + 1 + k) ∧ q = Y) ∨ ((κ, q) ∈ Record.crossingItems s ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s) := by
    intro κ q hq
    rcases hq with hq | ⟨e, hq⟩
    · rcases (cupWrap_cross s _ _ _ _ _ _ _ _).mp hq with e' | hq'
      · simp only [Prod.mk.injEq] at e'; exact .inl e'
      · exact .inr (.inl hq')
    · rw [hs₃, cupWrap_reads] at hq; exact .inr (.inr ⟨e, hq⟩)
  refine
    { wf := F₃
      shape := by rw [hs₃]; unfold Record.cupWrap; rw [st.shape]
      vtrees := by show s.vertexTrees ++ _ = _; rw [st.vtrees, List.append_assoc]
      flen := by rw [hs₃, cupWrap_faces_length s _ _ _ _ _ _ _ hfa hfW, st.flen]
      ext := ⟨more, hmore⟩
      endProg := by have e := st.endProg; rw [hln] at e; exact e
      wsExt := ⟨mws ++ mw, by rw [hmw, hmws, List.append_assoc]⟩
      wsB := hBw'
      noOcc := hno₃
      rd₁ := by rw [hs₃, cupWrap_getD_A s _ _ _ _ _ _ _ hFS.ne hfa, faceReading_single]; simp
      rd₂ := by rw [hs₃, cupWrap_getD_W s _ _ _ _ _ _ _ hfa hfW, faceReading_single]
      con₁ := cupWrap_content_A s _ _ _ _ _ _ _ hFS.ne hfa
      con₂ := by rw [hs₃, cupWrap_content_W s _ _ _ _ _ _ _ hfa hfW]; exact st.con₂
      exp₁ := ?_
      slotsA := ?_
      wordsA := ?_
      wordsB := ?_
      prevLt := fun q hq => by
        rcases List.mem_append.mp hq with h' | h'
        · have := st.prevLt q h'; omega
        · have := I.dLt q h'; simpa using this
      ta₁In := st.ta₁In
      pieces := by rw [List.append_assoc, ← leftPieces_cons_left ws f fs hf]; exact st.pieces
      keysI := fun it hit => by
        have hp' := (Record.cupWrap_allItems (K₀ := (2 * r.sbKeyBound + 1 + k)) (Y := Y) (c' := c') hFS.ne hfa hfW st.rd₁ hrW').subset hit
        rcases List.mem_append.mp hp' with h' | h'
        · have := st.keysI it h'; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
          rcases h' with rfl | rfl <;> (simp only; omega)
      keysC := fun x hx => by
        rcases (cupWrap_cross s _ _ _ _ _ _ _ x).mp hx with rfl | h'
        · simp only; omega
        · have := st.keysC x h'; omega
      keysR := fun x hx => by rw [hs₃, cupWrap_reads] at hx; exact st.keysR x hx
      key := fun {κ q q'} h₁ h₂ => by
        rcases hback h₁ with ⟨e₁, rfl⟩ | h₁' <;> rcases hback h₂ with ⟨e₂, rfl⟩ | h₂'
        · rfl
        · exfalso
          subst e₁
          rcases h₂' with h₂' | ⟨e, h₂'⟩
          · have := st.keysC _ h₂'; simp only at this; omega
          · have := st.keysR _ h₂'; simp only at this; omega
        · exfalso
          subst e₂
          rcases h₁' with h₁' | ⟨e, h₁'⟩
          · have := st.keysC _ h₁'; simp only at this; omega
          · have := st.keysR _ h₁'; simp only at this; omega
        · exact st.key h₁' h₂'
      crN := fun x hx => by
        rcases (cupWrap_cross s _ _ _ _ _ _ _ x).mp hx with rfl | h'
        · exact hacc Y hY
        · have := st.crN x h'; omega
      rdN := fun x hx => by rw [hs₃, cupWrap_reads] at hx; exact st.rdN x hx
      crossOld := fun x hx => (cupWrap_cross s _ _ _ _ _ _ _ x).mpr (.inr (st.crossOld x hx))
      readEq := by rw [hs₃, cupWrap_reads]; exact st.readEq
      sdOld := fun κ hκ c₀ => by
        rw [hs₃, cupWrap_sideDual_ne s _ _ _ _ _ _ _ (by omega) c₀]; exact st.sdOld κ hκ c₀
      iwOld := fun it hit => by rw [hiw₃ it (by omega)]; exact st.iwOld it hit
      fsSub := fun g hg => st.fsSub g (List.mem_cons_of_mem _ hg)
      others := fun g h₁ h₂ => by rw [hs₃, cupWrap_getD_O s _ _ _ _ _ _ _ h₁ h₂]; exact st.others g h₁ h₂
      darts₁ := by rw [hs₃, cupWrap_getD_A s _ _ _ _ _ _ _ hFS.ne hfa]; exact st.darts₁
      darts₂ := by rw [hs₃, cupWrap_getD_W s _ _ _ _ _ _ _ hfa hfW]; exact st.darts₂ }
  · rw [cupWrap_content_A s _ _ _ _ _ _ _ hFS.ne hfa, List.length_append,
      cupDatas_append (Cat := Cat) _ _ Prev pn pn.length le_rfl, chainE_append,
      cupDatas_prefix (Cat := Cat) _ _ Prev pn Prev.length le_rfl, fwdItems_append, dualRevItems_append]
    simpa [List.append_assoc] using hXn
  · show Cat.pLen s.program (Cat.ports s.program (fwdItems (Prev ++ pn))) =
      (Record.itemSlots Cat s (A₁ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)))).length
    have e1 : Cat.ports s.program (fwdItems Prev ++ fwdItems pn) =
        Cat.ports s.program (fwdItems Prev) ++ Cat.ports s.program (fwdItems pn) := by simp [PlusCatalogue.ports]
    have e2 : ∀ a b : List (ℕ × Bool), Cat.pLen s.program (a ++ b) = Cat.pLen s.program a + Cat.pLen s.program b := by
      intro a b; simp [PlusCatalogue.pLen]
    rw [fwdItems_append, e1, e2, st.slotsA, ← Hy.hLY, ← Hy.hLM]
    simp [Record.itemSlots, List.flatMap_append]
  · have e : (A₁ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap s₃.itemWord = (A₁ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap s.itemWord :=
      List.flatMap_congr fun it hit => hiw₃ it (by
        rcases List.mem_append.mp hit with h' | h'
        · exact hallK it (hreadA it (List.mem_append_left _ h'))
        · have := hMvK it h'; omega)
    show itemsWord s.program (fwdItems (Prev ++ pn)) = _
    rw [e, List.flatMap_append, ← st.wordsA, ← hpnw, fwdItems_append]
    simp [itemsWord]
  · show itemsWord s.program (dualRevItems (Prev ++ pn) ++ ta₁) = _
    calc itemsWord s.program (dualRevItems (Prev ++ pn) ++ ta₁) =
        itemsWord s.program (dualRevItems pn) ++ itemsWord s.program (dualRevItems Prev ++ ta₁) := by
          rw [dualRevItems_append, List.append_assoc]; simp [itemsWord]
      _ = WordNode.dualWord (s.program.word Y) ++ B₁.flatMap s.itemWord := by
          rw [itemsWord_dualRevItems', hpnw, ← hYw, st.wordsB]
      _ = _ := by rw [List.flatMap_cons, hK₀w, hB₁]

/-- **The cups of all the trees still to come** keep the runs of the diagram: a row of operations to the record
after the last tree. -/
theorem Record.LeftState.run (hI : RunInv K r) (h : SBShape r d) (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hF : Cat.FlatCat) (hK : K.DetachedLocal) (hRF : RunInv K (r.sbF d ops))
    (hWL : Cat.WordsListed (r.sbF d ops).program) (hOW : Cat.OldWords (r.sbF d ops).program)
    {ta₁ : List Item} {x₀ : CExpr P.R.signature} :
    ∀ (fs : List (Bool × RTree)) (ws : WordProgram) (k : ℕ) (Prev : List ℕ) (A₁ B₁ N₂ : List RItem)
      (CrD : List (ℕ × RTree)) (s : Record),
    Record.LeftState Cat r d ops ta₁ x₀ s fs ws k Prev A₁ B₁ N₂ CrD →
    ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (s :: rs) ∧
      Record.LeftState Cat r d ops ta₁ x₀ (rs.getLastD s) [] (leftNodes ws fs).2
        (k + (leftNodes ws fs).1.length) (Prev ++ leftPieces ws fs)
        (A₁ ++ ((fs.filter fun f => !f.1).flatMap fun f => f.2.ritems).map (relabel r.sbKeyBound (r.sbRrKeys d)))
        (farCup fs (leftKeysAt (2 * r.sbKeyBound + 1 + k) (leftNodes ws fs).1.length) (leftNodes ws fs).1 ++ B₁)
        (N₂ ++ nearCup (relabel r.sbKeyBound (r.sbRrKeys d)) fs (leftKeysAt (2 * r.sbKeyBound + 1 + k) (leftNodes ws fs).1.length)
          (leftNodes ws fs).1)
        (CrD ++ crossCup fs (leftKeysAt (2 * r.sbKeyBound + 1 + k) (leftNodes ws fs).1.length)
          (leftNodes ws fs).1)
  | [], ws, k, Prev, A₁, B₁, N₂, CrD, s, st => by
    refine ⟨[], .singleton s, ?_⟩
    simpa [leftNodes, leftPieces, farCup, nearCup, crossCup] using st
  | f :: fs, ws, k, Prev, A₁, B₁, N₂, CrD, s, st => by
    by_cases hf : f.1 = true
    · obtain ⟨rs, hch, stf⟩ := Record.LeftState.run hI h hR hfs hFS hF hK hRF hWL hOW fs ws k Prev A₁ B₁
        (N₂ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))) CrD s (st.shaded ops hf)
      refine ⟨rs, hch, ?_⟩
      have hln : leftNodes ws (f :: fs) = leftNodes ws fs := by simp [leftNodes, hf]
      rw [hln, leftPieces_cons_shaded ws f fs hf]
      simpa [farCup, nearCup, crossCup, hf, List.append_assoc] using stf
    · have hf' : f.1 = false := by simpa using hf
      have hln : leftNodes ws (f :: fs) = ((pushAll ws f.2.contour).1 ::
          (leftNodes (pushAll ws f.2.contour).2 fs).1, (leftNodes (pushAll ws f.2.contour).2 fs).2) := by
        simp only [leftNodes, hf', Bool.false_eq_true, ↓reduceIte]; rfl
      cases hY : (pushAll ws f.2.contour).1 with
      | none =>
        have hws : (pushAll ws f.2.contour).2 = ws := by rw [pushAll_none_iff ws _ hY]; rfl
        obtain ⟨rs, hch, stf⟩ := Record.LeftState.run hI h hR hfs hFS hF hK hRF hWL hOW fs ws (k + 1) Prev A₁ B₁
          N₂ CrD s (st.empty ops hf' hY)
        refine ⟨rs, hch, ?_⟩
        have hc : f.2.contour = [] := pushAll_none_iff ws _ hY
        have hri : f.2.ritems = [] := by
          have h1 := RTree.zitems_fst f.2
          have h2 := RTree.zitems_snd f.2
          rw [hc] at h2
          have : f.2.zitems = [] := List.map_eq_nil_iff.mp h2
          rw [this] at h1; exact h1.symm
        rw [hln, hY, leftPieces_cons_left ws f fs hf', hws, hc]
        simp only [List.length_cons, leftKeysAt_succ]
        simpa [farCup, nearCup, crossCup, hf', hri, pushAllPieces, Nat.add_assoc, Nat.add_comm 1] using stf
      | some Y =>
        obtain ⟨s₃, hL, st₃⟩ := st.cup ops hI h hR hfs hFS hF hK hRF hWL hOW hf' hY
        obtain ⟨rs, hch, stf⟩ := Record.LeftState.run hI h hR hfs hFS hF hK hRF hWL hOW fs _ (k + 1) _ _ _ _ _ s₃ st₃
        refine ⟨s₃ :: rs, .cons_cons hL hch, ?_⟩
        rw [List.getLastD_cons, hln, hY, leftPieces_cons_left ws f fs hf']
        simp only [List.length_cons, leftKeysAt_succ]
        simpa [farCup, nearCup, crossCup, hf', List.append_assoc, Nat.add_assoc, Nat.add_comm 1] using stf

/-- **The record before the cups of the trees of the left side.** -/
theorem Record.LeftState.init (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hRF : RunInv K (r.sbF d ops)) (hcovF : Record.Covered Cat K (r.sbF d ops))
    (hWL : Cat.WordsListed (r.sbF d ops).program) (hOW : Cat.OldWords (r.sbF d ops).program)
    {s : Record} {B₁ N₂ : List RItem} {CrD : List (ℕ × RTree)} {ta₁ : List Item}
    (F : Record.WrapFacts Cat K s) (hshape : s = { r.sbRrE d ops with vertexTrees := s.vertexTrees, faces := s.faces })
    (hvt : s.vertexTrees = r.sbRrTrees d ++ CrD) (hlen : s.faces.length = r.faces.length)
    (hno : Record.NoOcc Cat K s (r.sbParts d).sI.2.length (r.sbF d ops).program.length)
    (hr₁ : Record.faceReading (s.faces.getD (r.sbI₁ d) ([], [], 0)) = B₁)
    (hr₂ : Record.faceReading (s.faces.getD (r.sbI₂ d) ([], [], 0)) =
      N₂ ++ (stretchItemsOf (r.sbJI d)).map (relabel r.sbKeyBound (r.sbRrKeys d)))
    (hc₁ : Record.faceContent s (r.sbI₁ d) = (r.sbPr₂ d ops).contentOf 0)
    (hc₂ : Record.faceContent s (r.sbI₂ d) = (r.sbPr₄ d ops).contentOf 1)
    (hlegs₁ : s.exprLegs K (Record.faceContent s (r.sbI₁ d)) = some ([], ta₁))
    (hw₁ : itemsWord s.program ta₁ = B₁.flatMap s.itemWord) (hin₁ : ∀ it ∈ ta₁, it.InProgram r.program)
    (hkI : ∀ it ∈ s.allItems, it.key < 2 * r.sbKeyBound + 1)
    (hkC : ∀ x ∈ Record.crossingItems s, x.1 < 2 * r.sbKeyBound + 1)
    (hkR : ∀ x ∈ Record.readoutItems s, x.1 < 2 * r.sbKeyBound)
    (hkey : ∀ {κ q q' : ℕ}, ((κ, q) ∈ Record.crossingItems s ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s) →
      ((κ, q') ∈ Record.crossingItems s ∨ ∃ e, (κ, q', e) ∈ Record.readoutItems s) → q = q')
    (hcrN : ∀ x ∈ Record.crossingItems s, x.2 < (r.sbParts d).sI.2.length)
    (hrdN : ∀ x ∈ Record.readoutItems s, x.2.1 < r.program.length)
    (hcrO : ∀ x ∈ Record.crossingItems (r.sbRr d ops), x ∈ Record.crossingItems s)
    (hrdE : Record.readoutItems s = Record.readoutItems (r.sbRr d ops))
    (hsd : ∀ κ < 2 * r.sbKeyBound, ∀ c, Record.sideDual s κ c = Record.sideDual (r.sbRr d ops) κ c)
    (hiw : ∀ it : RItem, it.key < 2 * r.sbKeyBound → s.itemWord it = (r.sbRr d ops).itemWord it)
    (hoth : ∀ f, f ≠ r.sbI₁ d → f ≠ r.sbI₂ d →
      s.faces.getD f ([], [], 0) = (r.sbRrE d ops).faces.getD f ([], [], 0))
    (hd₁ : (s.faces.getD (r.sbI₁ d) ([], [], 0)).1 = (r.faces.getD (r.sbI₁ d) ([], [], 0)).1)
    (hd₂ : (s.faces.getD (r.sbI₂ d) ([], [], 0)).1 = (r.faces.getD (r.sbI₂ d) ([], [], 0)).1) :
    ∃ x₀, Record.LeftState Cat r d ops ta₁ x₀ s (r.sbJI d) (r.sbParts d).sI.2 0 [] [] B₁ N₂ CrD := by
  have hp : s.program = (r.sbF d ops).program := by rw [hshape]; rfl
  have he : s.exprs = (r.sbF d ops).exprs := by rw [hshape]; rfl
  have hlegF : (r.sbF d ops).exprLegs K (Record.faceContent s (r.sbI₁ d)) = some ([], ta₁) := by
    rw [← exprLegs_congr hp he]; exact hlegs₁
  obtain ⟨x₀, hx₀⟩ := Record.plusAt_some (Cat := Cat) hWL hOW hRF.typed hcovF hlegF
  obtain ⟨c, hc, -⟩ := sbF_program r d ops
  obtain ⟨mL, hmL⟩ := Record.sb_program_grow_sLL hI d
  obtain ⟨-, -, -, ⟨mS, hmS⟩⟩ := Record.sb_sLL_spec hI d
  obtain ⟨⟨mr, hmr⟩, hBI, -⟩ := Record.sb_sI_spec hI d
  refine ⟨x₀,
    { wf := F
      shape := hshape
      vtrees := hvt
      flen := hlen
      ext := ⟨mS ++ mL ++ c, by
        rw [hp, hc, hmL, hmS]; simp only [List.append_assoc]; rfl⟩
      endProg := rfl
      wsExt := ⟨mr, hmr⟩
      wsB := hBI
      noOcc := hno
      rd₁ := by rw [hr₁]; rfl
      rd₂ := hr₂
      con₁ := hc₁
      con₂ := hc₂
      exp₁ := ⟨hx₀, by simpa [fwdItems, dualRevItems] using hlegF⟩
      slotsA := rfl
      wordsA := rfl
      wordsB := hw₁
      prevLt := fun q hq => absurd hq List.not_mem_nil
      ta₁In := hin₁
      pieces := rfl
      keysI := fun it hit => by have := hkI it hit; omega
      keysC := fun x hx => by have := hkC x hx; omega
      keysR := hkR
      key := hkey
      crN := hcrN
      rdN := hrdN
      crossOld := hcrO
      readEq := hrdE
      sdOld := hsd
      iwOld := hiw
      fsSub := fun f hf => hf
      others := hoth
      darts₁ := hd₁
      darts₂ := hd₂ }⟩

end Left

end SymPlGH.Paper.Section14Record
