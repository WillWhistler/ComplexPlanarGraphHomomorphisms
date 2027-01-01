module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapL
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStartNoOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPreFlip

/-!
# From the start of the row to the cups of the trees of the left side (Lemma 14.40)

From the record at the start of the row, the two rotations of the pipeline and, when the string of `I` has a node,
its cup with the crossing `2b` and the rotation past it, are a row of operations that keep the runs of the diagram
and end at a record from which the cups of the trees of the left side start (`Record.sbLeft_start`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem mem_allItems_faces (t : Record) (it : RItem) :
    it ∈ t.allItems ↔ ∃ f < t.faces.length, it ∈ Record.faceReading (t.faces.getD f ([], [], 0)) := by
  unfold Record.allItems
  constructor
  · intro h
    obtain ⟨F, hF, hit⟩ := List.mem_flatMap.mp h
    obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem hF
    exact ⟨f, hf, by rw [List.getD_eq_getElem _ _ hf]; exact (faceReading_mem_iff _ _).mpr hit⟩
  · rintro ⟨f, hf, hit⟩
    rw [List.getD_eq_getElem _ _ hf] at hit
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hf, (faceReading_mem_iff _ _).mp hit⟩

section Start

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

/-- **The facts of the trees after the re-rooting**, for a record with those trees: its crossings and readout
leaves have keys below `2b`, one node a key, nodes in the old program, and the sides and words of the items
are those after the re-rooting. -/
theorem Record.sbRr_treeFacts (hI : RunInv K r) (h : SBShape r d) {s : Record}
    (hp : s.program = (r.sbF d ops).program) (hv : s.vertexTrees = r.sbRrTrees d) (hst : s.stretches = r.stretches) :
    (∀ x ∈ Record.crossingItems s, x.1 < 2 * r.sbKeyBound) ∧
    (∀ x ∈ Record.readoutItems s, x.1 < 2 * r.sbKeyBound) ∧
    (∀ {κ q q' : ℕ}, ((κ, q) ∈ Record.crossingItems s ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s) →
      ((κ, q') ∈ Record.crossingItems s ∨ ∃ e, (κ, q', e) ∈ Record.readoutItems s) → q = q') ∧
    (∀ x ∈ Record.crossingItems s, x.2 < r.program.length) ∧
    (∀ x ∈ Record.readoutItems s, x.2.1 < r.program.length) ∧
    Record.crossingItems s = Record.crossingItems (r.sbRr d ops) ∧
    Record.readoutItems s = Record.readoutItems (r.sbRr d ops) ∧
    Record.sideDual s = Record.sideDual (r.sbRr d ops) ∧ s.itemWord = (r.sbRr d ops).itemWord := by
  have hRI := Record.sbRr_rerootItems hI h ops
  have htrees : s.trees = (r.sbRr d ops).trees := by unfold Record.trees; rw [hv, hst]; rfl
  have hcrS : Record.crossingItems s = Record.crossingItems (r.sbRr d ops) := by
    unfold Record.crossingItems; rw [htrees]
  have hrdS : Record.readoutItems s = Record.readoutItems (r.sbRr d ops) := by
    unfold Record.readoutItems; rw [htrees]
  have hinvS : Record.crossingInvs s = Record.crossingInvs (r.sbRr d ops) := by
    unfold Record.crossingInvs; rw [htrees]
  have hkB : ∀ κ, κ < r.sbKeyBound → rerootKey r.sbKeyBound (r.sbRrKeys d) κ < 2 * r.sbKeyBound := by
    intro κ hκ; unfold rerootKey; split <;> omega
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun {κ q q'} h₁ h₂ => ?_, fun x hx => ?_, fun x hx => ?_, hcrS, hrdS,
    by funext κ c; unfold Record.sideDual; rw [hinvS],
    Record.itemWord_congr_trees (s := r.sbRr d ops) (s' := s) hp hv hst⟩
  · rw [hcrS] at hx; obtain ⟨y, -, hyB, rfl⟩ := hRI.cross_of' hx; exact hkB _ hyB
  · rw [hrdS] at hx; obtain ⟨y, -, hyB, rfl⟩ := hRI.read_of' hx; exact hkB _ hyB
  · have back : ∀ {q : ℕ}, ((κ, q) ∈ Record.crossingItems s ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s) →
        ∃ κ₀, κ₀ < r.sbKeyBound ∧ κ = rerootKey r.sbKeyBound (r.sbRrKeys d) κ₀ ∧
          ((κ₀, q) ∈ Record.crossingItems r ∨ ∃ e, (κ₀, q, e) ∈ Record.readoutItems r) := by
      intro q hq
      rcases hq with hq | ⟨e, hq⟩
      · rw [hcrS] at hq
        obtain ⟨⟨y₁, y₂⟩, hy, hyB, hyx⟩ := hRI.cross_of' hq
        simp only [Prod.mk.injEq] at hyx
        obtain ⟨rfl, rfl⟩ := hyx
        exact ⟨y₁, hyB, rfl, .inl hy⟩
      · rw [hrdS] at hq
        obtain ⟨⟨y₁, y₂, y₃⟩, hy, hyB, hyx⟩ := hRI.read_of' hq
        simp only [Prod.mk.injEq] at hyx
        obtain ⟨rfl, rfl, rfl⟩ := hyx
        exact ⟨y₁, hyB, rfl, .inr ⟨_, hy⟩⟩
    obtain ⟨κ₁, h₁B, e₁, h₁'⟩ := back h₁
    obtain ⟨κ₂, h₂B, e₂, h₂'⟩ := back h₂
    have e := rerootKey_inj h₁B h₂B (e₁.symm.trans e₂)
    subst e
    exact trees_keyNode_unique (ts := r.trees) hI.keysNodup h₁' h₂'
  · rw [hcrS] at hx
    obtain ⟨⟨y₁, y₂⟩, hy, -, rfl⟩ := hRI.cross_of' hx
    exact crossNode_lt_core hI.toCore hy
  · rw [hrdS] at hx
    obtain ⟨⟨y₁, y₂, y₃⟩, hy, -, rfl⟩ := hRI.read_of' hx
    exact readNode_lt_core hI.toCore hy

/-- **From the start of the row to the cups of the trees of the left side**: the rotations of the pipeline and the
cup of the string of `I` keep the runs of the diagram, and end at a record from which the cups of the trees of the
left side start. -/
theorem Record.sbLeft_start (hI : RunInv K r) (h : SBShape r d) (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hRF : RunInv K (r.sbF d ops)) (hcovF : Record.Covered Cat K (r.sbF d ops)) (hP : PlusInv Cat K r)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (F : Record.WrapFacts Cat K (r.sbRrE d ops)) :
    ∃ (rs : List Record) (ta₁ : List Item) (x₀ : CExpr P.R.signature),
      List.IsChain (Record.RunLink Cat K) (r.sbRrE d ops :: rs) ∧
      Record.LeftState Cat r d ops ta₁ x₀ (rs.getLastD (r.sbRrE d ops)) (r.sbJI d) (r.sbParts d).sI.2 0 [] []
        ((r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ r.sbSide2b d true)
        (r.sbSide2b d false ++ (r.sbRest₂ d ++ r.sbZ₂ d ++ r.sbRotO₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) (r.sbSideCross d) := by
  set Q : Record → Prop := fun s => s = { r.sbRrE d ops with faces := s.faces } ∧
    Record.NoOcc Cat K s r.program.length (r.sbF d ops).program.length with hQd
  have hQ : ∀ {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)}, Record.RotContent Cat K s V fi Y C →
      V = { s with faces := V.faces } → Q s → Q V := by
    rintro s V fi Y C hrc hV ⟨hs, hn⟩
    refine ⟨?_, Record.NoOcc.rot hrc (le_of_eq (by rw [hs]; rfl)) hn⟩
    have e : V = { { r.sbRrE d ops with faces := s.faces } with faces := V.faces } := by rw [← hs]; exact hV
    rw [e]
  have hQs : Q (r.sbRrE d ops) := ⟨rfl, Record.sbRrE_noOcc ops hI h hFS hCat hNew hK hF hRF hP hfs⟩
  obtain ⟨rs, hch, F₂, hr₁, hr₂, hc₁, hc₂, hp, he, hv, hs, hl, ho, ⟨hsh, hno⟩, ta₁, ta₂, htr₁, htr₂, hin₁, hin₂,
    hkeys, hdarts⟩ := Record.sbRot_facts (Cat := Cat) ops Q hQ hI h hfs hFS hK hWL hOW F hQs
  set s₂ := rs.getLastD (r.sbRrE d ops) with hs₂
  obtain ⟨tk₁, tk₂, tkey, tcN, trN, tcr, trd, tsd, tiw⟩ := Record.sbRr_treeFacts ops hI h hp hv hs
  have hRI := Record.sbRr_rerootItems hI h ops
  obtain ⟨⟨mr, hmr⟩, -, hPI⟩ := Record.sb_sI_spec hI d
  have hloI : r.program.length ≤ (r.sbParts d).sI.2.length := by rw [hmr, List.length_append]; omega
  have hlenE : (r.sbRrE d ops).faces.length = r.faces.length := by rw [Record.sbRrE_faces, List.length_map]
  have hsh' : s₂ = { r.sbRrE d ops with vertexTrees := s₂.vertexTrees, faces := s₂.faces } := by
    rw [hv]; exact hsh
  have hd : ∀ f, f < r.faces.length → (s₂.faces.getD f ([], [], 0)).1 = (r.faces.getD f ([], [], 0)).1 := by
    intro f hf; rw [hdarts, Record.sbRrE_getD ops hf]
  have hRot₂ := Record.sbRot₂_split hI hFS hR.2
  have hRot₁ := Record.sbRot₁_split hI hFS hR.1
  have hJI : stretchItemsOf (r.sbJI d) = stretchItemsOf (r.sbParts d).J ++ stretchItemsOf (r.sbParts d).I := by
    simp [stretchItemsOf, List.flatMap_append]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc₃, -, -, -, -, -, -, -, -⟩ :=
    Record.sbPipe_stages (Cat := Cat) ops hI hfs hFS
  have hall₂ : ∀ it ∈ s₂.allItems, it.key < 2 * r.sbKeyBound := hkeys
  cases hsI : (r.sbParts d).sI.1 with
  | none =>
    have hIe : stretchItemsOf (r.sbParts d).I = [] := by
      have hc : stretchContour (r.sbParts d).I = [] := pushAll_none_iff r.program _ hsI
      have := length_stretchItemsOf (r.sbParts d).I
      rw [hc] at this
      exact List.length_eq_zero_iff.mp this
    have hside : ∀ c, r.sbSide2b d c = [] := fun c => by unfold Record.sbSide2b; rw [hsI]
    have hcross : r.sbSideCross d = [] := by unfold Record.sbSideCross; rw [hsI]
    have e4 : r.sbPr₄ d ops = r.sbPr₃ d ops := by unfold Record.sbPr₄; rw [hsI]; rfl
    obtain ⟨x₀, st⟩ := Record.LeftState.init (B₁ := (r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ r.sbSide2b d true)
      (N₂ := r.sbSide2b d false ++ (r.sbRest₂ d ++ r.sbZ₂ d ++ r.sbRotO₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
      (CrD := r.sbSideCross d) ops hI hfs hFS hRF hcovF (hWL _) (hOW _) F₂ hsh'
      (by rw [hcross, List.append_nil]; exact hv) (by rw [hl])
      (fun q h₁ h₂ hpos B => hno q (by omega) h₂ hpos B)
      (by rw [hr₁, hRot₁, hIe, hside]; simp)
      (by rw [hr₂, hRot₂, hJI, hIe, hside]; simp)
      hc₁ (by rw [hc₂, e4, hc₃]) htr₁.legs
      (by rw [htr₁.words, hRot₁, hIe, hside]; simp) hin₁
      (fun it hit => by have := hall₂ it hit; omega) (fun x hx => by have := tk₁ x hx; omega) tk₂ tkey
      (fun x hx => by have := tcN x hx; omega) trN (fun x hx => by rw [tcr]; exact hx) trd
      (fun κ _ c => by rw [tsd]) (fun it _ => by rw [tiw]) ho (hd _ hFS.i₁_lt) (hd _ hFS.i₂_lt)
    exact ⟨rs, ta₁, x₀, hch, st⟩
  | some p =>
    obtain ⟨s₄, hch₄, F₄, hno₄, hp₄, he₄, hvt₄, hst₄, hl₄, hr₂₄, hc₂₄, hr₁₄, hc₁₄, hoth₄, hsh₄, hd₄⟩ :=
      Record.sbWrapI_step ops hI h hR hfs hFS hF hK hRF hcovF (hWL _) (hOW _) F₂ hp he hv hs hall₂ htr₁ htr₂ hin₂ hc₂
        hno hsI
    set s₃ := s₂.cupWrap (r.sbI₂ d) (r.sbI₁ d) ([] ++ ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ [⟨2 * r.sbKeyBound, some false, p⟩] ++ (((r.sbRest₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ (r.sbZ₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ (r.sbRot₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))))
      (((r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ [⟨2 * r.sbKeyBound, some true, p⟩] ++ []) ((Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)).contentOf 1) (2 * r.sbKeyBound) p with hs₃
    obtain ⟨hchain, hlast⟩ := links_append hch hch₄
    have hlast' : (rs ++ [s₃, s₄]).getLastD (r.sbRrE d ops) = s₄ := by rw [hlast]; rfl
    have htr43 : s₄.trees = s₃.trees := by
      unfold Record.trees; rw [hvt₄, hst₄]; rfl
    have hcr₄ : ∀ x, x ∈ Record.crossingItems s₄ ↔ x = (2 * r.sbKeyBound, p) ∨ x ∈ Record.crossingItems s₂ := by
      intro x
      have e : Record.crossingItems s₄ = Record.crossingItems s₃ := by unfold Record.crossingItems; rw [htr43]
      rw [e, hs₃, cupWrap_cross]
    have hrd₄ : Record.readoutItems s₄ = Record.readoutItems s₂ := by
      have e : Record.readoutItems s₄ = Record.readoutItems s₃ := by unfold Record.readoutItems; rw [htr43]
      rw [e, hs₃, cupWrap_reads]
    have hinv₄ : Record.crossingInvs s₄ = Record.crossingInvs s₃ := by unfold Record.crossingInvs; rw [htr43]
    have hiw₄ : s₄.itemWord = s₃.itemWord := Record.itemWord_congr_trees (s := s₃) (s' := s₄) hp₄ hvt₄ hst₄
    have hiwN : ∀ it : RItem, it.key ≠ 2 * r.sbKeyBound → s₄.itemWord it = s₂.itemWord it := fun it h' => by
      rw [hiw₄]; exact cupWrap_itemWord_ne s₂ _ _ _ _ _ _ _ h'
    have hinv₃ : ∀ t ∈ s₂.rtrees, RTree.invOf (2 * r.sbKeyBound) t = none := by
      intro t ht
      cases hio : RTree.invOf (2 * r.sbKeyBound) t with
      | none => rfl
      | some v =>
        exfalso
        have hk : 2 * r.sbKeyBound ∈ t.crossingKeys := RTree.invOf_some_mem _ _ hio
        rw [← RTree.crossingKeys_map] at hk
        obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hk
        have := tk₁ x (List.mem_flatMap.mpr ⟨t, ht, hx⟩)
        omega
    have hw2b : s₄.itemWord ⟨2 * r.sbKeyBound, some true, p⟩ = s₂.program.word p := by
      rw [hiw₄]
      unfold Record.itemWord
      rw [cupWrap_invOf_self s₂ _ _ _ _ _ _ _ hinv₃]
      rfl
    obtain ⟨hYw, -⟩ := Record.sbI_words ops hI h hR hFS hp hv hs hsI
    have hold₂ : ∀ it ∈ r.allItems, ((relabel r.sbKeyBound (r.sbRrKeys d)) it).key ≠ 2 * r.sbKeyBound := fun it hit =>
      (relabel_key_lt (key_lt_of_allItems' hit)).ne
    have hm₁ : ∀ it ∈ r.sbY₁ d ++ r.sbRot₁ d, it ∈ r.allItems := by
      have e : Record.faceReading (r.faces.getD (r.sbI₁ d) ([], [], 0)) = r.sbRot₁ d ++ r.sbY₁ d :=
        Record.faceReading_rot_split (hI.facesNodup.2.2 _ (sbF₁_mem hFS)) hFS.q_mem
          (stretchItemsOf (r.sbParts d).I).length
      intro it hit
      refine List.mem_flatMap.mpr ⟨_, sbF₁_mem hFS, (faceReading_mem_iff _ _).mp ?_⟩
      show it ∈ Record.faceReading (r.faces.getD (r.sbI₁ d) ([], [], 0))
      rw [e]; simp only [List.mem_append] at hit ⊢; tauto
    have hin₂I : ∀ it ∈ Record.faceReading (s₂.faces.getD (r.sbI₂ d) ([], [], 0)), it ∈ s₂.allItems :=
      fun it hit => (mem_allItems_faces s₂ it).mpr ⟨_, htr₂.fi_lt, hit⟩
    have hin₁I : ∀ it ∈ Record.faceReading (s₂.faces.getD (r.sbI₁ d) ([], [], 0)), it ∈ s₂.allItems :=
      fun it hit => (mem_allItems_faces s₂ it).mpr ⟨_, htr₁.fi_lt, hit⟩
    have hside : ∀ c, r.sbSide2b d c = [⟨2 * r.sbKeyBound, some c, p⟩] := fun c => by
      unfold Record.sbSide2b; rw [hsI]
    have hcross : r.sbSideCross d = [(0, RTree.crossing (2 * r.sbKeyBound) p false (.equality .nil))] := by
      unfold Record.sbSideCross; rw [hsI]
    have hpI := hPI p hsI
    obtain ⟨x₀, st⟩ := Record.LeftState.init (B₁ := (r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ r.sbSide2b d true)
      (N₂ := r.sbSide2b d false ++ (r.sbRest₂ d ++ r.sbZ₂ d ++ r.sbRotO₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
      (CrD := r.sbSideCross d) ops hI hfs hFS hRF hcovF (hWL _) (hOW _) F₄
      (by have e := hsh₄; rw [hsh] at e; exact e)
      (by rw [hvt₄, hcross, hv]; rfl) (by rw [hl₄, hl])
      hno₄
      (by rw [hr₁₄, hside])
      (by rw [hr₂₄, hRot₂, hJI, hside]; simp)
      (by rw [hc₁₄, hc₁]) hc₂₄
      (by rw [hc₁₄, exprLegs_congr hp₄ he₄]; exact htr₁.legs)
      (by
        rw [hp₄, htr₁.words, hRot₁, hside, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, hw2b, hYw]
        simp only [List.map_append, List.flatMap_append, List.append_assoc]
        congr 1
        · exact List.flatMap_congr fun it hit => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
            exact (hiwN _ (hold₂ x (hm₁ x (List.mem_append_left _ hx)))).symm
        · congr 1
          exact List.flatMap_congr fun it hit => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
            exact (hiwN _ (hold₂ x (hm₁ x (by rw [hRot₁]; simp [hx])))).symm)
      hin₁
      (fun it hit => by
        obtain ⟨f, hf, hit⟩ := (mem_allItems_faces s₄ it).mp hit
        by_cases h₂ : f = r.sbI₂ d
        · subst h₂
          rw [hr₂₄] at hit
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hit
          rcases hit with rfl | hit | hit
          · simp only; omega
          · have := hall₂ it (hin₂I it (by rw [htr₂.reading]; simp only [List.mem_append]; tauto)); omega
          · have := hall₂ it (hin₁I it (by rw [htr₁.reading, hRot₁]; simp [hit])); omega
        · by_cases h₁ : f = r.sbI₁ d
          · subst h₁
            rw [hr₁₄] at hit
            simp only [List.mem_append, List.mem_singleton] at hit
            rcases hit with hit | rfl
            · have := hall₂ it (hin₁I it (by
                rw [htr₁.reading, hRot₁]; simp only [List.map_append, List.mem_append] at hit ⊢; tauto)); omega
            · simp only; omega
          · rw [hoth₄ f h₁ h₂] at hit
            have := hall₂ it ((mem_allItems_faces s₂ it).mpr ⟨f, by rw [← hl₄]; exact hf, hit⟩); omega)
      (fun x hx => by
        rcases (hcr₄ x).mp hx with rfl | hx'
        · simp only; omega
        · have := tk₁ x hx'; omega)
      (fun x hx => by rw [hrd₄] at hx; exact tk₂ x hx)
      (fun {κ q q'} h₁ h₂ => by
        have back : ∀ {q : ℕ}, ((κ, q) ∈ Record.crossingItems s₄ ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s₄) →
            (κ = 2 * r.sbKeyBound ∧ q = p) ∨
              ((κ, q) ∈ Record.crossingItems s₂ ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s₂) := by
          intro q hq
          rcases hq with hq | ⟨e, hq⟩
          · rcases (hcr₄ _).mp hq with e' | hq'
            · simp only [Prod.mk.injEq] at e'; exact .inl e'
            · exact .inr (.inl hq')
          · rw [hrd₄] at hq; exact .inr (.inr ⟨e, hq⟩)
        rcases back h₁ with ⟨e₁, rfl⟩ | h₁' <;> rcases back h₂ with ⟨e₂, rfl⟩ | h₂'
        · rfl
        · exfalso; subst e₁
          rcases h₂' with h₂' | ⟨e, h₂'⟩
          · have := tk₁ _ h₂'; simp only at this; omega
          · have := tk₂ _ h₂'; simp only at this; omega
        · exfalso; subst e₂
          rcases h₁' with h₁' | ⟨e, h₁'⟩
          · have := tk₁ _ h₁'; simp only at this; omega
          · have := tk₂ _ h₁'; simp only at this; omega
        · exact tkey h₁' h₂')
      (fun x hx => by
        rcases (hcr₄ x).mp hx with rfl | hx'
        · exact hpI
        · have := tcN x hx'; omega)
      (fun x hx => by rw [hrd₄] at hx; exact trN x hx)
      (fun x hx => (hcr₄ x).mpr (.inr (by rw [tcr]; exact hx)))
      (by rw [hrd₄, trd])
      (fun κ hκ c => by
        have e : Record.sideDual s₄ = Record.sideDual s₃ := by funext κ' c'; unfold Record.sideDual; rw [hinv₄]
        rw [e, hs₃, cupWrap_sideDual_ne s₂ _ _ _ _ _ _ _ (by omega) c, tsd])
      (fun it hit => by rw [hiwN it (by omega), tiw])
      (fun f h₁ h₂ => by rw [hoth₄ f h₁ h₂, ho f h₁ h₂])
      (by rw [hd₄, hd _ hFS.i₁_lt]) (by rw [hd₄, hd _ hFS.i₂_lt])
    exact ⟨rs ++ [s₃, s₄], ta₁, x₀, hchain, by rw [hlast']; exact st⟩

end Start

end SymPlGH.Paper.Section14Record
