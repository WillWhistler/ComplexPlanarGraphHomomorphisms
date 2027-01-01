module

public import SymPlGH.Paper.Section14RecordMoveM2FacesMid
public import SymPlGH.Paper.Section14RecordMoveM2State
public import SymPlGH.Paper.Section14RecordMoveWLPLetters

/-!
# The state described by the record on a longer program (Lemma 14.8)

Appending nodes to the program of a record of the run changes neither its trees of the diagram, nor the legs of its
readings, nor the values of its contents. So a state described by the record is described by the record with the
longer program (`Denotes.withProgram`), and the data of the contraction on the state carry over
(`M2Run.withProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

theorem forall₂_imp_memR {α β : Type} {R S : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, (∀ a b, b ∈ l₂ → R a b → S a b) → List.Forall₂ R l₁ l₂ → List.Forall₂ S l₁ l₂
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, h, .cons hab rest =>
    .cons (h _ _ List.mem_cons_self hab) (forall₂_imp_memR (fun a b hb => h a b (List.mem_cons_of_mem _ hb)) rest)

theorem forall₂_imp_memL {α β : Type} {R S : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, (∀ a b, a ∈ l₁ → R a b → S a b) → List.Forall₂ R l₁ l₂ → List.Forall₂ S l₁ l₂
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, h, .cons hab rest =>
    .cons (h _ _ List.mem_cons_self hab)
      (forall₂_imp_memL (fun a b ha => h a b (List.mem_cons_of_mem _ ha)) rest)

theorem mem_of_lookup_eq {β : Type} (i : ℕ) (l : β) :
    ∀ L : List (ℕ × β), L.lookup i = some l → (i, l) ∈ L
  | [], h => by simp [List.lookup] at h
  | (j, c) :: L, h => by
    simp only [List.lookup] at h
    split at h <;> simp_all [mem_of_lookup_eq i l L]

/-- A hanging tree of a stretch is a tree of the record. -/
theorem stretch_tree_mem {r : Record} {i : ℕ} {g : Bool × RTree} (hg : g ∈ (r.stretches.lookup i).getD []) :
    g.2 ∈ r.trees := by
  cases hl : r.stretches.lookup i with
  | none => rw [hl] at hg; simp at hg
  | some l =>
    rw [hl, Option.getD_some] at hg
    simp only [Record.trees, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨(i, l), mem_of_lookup_eq i l _ hl, g, hg, rfl⟩

variable {K : RecordKit} {r : Record} (hI : RunInvCore K r) (more : WordProgram)
include hI

/-- The trees of the diagram stay on the longer program. -/
theorem toCTree_withProgram (nm : Naming) {t : RTree} (ht : t ∈ r.trees) :
    t.toCTree (r.program ++ more) nm = t.toCTree r.program nm :=
  RTree.toCTree_append r.program more hI.backward nm nm t (hI.treesBelow t ht) fun _ _ _ _ => rfl

/-- The legs of items of the readings stay on the longer program. -/
theorem readingLegs_withProgram (nm : Naming) {its : List RItem} (h : ∀ it ∈ its, it ∈ r.allItems) :
    readingLegs (r.program ++ more) nm its = readingLegs r.program nm its := by
  unfold readingLegs
  refine List.flatMap_congr fun it hit => ?_
  obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it (h it hit))
  have hb := (RTree.mem_ritems t (hI.treesBelow t ht) it hit').2
  simp only [RItem.legs, WordProgram.word_append _ _ hb]

theorem faceItems_allItems {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {its : List RItem}
    (hits : its ∈ f.2.1) : ∀ it ∈ its, it ∈ r.allItems := fun it hit =>
  List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨its, hits, hit⟩⟩

theorem faceReading_allItems {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    ∀ it ∈ Record.faceReading f, it ∈ r.allItems := fun it hit => by
  unfold Record.faceReading at hit
  obtain ⟨its, hits, hit⟩ := List.mem_flatten.mp hit
  exact faceItems_allItems hI hf (List.mem_reverse.mp hits) it hit

/-- **A face matched by the record is matched by the record on the longer program.** -/
theorem faceMatch_withProgram (hK : K.DetachedLocal) (nm : Naming) {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m)
    (entry : Dt → Dt → List Decision.Even.Open.Item) (ltr : ℕ → Letter) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (ds : List Dt) (R : List ℕ → ℂ) (reading : List Decision.Even.Open.Item) (h : FaceMatch K r nm e entry ltr f ds R reading) :
    FaceMatch K (r.withProgram (r.program ++ more)) nm e entry ltr f ds R reading := by
  have hE : r.Extends (r.withProgram (r.program ++ more)) := ⟨⟨more, rfl⟩, ⟨[], by simp [Record.withProgram]⟩⟩
  obtain ⟨tgt, hl⟩ := hI.contentLegs f hf
  have hc : contentMap K (r.withProgram (r.program ++ more)) f.2.2 = contentMap K r f.2.2 := by
    unfold contentMap
    rw [nodeValue_extend hK hE hI.backward hI.exprsBelow _ (lt_of_exprLegs_some hl)]
  obtain ⟨hent, j, t, hds, hrd, hval⟩ := h
  have hR := readingLegs_withProgram hI more nm (faceReading_allItems hI hf)
  refine ⟨forall₂_imp_memR (fun ww its hits hw => ?_) hent, j, t, hds, ?_, ?_⟩
  · show entry ww.1 ww.2 = (readingLegs (r.program ++ more) nm its).map Sum.inl
    rw [readingLegs_withProgram hI more nm (faceItems_allItems hI hf hits)]; exact hw
  · show reading = ((readingLegs (r.program ++ more) nm (Record.faceReading f)).map Sum.inl).rotate t
    rw [hR]; exact hrd
  · intro l hv
    show R (l.rotate t) = contentMap K (r.withProgram (r.program ++ more)) f.2.2 l
    rw [hc]
    exact hval l (by rw [← hR]; exact hv)

theorem strandTrees_withProgram (nm : Naming) :
    (r.withProgram (r.program ++ more)).strandTrees nm = r.strandTrees nm := by
  unfold Record.strandTrees
  show (r.vertexTrees.map fun v => (r.graph.shore.getD v.1 false, v.2.toCTree (r.program ++ more) nm)) ++
      r.stretches.flatMap (fun s => s.2.map fun t => (t.1, t.2.toCTree (r.program ++ more) nm)) = _
  congr 1
  · refine List.map_congr_left fun v hv => ?_
    rw [toCTree_withProgram hI more nm (List.mem_append_left _ (List.mem_map_of_mem hv))]
  · refine List.flatMap_congr fun s hs => List.map_congr_left fun t ht => ?_
    have htr : t.2 ∈ r.trees := by
      simp only [Record.trees, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨s, hs, t, ht, rfl⟩
    rw [toCTree_withProgram hI more nm htr]

theorem ctrees_withProgram (nm : Naming) : (r.withProgram (r.program ++ more)).ctrees nm = r.ctrees nm := by
  rw [Record.ctrees_eq, Record.ctrees_eq, strandTrees_withProgram hI more nm]

variable {Kt : OpenKit} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {nm : Naming}

/-- The trees of the vertices matched by the state stay matched on the longer program. -/
theorem vertsMatch_withProgram {e : Dt ≃ Fin r.graph.count}
    (h : ∃ vs : List (VRec Dt), vs.Perm st.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree r.program nm))
        vs r.vertexTrees) :
    ∃ vs : List (VRec Dt), vs.Perm st.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree (r.program ++ more) nm))
        vs r.vertexTrees := by
  obtain ⟨vs, hvs, hV⟩ := h
  refine ⟨vs, hvs, forall₂_imp_memR (fun v w hw hvw => ⟨hvw.1, ?_⟩) hV⟩
  rw [toCTree_withProgram hI more nm (List.mem_append_left _ (List.mem_map_of_mem hw))]
  exact hvw.2

/-- The fringes matched by the state stay matched on the longer program. -/
theorem fringesMatch_withProgram {e : Dt ≃ Fin r.graph.count}
    (h : ∀ x, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (st.fringes x) ((r.stretches.lookup (e x).val).getD [])) :
    ∀ x, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree (r.program ++ more) nm)) (st.fringes x)
        ((r.stretches.lookup (e x).val).getD []) := fun x =>
  forall₂_imp_memR (fun f g hg hfg => ⟨hfg.1, by rw [toCTree_withProgram hI more nm (stretch_tree_mem hg)]; exact hfg.2⟩)
    (h x)

/-- The faces matched by the state stay matched on the longer program. -/
theorem facesMatch_withProgram (hK : K.DetachedLocal) {e : Dt ≃ Fin r.graph.count}
    (h : ∃ outer inner, r.faces = outer :: inner ∧
      (∃ ds₀, st.pieces = [.face ds₀] ∧
        FaceMatch K r nm e st.frame.dc.entry st.ltr outer ds₀ st.outerMap st.frame.outerReading) ∧
      ∃ ws : List (WRec Dt), ws.Perm st.whites ∧
        List.Forall₂ (fun f (w : WRec Dt) =>
          FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds)) inner ws) :
    ∃ outer inner, (r.withProgram (r.program ++ more)).faces = outer :: inner ∧
      (∃ ds₀, st.pieces = [.face ds₀] ∧
        FaceMatch K (r.withProgram (r.program ++ more)) nm e st.frame.dc.entry st.ltr outer ds₀ st.outerMap
          st.frame.outerReading) ∧
      ∃ ws : List (WRec Dt), ws.Perm st.whites ∧
        List.Forall₂ (fun f (w : WRec Dt) =>
          FaceMatch K (r.withProgram (r.program ++ more)) nm e st.frame.dc.entry st.ltr f w.ds w.R
            (st.frame.dc.reading w.ds)) inner ws := by
  obtain ⟨outer, inner, hfs, ⟨ds₀, hp, hm₀⟩, ws, hws, hF⟩ := h
  have hmem : ∀ f ∈ outer :: inner, f ∈ r.faces := fun f hf => hfs ▸ hf
  refine ⟨outer, inner, hfs, ⟨ds₀, hp, faceMatch_withProgram hI more hK nm e _ _ (hmem _ List.mem_cons_self) _ _ _ hm₀⟩,
    ws, hws, ?_⟩
  exact forall₂_imp_memL (fun f w hf hm =>
    faceMatch_withProgram hI more hK nm e _ _ (hmem f (List.mem_cons_of_mem _ hf)) _ _ _ hm) hF

/-- **A state described by the record is described by the record on the longer program.** -/
theorem Denotes.withProgram (hK : K.DetachedLocal) (hD : Denotes Kt K r nm st) :
    Denotes Kt K (r.withProgram (r.program ++ more)) nm st := by
  obtain ⟨e, hL, hR, hS, hC, hN, hV, hFr, outer, inner, hfs, hO, hW⟩ := hD.darts
  refine ⟨hD.dim, ⟨e, hL, hR, hS, hC, hN, vertsMatch_withProgram hI more hV, fringesMatch_withProgram hI more hFr,
    ?_⟩, ?_, ?_, ?_, ?_⟩
  · rcases hO with hO | ⟨hp, hc, hi, h₁, h₂, hm⟩
    · exact Denotes.faces_of_piece (facesMatch_withProgram hI more hK ⟨outer, inner, hfs, hO, hW⟩)
    · have hf : outer ∈ r.faces := by rw [hfs]; exact List.mem_cons_self
      have hE : r.Extends (r.withProgram (r.program ++ more)) := ⟨⟨more, rfl⟩, ⟨[], by simp [Record.withProgram]⟩⟩
      obtain ⟨tgt, hl⟩ := hI.contentLegs outer hf
      have hcm : contentMap K (r.withProgram (r.program ++ more)) outer.2.2 = contentMap K r outer.2.2 := by
        unfold contentMap
        rw [nodeValue_extend hK hE hI.backward hI.exprsBelow _ (lt_of_exprLegs_some hl)]
      subst hi
      obtain ⟨ws, hwp, hwf⟩ := hW
      refine ⟨outer, [], hfs, .inr ⟨hp, hc, rfl, h₁, h₂, by rw [hcm]; exact hm⟩, ws, hwp, ?_⟩
      cases hwf
      exact .nil
  · rw [strandTrees_withProgram hI more nm]; exact hD.letters
  · intro t ht o ho
    have hb := (RTree.readoutLeaves_spec t (hI.treesBelow t ht) o ho).2
    show (names nm o.1 readSide 0 ((r.program ++ more).word o.2.2.1).length).map st.ltr =
      (r.program ++ more).word o.2.2.1
    rw [WordProgram.word_append _ _ hb]
    exact hD.readoutWords t ht o ho
  · rw [ctrees_withProgram hI more nm]; exact hD.legs
  · rw [ctrees_withProgram hI more nm]; exact hD.corners

variable {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {d : ℕ}

/-- **The data of the contraction on the state carry over to the record on the longer program.** -/
def M2Run.withProgram (hK : K.DetachedLocal) (R : M2Run Kt K letters decs PM r nm d st) :
    M2Run Kt K letters decs PM (r.withProgram (r.program ++ more)) nm d st :=
  { R with
    hV := vertsMatch_withProgram hI more R.hV
    hFr := fringesMatch_withProgram hI more R.hFr
    hFaces := facesMatch_withProgram hI more hK R.hFaces }

end SymPlGH.Paper.Section14Record
