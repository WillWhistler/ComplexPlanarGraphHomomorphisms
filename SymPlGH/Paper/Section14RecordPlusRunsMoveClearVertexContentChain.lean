module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexAlign
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvFold
public import SymPlGH.Paper.Section14RecordMoveM2InvCup
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusRunsExpansionTotal
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvFinal

/-!
# The contents after the clearing, expanded (Theorem 14.10, Lemma 14.23, Lemma 14.39)

The cups that the clearing places in the content of a face are a chain of placed cups (`Record.PlacedAt`): each is a
node `placeCup` on the node before it. Along such a chain the expansion with markers is the expansion of the first
node with the cups of the chain placed one after the other (`cupChainData`), and the items are the items with the
cups inserted (`placedAt_tagged`). The clearing writes such a chain for every face (`clearFaces_placed`), so the
expansion of the content of a face after the clearing is the expansion of its content before, with its cups placed
(`clearVertex_content_chain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Even.Open

variable {Pd : PlusData} (Cat : PlusCatalogue Pd)

/-- **The placed cups of a chain of cups on items**: for each cup, the ports of the items before its cut, its port, and
the ports of the items after the cut, the items of the cup inserted for the next. -/
def cupChainData (ws : WordProgram) : List Item → List (ℕ × ℕ) → List PlusCatalogue.CupData
  | _, [] => []
  | its, c :: cs =>
    match splitItems ws c.1 its with
    | some sp => (Cat.ports ws sp.1, (Cat.flatAddr ws c.2, false), Cat.ports ws sp.2) ::
        cupChainData ws (sp.1 ++ [.node c.2 false, .node c.2 true] ++ sp.2) cs
    | none => []

/-- **A chain of placed cups in the expressions of a record**, from the node `a` to the node `n`. -/
def Record.PlacedAt (R : Record) : ℕ → List (ℕ × ℕ) → ℕ → Prop
  | a, [], n => n = a
  | a, c :: cs, n => ∃ (m : ℕ) (h : m < R.exprs.length), a < m ∧ R.exprs[m] = .placeCup c.2 a c.1 ∧
      Record.PlacedAt R m cs n

variable (K : RecordKit)

/-- **The expansion along a chain of placed cups**: the expansion of the first node with the cups placed one after
the other, and the items with the cups inserted. -/
theorem placedAt_tagged (R : Record) (letters : List ℕ) :
    ∀ (cups : List (ℕ × ℕ)) (a n : ℕ) (its : List Item) (x : CExpr Pd.R.signature),
      Record.PlacedAt R a cups n → R.exprLegs K a = some ([], its) →
      (Cat.plusFrom R.program (Cat.legTag R.program) K (R.exprLegs K) 0 [] R.exprs).getD a none = some x →
      ChainFits R.program letters its cups →
      (Cat.plusFrom R.program (Cat.legTag R.program) K (R.exprLegs K) 0 [] R.exprs).getD n none =
          some (Cat.chainE R.program x (cupChainData Cat R.program its cups)) ∧
        R.exprLegs K n = some ([], chainItems R.program its cups)
  | [], a, n, its, x, hP, hl, hx, _ => by
    simp only [Record.PlacedAt] at hP
    subst hP
    exact ⟨by rw [hx]; rfl, by rw [hl]; rfl⟩
  | c :: cs, a, n, its, x, hP, hl, hx, hch => by
    obtain ⟨m, hm, ham, he, hP'⟩ := hP
    obtain ⟨-, -, sp, hsp, hch'⟩ := hch
    have hxm := PlusCatalogue.plusFrom_placeCup (Cat := Cat) (ws := R.program) (Cat.legTag R.program) K
      (R.exprLegs K) R.exprs hm he ham
    rw [hx, hl] at hxm
    simp only [Option.bind_some, hsp, Option.map_some] at hxm
    have hlm : R.exprLegs K m = some ([], sp.1 ++ [Item.node c.2 false, Item.node c.2 true] ++ sp.2) := by
      rw [exprLegs_placeCup_at hm he ham, hl]; simp [hsp]
    obtain ⟨h₁, h₂⟩ := placedAt_tagged R letters cs m n _ _ hP' hlm hxm hch'
    refine ⟨?_, ?_⟩
    · rw [h₁]; simp only [cupChainData, hsp, PlusCatalogue.chainE]
    · rw [h₂]; simp only [chainItems, hsp]

/-- **The cups placed one after the other on a content** append nodes, and give a chain of placed cups from the old
content to the new one in every record whose expressions start with them. -/
theorem placeCups_placed : ∀ (cups : List (ℕ × ℕ)) (es : List ENode) (fs : List BVForm) (a : ℕ),
    a < es.length →
      (∃ new, (placeCups (es, fs, a) cups).1 = es ++ new) ∧
        (placeCups (es, fs, a) cups).2.2 < (placeCups (es, fs, a) cups).1.length ∧
        ∀ R : Record, (∃ more, R.exprs = (placeCups (es, fs, a) cups).1 ++ more) →
          Record.PlacedAt R a cups (placeCups (es, fs, a) cups).2.2
  | [], es, fs, a, ha => ⟨⟨[], by simp [placeCups]⟩, by simpa [placeCups] using ha, fun R _ => rfl⟩
  | c :: cs, es, fs, a, ha => by
    have e : placeCups (es, fs, a) (c :: cs) = placeCups (placeOneCup (es, fs, a) c) cs := rfl
    rw [e]
    unfold placeOneCup
    split
    · rename_i fm hfm
      have hlt : es.length + 1 < (es ++ [ENode.placeCup c.2 fm.map c.1, ENode.placeCup c.2 a c.1]).length := by simp
      obtain ⟨⟨new, hn⟩, h₂, h₃⟩ := placeCups_placed cs _ _ (es.length + 1) hlt
      refine ⟨⟨[ENode.placeCup c.2 fm.map c.1, ENode.placeCup c.2 a c.1] ++ new, by
        rw [hn, List.append_assoc]⟩, h₂, fun R ⟨more, hR⟩ => ?_⟩
      have hRl : es.length + 1 < R.exprs.length := by rw [hR, hn]; simp
      refine ⟨es.length + 1, hRl, by omega, ?_, h₃ R ⟨more, hR⟩⟩
      simp only [hR, hn]
      rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp)]
      simp
    · have hlt : es.length < (es ++ [ENode.placeCup c.2 a c.1]).length := by simp
      obtain ⟨⟨new, hn⟩, h₂, h₃⟩ := placeCups_placed cs _ _ es.length hlt
      refine ⟨⟨[ENode.placeCup c.2 a c.1] ++ new, by rw [hn, List.append_assoc]⟩, h₂, fun R ⟨more, hR⟩ => ?_⟩
      have hRl : es.length < R.exprs.length := by rw [hR, hn]; simp
      refine ⟨es.length, hRl, ha, ?_, h₃ R ⟨more, hR⟩⟩
      simp only [hR, hn]
      rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp)]
      simp

/-- The cups placed on a content append nodes. -/
theorem placeCups_prefix : ∀ (cups : List (ℕ × ℕ)) (s : CupState), ∃ new, (placeCups s cups).1 = s.1 ++ new
  | [], s => ⟨[], by simp [placeCups]⟩
  | c :: cs, s => by
    obtain ⟨n₁, h₁⟩ : ∃ new, (placeOneCup s c).1 = s.1 ++ new := by
      unfold placeOneCup; split <;> exact ⟨_, rfl⟩
    obtain ⟨n₂, h₂⟩ := placeCups_prefix cs (placeOneCup s c)
    exact ⟨n₁ ++ n₂, by rw [show placeCups s (c :: cs) = placeCups (placeOneCup s c) cs from rfl, h₂, h₁,
      List.append_assoc]⟩

/-- **The faces of the clearing, one by one**: each content of a new face is the old content with its cups placed on
expressions that start with the expressions before, and the expressions of the clearing start with them. -/
theorem clearFaces_placed (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (es : List ENode) (fms : List BVForm),
      (clearFaces r ws x secs fs (es, fms)).1.length = fs.length ∧
      (∃ new, (clearFaces r ws x secs fs (es, fms)).2.1 = es ++ new) ∧
      ∀ k (hk : k < fs.length), ∃ (es' : List ENode) (fms' : List BVForm),
        (∃ pre, es' = es ++ pre) ∧
        (∃ more, (clearFaces r ws x secs fs (es, fms)).2.1 =
          (placeCups (es', fms', fs[k].2.2) (clearFaceCups r ws x secs fs[k])).1 ++ more) ∧
        ((clearFaces r ws x secs fs (es, fms)).1.getD k ([], [], 0)).2.2 =
          (placeCups (es', fms', fs[k].2.2) (clearFaceCups r ws x secs fs[k])).2.2
  | [], es, fms => ⟨rfl, ⟨[], by simp [clearFaces]⟩, fun k hk => absurd hk (by simp)⟩
  | f :: fs, es, fms => by
    set t := placeCups (es, fms, f.2.2) (clearFaceCups r ws x secs f) with ht
    have hc : clearFaces r ws x secs (f :: fs) (es, fms) =
        ((f.1, clearEntries r x secs f, t.2.2) :: (clearFaces r ws x secs fs (t.1, t.2.1)).1,
          (clearFaces r ws x secs fs (t.1, t.2.1)).2) := rfl
    obtain ⟨tnew, htn⟩ : ∃ new, t.1 = es ++ new := placeCups_prefix (clearFaceCups r ws x secs f) (es, fms, f.2.2)
    obtain ⟨L, ⟨new, hn⟩, H⟩ := clearFaces_placed r ws x secs fs t.1 t.2.1
    rw [hc]
    refine ⟨by simp [L], ⟨tnew ++ new, by rw [hn, htn, List.append_assoc]⟩, fun k hk => ?_⟩
    rcases k with _ | k
    · exact ⟨es, fms, ⟨[], by simp⟩, ⟨new, by rw [hn]; rfl⟩, rfl⟩
    · obtain ⟨es', fms', ⟨pre, hp⟩, hm, he⟩ := H k (by simpa using hk)
      exact ⟨es', fms', ⟨tnew ++ pre, by rw [hp, htn, List.append_assoc]⟩, hm, he⟩

section Clear

variable {Cat K} {Kt : OpenKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
  {ws : WordProgram}

/-- **The clearing extends the record.** -/
theorem clearVertex_extends (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws)) :
    r.Extends (r.clearVertex x) ∧ (r.clearVertex x).program = ws ∧
      (r.clearVertex x).exprs = (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).2.1 ∧
      (r.clearVertex x).faces = (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).1 := by
  have e : r.clearVertex x = { r with
      vertexTrees := r.vertexTrees.set (r.hubIndex x)
        (x, RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty))
      stretches := appendStretch r.stretches (r.graph.R x)
        ((ch.takeWhile fun t => t.cornerNames.isEmpty).map fun g => (r.graph.shore.getD x false, g))
      faces := (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).1
      program := ws
      exprs := (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).2.1
      forms := (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).2.2 } := by
    unfold Record.clearVertex; rw [hd]
  obtain ⟨-, more, hws⟩ := clearData_program hd hS.backward hS.treesBelow hS.fit
  obtain ⟨-, ⟨new, hn⟩, -⟩ := clearFaces_placed r ws x (splitCorners (chainToks ch gp)) r.faces r.exprs r.forms
  rw [e]
  exact ⟨⟨⟨more, hws⟩, ⟨new, hn⟩⟩, rfl, rfl, rfl⟩

/-- **The content of a face after the clearing, expanded**: the expansion of its content before the clearing (with
the program of the clearing) with the cups of the face placed one after the other; its items are the old items with
the cups inserted. -/
theorem clearVertex_content_chain (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hs : ClearSpot r x)
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hcov : Record.Covered Cat K r)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hd : r.clearData x = some (ρ, ch, gp, ws))
    {f : ℕ} (hf : f < r.faces.length) :
    (r.clearGrown x).exprLegs K (Record.faceContent (r.clearGrown x) f) =
        some ([], (r.contentIts K hS.contentItems f).flatten) ∧
      ChainFits ws letters (r.contentIts K hS.contentItems f).flatten
        (clearFaceCups r ws x (splitCorners (chainToks ch gp)) r.faces[f]) ∧
      Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f) =
        Cat.chainE ws (Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f))
          (cupChainData Cat ws (r.contentIts K hS.contentItems f).flatten
            (clearFaceCups r ws x (splitCorners (chainToks ch gp)) r.faces[f])) ∧
      (r.clearVertex x).exprLegs K (Record.faceContent (r.clearVertex x) f) =
        some ([], chainItems ws (r.contentIts K hS.contentItems f).flatten
          (clearFaceCups r ws x (splitCorners (chainToks ch gp)) r.faces[f])) := by
  obtain ⟨m, hm, hx⟩ := hs.x_at
  set secs := splitCorners (chainToks ch gp)
  set its := (r.contentIts K hS.contentItems f).flatten
  set cups := clearFaceCups r ws x secs r.faces[f]
  set c₀ := (r.faces[f]).2.2
  obtain ⟨hlc, hfit⟩ := r.contentIts_spec K hS.contentItems hf
  have hc₀ : c₀ < r.exprs.length := by
    obtain ⟨fm, hfm, hn⟩ := hF.2 _ (List.getElem_mem hf); have := (hF.1 fm hfm).1; rw [hn] at this; exact this
  obtain ⟨-, hch, -⟩ := clear_chainFits hs hS hd hm hx hF (List.getElem_mem hf) hlc hfit
  obtain ⟨hext, hprog, hexprs, hfaces⟩ := clearVertex_extends hS hd
  obtain ⟨-, more, hws⟩ := clearData_program hd hS.backward hS.treesBelow hS.fit
  have hon := itemsOn_of_wellTyped hS.typed
  have hg : (r.clearGrown x) = { r with program := ws } := by unfold Record.clearGrown; rw [hd]
  have hgext : r.Extends (r.clearGrown x) := ⟨⟨more, by rw [hg]; exact hws⟩, ⟨[], by rw [hg]; simp⟩⟩
  have hfc₀ : Record.faceContent (r.clearGrown x) f = c₀ := by
    rw [hg]; simp [Record.faceContent, List.getElem?_eq_getElem hf, c₀]
  -- the legs of the old content
  have hl₀ : (r.clearGrown x).exprLegs K c₀ = some ([], its) := by
    rw [exprLegs_extend hK hgext hS.backward hS.exprsBelow hon c₀ hc₀]; exact hlc
  -- the content of the new face
  obtain ⟨hlenF, -, hfaces'⟩ := clearFaces_placed r ws x secs r.faces r.exprs r.forms
  obtain ⟨es', fms', ⟨pre, hpre⟩, ⟨more', hmore⟩, hcont⟩ := hfaces' f hf
  have hc₀' : c₀ < es'.length := by rw [hpre]; simp; omega
  obtain ⟨-, -, hplaced⟩ := placeCups_placed cups es' fms' c₀ hc₀'
  have hP : Record.PlacedAt (r.clearVertex x) c₀ cups (Record.faceContent (r.clearVertex x) f) := by
    have : Record.faceContent (r.clearVertex x) f = (placeCups (es', fms', c₀) cups).2.2 := by
      unfold Record.faceContent; rw [hfaces]; exact hcont
    rw [this]
    exact hplaced _ ⟨more', by rw [hexprs]; exact hmore⟩
  -- the expansion of the old content in the cleared record
  obtain ⟨X, hX⟩ := Record.plusFrom_some hl hold hS.typed hcov hlc
  have hE := progExt_of_extends Cat hCat hS.backward hext
  obtain ⟨new, hn⟩ := hext.exprs
  have key := PlusCatalogue.plusFrom_ren hE (PlusCatalogue.legTag_legRen Cat hE.flat) K hK (r.exprLegs K)
    ((r.clearVertex x).exprLegs K) r.exprs new
    (fun j hj => exprLegs_extend hK hext hS.backward hS.exprsBelow hon j hj)
    (fun j _ x hx => hon j x hx) (fun i hi => hS.exprBackward i hi) hS.exprsBelow (fun e he => hcov e he) c₀ hc₀
  rw [hX, ← hn] at key
  have hE₀ : Record.nodeTagged Cat K (r.clearGrown x) c₀ =
      renameP (Cat.plusRen r.program (r.clearVertex x).program) X := by
    rw [nodeTagged_extend_grow hCat hK hS.growInv hcov hgext hc₀]
    unfold Record.nodeTagged; rw [hX]
    show renameP (Cat.plusRen r.program (r.clearGrown x).program) X = _
    rw [hg, hprog]
  have hlr : (r.clearVertex x).exprLegs K c₀ = some ([], its) := by
    rw [exprLegs_extend hK hext hS.backward hS.exprsBelow hon c₀ hc₀]; exact hlc
  have hch' : ChainFits (r.clearVertex x).program letters its cups := by rw [hprog]; exact hch
  obtain ⟨h₁, h₂⟩ := placedAt_tagged Cat K (r.clearVertex x) letters cups c₀ _ its _ hP hlr key hch'
  refine ⟨by rw [hfc₀]; exact hl₀, hch, ?_, by rw [h₂, hprog]⟩
  unfold Record.nodeTagged
  rw [h₁, hfc₀, ← Record.nodeTagged.eq_def, hE₀, hprog]
  rfl

end Clear

end SymPlGH.Paper.Section14Record
