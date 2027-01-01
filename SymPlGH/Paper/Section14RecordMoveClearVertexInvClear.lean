module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvFold
public import SymPlGH.Paper.Section14RecordMoveClearVertexCounts
public import SymPlGH.Paper.Section14RecordMoveWBPieces

/-!
# The clearing of a vertex as cups placed face by face (proof of Lemma 14.23, `Boxes`)

The clearing of a vertex (`Record.clearVertex`) is the record with the cleared trees, the new program and the new
entries of the faces, with the old expressions and forms (`Record.clearBase`), followed by the cups of every face
placed in its content, face after face (`Record.cupAll`; `clearVertex_eq_cupAll`). The base keeps the invariants of
the expressions and the forms of the record (`clearBase_cupInv`): the program only grows.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The cleared record before its cups**: the cleared trees, the program `ws` and the new entries, with the old
expressions, forms and contents. -/
def Record.clearBase (r : Record) (x : ℕ) (ch : List RTree) (gp : List (Option ℕ)) (ws : WordProgram) : Record :=
  { r with
    vertexTrees := r.vertexTrees.set (r.hubIndex x)
      (x, RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty))
    stretches := appendStretch r.stretches (r.graph.R x)
      ((ch.takeWhile fun t => t.cornerNames.isEmpty).map fun g => (r.graph.shore.getD x false, g))
    faces := r.faces.map fun f => (f.1, clearEntries r x (splitCorners (chainToks ch gp)) f, f.2.2)
    program := ws }

/-- The cups of the face at the place `k` in the clearing. -/
def Record.clearCupsOf (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) (k : ℕ) : List (ℕ × ℕ) :=
  clearFaceCups r ws x secs (r.faces.getD k ([], [], 0))

theorem cupSteps_eq : ∀ (cups : List (ℕ × ℕ)) (R : Record) (fi : ℕ), fi < R.faces.length →
    R.cupSteps fi cups =
      { R with
        exprs := (placeCups (R.exprs, R.forms, R.cvFaceContent fi) cups).1
        forms := (placeCups (R.exprs, R.forms, R.cvFaceContent fi) cups).2.1
        faces := R.faces.modify fi fun f => (f.1, f.2.1, (placeCups (R.exprs, R.forms, R.cvFaceContent fi) cups).2.2) }
  | [], R, fi, hfi => by
    have hf : R.faces.modify fi (fun f => (f.1, f.2.1, R.cvFaceContent fi)) = R.faces := by
      refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
      simp only [List.getElem_modify]
      split
      · next h => subst h; simp [Record.cvFaceContent, List.getElem?_eq_getElem hfi]
      · rfl
    simp only [Record.cupSteps, List.foldl_nil, placeCups, hf]
  | c :: cs, R, fi, hfi => by
    have h₁ : R.cupSteps fi (c :: cs) = (R.cupStep fi c).cupSteps fi cs := rfl
    have hfi₁ : fi < (R.cupStep fi c).faces.length := by simpa [Record.cupStep] using hfi
    rw [h₁, cupSteps_eq cs (R.cupStep fi c) fi hfi₁]
    have hc : (R.cupStep fi c).cvFaceContent fi = (placeOneCup (R.exprs, R.forms, R.cvFaceContent fi) c).2.2 := by
      simp [Record.cupStep, Record.cvFaceContent, List.getElem?_eq_getElem hfi]
    have hp : placeCups (R.exprs, R.forms, R.cvFaceContent fi) (c :: cs) =
        placeCups (placeOneCup (R.exprs, R.forms, R.cvFaceContent fi) c) cs := rfl
    simp only [hc, hp]
    have hs : placeOneCup (R.exprs, R.forms, R.cvFaceContent fi) c =
        ((R.cupStep fi c).exprs, (R.cupStep fi c).forms, (placeOneCup (R.exprs, R.forms, R.cvFaceContent fi) c).2.2) :=
      rfl
    rw [hs]
    simp only [Record.cupStep, List.modify_modify_eq]
    rfl

/-- **The cups of the remaining faces placed face by face are the faces of `clearFaces`.** -/
theorem cupAll_clearFaces (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (R : Record) (m : ℕ), R.faces.length = m + fs.length →
      R.faces.drop m = fs.map (fun f => (f.1, clearEntries r x secs f, f.2.2)) →
      (∀ i < fs.length, r.clearCupsOf ws x secs (m + i) = clearFaceCups r ws x secs (fs.getD i ([], [], 0))) →
      R.cupAll (r.clearCupsOf ws x secs) m fs.length =
        { R with
          faces := R.faces.take m ++ (clearFaces r ws x secs fs (R.exprs, R.forms)).1
          exprs := (clearFaces r ws x secs fs (R.exprs, R.forms)).2.1
          forms := (clearFaces r ws x secs fs (R.exprs, R.forms)).2.2 }
  | [], R, m, hl, _, _ => by
    simp only [List.length_nil, Nat.add_zero] at hl
    simp only [clearFaces, List.append_nil, List.take_of_length_le (le_of_eq hl)]
    rfl
  | f :: fs, R, m, hl, hd, hc => by
    have hm : m < R.faces.length := by simp at hl; omega
    have hRm : R.faces[m] = (f.1, clearEntries r x secs f, f.2.2) := by
      have := congrArg List.head? hd
      rw [List.head?_drop, List.getElem?_eq_getElem hm] at this
      simpa using this
    have hcont : R.cvFaceContent m = f.2.2 := by simp [Record.cvFaceContent, List.getElem?_eq_getElem hm, hRm]
    have hcm : r.clearCupsOf ws x secs m = clearFaceCups r ws x secs f := by
      simpa using hc 0 (by simp)
    have e₁ : R.cupAll (r.clearCupsOf ws x secs) m (f :: fs).length =
        (R.cupSteps m (r.clearCupsOf ws x secs m)).cupAll (r.clearCupsOf ws x secs) (m + 1) fs.length := rfl
    rw [e₁, cupSteps_eq _ R m hm, hcm, hcont]
    set t := placeCups (R.exprs, R.forms, f.2.2) (clearFaceCups r ws x secs f) with ht
    rw [cupAll_clearFaces r ws x secs fs _ (m + 1) (by simp at hl ⊢; omega) ?_ ?_]
    · simp only [clearFaces]
      congr 1
      rw [← ht]
      have : (R.faces.modify m fun f => (f.1, f.2.1, t.2.2)).take (m + 1) =
          R.faces.take m ++ [(f.1, clearEntries r x secs f, t.2.2)] := by
        refine List.ext_getElem (by simp; omega) fun k h₁ h₂ => ?_
        simp only [List.getElem_take, List.getElem_modify, List.getElem_append]
        by_cases hk : k < m
        · simp only [show m ≠ k by omega, ite_false]
          rw [dite_cond_eq_true (by simp; omega)]
        · have : k = m := by simp at h₁; omega
          subst this
          simp [hRm]
      rw [this, List.append_assoc]
      rfl
    · rw [← List.drop_drop]
      have : (R.faces.modify m fun f => (f.1, f.2.1, t.2.2)).drop m =
          (f.1, clearEntries r x secs f, t.2.2) :: R.faces.drop (m + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp [hRm, List.drop_modify_of_lt]
      rw [this, List.drop_one, List.tail_cons, ← List.drop_drop, hd]
      simp
    · intro i hi
      have := hc (i + 1) (by simp; omega)
      rw [show m + (i + 1) = m + 1 + i by omega] at this
      simpa using this

/-- **The clearing of a vertex is its base with the cups of every face placed in its content.** -/
theorem clearVertex_eq_cupAll {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
    (h : r.clearData x = some (ρ, ch, gp, ws)) :
    r.clearVertex x =
      (r.clearBase x ch gp ws).cupAll (r.clearCupsOf ws x (splitCorners (chainToks ch gp))) 0 r.faces.length := by
  have e := cupAll_clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.clearBase x ch gp ws) 0
    (by simp [Record.clearBase]) (by simp [Record.clearBase]) (fun i _ => by simp [Record.clearCupsOf])
  rw [e]
  unfold Record.clearVertex
  rw [h]
  rfl

theorem cvNodesBelow_mono {b b' : ℕ} (hb : b ≤ b') : ∀ e : ENode, e.NodesBelow b → e.NodesBelow b'
  | .fixed _ s g, h => ⟨fun p hp => by have := h.1 p hp; omega, fun p hp => by have := h.2 p hp; omega⟩
  | .cup p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .placeCup p _ _, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .close _ _ p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .ident p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .fixedMap _ s g, h => ⟨fun p hp => by have := h.1 p hp; omega, fun p hp => by have := h.2 p hp; omega⟩
  | .transport p _ _, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .detached t _, h => RTree.nodesBelow_mono hb t h
  | .juxt _ _, _ => trivial
  | .rotate _ _, _ => trivial
  | .apply _ _, _ => trivial
  | .scalar _ _, _ => trivial
  | .mtensor _ _, _ => trivial
  | .mcomp _ _, _ => trivial
  | .bend _ _, _ => trivial
  | .rotMap _ _ _ _, _ => trivial

theorem below_congr_exprs {r s : Record} (he : r.exprs = s.exprs) : ∀ f u, r.below f u = s.below f u
  | 0, _ => rfl
  | f + 1, u => by
    rw [Record.below.eq_2, Record.below.eq_2, he]
    congr 1
    exact List.flatMap_congr fun c _ => below_congr_exprs he f c

section Base

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {x : ℕ} {ch : List RTree}
  {gp : List (Option ℕ)} {ws : WordProgram}

theorem clearBase_extends (hws : ∃ more, ws = r.program ++ more) : r.Extends (r.clearBase x ch gp ws) :=
  ⟨hws, ⟨[], by simp [Record.clearBase]⟩⟩

theorem clearBase_contents : (r.clearBase x ch gp ws).faces.map (fun f => f.2.2) = r.faces.map (fun f => f.2.2) := by
  simp [Record.clearBase, Function.comp_def]

theorem mem_clearBase_contents {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ (r.clearBase x ch gp ws).faces) :
    ∃ f₀ ∈ r.faces, f₀.2.2 = f.2.2 := by
  simp only [Record.clearBase, List.mem_map] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  exact ⟨f₀, hf₀, rfl⟩

/-- **The base of the clearing keeps the invariants of the expressions and the forms**: the program only grows. -/
theorem clearBase_cupInv (hK : K.DetachedLocal) (hS : StageInv K letters r) (hF : r.FormsSound K Kt)
    (hws : ∃ more, ws = r.program ++ more) (hB : Backward ws) : CupInv K Kt (r.clearBase x ch gp ws) := by
  have hE := clearBase_extends (x := x) (ch := ch) (gp := gp) hws
  have hO : OldExprs K r := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  have hle := hE.programLength_le
  have hnv : ∀ i < r.exprs.length, nodeValue K (r.clearBase x ch gp ws) i = nodeValue K r i := fun i hi =>
    nodeValue_extend hK hE hS.backward hS.exprsBelow i hi
  have hlg : ∀ i < r.exprs.length, (r.clearBase x ch gp ws).exprLegs K i = r.exprLegs K i := fun i hi =>
    exprLegs_extend hK hE hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) i hi
  have hfl : ∀ fm ∈ r.forms, fm.node < r.exprs.length ∧ fm.map < r.exprs.length := fun fm hfm =>
    ⟨(hF.1 fm hfm).1, (hF.1 fm hfm).2.1⟩
  have hex : (r.clearBase x ch gp ws).exprs = r.exprs := rfl
  have hfo : (r.clearBase x ch gp ws).forms = r.forms := rfl
  refine ⟨hB, fun e he => cvNodesBelow_mono hle e (hS.exprsBelow e he), hS.exprLinear, hS.exprBackward,
    ⟨by rw [clearBase_contents]; exact hS.contentsFree.1, fun f hf => ?_⟩, fun fm hfm => ?_, hS.formsNodup,
    fun fm hfm => ?_, hS.formsInBanks, fun fm hfm => ?_,
    exprTyped_extend hO hE hS.exprTyped hS.exprBackward fun i hi hold => absurd hi (by rw [hex]; omega),
    fixedArity_extend hE hS.exprsBelow hS.fixedArity (new := []) (by rw [hex, List.append_nil]) (by simp),
    wellTyped_extend hO hE fun i hold hi => absurd hi (by rw [hex]; omega), ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨f₀, hf₀, he⟩ := mem_clearBase_contents hf
    rw [← he]; exact hS.contentsFree.2 f₀ hf₀
  · obtain ⟨h₁, h₂, h₃⟩ := hS.mapsFree fm hfm
    refine ⟨h₁, h₂, fun f hf => ?_⟩
    obtain ⟨f₀, hf₀, he⟩ := mem_clearBase_contents hf
    rw [← he]; exact h₃ f₀ hf₀
  · obtain ⟨src, tgt, h₁, h₂⟩ := hS.formItems fm hfm
    exact ⟨src, tgt, by rw [hlg _ (hfl fm hfm).1, h₁], by rw [hlg _ (hfl fm hfm).2, h₂]⟩
  · rw [hnv _ (hfl fm hfm).2]; exact hS.formsGen fm hfm
  · rw [clearBase_contents]
    have := hS.belowSep.1
    rwa [show (r.clearBase x ch gp ws).below = r.below from funext fun f => funext fun u => below_congr_exprs hex f u]
  · have := hS.belowSep.2.1
    rwa [show (r.clearBase x ch gp ws).below = r.below from funext fun f => funext fun u => below_congr_exprs hex f u]
  · intro f hf fm hfm hne y hy hy'
    obtain ⟨f₀, hf₀, he⟩ := mem_clearBase_contents hf
    rw [show (r.clearBase x ch gp ws).below = r.below from funext fun f => funext fun u => below_congr_exprs hex f u]
      at hy hy'
    rw [← he] at hy
    exact hS.belowSep.2.2 f₀ hf₀ fm hfm (he ▸ hne) y hy hy'
  · rw [formsSound_iff]
    refine ⟨fun fm hfm => ?_, fun f hf => ?_⟩
    · obtain ⟨n1, n2, hsrc, hfo'⟩ := (formsSound_iff K Kt r).mp hF |>.1 fm hfm
      refine ⟨n1, n2, ?_⟩
      rw [hnv _ n1, hnv _ n2]
      exact ⟨hsrc, hfo'⟩
    · obtain ⟨f₀, hf₀, he⟩ := mem_clearBase_contents hf
      obtain ⟨fm, hfm, hn⟩ := hF.2 f₀ hf₀
      exact ⟨fm, hfm, hn.trans he⟩

end Base

end SymPlGH.Paper.Section14Record
