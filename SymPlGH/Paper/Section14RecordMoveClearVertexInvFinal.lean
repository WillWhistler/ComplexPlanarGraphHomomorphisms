module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvMain

/-!
# The record after the clearing of a vertex (proof of Theorem 14.10, `Clearing`; Lemma 14.23)

The clearing of a vertex is its base followed by the cups of every face (`clearVertex_eq_cupAll`); the cups fit
(`clear_chainFits`), so the record after the clearing keeps the invariants of the expressions and the forms, and the
content of every face has the letters and the target items of its new reading (`clearVertex_cups`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped List

section Final

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree}
  {gp : List (Option ℕ)} {ws : WordProgram}

/-- The items of the content of the face at the place `k`, item by item of its reading. -/
def Record.contentIts (K : RecordKit) (r : Record) (hC : r.ContentItems K) (k : ℕ) : List (List Item) :=
  if h : k < r.faces.length then Classical.choose (hC _ (List.getElem_mem h)) else []

theorem Record.contentIts_spec (K : RecordKit) (r : Record) (hC : r.ContentItems K) {k : ℕ}
    (h : k < r.faces.length) :
    r.exprLegs K (r.faces[k]).2.2 = some ([], (r.contentIts K hC k).flatten) ∧
      List.Forall₂ (fun (it : RItem) (l : List Item) =>
        (itemsWord r.program l).length = (r.program.word it.node).length)
        (Record.faceReading r.faces[k]) (r.contentIts K hC k) := by
  unfold Record.contentIts
  rw [dif_pos h]
  exact Classical.choose_spec (hC _ (List.getElem_mem h))

/-- **The record after the clearing of a vertex**: it keeps the invariants of the expressions and the forms, the
program of the clearing, the cleared trees, the darts of the faces with the new entries, and two nodes are written
for each cup; the content of every face has the letters of its new reading and target items standing at its items. -/
theorem clearVertex_cups (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f) (hs : ClearSpot r x) (hS : StageInv K letters r)
    (hF : r.FormsSound K Kt) (hd : r.clearData x = some (ρ, ch, gp, ws)) :
    CupInv K Kt (r.clearVertex x) ∧ (r.clearVertex x).program = ws ∧
      (r.clearVertex x).vertexTrees = (r.clearBase x ch gp ws).vertexTrees ∧
      (r.clearVertex x).stretches = (r.clearBase x ch gp ws).stretches ∧
      (r.clearVertex x).faces.map (fun f => (f.1, f.2.1)) =
        r.faces.map (fun f => (f.1, clearEntries r x (splitCorners (chainToks ch gp)) f)) ∧
      (∃ new : List ENode, (r.clearVertex x).exprs = r.exprs ++ new ∧
        new.length = 2 * ((List.range r.faces.length).map fun i =>
          (r.clearCupsOf ws x (splitCorners (chainToks ch gp)) i).length).sum) ∧
      ∀ f ∈ (r.clearVertex x).faces,
        (nodeValue K (r.clearVertex x) f.2.2).tgt = (Record.faceReading f).flatMap (r.clearVertex x).itemWord ∧
        ∃ its : List (List Item), (r.clearVertex x).exprLegs K f.2.2 = some ([], its.flatten) ∧
          List.Forall₂ (fun (it : RItem) (l : List Item) =>
            (itemsWord (r.clearVertex x).program l).length = ((r.clearVertex x).program.word it.node).length)
            (Record.faceReading f) its := by
  obtain ⟨m, hm, hx⟩ := hs.x_at
  obtain ⟨hB, hW, -⟩ := chains_ext hs hS hd
  set secs := splitCorners (chainToks ch gp)
  set R0 := r.clearBase x ch gp ws
  set N := r.faces.length
  have hI0 := clearBase_cupInv (x := x) (ch := ch) (gp := gp) hK hS hF hW hB
  have hE : r.Extends R0 := clearBase_extends hW
  have hlenR0 : R0.faces.length = N := by simp [R0, Record.clearBase, N]
  have hR0k : ∀ k (hk : k < N), R0.cvFaceContent k = (r.faces[k]).2.2 := by
    intro k hk; simp [R0, Record.cvFaceContent, Record.clearBase, List.getElem?_eq_getElem hk]
  have hcl : ∀ k (hk : k < N), (r.faces[k]).2.2 < r.exprs.length := by
    intro k hk
    obtain ⟨fm, hfm, hn⟩ := hF.2 _ (List.getElem_mem hk); exact hn ▸ (hF.1 fm hfm).1
  have hlg : ∀ i < r.exprs.length, R0.exprLegs K i = r.exprLegs K i := fun i hi =>
    exprLegs_extend hK hE hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) i hi
  have hnv : ∀ i < r.exprs.length, nodeValue K R0 i = nodeValue K r i := fun i hi =>
    nodeValue_extend hK hE hS.backward hS.exprsBelow i hi
  have hcups : ∀ k (hk : k < N), r.clearCupsOf ws x secs k = clearFaceCups r ws x secs r.faces[k] := by
    intro k hk; simp [Record.clearCupsOf, List.getElem?_eq_getElem hk]
  have hfits : ∀ k (hk : k < N), ItsFit ws (r.faceAtoms x secs (splitAC ((r.cvTree x).midA none r.cvState)) r.faces[k])
      (r.contentIts K hS.contentItems k) ∧
      ChainFits ws letters (r.contentIts K hS.contentItems k).flatten (clearFaceCups r ws x secs r.faces[k]) ∧
      chainItems ws (r.contentIts K hS.contentItems k).flatten (clearFaceCups r ws x secs r.faces[k]) =
        (expandIts (r.faceAtoms x secs (splitAC ((r.cvTree x).midA none r.cvState)) r.faces[k])
          (r.contentIts K hS.contentItems k)).flatten := fun k hk =>
    clear_chainFits hs hS hd hm hx hF (List.getElem_mem hk) (r.contentIts_spec K hS.contentItems hk).1
      (r.contentIts_spec K hS.contentItems hk).2
  have hspec := cupAll_spec hK hdim PL M (r.clearCupsOf ws x secs) (fun k => (r.contentIts K hS.contentItems k).flatten)
    N R0 0 hI0 (by omega) (fun i hi => by
      simp only [Nat.zero_add]
      refine ⟨by rw [hR0k i hi, hlg _ (hcl i hi)]; exact (r.contentIts_spec K hS.contentItems hi).1, ?_⟩
      rw [hcups i hi]; exact (hfits i hi).2.1)
  rw [clearVertex_eq_cupAll hd]
  obtain ⟨I, P, G, V, S, Q, F, ⟨new, e, l⟩, X, O, OLD⟩ := hspec
  have hF' : (R0.cupAll (r.clearCupsOf ws x secs) 0 N).faces.map (fun f => (f.1, f.2.1)) =
      r.faces.map (fun f => (f.1, clearEntries r x secs f)) := by
    rw [F]; simp [R0, Record.clearBase, Function.comp_def]
    try (intros; rfl)
  refine ⟨I, P, V, S, hF', ⟨new, e, by simpa using l⟩, fun f hf => ?_⟩
  set Fin := R0.cupAll (r.clearCupsOf ws x secs) 0 N
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
  have hkN : k < N := by
    have := congrArg List.length hF'; simp at this; omega
  have hcomp := congrArg (fun L => L[k]?) hF'
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkN, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at hcomp
  obtain ⟨-, hent⟩ := hcomp
  have hcont : Fin.faces[k].2.2 = Fin.cvFaceContent k := by
    simp [Record.cvFaceContent, List.getElem?_eq_getElem hk]
  have hread : Record.faceReading Fin.faces[k] =
      Record.faceReading ((r.faces[k]).1, clearEntries r x secs r.faces[k], Fin.cvFaceContent k) := by
    simp [Record.faceReading, hent]
  obtain ⟨X₁, X₂⟩ := X k hkN
  simp only [Nat.zero_add] at X₁ X₂
  have htr : Fin.rtrees = R0.rtrees := by unfold Record.rtrees; rw [V, S]
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := face_atoms hs hS hd (r'' := Fin) htr P hm hx (List.getElem_mem hkN)
    (Fin.cvFaceContent k)
  rw [hcont, hread]
  refine ⟨?_, ?_⟩
  · rw [X₂, insCups_tgt, hR0k k hkN, hnv _ (hcl k hkN), hS.contentWord _ (List.getElem_mem hkN),
      ← cvFlatMap_eq_of_forall₂ a₄, hcups k hkN, ← a₅]
    have := a₂.insW_atoms ws [] []
    simp only [List.nil_append, List.append_nil, List.length_nil] at this
    show insW R0.program _ _ = _
    rw [show R0.program = ws from rfl, this, a₁.atomsWord_eq]
  · obtain ⟨chunks, hc₁, hc₂⟩ := a₁.chunks _ (hfits k hkN).1
    refine ⟨chunks, ?_, ?_⟩
    · rw [X₁, hcups k hkN, show R0.program = ws from rfl, (hfits k hkN).2.2, hc₂]
    · rw [P]
      change List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord ws l).length = (ws.word it.node).length) _ _
      exact cvForall₂_imp_right_mem hc₁ fun it l _ h => by rw [h, length_itemWord_S, P]; rfl

end Final

end SymPlGH.Paper.Section14Record
