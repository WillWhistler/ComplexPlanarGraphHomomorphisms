module

public import SymPlGH.Paper.Section14RecordMoveShadedCoarseEntries
public import SymPlGH.Paper.Section14RecordMoveShadedStubWords

/-!
# The content of the merged face after the shaded bigon with its forms (proof of Lemma 14.23, `Boxes`)

The content of the merged face of the move with its forms reads the strings after the move of the reading of the
merged face (`Record.sbF_merged_content`), and its items, regrouped as the normal forms merge them, have the letters of
the items of that reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **Groups merged in neighbouring blocks** can be regrouped along the blocks. -/
theorem regroup_exists {α : Type} (f : α → Word) : ∀ (B : List (List Word)) (G : List α), G.map f = B.flatten →
    ∃ its : List (List α), its.flatten = G ∧ its.map (fun l => (l.map f).flatten) = B.map List.flatten
  | [], G, h => ⟨[], by simpa using h, rfl⟩
  | b :: B, G, h => by
    rw [List.flatten_cons] at h
    obtain ⟨G₁, G₂, rfl, e₁, e₂⟩ := List.map_eq_append_iff.mp h
    obtain ⟨its, h₁, h₂⟩ := regroup_exists f B G₂ e₂
    exact ⟨G₁ :: its, by simp [h₁], by simp [h₂, e₁]⟩


namespace Record

section Content

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D}

/-- An item of the merged face reads the same string after the move with or without its forms. -/
theorem sbF_itemWord_merged (hI : RunInv K r) {d : ℕ} (hS : SBShape r d) {Kt₂ : OpenKit} {letters₂ : List ℕ}
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt₂ letters₂ bank Gen) :
    ∀ it ∈ Record.faceReading (r.sbMerged d), (r.sbF d ops).itemWord it = (r.sb d).itemWord it := by
  intro it hit
  have hmem : it ∈ (r.sb d).allItems :=
    List.mem_flatMap.mpr ⟨r.sbMerged d, sb_merged_mem r d, by simpa [Record.faceReading] using hit⟩
  obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (sb_itemsOfTrees hI hS it hmem)
  have hn := (RTree.mem_ritems t (sb_trees_fine hI d t ht).1 it hit').2
  rw [Record.itemWord_eq, Record.itemWord_eq]
  obtain ⟨more, hm, -⟩ := sbF_program r d ops
  show wordOf (r.sbF d ops).program _ it = _
  rw [hm, wordOf_append _ hn]
  rfl

/-- **The content of the merged face after the shaded bigon with its forms** (proof of Lemma 14.23, `Boxes`): its
items, regrouped as the normal forms merge the items of the merged reading, have the letters of the items of the
merged face, and it reads their strings. -/
theorem sbF_merged_content (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ}
    {e₀ : D} {pl : BBPlan D} (dat : BBData ((st.liftAt c).bbNorm e₀) pl)
    (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀)) (he : pl.e₁ = e₀)
    (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hfs : r.FormsSound K Kt) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d) (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d)) :
    (∃ its : List (List Item), (r.sbF d ops).exprLegs K ((r.sbPipe d ops).contentOf 0) = some ([], its.flatten) ∧
      List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord (r.sbF d ops).program l).length =
        ((r.sbF d ops).program.word it.node).length) (Record.faceReading (r.sbMerged d)) its) ∧
    (nodeValue K (r.sbF d ops) ((r.sbPipe d ops).contentOf 0)).tgt =
      (Record.faceReading (r.sbMerged d)).flatMap (r.sbF d ops).itemWord := by
  obtain ⟨hG, hFW, -, -⟩ := sbPipe_words_blocks hK hdim PL ops hrot M hbl hI hfs hon hFS hS hR₁ hR₂ hblk
  obtain ⟨fm, hfo, S, G, hc, -, hW, -⟩ := hFW
  obtain ⟨hfm, hnode⟩ := Record.formOfNode_mem_node hfo
  rw [hnode] at hc
  have hE := sb_entries_ok hd hu hp spot hI hs dat inv₁ he he₀ hS hFS hdc hFd hRR
  obtain ⟨B, hB₁, hB₂⟩ := sb_merged_coarse_of_entries hI d hS hE
  have hGB : G.map (itemsWord (r.sbPipe d ops).program) = B.flatten := by rw [← hW, hB₁]
  obtain ⟨its', h₁, h₂⟩ := regroup_exists _ B G hGB
  have hiw := sbF_itemWord_merged hI hS ops
  have hmapF : (Record.faceReading (r.sbMerged d)).map (r.sbF d ops).itemWord = B.map List.flatten := by
    rw [← hB₂]; exact List.map_congr_left hiw
  refine ⟨⟨its'.map List.flatten, ?_, ?_⟩, ?_⟩
  · show (r.sbPipe d ops).exprLegs K _ = _
    rw [hc, ← List.flatten_flatten, h₁]
  · have e1 : ∀ l : List (List Item), itemsWord (r.sbF d ops).program l.flatten =
        (l.map (itemsWord (r.sbPipe d ops).program)).flatten := fun l => itemsWord_flatten_map _ l
    have k1 : (its'.map List.flatten).map (fun l => (itemsWord (r.sbF d ops).program l).length) =
        (B.map List.flatten).map List.length := by
      rw [← h₂, List.map_map, List.map_map]
      exact List.map_congr_left fun l _ => by simp only [Function.comp_apply]; rw [e1]
    have key : (Record.faceReading (r.sbMerged d)).map (fun it => ((r.sbF d ops).program.word it.node).length) =
        (its'.map List.flatten).map (fun l => (itemsWord (r.sbF d ops).program l).length) := by
      rw [k1, ← hmapF, List.map_map]
      exact List.map_congr_left fun it _ => (itemWord_length (r.sbF d ops) it).symm
    exact (forall₂_of_map_eq key).imp fun _ _ h => h.symm
  · obtain ⟨src, tgt, he', -, ht, -⟩ := hG.old.typed fm.node (hG.sound fm hfm).1
    rw [hnode, hc] at he'
    simp only [Option.some.injEq, Prod.mk.injEq] at he'
    obtain ⟨-, rfl⟩ := he'
    show (nodeValue K (r.sbPipe d ops) _).tgt = _
    rw [← hnode, ← ht, itemsWord_flatten_map, ← hW, ← List.flatMap_def,
      sbF_merged_words hd hu hp spot hI hs dat inv₁ he he₀ hS hFS hdc hFd hRR ops]

end Content

end Record

end SymPlGH.Paper.Section14Record
