module

public import SymPlGH.Even.Direct.LabelsCoveredOwners
public import SymPlGH.Even.Direct.TerminalMembers

/-!
# The nodes of the strands of the owners of a terminal state

Lemma 14.34 (the letters of an owner are read through the keys
of their strands).

In the decorated replay of the terminal datum of a state, the segment of a letter of an owner recipe has the node of
the key of the letter (`segRef_terminal`), and the keys of the letters of one strand have one node
(`letterKey_fst_of_linked`). A place of the target of an owner has the node of a port segment, a leaf of the ribbon of
the port: the label of its decorated letter is the label of a place of the drawing, read at a node
(`portKey_label_read`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

section Keys

variable {listOne tsrc} {p : MacroState} (hF : SegFacts listOne tsrc p)

include hF

/-- **The keys of the letters of one strand of an owner have one node** (Lemma 14.34). -/
theorem letterKey_fst_of_linked {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    {x y : ℕ × ℕ} (h : r.Linked p.1.1 listOne tsrc x y) :
    (letterKey listOne tsrc p v r x).1 = (letterKey listOne tsrc p v r y).1 := by
  unfold Expr.Linked at h
  induction h with
  | rel x y hxy =>
      obtain ⟨φ, hJ⟩ := hxy
      rw [letterKey_of_joins hF hv hr hJ]
      split_ifs <;> rfl
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The segment of a letter of an owner has the node of its key** in the decorated replay of the terminal datum. -/
theorem segRef_terminal {L : ExactFieldPresentation} {R : RecordDatum L} (rail : Letter → Bool)
    (NT : NodeTables R.signature) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    {x : ℕ × ℕ} (hx : x ∈ Expr.positions p.1.1 r) :
    segRef ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p) x =
      ((letterKey listOne tsrc p v r x).1, 0, (letterKey listOne tsrc p v r x).2.1) := by
  obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
  obtain ⟨rfl, hlt⟩ := (Expr.mem_posWord p.1.1).mp hxa
  have hseg := segsAt_terminal (rail := rail) (NT := NT) hF hv hr ha
  simp only [segRef, hseg, List.getD_eq_getElem?_getD, List.getElem?_map]
  simp [Expr.posWord, hlt]

omit hF in
/-- **A port segment of a node is read by a letter with the label of a place of the drawing**, read at a node
(Lemma 14.34): the node of a port segment is a leaf of the ribbon of its port, carrying the label of its place
in the replay of the starts; every decorated letter of that node carries it, and it is the label of a read of a node. -/
theorem portSeg_label_read (hhist : p.StartsHistory) (hwf : p.1.WellFormed) (hopp : p.1.OppositeEnds)
    (dd : MacroState → RecipeDatum) (endOf : ℕ → Bool) (n : MacroVertex → ℕ) {v : MacroVertex}
    (hv : v ∈ p.1.2.2) {s : ℕ × Bool × Bool × ℕ} (hs : s ∈ portSegsZero p v) (o : Bool) {t' : DecoLetter}
    (ht : (decoWordAt (compressDeco (derivedProg dd) wrapperAddr p) s.1 o)[0]? = some t') :
    ∃ v' ∈ p.1.2.2, ∃ m ∈ readsMarks (compressDeco (derivedProg dd) wrapperAddr p)
      endOf v'.2 (n v') (startPieces (derivedProg dd) wrapperAddr p), m.1 = t'.2.1 := by
  obtain ⟨extra, hext⟩ := prog_eq_ribbonProgram_append dd p
  -- the decorated letter of the node carries the label of the node
  have hseg := portSegsZero_segLetter hhist hwf hv extra
  obtain ⟨k, hk, hks⟩ := List.getElem_of_mem hs
  have hkl : k < (v.2.flatMap (portWord (macroWord p.1))).length := hseg.length_eq ▸ hk
  have hSL : decoWordAt (compressDeco (derivedProg dd) wrapperAddr p) s.1 s.2.1 =
      [((v.2.flatMap (portWord (macroWord p.1)))[k], nodeLabel p s.1, [])] := by
    have := hseg.get hk hkl
    simp only [List.get_eq_getElem, hks] at this
    rw [hext]
    exact this
  have hlen : (compressDeco (derivedProg dd) wrapperAddr p).len s.1 = 1 := by
    have h := congrArg List.length hSL
    rw [length_decoWordAt] at h
    simpa using h
  have hlab : t'.2.1 = nodeLabel p s.1 := by
    have h := label_decoWordAt_flip hlen o s.2.1 ht
    rw [hSL] at h
    simpa using h.symm
  -- the node is a leaf of the ribbon of a port, at a place of the drawing
  obtain ⟨q, hq, x', hx', hsx⟩ := mem_portSegsZero hs
  have he : q.1 ∈ p.1.2.1.map Prod.fst := hwf.ports v hv q hq
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx'
  have hrib := congrArg (fun L => L[j]?) (occs_ribbon_labels p he)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, hjx, Option.map_some] at hrib
  obtain ⟨t, ht', htl⟩ := Option.map_eq_some_iff.mp hrib.symm
  have hpl : positionLabel p (q.1, j) = some (nodeLabel p x'.1) := by
    unfold positionLabel
    simp only [ht', Option.map_some, Option.some.injEq]
    have := congrArg (fun z : LabelSeg => z.1) htl
    simpa using this
  have hds := mem_drawingStarts_of_positionLabel hhist he hpl
  obtain ⟨v', hv', m, hm, hml⟩ := exists_readsMarks_label (fun p' => derivedProg_eq dd p') hopp endOf n hds hpl
  exact ⟨v', hv', m, hm, by rw [hml, hlab, hsx]⟩

/-- **A place of the target of an owner has the node of a port segment**, whose decorated letters carry the label of a
place of the drawing, read at a node (Lemma 14.34). -/
theorem portKey_label_read (hopp : p.1.OppositeEnds) (dd : MacroState → RecipeDatum) (endOf : ℕ → Bool)
    (n : MacroVertex → ℕ) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    {K : ℕ} {x : ℕ × ℕ} {b' : Bool} (hK : (r.tgtPos p.1.1)[K]? = some (x, b')) (o : Bool) {t' : DecoLetter}
    (ht : (decoWordAt (compressDeco (derivedProg dd) wrapperAddr p) (letterKey listOne tsrc p v r x).1 o)[0]? =
      some t') :
    ∃ v' ∈ p.1.2.2, ∃ m ∈ readsMarks (compressDeco (derivedProg dd) wrapperAddr p)
      endOf v'.2 (n v') (startPieces (derivedProg dd) wrapperAddr p), m.1 = t'.2.1 := by
  have hkeys := congrArg (fun L => L[K]?) (tgtKeys_terminal hF hv hr)
  simp only [List.getElem?_map, hK, Option.map_some] at hkeys
  obtain ⟨s, hs, hks⟩ := Option.map_eq_some_iff.mp hkeys.symm
  have hnode : s.1 = (letterKey listOne tsrc p v r x).1 := by
    have := congrArg (fun z : ℕ × Bool × Bool => z.1) hks
    cases b' <;> simpa [segKey] using this
  rw [← hnode] at ht
  exact portSeg_label_read hF.history hF.wf hopp dd endOf n hv (List.mem_of_getElem? hs) o ht

end Keys

end SymPlGH.Record.Direct
