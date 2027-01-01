module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipe
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDenotes
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWords
public import SymPlGH.Paper.Section14RecordMoveShadedFormsPipe

/-!
# The start of the pipeline of the shaded doubled leaf (proof of Lemma 14.23, `Boxes`)

On the program of the normal forms, the content of a face of a record of the run with its stored form is a node in
the pipeline (`sl_pipe_start`): the program refers backwards and extends the old one, its words are words of the
listed letters and nonempty, the stored form is sound with bank wires, and its map has the string of its node and is
generated.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The stored form of the content of a face** is a form of the record with that node. -/
theorem Record.slFormOf_mem {r : Record} {n : ℕ} (h : ∃ g ∈ r.forms, g.node = n) :
    r.slFormOf n ∈ r.forms ∧ (r.slFormOf n).node = n := by
  unfold Record.slFormOf
  cases hf : r.forms.find? (fun f => decide (f.node = n)) with
  | none =>
    obtain ⟨g, hg, hgn⟩ := h
    rw [List.find?_eq_none] at hf
    exact absurd (by simpa using hgn) (hf g hg)
  | some g =>
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    exact ⟨List.mem_of_find?_eq_some hf, this⟩

/-- **The start of the pipeline**: the content of a face of a record of the run, with its stored form, on the
program of the normal forms of the shaded doubled leaf. -/
theorem sl_pipe_start (hK : K.DetachedLocal) {r : Record} (hI : RunInv K r) (hfs : r.FormsSound K Kt)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (d : ℕ)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    PipeOK K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)
      ({ r with program := r.slProgram d }, r.slFormOf f.2.2) ∧
      ∀ i, nodeValue K { r with program := r.slProgram d } i = nodeValue K r i := by
  obtain ⟨more, hmore⟩ := Record.slProgram_extends hI d
  have hB : Backward (r.slProgram d) := (Record.sl_norm_y hI d shadedKit₀ false).backward
  have hv : ∀ i, nodeValue K { r with program := r.slProgram d } i = nodeValue K r i := by
    intro i
    simp only [nodeValue]
    rw [hmore, valuesFrom_append K hK r.program more hI.backward [] r.exprs hI.exprsBelow]
  obtain ⟨hmem, hnode⟩ := Record.slFormOf_mem (hfs.2 f hf)
  set g := r.slFormOf f.2.2 with hg
  obtain ⟨hn, hm, hs, hF⟩ := hfs.1 g hmem
  have hon' := Record.sl_progOn hI d (wordClosed_onWord letters) hon
  have hne' := Record.sl_progOn hI d wordClosed_ne hI.wordsNonempty
  refine ⟨⟨hB, fun e he => ?_, hon', hne', ⟨hn, hm, ?_⟩, fun N hN => (hI.formsInBanks g hmem).1 N hN,
    fun N hN => (hI.formsInBanks g hmem).2 N hN, ?_, ?_⟩, hv⟩
  · show e.NodesBelow (r.slProgram d).length
    rw [hmore]
    exact ENode.nodesBelow_mono (by simp) e (hI.exprsBelow e he)
  · show (nodeValue K _ g.map).src = _ ∧ FormOf K.A.dim Kt (nodeValue K _ g.node) _ (nodeValue K _ g.map)
    rw [hv, hv]
    exact ⟨hs, fun o ho => hF.1 o ho, hF.2⟩
  · show (nodeValue K _ g.map).tgt = (nodeValue K _ g.node).tgt
    rw [hv, hv]; exact hI.form_mapTgt hmem hn hm
  · show K.gen (nodeValue K _ g.map).src (nodeValue K _ g.map).tgt (nodeValue K _ g.map).f
    rw [hv]; exact hI.formsGen g hmem

end SymPlGH.Paper.Section14Record
