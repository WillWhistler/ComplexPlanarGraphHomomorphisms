module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoCopiesRecord
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValues
public import SymPlGH.Paper.Section14RecordPlusDecoLetterAtP

/-!
# The decorated program of the private expression of `D⁺` with the input references (Section 14.10, Lemma 14.37)

The decorated program of the walk of the private expression of a record (`Record.privP0I`) is the decorated program of
the evaluation expression with the copies of its island entries (`Record.privP0C`) followed by the input nodes of its transports (`inSuffix`), the fresh letter
of the source letter `k` of the word node at offset `u` labelled by the label of the source letter `k` of the leaf of
the word node of `D⁺` at the same site (`Record.privInLab`, through `Record.privSiteMap`), its variable read as a
variable of the private expression. It erases to the evaluation program followed by further nodes
(`eraseDecorated_privP0I`), so it keeps the expansion of an expression with its ports in the evaluation program
(`expandVars_privP0I`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (slL dlL : ℕ → Bool)

/-- **The port of the table at a word node of the evaluation expression**, read off its token (`0` off the word
nodes). -/
def Record.privInPort (r : Record) (u : ℕ) : ℕ :=
  (((wordToksFrom (Record.evalWith Cat Ev K starts r).2.tokens 0 0).find? fun e => decide (e.1 = u)).map
    fun e => e.2.2.2.2.1.1).getD 0

/-- **The port of a table of the evaluation expression is read off its word node.** -/
theorem privInPort_of_mem (r : Record) {e : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0) :
    Record.privInPort Cat Ev K starts r e.1 = (nodeTok e.2.2).2.2.1.1 := by
  unfold Record.privInPort
  rw [wordToksFrom_tokens, List.find?_map]
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom _ he
  have hnd : ((wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0).map Prod.fst).Nodup := by
    rw [offsets_wordNodesFrom]; exact List.nodup_range' ..
  have hf : (wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0).find?
      ((fun x : ℕ × ℕ × CToken => decide (x.1 = e.1)) ∘ fun e => (e.1, e.2.1, nodeTok e.2.2)) = some e := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp, e.1, hl, hg, fun j hj => ?_⟩
    have hj' : j < (wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0).length := by omega
    have hne : (wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)[j].1 ≠ e.1 := by
      intro hjE
      have := (List.Nodup.getElem_inj_iff hnd (i := j) (j := e.1) (hi := by simpa using hj')
        (hj := by simpa using hl)).mp (by simp [hjE, hg])
      omega
    simp [hne]
  rw [hf]
  rfl

/-- **The label of the fresh letter of the source letter `k` of a word node of the private expression**: at the source
letter `0` of a transport whose travelling word is one letter of a port of a node of `D⁺` that is no letter (a
flattened node, read forwards below the flattened prefix and through its dual after it; the letter a name of it), the label of the letter of the word of that port in the decorated program
of `D⁺` at private variables; otherwise the variable of the label of the source letter `k` of the leaf of the word
node of `D⁺` at the same site, read as a variable of the private expression by `varOf`. -/
def Record.privInLab (varOf : ℕ → ℕ) (r : Record) (u _o k : ℕ) : ℕ × ℕ :=
  match Record.privSiteMap Cat Ev K starts r (u, 0, .select []) with
  | none => (0, 0)
  | some e' =>
    let E := Record.evalProgram Cat Ev K r
    let cg := SymPlGH.Record.Direct.wordNodeCode (E.getD (Record.privInPort Cat Ev K starts r u) .empty)
    let cx := SymPlGH.Record.Direct.wordNodeCode (E.getD cg.2.1 .empty)
    let qc := (SymPlGH.Record.Direct.wordNodeCode (E.getD
      (if cg.2.1 < Cat.n0 r.program then cg.2.1 else if cx.1 = 4 then cx.2.1 else cg.2.1) .empty)).1
    if k = 0 ∧ cg.1 = 3 ∧ (E.word cg.2.1).length = 1 ∧ ¬(qc = 1 ∨ qc = 2) then
      (decoLetterAt (Record.privPlusDeco Cat wl K varOf r) cg.2.1 0).2.1
    else (varOf (Record.srcLab Cat K r e'.2.1 k).1, 0)

/-- **The decorated program of the walk of the private expression with the input references.** -/
def Record.privP0I (varOf : ℕ → ℕ) (r : Record) : DecoProgram :=
  Record.privP0C Cat Ev wl K starts slL dlL varOf r ++
    inSuffix (eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r))
      Cat.transLabel (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length
      (Record.privInLab Cat Ev wl K starts varOf r) (Record.evalWith Cat Ev K starts r).2

/-- **The decorated program with the copies erases to the evaluation program followed by further nodes.** -/
theorem eraseDecorated_privP0C (varOf : ℕ → ℕ) (r : Record) (hflat : Cat.flat r.program = flatD wl r.program) :
    ∃ m, eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r) =
      Record.evalProgram Cat Ev K r ++ m := by
  unfold Record.privP0C
  rw [List.append_assoc, eraseDecorated_append, eraseDecorated_privP0 Cat Ev wl K starts varOf r hflat,
    List.append_assoc]
  exact ⟨_, rfl⟩

/-- **The decorated program with the input references erases to the evaluation program followed by further nodes.** -/
theorem eraseDecorated_privP0I (varOf : ℕ → ℕ) (r : Record) (hflat : Cat.flat r.program = flatD wl r.program) :
    ∃ m, eraseDecorated (Record.privP0I Cat Ev wl K starts slL dlL varOf r) =
      Record.evalProgram Cat Ev K r ++ m := by
  obtain ⟨m, hm⟩ := eraseDecorated_privP0C Cat Ev wl K starts slL dlL varOf r hflat
  exact eraseDecorated_inSuffix_prefix _ _ _ hm

/-- **The decorated program with the input references keeps the expansion** of an expression with its ports in the
evaluation program. -/
theorem expandVars_privP0I (varOf : ℕ → ℕ) (r : Record) (hflat : Cat.flat r.program = flatD wl r.program)
    (Xe : CompressedExpansion P.R.signature) (c : CExpr P.R.signature)
    (hc : c.PortsBelow (Record.evalProgram Cat Ev K r).length) :
    CExpr.expandVars Xe (eraseDecorated (Record.privP0I Cat Ev wl K starts slL dlL varOf r))
        c = CExpr.expandVars Xe (Record.evalProgram Cat Ev K r) c := by
  obtain ⟨m, hm⟩ := eraseDecorated_privP0I Cat Ev wl K starts slL dlL varOf r hflat
  rw [hm]
  exact expandVars_append Xe _ m c hc

end SymPlGH.Paper.Section14Record
