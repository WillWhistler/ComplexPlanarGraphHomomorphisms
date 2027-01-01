module

public import SymPlGH.Evaluation.Odd.Record.PhaseTargetAssembly
public import SymPlGH.Evaluation.Odd.Record.Flatten

/-!
# The entry program from one program of Lemma 15.24 for each top label

Lemma 15.24 (each top label is read at its own member of the slot orbit),
Section 15, Lemma 15.17.

The top label of the tree of a shaped input is the second entry of the label list of its token input: `Expr.decode`
reads the label of every node before those of its children, the closed expression is `comp tree caps`, and the top
label of the tree is the first label it reads (`decode_head`, `labels_getElem_one`). So the entry program reads the
code of the top label from the token input (`getAt` at index `1`), prints the tree input, and runs the program of
Lemma 15.24 of that label (`recordReadEntryProgram_of_labels`); with one recipe for each top label, it runs the parts
of that label (`exists_entryProgramAtOn`, `recordReadEntryProgramOn_of_labelParts`), on the records whose shaped inputs
lie in a domain, and on all records (`recordReadEntryProgram_of_labelParts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput PhysTreeValid physTreeInputBits PhysPhaseProgram)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The first label read by the decoding is the top label.** -/
theorem decode_head {d : ℕ} (code : R.Perms ↪ Fin d) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (w : List (Fin d))
      (ℓ : Expr.Labels R.Perms R.readerCount e) (rest : List (Fin d)),
      Expr.decode code e w = some (ℓ, rest) → w.head? = some (code (R.topLabel e ℓ))
  | _, _, .coupon _, w, ℓ, rest, h => by
    match w, h with
    | c :: r, h =>
      simp only [Expr.decode, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨g, hg, rfl, -⟩ := h
      simp [RecordDatum.topLabel, Expr.eq_of_decodePerm code hg]
  | _, _, .id _, w, ℓ, rest, h => by
    match w, h with
    | c :: r, h =>
      simp only [Expr.decode, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨g, hg, rfl, -⟩ := h
      simp [RecordDatum.topLabel, Expr.eq_of_decodePerm code hg]
  | _, _, .read _, w, ℓ, rest, h => by
    match w, h with
    | c :: c' :: r, h =>
      simp only [Expr.decode, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      split_ifs at h with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [RecordDatum.topLabel, Expr.eq_of_decodePerm code hg]
  | _, _, .comp _ _, w, ℓ, rest, h => by
    match w, h with
    | c :: r, h =>
      simp only [Expr.decode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨y, hy, p, -, q, -, hq⟩ := h
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, -⟩ := hq
      simp [RecordDatum.topLabel, Expr.eq_of_decodePerm code hy]
  | _, _, .tensor _ _, w, ℓ, rest, h => by
    match w, h with
    | c :: r, h =>
      simp only [Expr.decode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨y, hy, p, -, q, -, hq⟩ := h
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, -⟩ := hq
      simp [RecordDatum.topLabel, Expr.eq_of_decodePerm code hy]

/-- **The top label of the tree is the second entry of the label list of a shaped input.** -/
theorem labels_getElem_one {d : ℕ} (code : R.Perms ↪ Fin d) (x : ShapedInput R) {w : List (Fin d)}
    (h : Expr.decode code x.expr w = some (x.labels, [])) :
    w[1]? = some (code (R.topLabel x.tree x.treeLabels)) := by
  match w, h with
  | c :: r, h =>
    simp only [ShapedInput.expr, Expr.decode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨y, -, p, hp, q, -, hq⟩ := h
    simp only [ShapedInput.labels, Prod.mk.injEq] at hq
    obtain ⟨⟨-, hp1, -⟩, -⟩ := hq
    have hhead := decode_head code x.tree r p.1 p.2 (by rw [hp])
    rw [hp1] at hhead
    simpa [List.head?_eq_getElem?] using hhead

/-- **The entry program of one top label on a domain** (for Lemma 15.24): the gated tree program prints the tree
input, the program of Lemma 15.24 of the label `g` evaluates it, and the retraction of the embedding of the record
field reads the entry. It is the entry at every record read at every letter whose shaped inputs lie
in the domain `D` and
whose label list carries no code of a top label other than `g` as its second entry; and the entry vanishes there where
that entry is the code of no top label. -/
theorem exists_entryProgramAtOn (P : PhaseRecipe R laws) {d : ℕ} (code : R.Perms ↪ Fin d) (g : R.Perms)
    (E : TreeEncoding P) {D : ShapedInput R → Prop} (hcorrect : E.CorrectReadOn D) (hvalid : PhaseTreesValidReadOn E D)
    (htrees : PhaseTreesGatedReadOn P code E D)
    (phase : PhysPhaseProgram (F := E.frame) E.T P.spinors P.conj' E.reading (E.AdmissibleReadAtOn D g)) :
    ∃ program : Program (List ExprToken × List (Fin d)) L.K
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) L.toValueCodecPresentation.bitEncoding,
      ∀ (e : Expr R.signature [] []), Bend.ReadRecordShape e → (∀ x : ShapedInput R, x.expr = e → D x) →
        ∀ z : Fin (Expr.arity e) → Fin d,
        ((∀ g', (List.ofFn z)[1]? = some (code g') → g' = g) →
          program.run (e.tokens, List.ofFn z) = Expr.tupleRecord code (R.recordOf laws e) z) ∧
        ((∀ g', (List.ofFn z)[1]? ≠ some (code g')) → Expr.tupleRecord code (R.recordOf laws e) z = 0) := by
  obtain ⟨tree, htree⟩ := htrees
  let K' := P.L'.toValueCodecPresentation.bitEncoding
  let retract := rationalLinearProgram P.L'.toValueCodecPresentation L.toValueCodecPresentation
    (fieldEmbeddingRetraction L.toValueCodecPresentation P.L'.toValueCodecPresentation P.ι.toRatAlgHom)
  have hretract : ∀ a : L.K, retract.run (P.ι a) = a := fun a =>
    fieldEmbeddingRetraction_apply L.toValueCodecPresentation P.L'.toValueCodecPresentation P.ι.toRatAlgHom a
  let default : PhysTreeInput (F := E.frame) E.T P.spinors.size := ([], [], ([], [], []))
  let answer := (optionGetD K' 0).comp ((mapOptionProgram phase.program default).comp tree)
  refine ⟨retract.comp answer, fun e hshape hD z => ⟨fun hg => ?_, fun hno => ?_⟩⟩
  · rw [Program.comp_run]
    have hans : answer.run (e.tokens, List.ofFn z) =
        ((tree.run (e.tokens, List.ofFn z)).map phase.program.run).getD 0 := by
      show (optionGetD K' 0).run ((mapOptionProgram phase.program default).run
        (tree.run (e.tokens, List.ofFn z))) = _
      exact (congrArg (optionGetD K' 0).run (mapOptionProgram_run phase.program default _)).trans
        (optionGetD_run _ _ _)
    rw [hans]
    cases ht : tree.run (e.tokens, List.ofFn z) with
    | none =>
      rw [(htree e hshape hD z).1 ht]
      exact map_zero _
    | some raw =>
      obtain ⟨x, hxD, hx, z', heq, hdec, hraw⟩ := (htree e hshape hD z).2 raw ht
      obtain ⟨htok, hz⟩ := Prod.mk.inj heq
      have hex : e = x.expr := eq_of_tokens_eq htok
      subst hex
      have hread := x.isRead_of_shape hshape
      have hzz : z = z' := List.ofFn_injective hz
      subst hzz
      have htop : R.topLabel x.tree x.treeLabels = g := hg _ (labels_getElem_one code x hdec)
      simp only [Option.map_some, Option.getD_some]
      rw [hraw, phase.correct _ (hvalid x hxD hx hread) ⟨x, hxD, hx, hread, htop, rfl⟩, hcorrect x hxD hx hread,
        hretract]
      simp only [Expr.tupleRecord, hdec]
  · cases ht : tree.run (e.tokens, List.ofFn z) with
    | none => exact (htree e hshape hD z).1 ht
    | some raw =>
      obtain ⟨x, hxD, hx, z', heq, hdec, hraw⟩ := (htree e hshape hD z).2 raw ht
      obtain ⟨htok, hz⟩ := Prod.mk.inj heq
      have hex : e = x.expr := eq_of_tokens_eq htok
      subst hex
      have hzz : z = z' := List.ofFn_injective hz
      subst hzz
      exact absurd (labels_getElem_one code x hdec) (hno _)

/-- **The entry program on the records of a domain read at every letter from one recipe and program of Lemma 15.24 for
each top label** (Lemma 15.24): the entry program reads the code of the top label from the token input (the second
entry of the label list) and runs the entry program of that label; it is correct on the records whose shaped inputs
lie in the domain. -/
theorem recordReadEntryProgramOn_of_labelParts {d : ℕ} (code : R.Perms ↪ Fin d) {D : ShapedInput R → Prop}
    (parts : ∀ g : R.Perms, ∃ (P : PhaseRecipe R laws) (E : TreeEncoding P), E.CorrectReadOn D ∧
      PhaseTreesValidReadOn E D ∧ PhaseTreesGatedReadOn P code E D ∧
        Nonempty (PhysPhaseProgram (F := E.frame) E.T P.spinors P.conj' E.reading (E.AdmissibleReadAtOn D g))) :
    Nonempty (RecordReadEntryProgramOn R laws code fun e => ∀ x : ShapedInput R, x.expr = e → D x) := by
  classical
  have hprog : ∀ g : R.Perms, ∃ program : Program (List ExprToken × List (Fin d)) L.K
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) L.toValueCodecPresentation.bitEncoding,
      ∀ (e : Expr R.signature [] []), Bend.ReadRecordShape e → (∀ x : ShapedInput R, x.expr = e → D x) →
        ∀ z : Fin (Expr.arity e) → Fin d,
        ((∀ g', (List.ofFn z)[1]? = some (code g') → g' = g) →
          program.run (e.tokens, List.ofFn z) = Expr.tupleRecord code (R.recordOf laws e) z) ∧
        ((∀ g', (List.ofFn z)[1]? ≠ some (code g')) → Expr.tupleRecord code (R.recordOf laws e) z = 0) := by
    intro g
    obtain ⟨P, E, hcorrect, hvalid, htrees, ⟨phase⟩⟩ := parts g
    exact exists_entryProgramAtOn P code g E hcorrect hvalid htrees phase
  choose prog hprogOK using hprog
  let I := prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))
  let K := L.toValueCodecPresentation.bitEncoding
  let client : Fin d → Program (List ExprToken × List (Fin d)) L.K I K :=
    fun k => if h : ∃ g, code g = k then prog (Classical.choose h) else constant _ _ 0
  let select : Program (Fin d × (List ExprToken × List (Fin d))) L.K (prodBitEncoding (finBitEncoding d) I) K :=
    selectFiniteProgram (finBitEncoding d) I K client 0
  let labelP : Program _ (Fin d) I (finBitEncoding d) :=
    (selectFramedListGetD (finBitEncoding d) (code 1)).comp
      ((constant I natBitEncoding 1).fanout (projectSecond tokensBits (listBitEncoding (finBitEncoding d))))
  refine ⟨⟨select.comp (labelP.fanout (Program.identity I)), ?_⟩⟩
  intro e hshape hD z
  have hlabel : labelP.run (e.tokens, List.ofFn z) = (List.ofFn z)[1]?.getD (code 1) := by
    simp only [labelP, Program.comp_run, Program.fanout_run, constant_run, projectSecond_run]
    exact selectFramedListGetD_run _ _ _ _
  rw [Program.comp_run, Program.fanout_run, hlabel, Program.identity_run]
  erw [selectFiniteProgram_run]
  by_cases hk : ∃ g, code g = (List.ofFn z)[1]?.getD (code 1)
  · have hcl : client ((List.ofFn z)[1]?.getD (code 1)) = prog (Classical.choose hk) :=
      dite_eq_left_of_eq_true (eq_true hk)
    rw [hcl]
    refine (hprogOK (Classical.choose hk) e hshape hD z).1 fun g' hg' => code.injective ?_
    have h2 : (List.ofFn z)[1]?.getD (code 1) = code g' := by rw [hg', Option.getD_some]
    exact ((Classical.choose_spec hk).trans h2).symm
  · have hcl : client ((List.ofFn z)[1]?.getD (code 1)) = constant _ _ 0 := by
      simp only [client, hk, ↓reduceDIte]
    rw [hcl, constant_run]
    refine ((hprogOK 1 e hshape hD z).2 fun g' hg' => hk ⟨g', ?_⟩).symm
    rw [hg', Option.getD_some]


end SymPlGH.Evaluation.Odd.Record
