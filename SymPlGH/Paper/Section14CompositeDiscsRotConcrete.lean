module

public import SymPlGH.Paper.Section14CompositeDiscsStagesRot
public import SymPlGH.Paper.Section14CompositeDiscsRotConcreteSides

/-!
# The sides of the rotations of banked forms are read at the matrix of the datum (Section 14.10, Lemma 14.43)

At the matrix of the datum, with the catalogue of the expansion, the kit of the record and the operations of the kit
on forms, the map of the rotation of a banked form across the string of a node of the program reads its two sides in
every final record (`concreteCat_rotReadSpec`), already when the final record extends the first four nodes of the
rotation (`concreteCat_rotReadW`): the two sides are the nodes written by the rotation, each the identity
of the string of the node or the inverse map `β` of that string past a bank wire; the map of the rotation is well typed,
so the first items of the target of the map of the form spell the dual of the string; and each side is then read
(`concreteCat_rotSide_isSome`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Decision.Even.Exist
open SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (r : ℕ)

/-- **The sides of the rotations of banked forms are read** at the matrix of the datum, in every final record that
extends the first four nodes of the rotation (the two sides, the map of the rotation and the scalar times it): the map
of the rotation of a banked form across the string of a node of the program reads its two sides. -/
theorem concreteCat_rotReadW (dimE : ℕ → ℕ) (wk : ℕ → Word) (m : ℕ)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) :
    ∀ (s : Record) (fm : BVForm) (p k : ℕ), p < s.program.length → k = (s.program.word p).length →
      fm.Banked (fun s b => (recordKit X r).bank s ((recordKit X r).wire b)) →
      MagicBlocks.OnWord (routeBlocks X).letters (s.program.word p) →
      ∀ Rf, (s.pushExprs ((rotateNodes (concreteFormOps X r) s fm p k).take 4)).Extends Rf →
        Record.DiscHyps (concreteCat X) dimE (recordKit X r) wk m leg Rf →
          Record.RotRead (concreteCat X) leg (recordKit X r) Rf (s.exprs.length + 2) s.exprs.length
            (s.exprs.length + 1) fm.map k := by
  intro s fm p k hp hk hbk _ Rf hext hH lR lL lJ cJ cR cL cLt cRt hlR hlL hlJ hcJ hcR hc_l hcLt hcRt
  have hn := Record.pushExprs_exprs s ((rotateNodes (concreteFormOps X r) s fm p k).take 4)
  have aR := at_new hn hext (i := 0) (by simp [rotateNodes])
  have aL := at_new hn hext (i := 1) (by simp [rotateNodes])
  have aM := at_new hn hext (i := 2) (by simp [rotateNodes])
  simp only [rotateNodes, List.take_succ_cons, List.take_zero, List.getElem_cons_zero, List.getElem_cons_succ,
    Nat.add_zero] at aR aL aM
  have hlen : (s.pushExprs ((rotateNodes (concreteFormOps X r) s fm p k).take 4)).exprs.length ≤
      Rf.exprs.length := hext.length_le
  rw [hn, List.length_append] at hlen
  simp only [rotateNodes, List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil] at hlen
  obtain ⟨⟨more, hmore⟩, -⟩ := hext
  rw [Record.pushExprs_program] at hmore
  have hQ : Rf.program.word p = s.program.word p := by rw [hmore]; exact WordProgram.word_append _ _ hp
  rw [← hQ] at aR aL hk
  -- the map of the rotation is well typed
  obtain ⟨S, T', hL, -, -, -⟩ := hH.value.typed (s.exprs.length + 2) (by omega)
  rw [legs_at aM] at hL
  simp only [ENode.legs, Option.bind_eq_some_iff] at hL
  obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, cJ', hcJ', cR', -, cL', -, cLt', hcLt', cRt', hcRt', hif⟩ := hL
  obtain ⟨hjlt, hxJ⟩ := envSome' hxJ
  replace hxR := (envSome' hxR).2
  replace hxL := (envSome' hxL).2
  rw [hlR, Option.some.injEq] at hxR
  rw [hlL, Option.some.injEq] at hxL
  rw [hlJ, Option.some.injEq] at hxJ
  subst hxR hxL hxJ
  rw [hcJ, Option.some.injEq] at hcJ'
  rw [hcLt, Option.some.injEq] at hcLt'
  rw [hcRt, Option.some.injEq] at hcRt'
  subst hcJ' hcLt' hcRt'
  split_ifs at hif with hcond
  obtain ⟨-, -, -, -, hY5, hY6⟩ := hcond
  -- the first items of the target of the map of the form are in the program
  obtain ⟨S', T'', hL', -, -, hin⟩ := hH.value.typed fm.map (by omega)
  rw [hlJ, Option.some.injEq] at hL'
  have hJin : ∀ it ∈ cJ.1, it.InProgram Rf.program := by
    intro it hit
    refine hin it (List.mem_append_right _ ?_)
    rw [← (Prod.mk.inj hL').2, (splitItems_spec Rf.program k lJ.2 cJ hcJ).1]
    exact List.mem_append_left _ hit
  have hpc := hH.value.pieces
  have hwl := hH.value.laws.dims.wl
  exact ⟨concreteCat_rotSide_isSome leg hpc hwl hk true fm.right hbk.1 aR hlR hcR hcRt hJin hY6 _ _ _,
    concreteCat_rotSide_isSome leg hpc hwl hk false fm.left hbk.2 aL hlL hc_l hcLt hJin hY5 _ _ _⟩

/-- **The sides of the rotations of banked forms are read** at the matrix of the datum: the map of the rotation of a
banked form across the string of a node of the program reads its two sides in every final record. -/
theorem concreteCat_rotReadSpec (dimE : ℕ → ℕ) (wk : ℕ → Word) (m : ℕ)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) :
    RotReadSpec (concreteCat X) dimE wk m leg (concreteFormOps X r) := by
  intro s fm p k hp hk hbk hon Rf hext hH
  refine concreteCat_rotReadW X r dimE wk m leg s fm p k hp hk hbk hon Rf (extends_trans ?_ hext) hH
  refine ⟨⟨[], by simp [Record.pushExprs_program]⟩,
    ⟨(rotateNodes (concreteFormOps X r) s fm p k).drop 4, ?_⟩⟩
  rw [Record.pushExprs_exprs, Record.pushExprs_exprs, List.append_assoc, List.take_append_drop]

end Route

end SymPlGH.Paper.Section14Composite
