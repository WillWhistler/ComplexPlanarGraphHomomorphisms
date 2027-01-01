module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryFiniteMarkMenu
public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductFiniteTableEvaluator

/-!
# The exact discarded-factor value on the original marked graph
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : TwoPrimaryMarkLift (m := m) (n := n) P R}
  {O : TwoPrimaryOriginalBlock D} (F : WholeWordOddFields O)
  {A : Type} [AddCommGroup A] [Fintype A] (C : FixedAffineProductPresentation A)
  (leftBasis : Fin m ≃ A)

abbrev Q_twoPrimaryFiniteMarkEvaluator := P.field.cyclicNetworkCodecPresentation m
abbrev E_twoPrimaryFiniteMarkEvaluator := P.field.complexEmbedding
abbrev TwoPrimaryFiniteMarkEvaluator.V (K : ExactFieldPresentation) := valueBitEncoding K.toValueCodecPresentation
open TwoPrimaryFiniteMarkEvaluator

private def shoreLabelEquiv (u v : ℕ) :
    (Fin (u+v) → Fin m) ≃ (Fin u → Fin m) × (Fin v → Fin m) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Cost the original odd subproblem from its two finite menus and
the quadratic bipartite interaction. The actual left and right
mark words, degrees and all repeated edges are preserved. -/
theorem exists_oddProgram_of_finiteMenus
    (rightToOriginal : Fin m ≃ Fin m)
    (left : FiniteWordMarkMenu C (Q_twoPrimaryFiniteMarkEvaluator (P := P) (m := m)) leftBasis (F.weight false))
    (right : FiniteWordMarkMenu C (Q_twoPrimaryFiniteMarkEvaluator (P := P) (m := m)) leftBasis
        (fun word degree a => F.weight true word degree (rightToOriginal a)))
    (edgeLive : ∀ a b, O.oddBlock a b ≠ 0)
    (edgePhase : GroupCopyEasyMark (fun a : A × A =>
      E_twoPrimaryFiniteMarkEvaluator (P := P) (O.oddBlock (leftBasis.symm a.1) (rightToOriginal (leftBasis.symm a.2)))))
    (leftPhase : ∀ word degree, GroupCopyEasyMark (fun a => E_twoPrimaryFiniteMarkEvaluator (P := P) (F.weight false word degree (leftBasis.symm a))))
    (rightPhase : ∀ word degree, GroupCopyEasyMark (fun a =>
        E_twoPrimaryFiniteMarkEvaluator (P := P) (F.weight true word degree (rightToOriginal (leftBasis.symm a))))) :
    ∃ program : Program (ResidueInput R) P.field.K (residueInputBits R) (V P.field),
      ∀ input, program.run input = oddGraphValue F input.val := by
  let App := Q_twoPrimaryFiniteMarkEvaluator (P := P) (m := m)
  let block (a b : Fin m) := O.oddBlock a (rightToOriginal b)
  let g (x : ResidueInput R) := x.val.graph.val
  let h (x : ResidueInput R) := Classical.choose x.val.graph.property
  let u (x : ResidueInput R) (i : Fin (g x).edges.length) : Fin ((g x).leftVertices+(g x).rightVertices) :=
    Fin.castAdd _ (⟨((g x).edges.get i).1,(h x i).1⟩ : Fin (g x).leftVertices)
  let v (x : ResidueInput R) (i : Fin (g x).edges.length) : Fin ((g x).leftVertices+(g x).rightVertices) :=
    Fin.natAdd _ (⟨((g x).edges.get i).2,(h x i).2⟩ : Fin (g x).rightVertices)
  let edge (x : ResidueInput R) (i : Fin (g x).edges.length) :=
    finiteEdgeTable App block (u x i).val (v x i).val
  let ltag (x : ResidueInput R) (i : Fin (g x).leftVertices) := left.choose.run (x.val.leftMarks i)
  let rtag (x : ResidueInput R) (i : Fin (g x).rightVertices) := right.choose.run (x.val.rightMarks i)
  let leftPacket (x : ResidueInput R) (i : Fin (g x).leftVertices) :=
    finiteVertexTable C App (left.table (ltag x i)) (left.rows (ltag x i)) i.val
  let rightPacket (x : ResidueInput R) (i : Fin (g x).rightVertices) :=
    finiteVertexTable C App (right.table (rtag x i)) (right.rows (rtag x i)) ((g x).leftVertices+i.val)
  let network (x : ResidueInput R) : FixedProductFiniteTableWord App :=
    let vertices := (g x).leftVertices+(g x).rightVertices
    (vertices,(vertices*C.factorCount,List.ofFn (edge x) ++ List.ofFn (leftPacket x) ++ List.ofFn (rightPacket x)))
  let clients : TwoSortedSiteClients (P := P) (fixedProductFiniteTableBits App) :=
    ⟨finiteEdgeTableProgram App block,
      finiteVertexTableProgram C App false left.choose left.rows left.table,
      finiteVertexTableProgram C App true right.choose right.rows right.table⟩
  let print := (clients.networkProgram C (R := R)).transport network (fun x => by
    rw [clients.networkProgram_run C x]
    simp only [clients,TwoSortedSiteClients.context,network,g,edge,leftPacket,rightPacket,
      finiteEdgeTableProgram_run,finiteVertexTableProgram_run,ltag,rtag,u,v,Fin.val_castAdd,
      Fin.val_natAdd,Bool.false_eq_true,ite_false,ite_true])
  have edgeRead (x : ResidueInput R) (a : Fin (network x).1 → Fin m) (i : Fin (g x).edges.length) :
      fixedProductFiniteTableRead App (List.ofFn fun j => (a j).val) (edge x i) =
        O.oddBlock (a (u x i)) (rightToOriginal (a (v x i))) :=
    finiteEdgeTable_read App block a (u x i) (v x i)
  have leftRead (x : ResidueInput R) (a : Fin (network x).1 → Fin m) (i : Fin (g x).leftVertices) :
      fixedProductFiniteTableRead App (List.ofFn fun j => (a j).val) (leftPacket x i) =
        F.weight false (x.val.leftMarks i) ((g x).leftDegree i) (a (Fin.castAdd _ i)) :=
    (finiteVertexTable_read C App _ _ a (Fin.castAdd _ i)).trans (left.exactWeight ..)
  have rightRead (x : ResidueInput R) (a : Fin (network x).1 → Fin m) (i : Fin (g x).rightVertices) :
      fixedProductFiniteTableRead App (List.ofFn fun j => (a j).val) (rightPacket x i) =
        F.weight true (x.val.rightMarks i) ((g x).rightDegree i) (rightToOriginal (a (Fin.natAdd _ i))) :=
    (finiteVertexTable_read C App _ _ a (Fin.natAdd _ i)).trans (right.exactWeight ..)
  have sites (x : ResidueInput R) (p : FixedProductFiniteTablePacket App) (present : p ∈ (network x).2.2) :
      (∃ i, p = edge x i) ∨ (∃ i, p = leftPacket x i) ∨ ∃ i, p = rightPacket x i := by
    change p ∈ List.ofFn (edge x) ++ List.ofFn (leftPacket x) ++ List.ofFn (rightPacket x) at present
    simp only [List.mem_append,List.mem_ofFn] at present
    rcases present with (⟨i,eq⟩ | ⟨i,eq⟩) | ⟨i,eq⟩
    · exact Or.inl ⟨i,eq.symm⟩
    · exact Or.inr (Or.inl ⟨i,eq.symm⟩)
    · exact Or.inr (Or.inr ⟨i,eq.symm⟩)
  have supports (x : ResidueInput R) (a : Fin (network x).1 → Fin m)
      (p : FixedProductFiniteTablePacket App) (present : p ∈ (network x).2.2) :
      SystemSolution C.commonModulus ((network x).2.1,p.1)
        (C.encodeLabelWord leftBasis (List.ofFn fun i => (a i).val)) ↔
        fixedProductFiniteTableRead App (List.ofFn fun i => (a i).val) p ≠ 0 := by
    rcases sites x p present with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [edgeRead]
      exact iff_of_true (C.physical_emptySystemSolution leftBasis a rfl) (edgeLive _ _)
    · rw [leftRead]
      exact (finiteVertexTable_support C App _ _ leftBasis a (Fin.castAdd _ i)
        (left.validRows (ltag x i)) (left.support (ltag x i))).trans
          (by rw [left.exactWeight (x.val.leftMarks i) ((g x).leftDegree i)])
    · rw [rightRead]
      exact (finiteVertexTable_support C App _ _ leftBasis a (Fin.natAdd _ i)
        (right.validRows (rtag x i)) (right.support (rtag x i))).trans
          (by rw [right.exactWeight (x.val.rightMarks i) ((g x).rightDegree i)])
  have easy (x : ResidueInput R) (p : FixedProductFiniteTablePacket App) (present : p ∈ (network x).2.2) :
      GroupCopyEasyMark (fun a : Fin (network x).1 → A =>
        E_twoPrimaryFiniteMarkEvaluator (P := P) (fixedProductFiniteTableRead App (List.ofFn fun i => (leftBasis.symm (a i)).val) p)) := by
    rcases sites x p present with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · simp only [edgeRead]
      exact groupCopyEasyMark_compAddHom edgePhase
        ((Pi.evalAddMonoidHom (fun _ : Fin (network x).1 => A) (u x i)).prod
          (Pi.evalAddMonoidHom (fun _ : Fin (network x).1 => A) (v x i)))
    · simp only [leftRead]
      exact groupCopyEasyMark_compAddHom (leftPhase ..)
        (Pi.evalAddMonoidHom (fun _ : Fin (network x).1 => A) (Fin.castAdd _ i))
    · simp only [rightRead]
      exact groupCopyEasyMark_compAddHom (rightPhase ..)
        (Pi.evalAddMonoidHom (fun _ : Fin (network x).1 => A) (Fin.natAdd _ i))
  obtain ⟨program, calculated⟩ := C.exists_fixedProductFiniteTableEvaluator App leftBasis
    (residueInputBits R) print (fun _ => rfl) supports easy
  let write := Program.ofPolytime App.bitEncoding (valueBitEncoding App) id (coordinates_to_bitized_value_polytime App)
  refine ⟨write.comp program,fun x => ?_⟩
  change program.run x = _
  rw [calculated x]
  rw [show oddGraphValue F x.val =
      ∑ pair : (Fin (g x).leftVertices → Fin m) × (Fin (g x).rightVertices → Fin m),
        (∏ i, O.oddBlock (pair.1 ⟨((g x).edges.get i).1,(h x i).1⟩)
          (pair.2 ⟨((g x).edges.get i).2,(h x i).2⟩)) *
        (∏ i, F.weight false (x.val.leftMarks i) ((g x).leftDegree i) (pair.1 i)) *
        (∏ i, F.weight true (x.val.rightMarks i) ((g x).rightDegree i) (pair.2 i)) by
    rw [Fintype.sum_prod_type]
    rfl]
  let reindex := (shoreLabelEquiv (g x).leftVertices (g x).rightVertices (m := m)).trans
    ((Equiv.refl _).prodCongr (Equiv.piCongrRight (fun _ => rightToOriginal)))
  apply Fintype.sum_equiv reindex
  intro a
  change ((List.ofFn (edge x) ++ List.ofFn (leftPacket x) ++ List.ofFn (rightPacket x)).map
    (fixedProductFiniteTableRead App (List.ofFn fun j => (a j).val))).prod = _
  simp only [List.map_append,List.prod_append,List.map_ofFn,List.prod_ofFn,Function.comp_def]
  have leftLabel (i : Fin (g x).leftVertices) : (reindex a).1 i = a (Fin.castAdd _ i) := rfl
  have rightLabel (i : Fin (g x).rightVertices) :
      (reindex a).2 i = rightToOriginal (a (Fin.natAdd _ i)) := rfl
  apply congrArg₂ (· * ·)
  · apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro i _
      rw [leftLabel,rightLabel]
      exact edgeRead x a i
    · apply Finset.prod_congr rfl
      intro i _
      rw [leftLabel]
      exact leftRead x a i
  · apply Finset.prod_congr rfl
    intro i _
    rw [rightLabel]
    exact rightRead x a i

end SymPlGH.TwoSorted.TwoPrimaryMarkLift
