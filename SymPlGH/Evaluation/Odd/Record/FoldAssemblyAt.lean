module

public import SymPlGH.Evaluation.Odd.Record.NodeFamilyAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerMemberAt
public import SymPlGH.Evaluation.Odd.Record.JoinNodeAt
public import SymPlGH.Evaluation.Odd.Record.JoinColumnsFoldAt
public import SymPlGH.Evaluation.Odd.Record.FoldAssembly
public import SymPlGH.Evaluation.Odd.Record.RouteLiftAt

/-!
# The tables of a tree of intervals at the members of a family of the phase calculation

See Section 15.

Over an abstract action and a family of members:

* `PhaseComp.joinVal_specN`: at a member, the values of a join of the families of the nodes of the halves (either
  half possibly on the empty word) are the tables, the vector tables and the labels of the family of flagged
  projected candidates, the family of the node, linearly independent.
* `PhaseFamily.joinNode_evalN`: at a node `A₁ ++ B₁` read at the member `i`, with the left half read at `i` and the
  right half at the member `j` reached at the right end of `A₁`, the values of the join are the tables, the vector
  tables and the labels of the family of projected ambient vectors of the node, from the juxtaposition of the corners
  of the halves (`PhaseFamily.juxt_corner_join`) and the absorption of the juxtaposed corners by the corner of the
  node (`PhaseComp.corner_candFam_labels`).
* `PhaseFamily.FoldValid`, `PhaseFamily.foldTree_eval`: a tree of intervals valid at the members of the family
  computes at its root the values of the family of its node, when its word is read at the member of its left end and
  the pieces read at a member are read at the members reached from it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum JoinCore JoinProg JoinAlg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (classThreeCycles selFam finProdFinEquiv_symm_val)
open VerShared (joinVal_spec_of_proj chainOn_ambVec)
open VerShared (classAverageOp permOp opCoords chainOn blockAverageOp candFam)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## The values of a join at a member -/

/-- **The values of a join of two node families at a member** (Section 15), on a word of read pieces:
as `joinVal_spec`, with the families of the halves the families of their nodes (`IsNodeFamily`, either half possibly
on the empty word); the family of projected candidates is the family of the node, and it is linearly independent. -/
theorem joinVal_specN (hA : A.Laws) (hAL : C.ActionLaws) (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    {n₁ n₂ : ℕ} (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K)
    (hf₁ : IsNodeFamily laws 𝔇₁ f₁) (hf₂ : IsNodeFamily laws 𝔇₂ f₂)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) L.K))
    (ops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base))
      (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K))
    (ops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base))
      (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K))
    (hne₁ : ops₁ ≠ []) (hne₂ : ops₂ ≠ []) (sch : List (List Term)) (hs : V.SchemeSplits A₁ B₁ ops ops₁ ops₂ sch)
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K))
    (vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K))
    (vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K))
    (vsch : List (List (VTerm L.K))) (hvs : V.VSchemeSplits A₁ B₁ vops vops₁ vops₂ vsch)
    (tests : List (Fin ops.length)) (gram : Fin ops.length) (hgram : ops.get gram = 1)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) → ∃ q, stateMat (A₁ ++ B₁) S = ops.get (tests.get q))
    (hW2 : ∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧ stateMat (A₁ ++ B₁) S = ops.get (tests.get q))
    (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) :
    let c := candFam A₁ B₁ f₁ f₂
    let W : Fin tests.length → _ := fun q => ops.get (tests.get q)
    let sel := sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))
    let f := fun s => stateMat (A₁ ++ B₁) D * c (sel.get s)
    let ci := ((candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTab R f₁ ops₁, semTab R f₂ ops₂),
      (tests.map Fin.val, gram.val))
    joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
        (semTab R f₁ ops₁) (semTab R f₂ ops₂) = semTab R f ops ∧
      IsNodeFamily laws (stateMat (A₁ ++ B₁) D) f ∧
      nodeVTab R.conj (Fintype.card R.Reg) (memCount (semTab R f₂ ops₂)) (vTab R f₁ vops₁) (vTab R f₂ vops₂) vsch
        ((s1Program (recPres L) (Fintype.card R.Reg)).run ci) ((c2Program (recPres L) R.conj (Fintype.card R.Reg)).run ci) =
        vTab R f vops ∧
      nodeLabels (memCount (semTab R f₂ ops₂)) ℓ₁ ℓ₂ ((s2Program (recPres L) R.conj (Fintype.card R.Reg)).run ci) =
        sel.map (fun α : Fin (n₁ * n₂) => ℓ₁.getD (α.val / n₂) [] ++ ℓ₂.getD (α.val % n₂) []) ∧
      LinearIndependent L.K f := by
  intro c W sel f ci
  obtain ⟨hproj, hfam⟩ := join_nodeFamily A₁ B₁ y 𝔇₁ 𝔇₂ hjoin f₁ f₂ hf₁ hf₂ hA hAL hU cls hcls D hD hy W hW1 hW2
  obtain ⟨hT, hVT, hL⟩ := joinVal_spec_of_proj A₁ B₁ f₁ f₂ (fun a => (hf₁.1 a).1) (fun b => (hf₂.1 b).1)
    (stateMat (A₁ ++ B₁) D) ops ops₁ ops₂ hne₁ hne₂ sch hs vops vops₁ vops₂ vsch hvs tests gram hgram hproj ℓ₁ ℓ₂
  have hproj' : ∀ α, stateMat (A₁ ++ B₁) D * c α =
      ∑ j, coef R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α j • selFam c j := hproj
  have hG : JoinCore.hgram R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) =
      JoinAlg.gramMat R (fun α => stateMat (A₁ ++ B₁) D * c α) := by
    ext α β
    simp only [JoinCore.hgram, JoinAlg.gramMat, Matrix.of_apply, hproj', JoinAlg.trForm_sum_sum,
      VerificationData.gtr_sel]
  exact ⟨hT, hfam, hVT, hL, linearIndependent_flagSel (fun α => stateMat (A₁ ++ B₁) D * c α) _ hG⟩

end PhaseComp

namespace PhaseFamily

open VerificationData (classThreeCycles isCornerFamily_reindex isNodeFamily_reindex semTab_reindex vTab_reindex
  get_cast_of_eq_map JVTree_eval_leaf JVTree_eval_node)
open VerShared (FoldTree)
open VerShared (classAverageOp permOp opCoords chainOn blockAverageOp candFam clsL clsR clsL_refines clsR_refines)

variable {V : VerShared R laws} {A : PhaseAction V} {F : PhaseFamily A}

/-- **The values of a join of node families at the members of a family** (Section 15): as
`joinNode_eval`, with the families of the halves the families of their nodes, either half possibly on
the empty word; the family of the projected ambient vectors of the concatenated labels is the family of the node,
linearly independent, its members projected candidates and its labels concatenations of labels of the halves. -/
theorem joinNode_evalN (hA : A.Laws) (hF : F.Laws) (hAL : ∀ i, (F.F i).ActionLaws) (i j : F.ι)
    (A₁ B₁ : List (Fin V.pieces)) (htr : F.trm i A₁ = some j) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin (A₁ ++ B₁).length → Cl) (hcls : ∀ a b, cls a = cls b → (A₁ ++ B₁).get a = (A₁ ++ B₁).get b)
    (hU : (F.F i).LiveWord (A₁ ++ B₁)) (hBj : (F.F j).LiveWord B₁)
    (D : (F.F i).NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (D₁ : (F.F i).NMor [] A₁) (hD₁ : D₁.ω = opCoords A₁ (V.classAverageOp A₁ (clsL A₁ B₁ cls)))
    (D₂ : (F.F j).NMor [] B₁) (hD₂ : D₂.ω = opCoords B₁ (V.classAverageOp B₁ (clsR A₁ B₁ cls)))
    (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) (hℓ₁ : ∀ ℓ ∈ ℓ₁, ℓ.length = A₁.length) (hℓ₂ : ∀ ℓ ∈ ℓ₂, ℓ.length = B₁.length)
    (hf₁ : IsNodeFamily laws (PhaseComp.stateMat A₁ D₁) (PhaseComp.labelFamily A₁ D₁ ℓ₁))
    (hf₂ : IsNodeFamily laws (PhaseComp.stateMat B₁ D₂) (PhaseComp.labelFamily B₁ D₂ ℓ₂))
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) L.K))
    (ops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base))
      (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K))
    (ops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base))
      (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K))
    (hne₁ : ops₁ ≠ []) (hne₂ : ops₂ ≠ []) (sch : List (List Term)) (hs : V.SchemeSplits A₁ B₁ ops ops₁ ops₂ sch)
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K))
    (vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K))
    (vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K))
    (vsch : List (List (VTerm L.K))) (hvs : V.VSchemeSplits A₁ B₁ vops vops₁ vops₂ vsch)
    (tests : List (Fin ops.length)) (gram : Fin ops.length) (hgram : ops.get gram = 1)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : (F.F i).NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) →
        ∃ q, PhaseComp.stateMat (A₁ ++ B₁) S = ops.get (tests.get q))
    (hW2 : ∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (F.F i).NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧
        PhaseComp.stateMat (A₁ ++ B₁) S = ops.get (tests.get q))
    (labs : List (List (ℕ × ℕ)))
    (hlabs : labs = nodeLabels (memCount (semTab R (PhaseComp.labelFamily B₁ D₂ ℓ₂) ops₂)) ℓ₁ ℓ₂
      ((s2Program (recPres L) R.conj (Fintype.card R.Reg)).run
        ((candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTab R (PhaseComp.labelFamily A₁ D₁ ℓ₁) ops₁,
          semTab R (PhaseComp.labelFamily B₁ D₂ ℓ₂) ops₂), (tests.map Fin.val, gram.val)))) :
    let f₁ := PhaseComp.labelFamily A₁ D₁ ℓ₁
    let f₂ := PhaseComp.labelFamily B₁ D₂ ℓ₂
    let ci := ((candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTab R f₁ ops₁, semTab R f₂ ops₂),
      (tests.map Fin.val, gram.val))
    (∀ ℓ ∈ labs, ℓ.length = (A₁ ++ B₁).length) ∧
      IsNodeFamily laws (PhaseComp.stateMat (A₁ ++ B₁) D) (PhaseComp.labelFamily (A₁ ++ B₁) D labs) ∧
      joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
          (semTab R f₁ ops₁) (semTab R f₂ ops₂) = semTab R (PhaseComp.labelFamily (A₁ ++ B₁) D labs) ops ∧
      nodeVTab R.conj (Fintype.card R.Reg) (memCount (semTab R f₂ ops₂)) (vTab R f₁ vops₁) (vTab R f₂ vops₂) vsch
          ((s1Program (recPres L) (Fintype.card R.Reg)).run ci) ((c2Program (recPres L) R.conj (Fintype.card R.Reg)).run ci) =
        vTab R (PhaseComp.labelFamily (A₁ ++ B₁) D labs) vops ∧
      LinearIndependent L.K (PhaseComp.labelFamily (A₁ ++ B₁) D labs) ∧
      (∀ k, ∃ α, PhaseComp.labelFamily (A₁ ++ B₁) D labs k =
        PhaseComp.stateMat (A₁ ++ B₁) D * candFam A₁ B₁ f₁ f₂ α) ∧
      ∀ ℓ ∈ labs, ∃ a ∈ ℓ₁, ∃ b ∈ ℓ₂, ℓ = a ++ b := by
  intro f₁ f₂ ci
  obtain ⟨y, hy, hjoin⟩ := juxt_corner_join hA hF hAL i j A₁ B₁ htr cls hcls hU hBj D₁ hD₁ D₂ hD₂
  have h := PhaseComp.joinVal_specN hA (hAL i) A₁ B₁ hU cls hcls D hD y hy (PhaseComp.stateMat A₁ D₁)
    (PhaseComp.stateMat B₁ D₂) hjoin f₁ f₂ hf₁ hf₂ ops ops₁ ops₂ hne₁ hne₂ sch hs vops vops₁ vops₂ vsch hvs tests
    gram hgram hW1 hW2 ℓ₁ ℓ₂
  have hT := h.1
  have hfam := h.2.1
  have hVT := h.2.2.1
  have hlab : labs = (sel₂ R.conj (blocksOf R (candFam A₁ B₁ f₁ f₂) 1)
      (fun r => blocksOf R (candFam A₁ B₁ f₁ f₂) (ops.get (tests.get r)))).map
      fun α : Fin (ℓ₁.length * ℓ₂.length) => ℓ₁.getD (α.val / ℓ₂.length) [] ++ ℓ₂.getD (α.val % ℓ₂.length) [] :=
    hlabs.trans h.2.2.2.1
  have hli := h.2.2.2.2
  have hlen : (sel₂ R.conj (blocksOf R (candFam A₁ B₁ f₁ f₂) 1)
      (fun r => blocksOf R (candFam A₁ B₁ f₁ f₂) (ops.get (tests.get r)))).length = labs.length := by
    rw [hlab, List.length_map]
  have hfg : ∀ k, PhaseComp.labelFamily (A₁ ++ B₁) D labs (Fin.cast hlen k) =
      PhaseComp.stateMat (A₁ ++ B₁) D * candFam A₁ B₁ f₁ f₂ ((sel₂ R.conj (blocksOf R (candFam A₁ B₁ f₁ f₂) 1)
        (fun r => blocksOf R (candFam A₁ B₁ f₁ f₂) (ops.get (tests.get r)))).get k) := by
    intro k
    rw [PhaseComp.corner_candFam_labels (hAL i) A₁ B₁ hU cls hcls D hD y hy D₁ D₂ hjoin ℓ₁ ℓ₂ hℓ₁]
    change PhaseComp.stateMat (A₁ ++ B₁) D * ambVec laws ((A₁ ++ B₁).map V.base) (labs.get (Fin.cast hlen k)) = _
    rw [get_cast_of_eq_map hlab hlen k]
  have c2 := isNodeFamily_reindex hlen _ _ _ hfg hfam
  have c3 := (semTab_reindex hlen _ _ hfg ops).symm
  have c4 := (vTab_reindex hlen _ _ hfg vops).symm
  have c5 : LinearIndependent L.K (PhaseComp.labelFamily (A₁ ++ B₁) D labs) := by
    have e : PhaseComp.labelFamily (A₁ ++ B₁) D labs =
        (fun k => PhaseComp.labelFamily (A₁ ++ B₁) D labs (Fin.cast hlen k)) ∘ Fin.cast hlen.symm := by
      funext j
      simp [Function.comp]
    rw [e]
    refine LinearIndependent.comp ?_ _ (Fin.cast_injective _)
    simp only [hfg]
    exact hli
  have c6 : ∀ k, ∃ α, PhaseComp.labelFamily (A₁ ++ B₁) D labs k =
      PhaseComp.stateMat (A₁ ++ B₁) D * candFam A₁ B₁ f₁ f₂ α := by
    intro k
    have e := hfg (Fin.cast hlen.symm k)
    rw [show Fin.cast hlen (Fin.cast hlen.symm k) = k from Fin.ext rfl] at e
    exact ⟨_, e⟩
  have c7 : ∀ ℓ ∈ labs, ∃ a ∈ ℓ₁, ∃ b ∈ ℓ₂, ℓ = a ++ b := by
    intro ℓ hℓ
    rw [hlab] at hℓ
    obtain ⟨α, -, rfl⟩ := List.mem_map.mp hℓ
    have hprod : 0 < ℓ₁.length * ℓ₂.length := Nat.lt_of_le_of_lt (Nat.zero_le _) α.isLt
    have hpos : 0 < ℓ₂.length := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.mul_zero] at hprod
      exact Nat.lt_irrefl 0 hprod
    have h1 : α.val / ℓ₂.length < ℓ₁.length := (Nat.div_lt_iff_lt_mul hpos).mpr α.isLt
    have h2 : α.val % ℓ₂.length < ℓ₂.length := Nat.mod_lt _ hpos
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
    exact ⟨_, List.getElem_mem h1, _, List.getElem_mem h2, rfl⟩
  refine ⟨?_, c2, hT.trans c3, hVT.trans c4, c5, c6, c7⟩
  intro ℓ hℓ
  obtain ⟨a, ha, b, hb, rfl⟩ := c7 ℓ hℓ
  rw [List.length_append, List.length_append, hℓ₁ a ha, hℓ₂ b hb]

/-! ## Trees of intervals with keys, valid at the members of a family -/

variable (F) in
/-- **Validity of a tree of intervals at a member of a family** (Section 15): at a leaf whose word is
read at the member, its values are the tables, the vector tables and the labels of a family of projected ambient
vectors at the member that is the family of its node (`IsNodeFamily`, linearly independent); at a join, the left
child is valid at the member and the right child at the member reached at the right end of the left child, the
schemes split the keys and the vectors, on a word read at the member the test keys list exactly the actions of the
class three-cycles at the member, and the Gram key is `1`. -/
inductive FoldValid {Cl : Type} [Fintype Cl] [DecidableEq Cl] :
    F.ι → (U : List (Fin V.pieces)) → (Fin U.length → Cl) → V.FoldTree U → Prop
  | leaf (i : F.ι) (U : List (Fin V.pieces)) (cls : Fin U.length → Cl) (x : NodeVal L.K)
      (ops : List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base))
        (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K))
      (vops : List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K))
      (hne : ops ≠ []) (hlen : ∀ ℓ ∈ x.2.2, ℓ.length = U.length)
      (hval : (F.F i).LiveWord U → ∀ D : (F.F i).NMor [] U, D.ω = opCoords U (V.classAverageOp U cls) →
          IsNodeFamily laws (PhaseComp.stateMat U D) (PhaseComp.labelFamily U D x.2.2) ∧
          x.1 = semTab R (PhaseComp.labelFamily U D x.2.2) ops ∧
          x.2.1 = vTab R (PhaseComp.labelFamily U D x.2.2) vops ∧
          LinearIndependent L.K (PhaseComp.labelFamily U D x.2.2)) :
      FoldValid i U cls (.leaf U x ops vops)
  | node (i j : F.ι) {A₁ B₁ : List (Fin V.pieces)} (cls : Fin (A₁ ++ B₁).length → Cl)
      (l : V.FoldTree A₁) (r : V.FoldTree B₁)
      (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))
        (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) L.K))
      (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K))
      (sch : List (List Term)) (vsch : List (List (VTerm L.K))) (tests : List (Fin ops.length))
      (gram : Fin ops.length)
      (htr : F.trm i A₁ = some j) (hl : FoldValid i A₁ (clsL A₁ B₁ cls) l)
      (hr : FoldValid j B₁ (clsR A₁ B₁ cls) r) (hne : ops ≠ [])
      (hs : V.SchemeSplits A₁ B₁ ops l.ops r.ops sch)
      (hvs : V.VSchemeSplits A₁ B₁ vops l.vops r.vops vsch) (hgram : ops.get gram = 1)
      (hW1 : (F.F i).LiveWord (A₁ ++ B₁) → ∀ g ∈ classThreeCycles cls, ∀ S : (F.F i).NMor [] (A₁ ++ B₁),
        S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) →
          ∃ q, PhaseComp.stateMat (A₁ ++ B₁) S = ops.get (tests.get q))
      (hW2 : (F.F i).LiveWord (A₁ ++ B₁) → ∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (F.F i).NMor [] (A₁ ++ B₁),
        S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧
          PhaseComp.stateMat (A₁ ++ B₁) S = ops.get (tests.get q)) :
      FoldValid i (A₁ ++ B₁) cls (.node l r ops vops sch vsch (tests.map Fin.val) gram.val)

/-- A valid tree at a member of a family of the phase calculation has a nonempty list of keys at its root. -/
theorem FoldValid.ops_ne_nil {Cl : Type} [Fintype Cl] [DecidableEq Cl] {i : F.ι} {U : List (Fin V.pieces)}
    {cls : Fin U.length → Cl} {τ : V.FoldTree U} (hv : FoldValid F i U cls τ) : τ.ops ≠ [] := by
  cases hv with
  | leaf _ _ _ _ _ _ hne => exact hne
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne => exact hne

/-- **The tree of intervals computes the values of the family of its word** at the members of a
family (Lemmas 15.17 and 15.24): for a tree valid at the member `i` whose word is read at `i`, the
pieces read at a member being read at the
members reached from it, the values of the root are the tables and the vector tables of the family of projected ambient
vectors of its labels, the family of the node of the word at `i`. -/
theorem foldTree_eval (hA : A.Laws) (hF : F.Laws) (hAL : ∀ i, (F.F i).ActionLaws) (hlive : LivePropagates F)
    {Cl : Type} [Fintype Cl] [DecidableEq Cl] {i : F.ι} {U : List (Fin V.pieces)} {cls : Fin U.length → Cl}
    {τ : V.FoldTree U} (hv : FoldValid F i U cls τ) (hcls : ∀ a b, cls a = cls b → U.get a = U.get b)
    (hU : (F.F i).LiveWord U) (D : (F.F i).NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) :
    ∃ labs : List (List (ℕ × ℕ)),
      τ.toJV.eval (recPres L) R.conj (Fintype.card R.Reg) =
        (semTab R (PhaseComp.labelFamily U D labs) τ.ops,
          vTab R (PhaseComp.labelFamily U D labs) τ.vops, labs) ∧
      (∀ ℓ ∈ labs, ℓ.length = U.length) ∧
      IsNodeFamily laws (PhaseComp.stateMat U D) (PhaseComp.labelFamily U D labs) ∧
      LinearIndependent L.K (PhaseComp.labelFamily U D labs) := by
  induction hv with
  | leaf i U cls x ops vops hne hlen hval =>
    obtain ⟨h1, h2, h3, h4⟩ := hval hU D hD
    refine ⟨x.2.2, ?_, hlen, h1, h4⟩
    rw [FoldTree.toJV_leaf, JVTree_eval_leaf]
    exact Prod.ext h2 (Prod.ext h3 rfl)
  | node i j cls l r ops vops sch vsch tests gram htr hl hr hne hs hvs hgram hW1 hW2 ihl ihr =>
    rename_i A₁ B₁
    have hA₁ : (F.F i).LiveWord A₁ := PhaseComp.LiveWord.left hU
    have hB₁ : (F.F j).LiveWord B₁ := fun p hp => hlive i A₁ j htr p (PhaseComp.LiveWord.right hU p hp)
    obtain ⟨D₁, hD₁⟩ := PhaseComp.cornerFacts (C := F.F i) A₁ Cl (clsL A₁ B₁ cls)
      (clsL_refines A₁ B₁ cls hcls) hA₁
    obtain ⟨D₂, hD₂⟩ := PhaseComp.cornerFacts (C := F.F j) B₁ Cl (clsR A₁ B₁ cls)
      (clsR_refines A₁ B₁ cls hcls) hB₁
    obtain ⟨ℓ₁, hl_eq, hlen₁, hf₁, -⟩ := ihl (clsL_refines A₁ B₁ cls hcls) hA₁ D₁ hD₁
    obtain ⟨ℓ₂, hr_eq, hlen₂, hf₂, -⟩ := ihr (clsR_refines A₁ B₁ cls hcls) hB₁ D₂ hD₂
    have key := joinNode_evalN hA hF hAL i j A₁ B₁ htr cls hcls hU hB₁ D hD D₁ hD₁ D₂ hD₂ ℓ₁ ℓ₂ hlen₁ hlen₂ hf₁ hf₂
      ops l.ops r.ops hl.ops_ne_nil hr.ops_ne_nil sch hs vops l.vops r.vops vsch hvs tests gram hgram (hW1 hU)
      (hW2 hU)
    obtain ⟨hlen, hfam, hT, hVT, hli, -, -⟩ := key _ rfl
    refine ⟨_, ?_, hlen, hfam, hli⟩
    rw [FoldTree.toJV_node, JVTree_eval_node, hl_eq, hr_eq]
    rw [FoldTree.ops_node, FoldTree.vops_node]
    dsimp only [joinVal]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · convert hT using 2
    · convert hVT using 2

end PhaseFamily

end SymPlGH.Evaluation.Odd.Record
