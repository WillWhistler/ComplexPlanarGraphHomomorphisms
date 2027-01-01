module

public import SymPlGH.Evaluation.Odd.Record.JoinColumnsFold
public import SymPlGH.Evaluation.Odd.Record.JoinColumnsAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerMemberAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerNodeAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The values of a join at keys acting on columns, at the members of a family

See Section 15.

At the members of a family of the phase calculation over an abstract action, the values of a join when the keys of
the node and of its children are linear maps of columns: at one member (`PhaseComp.joinVal_specC`) the tables are
those of the family of projected candidates at the keys of the node (`PhaseComp.joinTables_semTabC`), the vector
tables and the labels being computed as for operators; the projected candidate of a join is the projected ambient
vector of the concatenated labels (`PhaseComp.corner_candFam_labels`, Lemma 15.24); and at the members of a family,
the left half read at `i` and the right half at the member `j` reached at the right end of the left half
(`PhaseFamily.joinNode_evalC`), the values of the join are the tables, vector tables and labels of the family of
projected ambient vectors of the node, a linearly independent corner family, through the corner join of the halves
(`PhaseFamily.juxt_corner_join`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerShared R laws} {A : PhaseAction V}

open VerificationData (isUnit_gam classThreeCycles blocksOf_joinC vlinePair_sum_smul semTabC_reindex
  isCornerFamily_reindex vTab_reindex get_cast_of_eq_map gtr_sel finProdFinEquiv_symm_val vlinePair)
open VerShared (candVVal_eq chainOn_ambVec)
open VerShared (classAverageOp permOp opCoords chainOn blockAverageOp candFam candProgram_semTabC clsL clsR)

namespace PhaseComp

variable {C : PhaseComp A}

/-- **The values of a join at one member, at keys acting on columns** (Section 15): under the
hypotheses of `joinTables_semTabC` and a scheme splitting the vectors, the values of the join are the tables at the
keys and the vector tables of the family of projected candidates `f`, a corner family, and its labels are the
concatenated labels of the selected candidates. -/
theorem joinVal_specC (hA : A.Laws) (hAL : C.ActionLaws) (A₁ B₁ : List (Fin V.pieces))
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
    (hf₁ : IsCornerFamily laws 𝔇₁ f₁) (hf₂ : IsCornerFamily laws 𝔇₂ f₂)
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (A₁.map V.base))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (B₁.map V.base))))
    (hne₁ : Ks₁ ≠ []) (hne₂ : Ks₂ ≠ []) (sch : List (List Term)) (hs : V.SchemeSplitsC A₁ B₁ Ks Ks₁ Ks₂ sch)
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K))
    (vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K))
    (vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K))
    (vsch : List (List (VTerm L.K))) (hvs : V.VSchemeSplits A₁ B₁ vops vops₁ vops₂ vsch)
    {N : ℕ} (hN : Ks.length = N) (tests : List (Fin N)) (gram : Fin N) (hgram : Ks.getD gram 0 = mkey R 1)
    (W : Fin tests.length → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) L.K)
    (hWk : ∀ q, Ks.getD (tests.get q) 0 = mkey R (W q))
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) → ∃ q, stateMat (A₁ ++ B₁) S = W q)
    (hW2 : ∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧ stateMat (A₁ ++ B₁) S = W q)
    (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) :
    let c := candFam A₁ B₁ f₁ f₂
    let sel := sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))
    let f := fun s => stateMat (A₁ ++ B₁) D * c (sel.get s)
    let ci := ((candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTabC R f₁ Ks₁, semTabC R f₂ Ks₂),
      (tests.map Fin.val, gram.val))
    joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
        (semTabC R f₁ Ks₁) (semTabC R f₂ Ks₂) = semTabC R f Ks ∧
      IsCornerFamily laws (stateMat (A₁ ++ B₁) D) f ∧
      nodeVTab R.conj (Fintype.card R.Reg) (memCount (semTabC R f₂ Ks₂)) (vTab R f₁ vops₁) (vTab R f₂ vops₂) vsch
        ((s1Program (recPres L) (Fintype.card R.Reg)).run ci) ((c2Program (recPres L) R.conj (Fintype.card R.Reg)).run ci) =
        vTab R f vops ∧
      nodeLabels (memCount (semTabC R f₂ Ks₂)) ℓ₁ ℓ₂ ((s2Program (recPres L) R.conj (Fintype.card R.Reg)).run ci) =
        sel.map fun α : Fin (n₁ * n₂) => ℓ₁.getD (α.val / n₂) [] ++ ℓ₂.getD (α.val % n₂) [] := by
  intro c sel f ci
  have hT := joinTables_semTabC hA hAL A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin f₁ f₂ hf₁ hf₂ Ks Ks₁ Ks₂ hne₁ hne₂
    sch hs hN tests gram hgram W hWk hW1 hW2
  dsimp only at hT
  have hcRL₁ : ∀ a, R.RightLinVec laws (f₁ a) := fun a => (hf₁.1 a).1
  have hcRL₂ : ∀ b, R.RightLinVec laws (f₂ b) := fun b => (hf₂.1 b).1
  obtain ⟨hproj, -⟩ := join_projected hA hAL A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin (Set.range f₁)
    (Set.range f₂) (by rintro _ ⟨a, rfl⟩; exact hf₁.1 a) (by rintro _ ⟨b, rfl⟩; exact hf₂.1 b) hf₁.2 hf₂.2 c
    (fun α => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
    (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      refine Submodule.subset_span ⟨finProdFinEquiv (a, b), ?_⟩
      simp [c, candFam])
    W hW1 hW2
  -- the candidate tables and the input of the core
  let Bs : Fin N → Blocks L.K (Fintype.card R.Reg) (n₁ * n₂) := fun o => blocksOfC R c (Ks.getD o 0)
  have hct := candProgram_semTabC A₁ B₁ f₁ f₂ hcRL₁ hcRL₂ Ks Ks₁ Ks₂ hne₁ hne₂ sch hs hN
  have hBg : Bs gram = blocksOf R c 1 := by
    show blocksOfC R c (Ks.getD gram 0) = blocksOf R c 1
    rw [hgram, blocksOfC_mkey]
  have hTs : testsOf (recPres L) (Fintype.card R.Reg) Bs tests = fun r => blocksOf R c (W r) := by
    funext r
    show blocksOfC R c (Ks.getD (tests.get r) 0) = blocksOf R c (W r)
    rw [hWk, blocksOfC_mkey]
  have hΓ : IsUnit (gam R.conj (Bs gram) (testsOf (recPres L) (Fintype.card R.Reg) Bs tests)).det := by
    rw [hBg, hTs]
    exact isUnit_gam (laws := laws) c W
  have hci : ((candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTabC R f₁ Ks₁, semTabC R f₂ Ks₂),
      (tests.map Fin.val, gram.val)) = coreIn (recPres L) (Fintype.card R.Reg) Bs tests gram := by
    rw [hct]
  have hs1 := s1Program_run' (recPres L) (Fintype.card R.Reg) Bs tests gram
  have hs2 := s2Program_run' (recPres L) R.conj (Fintype.card R.Reg) Bs tests gram hΓ
  have hc2 := c2Program_run' (recPres L) R.conj (Fintype.card R.Reg) Bs tests gram hΓ
  rw [hBg] at hs1
  rw [hBg, hTs] at hs2 hc2
  have hm₂ : memCount (K := (recPres L).K) (semTabC R f₂ Ks₂) = n₂ := memCount_semTabC f₂ Ks₂ hne₂
  refine ⟨hT.1, hT.2, ?_, ?_⟩
  · -- the vector tables
    have hsel : (sel₁ (blocksOf R c 1)).map Fin.val = List.ofFn fun j => ((sel₁ (blocksOf R c 1)).get j).val := by
      conv_lhs => rw [← List.ofFn_get (sel₁ (blocksOf R c 1))]
      rw [List.map_ofFn]
      rfl
    have hzip : ∀ {α β : Type} {k : ℕ} (a : Fin k → α) (b : Fin k → β),
        (List.ofFn a).zip (List.ofFn b) = List.ofFn fun j => (a j, b j) := by
      intro α β k a b
      apply List.ext_getElem (by simp)
      intro n h1 h2
      simp
    rw [show ci = coreIn (recPres L) (Fintype.card R.Reg) Bs tests gram from hci, hs1, hc2, hm₂, hsel]
    unfold nodeVTab
    rw [show vTab R f vops = vops.map (vBlk R f) from rfl]
    apply List.ext_getElem (by rw [List.length_map, List.length_map, hvs.1])
    intro o h1 h2
    have ho : o < vsch.length := by simpa using h1
    have ho' : o < vops.length := by simpa using h2
    simp only [List.getElem_map, List.map_ofFn]
    change List.ofFn _ = List.ofFn fun σ => List.ofFn fun t => List.ofFn fun t' =>
      (R.adj (f σ) * vops[o]) ((Fintype.equivFin R.Reg).symm t, ()) ((Fintype.equivFin R.Reg).symm t', ())
    refine congrArg List.ofFn (funext fun σ => ?_)
    simp only [Function.comp_apply]
    rw [map_range_eq_ofFn]
    refine congrArg List.ofFn (funext fun t => ?_)
    rw [map_range_eq_ofFn]
    refine congrArg List.ofFn (funext fun t' => ?_)
    simp only [hzip, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    have hv : vops.getD o 0 = vops[o] := by simp [List.getD_eq_getElem?_getD, ho']
    have ht : vlinePair R (f σ) (vops.getD o 0) t t' =
        (R.adj (f σ) * vops[o]) ((Fintype.equivFin R.Reg).symm t, ()) ((Fintype.equivFin R.Reg).symm t', ()) := by
      rw [hv]
      unfold vlinePair
      rw [dite_eq_left ⟨t.isLt, t'.isLt⟩]
    refine Eq.trans ?_ ht
    change _ = vlinePair R (stateMat (A₁ ++ B₁) D * c (sel.get σ)) (vops.getD o 0) t t'
    rw [hproj, vlinePair_sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show vsch[o] = vsch.getD o [] by simp [List.getD_eq_getElem?_getD, ho],
      candVVal_eq A₁ B₁ f₁ f₂ vops vops₁ vops₂ vsch hvs o]
  · rw [show ci = coreIn (recPres L) (Fintype.card R.Reg) Bs tests gram from hci, hs2, hm₂]
    simp only [nodeLabels, List.map_map]
    rfl

/-- **The projected candidate of a join is the projected ambient vector of the concatenated labels** (Section 15):
the corner of the node absorbs the juxtaposed corners of the halves, the right half read at a member `C₂`. -/
theorem corner_candFam_labels (hAL : C.ActionLaws) {C₂ : PhaseComp A} (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ a b, cls a = cls b → (A₁ ++ B₁).get a = (A₁ ++ B₁).get b)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (D₁ : C.NMor [] A₁) (D₂ : C₂.NMor [] B₁)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (stateMat A₁ D₁ * X₁) (stateMat B₁ D₂ * X₂))
    (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) (hℓ₁ : ∀ ℓ ∈ ℓ₁, ℓ.length = A₁.length) (α : Fin (ℓ₁.length * ℓ₂.length)) :
    stateMat (A₁ ++ B₁) D * candFam A₁ B₁ (labelFamily A₁ D₁ ℓ₁) (labelFamily B₁ D₂ ℓ₂) α =
      stateMat (A₁ ++ B₁) D *
        ambVec laws ((A₁ ++ B₁).map V.base) (ℓ₁.getD (α.val / ℓ₂.length) [] ++ ℓ₂.getD (α.val % ℓ₂.length) []) := by
  obtain ⟨ha, hb⟩ := finProdFinEquiv_symm_val α
  have hga : ℓ₁.getD (α.val / ℓ₂.length) [] = ℓ₁.get (finProdFinEquiv.symm α).1 := by
    rw [← ha, List.getD_eq_getElem _ _ (finProdFinEquiv.symm α).1.isLt]
    rfl
  have hgb : ℓ₂.getD (α.val % ℓ₂.length) [] = ℓ₂.get (finProdFinEquiv.symm α).2 := by
    rw [← hb, List.getD_eq_getElem _ _ (finProdFinEquiv.symm α).2.isLt]
    rfl
  rw [hga, hgb]
  change _ * chainOn A₁ B₁ (stateMat A₁ D₁ * ambVec laws (A₁.map V.base) (ℓ₁.get _))
    (stateMat B₁ D₂ * ambVec laws (B₁.map V.base) (ℓ₂.get _)) = _
  rw [← hjoin _ _ (rightLinVec_ambVec laws _ _) (rightLinVec_ambVec laws _ _), ← Matrix.mul_assoc,
    ← stateMat_wordProd hAL, (wordProd_corner_block A₁ B₁ hU cls hcls D hD y hy).1,
    chainOn_ambVec A₁ B₁ _ _ (hℓ₁ _ (List.get_mem _ _))]

end PhaseComp

namespace PhaseFamily

variable {F : PhaseFamily A}

/-- **The values of a join at the members of a family, at keys acting on columns** (Section 15): at
the member `i`, with the corner family of the left half read at `i` and that of the right
half at the member `j` reached at the right end of the left half, on a word of read pieces, the values of the join are
the tables at the keys, the vector tables and the labels of the family of projected ambient vectors of the node, a
corner family; its labels are the concatenated labels of the selected candidates. The family is
linearly independent (the selected candidates are the flagged columns of
their trace Gram, Lemma 15.24), each of its members is a projected candidate, and each of its labels is a label of the
left half followed by one of the right half. -/
theorem joinNode_evalC (hA : A.Laws) (hF : F.Laws) (hAL : ∀ i, (F.F i).ActionLaws) (i j : F.ι)
    (A₁ B₁ : List (Fin V.pieces)) (htr : F.trm i A₁ = some j) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin (A₁ ++ B₁).length → Cl) (hcls : ∀ a b, cls a = cls b → (A₁ ++ B₁).get a = (A₁ ++ B₁).get b)
    (hU : (F.F i).LiveWord (A₁ ++ B₁)) (hBj : (F.F j).LiveWord B₁)
    (D : (F.F i).NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (D₁ : (F.F i).NMor [] A₁) (hD₁ : D₁.ω = opCoords A₁ (V.classAverageOp A₁ (clsL A₁ B₁ cls)))
    (D₂ : (F.F j).NMor [] B₁) (hD₂ : D₂.ω = opCoords B₁ (V.classAverageOp B₁ (clsR A₁ B₁ cls)))
    (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) (hℓ₁ : ∀ ℓ ∈ ℓ₁, ℓ.length = A₁.length) (hℓ₂ : ∀ ℓ ∈ ℓ₂, ℓ.length = B₁.length)
    (hf₁ : IsCornerFamily laws (PhaseComp.stateMat A₁ D₁) (PhaseComp.labelFamily A₁ D₁ ℓ₁))
    (hf₂ : IsCornerFamily laws (PhaseComp.stateMat B₁ D₂) (PhaseComp.labelFamily B₁ D₂ ℓ₂))
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (A₁.map V.base))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (B₁.map V.base))))
    (hne₁ : Ks₁ ≠ []) (hne₂ : Ks₂ ≠ []) (sch : List (List Term))
    (hs : V.SchemeSplitsC A₁ B₁ Ks Ks₁ Ks₂ sch)
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K))
    (vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K))
    (vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K))
    (vsch : List (List (VTerm L.K))) (hvs : V.VSchemeSplits A₁ B₁ vops vops₁ vops₂ vsch)
    {N : ℕ} (hN : Ks.length = N) (tests : List (Fin N)) (gram : Fin N) (hgram : Ks.getD gram 0 = mkey R 1)
    (W : Fin tests.length → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) L.K)
    (hWk : ∀ q, Ks.getD (tests.get q) 0 = mkey R (W q))
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : (F.F i).NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) → ∃ q, PhaseComp.stateMat (A₁ ++ B₁) S = W q)
    (hW2 : ∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (F.F i).NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧ PhaseComp.stateMat (A₁ ++ B₁) S = W q)
    (labs : List (List (ℕ × ℕ)))
    (hlabs : labs = nodeLabels (memCount (semTabC R (PhaseComp.labelFamily B₁ D₂ ℓ₂) Ks₂)) ℓ₁ ℓ₂
      ((s2Program (recPres L) R.conj (Fintype.card R.Reg)).run
        ((candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTabC R (PhaseComp.labelFamily A₁ D₁ ℓ₁) Ks₁,
          semTabC R (PhaseComp.labelFamily B₁ D₂ ℓ₂) Ks₂), (tests.map Fin.val, gram.val)))) :
    let f₁ := PhaseComp.labelFamily A₁ D₁ ℓ₁
    let f₂ := PhaseComp.labelFamily B₁ D₂ ℓ₂
    let ci := ((candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTabC R f₁ Ks₁, semTabC R f₂ Ks₂),
      (tests.map Fin.val, gram.val))
    (∀ ℓ ∈ labs, ℓ.length = (A₁ ++ B₁).length) ∧
      IsCornerFamily laws (PhaseComp.stateMat (A₁ ++ B₁) D) (PhaseComp.labelFamily (A₁ ++ B₁) D labs) ∧
      joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
          (semTabC R f₁ Ks₁) (semTabC R f₂ Ks₂) = semTabC R (PhaseComp.labelFamily (A₁ ++ B₁) D labs) Ks ∧
      nodeVTab R.conj (Fintype.card R.Reg) (memCount (semTabC R f₂ Ks₂)) (vTab R f₁ vops₁) (vTab R f₂ vops₂) vsch
          ((s1Program (recPres L) (Fintype.card R.Reg)).run ci) ((c2Program (recPres L) R.conj (Fintype.card R.Reg)).run ci) =
        vTab R (PhaseComp.labelFamily (A₁ ++ B₁) D labs) vops ∧
      LinearIndependent L.K (PhaseComp.labelFamily (A₁ ++ B₁) D labs) ∧
      (∀ k, ∃ α, PhaseComp.labelFamily (A₁ ++ B₁) D labs k =
        PhaseComp.stateMat (A₁ ++ B₁) D * candFam A₁ B₁ f₁ f₂ α) ∧
      ∀ ℓ ∈ labs, ∃ a ∈ ℓ₁, ∃ b ∈ ℓ₂, ℓ = a ++ b := by
  intro f₁ f₂ ci
  obtain ⟨y, hy, hjoin⟩ := juxt_corner_join hA hF hAL i j A₁ B₁ htr cls hcls hU hBj D₁ hD₁ D₂ hD₂
  have h := PhaseComp.joinVal_specC hA (hAL i) A₁ B₁ hU cls hcls D hD y hy
    (PhaseComp.stateMat A₁ D₁) (PhaseComp.stateMat B₁ D₂) hjoin f₁ f₂ hf₁ hf₂
    Ks Ks₁ Ks₂ hne₁ hne₂ sch hs vops vops₁ vops₂ vsch hvs hN tests gram hgram W hWk hW1 hW2 ℓ₁ ℓ₂
  have hT := h.1
  have hfam := h.2.1
  have hVT := h.2.2.1
  have hlab : labs = (sel₂ R.conj (blocksOf R (candFam A₁ B₁ f₁ f₂) 1)
      (fun r => blocksOf R (candFam A₁ B₁ f₁ f₂) (W r))).map
      fun α : Fin (ℓ₁.length * ℓ₂.length) => ℓ₁.getD (α.val / ℓ₂.length) [] ++ ℓ₂.getD (α.val % ℓ₂.length) [] :=
    hlabs.trans h.2.2.2
  have hlen : (sel₂ R.conj (blocksOf R (candFam A₁ B₁ f₁ f₂) 1)
      (fun r => blocksOf R (candFam A₁ B₁ f₁ f₂) (W r))).length = labs.length := by
    rw [hlab, List.length_map]
  have hfg : ∀ k, PhaseComp.labelFamily (A₁ ++ B₁) D labs (Fin.cast hlen k) =
      PhaseComp.stateMat (A₁ ++ B₁) D * candFam A₁ B₁ f₁ f₂
        ((sel₂ R.conj (blocksOf R (candFam A₁ B₁ f₁ f₂) 1)
          (fun r => blocksOf R (candFam A₁ B₁ f₁ f₂) (W r))).get k) := by
    intro k
    rw [PhaseComp.corner_candFam_labels (hAL i) A₁ B₁ hU cls hcls D hD y hy D₁ D₂ hjoin ℓ₁ ℓ₂ hℓ₁]
    change PhaseComp.stateMat (A₁ ++ B₁) D * ambVec laws ((A₁ ++ B₁).map V.base) (labs.get (Fin.cast hlen k)) = _
    rw [get_cast_of_eq_map hlab hlen k]
  have c2 := isCornerFamily_reindex hlen _ _ _ hfg hfam
  have c3 := (semTabC_reindex hlen _ _ hfg Ks).symm
  have c4 := (vTab_reindex hlen _ _ hfg vops).symm
  -- the selected projected candidates are linearly independent (the flagged columns of their trace Gram)
  have hli : LinearIndependent L.K (fun s => PhaseComp.stateMat (A₁ ++ B₁) D *
      candFam A₁ B₁ f₁ f₂ ((sel₂ R.conj (blocksOf R (candFam A₁ B₁ f₁ f₂) 1)
        (fun r => blocksOf R (candFam A₁ B₁ f₁ f₂) (W r))).get s)) := by
    obtain ⟨hproj, -⟩ := PhaseComp.join_projected hA (hAL i) A₁ B₁ hU cls hcls D hD y hy
      (PhaseComp.stateMat A₁ D₁) (PhaseComp.stateMat B₁ D₂) hjoin (Set.range f₁) (Set.range f₂)
      (by rintro _ ⟨a, rfl⟩; exact hf₁.1 a) (by rintro _ ⟨b, rfl⟩; exact hf₂.1 b) hf₁.2 hf₂.2
      (candFam A₁ B₁ f₁ f₂) (fun α => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
      (by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        refine Submodule.subset_span ⟨finProdFinEquiv (a, b), ?_⟩
        simp [candFam])
      W hW1 hW2
    have hgram : JoinCore.hgram R.conj (blocksOf R (candFam A₁ B₁ f₁ f₂) 1)
        (fun r => blocksOf R (candFam A₁ B₁ f₁ f₂) (W r)) =
        gramMat R (fun α => PhaseComp.stateMat (A₁ ++ B₁) D * candFam A₁ B₁ f₁ f₂ α) := by
      ext α β
      simp only [JoinCore.hgram, gramMat, Matrix.of_apply, hproj, trForm_sum_sum, gtr_sel]
    exact linearIndependent_flagSel _ _ hgram
  have c5 : LinearIndependent L.K (PhaseComp.labelFamily (A₁ ++ B₁) D labs) := by
    have e : PhaseComp.labelFamily (A₁ ++ B₁) D labs =
        (fun k => PhaseComp.labelFamily (A₁ ++ B₁) D labs (Fin.cast hlen k)) ∘ Fin.cast hlen.symm := by
      funext k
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

end PhaseFamily

end SymPlGH.Evaluation.Odd.Record
