module

public import SymPlGH.Evaluation.Odd.Record.JoinVec
public import SymPlGH.Evaluation.Odd.Record.NodeFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tables of a tree of intervals at the members of a family

See Section 15.

The values of a node of the fold are its tables at a list of keys, its vector tables at a list of vectors and the
labels of its family (`JoinProg.NodeVal`). At a join the values are computed from those of the children
(`JoinProg.joinVal`: the join core, `nodeVTab`, `nodeLabels`), and a tree of such joins is evaluated by `JVTree.eval`.

`joinNode_eval`: **at a node `A ++ B` read at the member `i`, with the left child read at `i` and the right child at
the member `j` reached at the right end of `A`, the values of the join are the tables, the vector tables and the labels
of the family of projected ambient vectors of the node** (the family of the corner of `A ++ B` at `i` applied to the
ambient vectors of the concatenated labels), from the corner join of the juxtaposed corners of the halves
(`juxt_corner_join`), the join of the corner families (`join_projected`, `joinTables_semTab`), the vector blocks of the
candidates (`candVVal_eq`) and the absorption of the joined corner by the corner of the node. The values of a join are
those of the flagged projected candidates as soon as the projections of the candidates are known
(`joinVal_spec_of_proj`).

The nodes of a tree of intervals carry the families of their nodes (`IsNodeFamily`: a corner family on a nonempty
word, the corner applied to the unit on the empty word, where the multiplier slots and the nullary nodes of the tree
sit). `joinNode_evalN` is `joinNode_eval` for them, from `join_nodeFamily`, and a tree valid at the members of a family
(`FoldValid`) computes at its root the values of the family of its node (`foldTree_eval`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum JoinCore JoinProg
open scoped BigOperators

namespace JoinProg

/-- The values of a node of the fold: its tables, its vector tables and the labels of its family. -/
abbrev NodeVal (K : Type) := Tab K × VTab K × List (List (ℕ × ℕ))

variable {d : ℕ} (P : Presentation d) (conj : P.K →+* P.K) (c : ℕ)

/-- **The values of a join** from those of its two children: the tables of the join core, the vector tables of the
family of the node and its labels. -/
def joinVal (sch : List (List Term)) (vsch : List (List (VTerm P.K))) (tests : List ℕ) (gram : ℕ)
    (x₁ x₂ : NodeVal P.K) : NodeVal P.K :=
  (joinTables P conj c sch tests gram x₁.1 x₂.1,
    nodeVTab conj c (memCount x₂.1) x₁.2.1 x₂.2.1 vsch
      ((s1Program P c).run ((candProgram P c).run (sch, x₁.1, x₂.1), (tests, gram)))
      ((c2Program P conj c).run ((candProgram P c).run (sch, x₁.1, x₂.1), (tests, gram))),
    nodeLabels (memCount x₂.1) x₁.2.2 x₂.2.2
      ((s2Program P conj c).run ((candProgram P c).run (sch, x₁.1, x₂.1), (tests, gram))))

/-- **A tree of intervals with the values of its leaves** and, at every join, its schemes, test keys and Gram key. -/
inductive JVTree (K : Type) where
  | leaf (x : NodeVal K) : JVTree K
  | node (sch : List (List Term)) (vsch : List (List (VTerm K))) (tests : List ℕ) (gram : ℕ) (l r : JVTree K) :
      JVTree K

/-- **The values of the root of a tree.** -/
def JVTree.eval : JVTree P.K → NodeVal P.K
  | .leaf x => x
  | .node sch vsch tests gram l r => joinVal P conj c sch vsch tests gram (JVTree.eval l) (JVTree.eval r)

end JoinProg

namespace VerificationData
open VerShared (blockAverageOp candBlocks_eq candFam chainOn classAverageOp clsL clsL_refines clsR clsR_refines opCoords
  permOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## Families reindexed along an equality of sizes -/

/-- A corner family stays a corner family when its index is cast along an equality of lengths. -/
theorem isCornerFamily_reindex {w : List (Fin R.letters)} {n n' : ℕ} (h : n = n')
    (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (g : Fin n' → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hfg : ∀ k, g (Fin.cast h k) = f k) (hf : IsCornerFamily laws 𝔇 f) : IsCornerFamily laws 𝔇 g := by
  subst h
  have e : g = f := funext fun k => hfg k
  rw [e]
  exact hf

/-- A node family stays a node family when its index is cast along an equality of lengths. -/
theorem isNodeFamily_reindex {w : List (Fin R.letters)} {n n' : ℕ} (h : n = n')
    (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (g : Fin n' → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hfg : ∀ k, g (Fin.cast h k) = f k) (hf : IsNodeFamily laws 𝔇 f) : IsNodeFamily laws 𝔇 g := by
  subst h
  have e : g = f := funext fun k => hfg k
  rw [e]
  exact hf

/-- The semantic table does not change when the family is reindexed along an equality of lengths. -/
theorem semTab_reindex {m : Type} [Fintype m] [DecidableEq m] {n n' : ℕ} (h : n = n')
    (f : Fin n → Matrix m (R.Reg × Unit) L.K) (g : Fin n' → Matrix m (R.Reg × Unit) L.K)
    (hfg : ∀ k, g (Fin.cast h k) = f k) (ops : List (Matrix m m L.K)) : semTab R g ops = semTab R f ops := by
  subst h
  have e : g = f := funext fun k => hfg k
  rw [e]

/-- The vector table does not change when the family is reindexed along an equality of lengths. -/
theorem vTab_reindex {m : Type} [Fintype m] {n n' : ℕ} (h : n = n')
    (f : Fin n → Matrix m (R.Reg × Unit) L.K) (g : Fin n' → Matrix m (R.Reg × Unit) L.K)
    (hfg : ∀ k, g (Fin.cast h k) = f k) (vs : List (Matrix m (R.Reg × Unit) L.K)) : vTab R g vs = vTab R f vs := by
  subst h
  have e : g = f := funext fun k => hfg k
  rw [e]

/-! ## The values of a join -/

/-- An entry of a mapped list, at the cast index, is the image of the entry of the list. -/
theorem get_cast_of_eq_map {α β : Type} {l : List α} {f : α → β} {L : List β} (h : L = l.map f)
    (hlen : l.length = L.length) (k : Fin l.length) : L.get (Fin.cast hlen k) = f (l.get k) := by
  subst h
  simp

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (isUnit_gam memCount_semTab selFam vlinePair vlinePair_sum_smul)

/-- **The values of a join from the projections of its candidates** (Section 15): with right-linear
families of the halves, schemes splitting the keys and the vectors of the node, and the projection of every candidate
under `𝔇` the combination of the flagged candidates with the coefficients `coef α`, the values of the join are the
tables and the vector tables of the flagged projected candidates `f`, and its labels are the concatenated labels of
the selected candidates. -/
theorem joinVal_spec_of_proj (A B : List (Fin V.pieces)) {n₁ n₂ : ℕ}
    (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K)
    (hcRL₁ : ∀ a, R.RightLinVec laws (f₁ a)) (hcRL₂ : ∀ b, R.RightLinVec laws (f₂ b))
    (𝔇 : Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K))
    (ops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K))
    (ops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K))
    (hne₁ : ops₁ ≠ []) (hne₂ : ops₂ ≠ []) (sch : List (List Term)) (hs : V.SchemeSplits A B ops ops₁ ops₂ sch)
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K))
    (vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K))
    (vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K))
    (vsch : List (List (VTerm L.K))) (hvs : V.VSchemeSplits A B vops vops₁ vops₂ vsch)
    (tests : List (Fin ops.length)) (gram : Fin ops.length) (hgram : ops.get gram = 1)
    (hproj : ∀ α, 𝔇 * candFam A B f₁ f₂ α =
      ∑ j, coef R.conj (blocksOf R (candFam A B f₁ f₂) 1)
        (fun r => blocksOf R (candFam A B f₁ f₂) (ops.get (tests.get r))) α j • selFam (candFam A B f₁ f₂) j)
    (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) :
    let c := candFam A B f₁ f₂
    let W : Fin tests.length → _ := fun q => ops.get (tests.get q)
    let sel := sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))
    let f := fun s => 𝔇 * c (sel.get s)
    let ci := ((candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTab R f₁ ops₁, semTab R f₂ ops₂),
      (tests.map Fin.val, gram.val))
    joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
        (semTab R f₁ ops₁) (semTab R f₂ ops₂) = semTab R f ops ∧
      nodeVTab R.conj (Fintype.card R.Reg) (memCount (semTab R f₂ ops₂)) (vTab R f₁ vops₁) (vTab R f₂ vops₂) vsch
        ((s1Program (recPres L) (Fintype.card R.Reg)).run ci) ((c2Program (recPres L) R.conj (Fintype.card R.Reg)).run ci) =
        vTab R f vops ∧
      nodeLabels (memCount (semTab R f₂ ops₂)) ℓ₁ ℓ₂ ((s2Program (recPres L) R.conj (Fintype.card R.Reg)).run ci) =
        sel.map fun α : Fin (n₁ * n₂) => ℓ₁.getD (α.val / n₂) [] ++ ℓ₂.getD (α.val % n₂) [] := by
  intro c W sel f ci
  have hT := joinTables_of_proj A B f₁ f₂ hcRL₁ hcRL₂ 𝔇 ops ops₁ ops₂ hne₁ hne₂ sch hs tests gram hgram hproj
  -- the candidate tables and the input of the core
  let Bs : Fin ops.length → Blocks L.K (Fintype.card R.Reg) (n₁ * n₂) := fun o => blocksOf R c (ops.get o)
  have hct : (candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTab R f₁ ops₁, semTab R f₂ ops₂) =
      List.ofFn fun o => encBlk (Bs o) := by
    have hc := candProgram_correct (recPres L) (Fintype.card R.Reg) sch (semTab R f₁ ops₁)
      (semTab R f₂ ops₂)
    rw [hc]
    have hm₁ : memCount (K := (recPres L).K) (semTab R f₁ ops₁) = n₁ := memCount_semTab f₁ ops₁ hne₁
    have hm₂ : memCount (K := (recPres L).K) (semTab R f₂ ops₂) = n₂ := memCount_semTab f₂ ops₂ hne₂
    rw [hm₁, hm₂]
    apply List.ext_get (by rw [List.length_map, List.length_ofFn, hs.1])
    intro o h1 h2
    have ho : o < sch.length := by simpa using h1
    have ho' : o < ops.length := hs.1 ▸ ho
    have h := candBlocks_eq A B f₁ f₂ hcRL₁ hcRL₂ ops ops₁ ops₂ sch hs o
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho', Option.getD_some] at h
    simp only [List.get_eq_getElem, List.getElem_map]
    rw [List.getElem_ofFn]
    exact congrArg encBlk h
  have hBg : Bs gram = blocksOf R c 1 := by simp only [Bs, hgram]
  have hTs : testsOf (recPres L) (Fintype.card R.Reg) Bs tests = fun r => blocksOf R c (W r) := rfl
  have hΓ : IsUnit (gam R.conj (Bs gram) (testsOf (recPres L) (Fintype.card R.Reg) Bs tests)).det := by
    rw [hBg, hTs]
    exact isUnit_gam (laws := laws) c W
  have hci : ((candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTab R f₁ ops₁, semTab R f₂ ops₂),
      (tests.map Fin.val, gram.val)) = coreIn (recPres L) (Fintype.card R.Reg) Bs tests gram := by
    rw [hct]
  have hs1 := s1Program_run' (recPres L) (Fintype.card R.Reg) Bs tests gram
  have hs2 := s2Program_run' (recPres L) R.conj (Fintype.card R.Reg) Bs tests gram hΓ
  have hc2 := c2Program_run' (recPres L) R.conj (Fintype.card R.Reg) Bs tests gram hΓ
  rw [hBg] at hs1
  rw [hBg, hTs] at hs2 hc2
  have hm₂ : memCount (K := (recPres L).K) (semTab R f₂ ops₂) = n₂ := memCount_semTab f₂ ops₂ hne₂
  refine ⟨hT, ?_, ?_⟩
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
    change _ = vlinePair R (𝔇 * c (sel.get σ)) (vops.getD o 0) t t'
    rw [hproj, vlinePair_sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show vsch[o] = vsch.getD o [] by simp [List.getD_eq_getElem?_getD, ho],
      candVVal_eq A B f₁ f₂ vops vops₁ vops₂ vsch hvs o]
  · rw [show ci = coreIn (recPres L) (Fintype.card R.Reg) Bs tests gram from hci, hs2, hm₂]
    simp only [nodeLabels, List.map_map]
    rfl

end VerShared

namespace VerificationData
open VerShared (chainOn_ambVec joinVal_spec_of_proj)

open VerShared (blockAverageOp candBlocks_eq candFam chainOn classAverageOp clsL clsL_refines clsR clsR_refines opCoords
  permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}


/-- **The values of a join of two node families at one member** (Section 15): as `joinVal_spec`, with
the families of the halves the families of their nodes (`IsNodeFamily`, either half possibly on the empty word); the
family of projected candidates is the family of the node. -/
theorem joinVal_specN (hM : V.ActMul) (hA : V.ActAdj) (A B : List (Fin V.pieces)) {C : Type} [Fintype C]
    [DecidableEq C] (cls : Fin (A ++ B).length → C) (hcls : ∀ i j, cls i = cls j → (A ++ B).get i = (A ++ B).get j)
    (D : V.NMor [] (A ++ B)) (hD : D.ω = opCoords (A ++ B) (V.classAverageOp (A ++ B) cls))
    (y : V.NMor [] (A ++ B)) (hy : y.ω = opCoords (A ++ B) (blockAverageOp A B cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      V.stateMat (A ++ B) y * chainOn A B X₁ X₂ = chainOn A B (𝔇₁ * X₁) (𝔇₂ * X₂))
    {n₁ n₂ : ℕ} (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K)
    (hf₁ : IsNodeFamily laws 𝔇₁ f₁) (hf₂ : IsNodeFamily laws 𝔇₂ f₂)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K))
    (ops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K))
    (ops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K))
    (hne₁ : ops₁ ≠ []) (hne₂ : ops₂ ≠ []) (sch : List (List Term)) (hs : V.SchemeSplits A B ops ops₁ ops₂ sch)
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K))
    (vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K))
    (vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K))
    (vsch : List (List (VTerm L.K))) (hvs : V.VSchemeSplits A B vops vops₁ vops₂ vsch)
    (tests : List (Fin ops.length)) (gram : Fin ops.length) (hgram : ops.get gram = 1)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : V.NMor [] (A ++ B), S.ω = opCoords (A ++ B) (V.permOp (A ++ B) g) →
      ∃ q, V.stateMat (A ++ B) S = ops.get (tests.get q))
    (hW2 : ∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : V.NMor [] (A ++ B),
      S.ω = opCoords (A ++ B) (V.permOp (A ++ B) g) ∧ V.stateMat (A ++ B) S = ops.get (tests.get q))
    (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) :
    let c := candFam A B f₁ f₂
    let W : Fin tests.length → _ := fun q => ops.get (tests.get q)
    let sel := sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))
    let f := fun s => V.stateMat (A ++ B) D * c (sel.get s)
    let ci := ((candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTab R f₁ ops₁, semTab R f₂ ops₂),
      (tests.map Fin.val, gram.val))
    joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
        (semTab R f₁ ops₁) (semTab R f₂ ops₂) = semTab R f ops ∧
      IsNodeFamily laws (V.stateMat (A ++ B) D) f ∧
      nodeVTab R.conj (Fintype.card R.Reg) (memCount (semTab R f₂ ops₂)) (vTab R f₁ vops₁) (vTab R f₂ vops₂) vsch
        ((s1Program (recPres L) (Fintype.card R.Reg)).run ci) ((c2Program (recPres L) R.conj (Fintype.card R.Reg)).run ci) =
        vTab R f vops ∧
      nodeLabels (memCount (semTab R f₂ ops₂)) ℓ₁ ℓ₂ ((s2Program (recPres L) R.conj (Fintype.card R.Reg)).run ci) =
        sel.map (fun α : Fin (n₁ * n₂) => ℓ₁.getD (α.val / n₂) [] ++ ℓ₂.getD (α.val % n₂) []) ∧
      LinearIndependent L.K f := by
  intro c W sel f ci
  obtain ⟨hproj, hfam⟩ := join_nodeFamily A B y 𝔇₁ 𝔇₂ hjoin f₁ f₂ hf₁ hf₂ hM hA cls hcls D hD hy W hW1 hW2
  obtain ⟨hT, hVT, hL⟩ := joinVal_spec_of_proj A B f₁ f₂ (fun a => (hf₁.1 a).1) (fun b => (hf₂.1 b).1)
    (V.stateMat (A ++ B) D) ops ops₁ ops₂ hne₁ hne₂ sch hs vops vops₁ vops₂ vsch hvs tests gram hgram hproj ℓ₁ ℓ₂
  have hproj' : ∀ α, V.stateMat (A ++ B) D * c α =
      ∑ j, coef R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α j • selFam c j := hproj
  have hG : JoinCore.hgram R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) =
      JoinAlg.gramMat R (fun α => V.stateMat (A ++ B) D * c α) := by
    ext α β
    simp only [JoinCore.hgram, JoinAlg.gramMat, Matrix.of_apply, hproj', JoinAlg.trForm_sum_sum, gtr_sel]
  exact ⟨hT, hfam, hVT, hL, linearIndependent_flagSel (fun α => V.stateMat (A ++ B) D * c α) _ hG⟩

/-- **The projected candidate of a join is the projected ambient vector of the concatenated labels** (Section 15):
the corner of the node absorbs the juxtaposed corners of the halves. -/
theorem corner_candFam_labels (Fam : VerFamily V.toLetters) (i j : Fam.ι) (hM : (V.memberOf Fam i).ActMul)
    (A B : List (Fin V.pieces)) {C : Type} [DecidableEq C]
    (cls : Fin (A ++ B).length → C) (hcls : ∀ a b, cls a = cls b → (A ++ B).get a = (A ++ B).get b)
    (D : (V.memberOf Fam i).NMor [] (A ++ B))
    (hD : D.ω = opCoords (V := (V.memberOf Fam i).toShared) (A ++ B) ((V.memberOf Fam i).classAverageOp (A ++ B) cls))
    (y : (V.memberOf Fam i).NMor [] (A ++ B))
    (hy : y.ω = opCoords (V := (V.memberOf Fam i).toShared) (A ++ B)
      (blockAverageOp (V := (V.memberOf Fam i).toShared) A B cls))
    (D₁ : (V.memberOf Fam i).NMor [] A) (D₂ : (V.memberOf Fam j).NMor [] B)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      (V.memberOf Fam i).stateMat (A ++ B) y * chainOn A B X₁ X₂ =
        chainOn A B ((V.memberOf Fam i).stateMat A D₁ * X₁) ((V.memberOf Fam j).stateMat B D₂ * X₂))
    (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) (hℓ₁ : ∀ ℓ ∈ ℓ₁, ℓ.length = A.length) (α : Fin (ℓ₁.length * ℓ₂.length)) :
    (V.memberOf Fam i).stateMat (A ++ B) D *
        candFam (V := V.toShared) A B ((V.memberOf Fam i).labelFamily A D₁ ℓ₁)
          ((V.memberOf Fam j).labelFamily B D₂ ℓ₂) α =
      (V.memberOf Fam i).stateMat (A ++ B) D *
        ambVec laws ((A ++ B).map V.base) (ℓ₁.getD (α.val / ℓ₂.length) [] ++ ℓ₂.getD (α.val % ℓ₂.length) []) := by
  obtain ⟨ha, hb⟩ := finProdFinEquiv_symm_val α
  have hga : ℓ₁.getD (α.val / ℓ₂.length) [] = ℓ₁.get (finProdFinEquiv.symm α).1 := by
    rw [← ha, List.getD_eq_getElem _ _ (finProdFinEquiv.symm α).1.isLt]
    rfl
  have hgb : ℓ₂.getD (α.val % ℓ₂.length) [] = ℓ₂.get (finProdFinEquiv.symm α).2 := by
    rw [← hb, List.getD_eq_getElem _ _ (finProdFinEquiv.symm α).2.isLt]
    rfl
  rw [hga, hgb]
  change _ * chainOn A B ((V.memberOf Fam i).stateMat A D₁ * ambVec laws (A.map V.base) (ℓ₁.get _))
    ((V.memberOf Fam j).stateMat B D₂ * ambVec laws (B.map V.base) (ℓ₂.get _)) = _
  rw [← hjoin _ _ (rightLinVec_ambVec laws _ _) (rightLinVec_ambVec laws _ _), ← Matrix.mul_assoc,
    ← stateMat_wordProd hM, (wordProd_corner_block (V := V.memberOf Fam i) A B cls hcls D hD y hy).1,
    chainOn_ambVec A B _ _ (hℓ₁ _ (List.get_mem _ _))]

/-- **The values of a join of node families at the members of a family** (Section 15): as
`joinNode_eval`, with the families of the halves the families of their nodes, either half possibly on
the empty word; the family of the projected ambient vectors of the concatenated labels is the family of the node, its
members projected candidates and its labels concatenations of labels of the halves. -/
theorem joinNode_evalN (Fam : VerFamily V.toLetters) (hcp : Fam.ClassParity) (i j : Fam.ι)
    (hM : (V.memberOf Fam i).ActMul) (hA : (V.memberOf Fam i).ActAdj)
    (A B : List (Fin V.pieces)) (htr : Fam.trm i A = some j) {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin (A ++ B).length → C) (hcls : ∀ a b, cls a = cls b → (A ++ B).get a = (A ++ B).get b)
    (D : (V.memberOf Fam i).NMor [] (A ++ B))
    (hD : D.ω = opCoords (V := (V.memberOf Fam i).toShared) (A ++ B) ((V.memberOf Fam i).classAverageOp (A ++ B) cls))
    (D₁ : (V.memberOf Fam i).NMor [] A)
    (hD₁ : D₁.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A (clsL A B cls)))
    (hJ : ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D₁.1) = act laws V.pass A D₁.1)
    (D₂ : (V.memberOf Fam j).NMor [] B)
    (hD₂ : D₂.ω = opCoords (V := (V.memberOf Fam j).toShared) B ((V.memberOf Fam j).classAverageOp B (clsR A B cls)))
    (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) (hℓ₁ : ∀ ℓ ∈ ℓ₁, ℓ.length = A.length) (hℓ₂ : ∀ ℓ ∈ ℓ₂, ℓ.length = B.length)
    (hf₁ : IsNodeFamily laws ((V.memberOf Fam i).stateMat A D₁) ((V.memberOf Fam i).labelFamily A D₁ ℓ₁))
    (hf₂ : IsNodeFamily laws ((V.memberOf Fam j).stateMat B D₂) ((V.memberOf Fam j).labelFamily B D₂ ℓ₂))
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K))
    (ops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K))
    (ops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K))
    (hne₁ : ops₁ ≠ []) (hne₂ : ops₂ ≠ []) (sch : List (List Term))
    (hs : (V.memberOf Fam i).SchemeSplits A B ops ops₁ ops₂ sch)
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K))
    (vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K))
    (vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K))
    (vsch : List (List (VTerm L.K))) (hvs : (V.memberOf Fam i).VSchemeSplits A B vops vops₁ vops₂ vsch)
    (tests : List (Fin ops.length)) (gram : Fin ops.length) (hgram : ops.get gram = 1)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : (V.memberOf Fam i).NMor [] (A ++ B),
      S.ω = opCoords (V := (V.memberOf Fam i).toShared) (A ++ B) ((V.memberOf Fam i).permOp (A ++ B) g) →
        ∃ q, (V.memberOf Fam i).stateMat (A ++ B) S = ops.get (tests.get q))
    (hW2 : ∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (V.memberOf Fam i).NMor [] (A ++ B),
      S.ω = opCoords (V := (V.memberOf Fam i).toShared) (A ++ B) ((V.memberOf Fam i).permOp (A ++ B) g) ∧
        (V.memberOf Fam i).stateMat (A ++ B) S = ops.get (tests.get q))
    (labs : List (List (ℕ × ℕ)))
    (hlabs : labs = nodeLabels (memCount (semTab R ((V.memberOf Fam j).labelFamily B D₂ ℓ₂) ops₂)) ℓ₁ ℓ₂
      ((s2Program (recPres L) R.conj (Fintype.card R.Reg)).run
        ((candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTab R ((V.memberOf Fam i).labelFamily A D₁ ℓ₁) ops₁,
          semTab R ((V.memberOf Fam j).labelFamily B D₂ ℓ₂) ops₂), (tests.map Fin.val, gram.val)))) :
    let f₁ := (V.memberOf Fam i).labelFamily A D₁ ℓ₁
    let f₂ := (V.memberOf Fam j).labelFamily B D₂ ℓ₂
    let ci := ((candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTab R f₁ ops₁, semTab R f₂ ops₂),
      (tests.map Fin.val, gram.val))
    (∀ ℓ ∈ labs, ℓ.length = (A ++ B).length) ∧
      IsNodeFamily laws ((V.memberOf Fam i).stateMat (A ++ B) D) ((V.memberOf Fam i).labelFamily (A ++ B) D labs) ∧
      joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
          (semTab R f₁ ops₁) (semTab R f₂ ops₂) = semTab R ((V.memberOf Fam i).labelFamily (A ++ B) D labs) ops ∧
      nodeVTab R.conj (Fintype.card R.Reg) (memCount (semTab R f₂ ops₂)) (vTab R f₁ vops₁) (vTab R f₂ vops₂) vsch
          ((s1Program (recPres L) (Fintype.card R.Reg)).run ci) ((c2Program (recPres L) R.conj (Fintype.card R.Reg)).run ci) =
        vTab R ((V.memberOf Fam i).labelFamily (A ++ B) D labs) vops ∧
      LinearIndependent L.K ((V.memberOf Fam i).labelFamily (A ++ B) D labs) ∧
      (∀ k, ∃ α, (V.memberOf Fam i).labelFamily (A ++ B) D labs k =
        (V.memberOf Fam i).stateMat (A ++ B) D * candFam (V := V.toShared) A B f₁ f₂ α) ∧
      ∀ ℓ ∈ labs, ∃ a ∈ ℓ₁, ∃ b ∈ ℓ₂, ℓ = a ++ b := by
  intro f₁ f₂ ci
  obtain ⟨y, hy, hjoin⟩ := juxt_corner_join Fam hcp i j A B htr cls hcls D₁ hD₁ hJ D₂ hD₂
    (VerComp.LiveWord.right (liveWord_of_corner (V := V.memberOf Fam i) hcls hD))
  have h := joinVal_specN (V := V.memberOf Fam i) hM hA A B cls hcls D hD y hy
    ((V.memberOf Fam i).stateMat A D₁) ((V.memberOf Fam j).stateMat B D₂) hjoin f₁ f₂ hf₁ hf₂
    ops ops₁ ops₂ hne₁ hne₂ sch hs vops vops₁ vops₂ vsch hvs tests gram hgram hW1 hW2 ℓ₁ ℓ₂
  have hT := h.1
  have hfam := h.2.1
  have hVT := h.2.2.1
  have hlab : labs = (sel₂ R.conj (blocksOf R (candFam (V := V.toShared) A B f₁ f₂) 1)
      (fun r => blocksOf R (candFam (V := V.toShared) A B f₁ f₂) (ops.get (tests.get r)))).map
      fun α : Fin (ℓ₁.length * ℓ₂.length) => ℓ₁.getD (α.val / ℓ₂.length) [] ++ ℓ₂.getD (α.val % ℓ₂.length) [] :=
    hlabs.trans h.2.2.2.1
  have hli := h.2.2.2.2
  have hlen : (sel₂ R.conj (blocksOf R (candFam (V := V.toShared) A B f₁ f₂) 1)
      (fun r => blocksOf R (candFam (V := V.toShared) A B f₁ f₂) (ops.get (tests.get r)))).length = labs.length := by
    rw [hlab, List.length_map]
  have hfg : ∀ k, (V.memberOf Fam i).labelFamily (A ++ B) D labs (Fin.cast hlen k) =
      (V.memberOf Fam i).stateMat (A ++ B) D * candFam (V := V.toShared) A B f₁ f₂ ((sel₂ R.conj (blocksOf R (candFam (V := V.toShared) A B f₁ f₂) 1)
        (fun r => blocksOf R (candFam (V := V.toShared) A B f₁ f₂) (ops.get (tests.get r)))).get k) := by
    intro k
    rw [corner_candFam_labels Fam i j hM A B cls hcls D hD y hy D₁ D₂ hjoin ℓ₁ ℓ₂ hℓ₁]
    change (V.memberOf Fam i).stateMat (A ++ B) D * ambVec laws ((A ++ B).map V.base) (labs.get (Fin.cast hlen k)) = _
    rw [get_cast_of_eq_map hlab hlen k]
  have c2 := isNodeFamily_reindex hlen _ _ _ hfg hfam
  have c3 := (semTab_reindex hlen _ _ hfg ops).symm
  have c4 := (vTab_reindex hlen _ _ hfg vops).symm
  have c5 : LinearIndependent L.K ((V.memberOf Fam i).labelFamily (A ++ B) D labs) := by
    have e : (V.memberOf Fam i).labelFamily (A ++ B) D labs =
        (fun k => (V.memberOf Fam i).labelFamily (A ++ B) D labs (Fin.cast hlen k)) ∘ Fin.cast hlen.symm := by
      funext j
      simp [Function.comp]
    rw [e]
    refine LinearIndependent.comp ?_ _ (Fin.cast_injective _)
    simp only [hfg]
    exact hli
  have c6 : ∀ k, ∃ α, (V.memberOf Fam i).labelFamily (A ++ B) D labs k =
      (V.memberOf Fam i).stateMat (A ++ B) D * candFam (V := V.toShared) A B f₁ f₂ α := by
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

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

variable (V) in
/-- **A tree of intervals with its keys** (Section 15): at a leaf its values (printed) with the operators of its
keys and its vectors; at a join the operators of the keys and the vectors of the node, the scheme splitting the keys,
the scheme splitting the vectors, the test keys and the Gram key. -/
inductive FoldTree : List (Fin V.pieces) → Type
  | leaf (U : List (Fin V.pieces)) (x : NodeVal L.K)
      (ops : List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K))
      (vops : List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)) : FoldTree U
  | node {A B : List (Fin V.pieces)} (l : FoldTree A) (r : FoldTree B)
      (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
        (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K))
      (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K))
      (sch : List (List Term)) (vsch : List (List (VTerm L.K))) (tests : List ℕ) (gram : ℕ) : FoldTree (A ++ B)

namespace FoldTree

/-- The operators of the keys of the root. -/
def ops : ∀ {U : List (Fin V.pieces)}, V.FoldTree U →
    List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K)
  | _, leaf _ _ ops _ => ops
  | _, node _ _ ops _ _ _ _ _ => ops

/-- The vectors of the root. -/
def vops : ∀ {U : List (Fin V.pieces)}, V.FoldTree U →
    List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
  | _, leaf _ _ _ vops => vops
  | _, node _ _ _ vops _ _ _ _ => vops

/-- **The program data of the tree**: the values of the leaves and, at every join, its schemes and keys. -/
def toJV {U : List (Fin V.pieces)} (τ : V.FoldTree U) : JVTree L.K := by
  induction τ with
  | leaf _ x _ _ => exact .leaf x
  | node _ _ _ _ sch vsch tests gram tl tr => exact .node sch vsch tests gram tl tr

/-- The keys of a join are its own keys. -/
theorem ops_node {A B : List (Fin V.pieces)} (l : V.FoldTree A) (r : V.FoldTree B)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K))
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K))
    (sch : List (List Term)) (vsch : List (List (VTerm L.K))) (tests : List ℕ) (gram : ℕ) :
    (node l r ops vops sch vsch tests gram).ops = ops := rfl

/-- The vectors of a join are its own vectors. -/
theorem vops_node {A B : List (Fin V.pieces)} (l : V.FoldTree A) (r : V.FoldTree B)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K))
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K))
    (sch : List (List Term)) (vsch : List (List (VTerm L.K))) (tests : List ℕ) (gram : ℕ) :
    (node l r ops vops sch vsch tests gram).vops = vops := rfl

/-- A leaf of the tree of intervals is a leaf of the tree of values with its value. -/
theorem toJV_leaf (U : List (Fin V.pieces)) (x : NodeVal L.K)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K))
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)) :
    (leaf U x ops vops).toJV = .leaf x := rfl

/-- A join of the tree of intervals is a join of the tree of values with its schedules, tests and Gram index. -/
theorem toJV_node {A B : List (Fin V.pieces)} (l : V.FoldTree A) (r : V.FoldTree B)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K))
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K))
    (sch : List (List Term)) (vsch : List (List (VTerm L.K))) (tests : List ℕ) (gram : ℕ) :
    (node l r ops vops sch vsch tests gram).toJV = .node sch vsch tests gram l.toJV r.toJV := rfl

end FoldTree

end VerShared

namespace VerificationData
open VerShared (FoldTree)

open VerShared (blockAverageOp candBlocks_eq candFam chainOn classAverageOp clsL clsL_refines clsR clsR_refines opCoords
  permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **Validity of a tree of intervals at a member** (Section 15): at a leaf, its values are the tables,
the vector tables and the labels of a family of projected ambient vectors at the member that is the family of its
node (`IsNodeFamily`: a corner family, the corner itself on the empty word); at a join, the left
child is valid at the member and the right child at the member reached at the right end of the left child, the
schemes split the keys and the vectors, the test keys list exactly the actions of the class three-cycles at the
member and the Gram key is `1`. -/
inductive FoldValid (Fam : VerFamily V.toLetters) {C : Type} [Fintype C] [DecidableEq C] :
    Fam.ι → (U : List (Fin V.pieces)) → (Fin U.length → C) → V.FoldTree U → Prop
  | leaf (i : Fam.ι) (U : List (Fin V.pieces)) (cls : Fin U.length → C) (x : NodeVal L.K)
      (ops : List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K))
      (vops : List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K))
      (hne : ops ≠ []) (hlen : ∀ ℓ ∈ x.2.2, ℓ.length = U.length)
      (hval : ∀ D : (V.memberOf Fam i).NMor [] U,
        D.ω = opCoords (V := (V.memberOf Fam i).toShared) U ((V.memberOf Fam i).classAverageOp U cls) →
          IsNodeFamily laws ((V.memberOf Fam i).stateMat U D) ((V.memberOf Fam i).labelFamily U D x.2.2) ∧
          x.1 = semTab R ((V.memberOf Fam i).labelFamily U D x.2.2) ops ∧
          x.2.1 = vTab R ((V.memberOf Fam i).labelFamily U D x.2.2) vops ∧
          LinearIndependent L.K ((V.memberOf Fam i).labelFamily U D x.2.2)) :
      FoldValid Fam i U cls (.leaf U x ops vops)
  | node (i j : Fam.ι) {A B : List (Fin V.pieces)} (cls : Fin (A ++ B).length → C)
      (l : V.FoldTree A) (r : V.FoldTree B)
      (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
        (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K))
      (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K))
      (sch : List (List Term)) (vsch : List (List (VTerm L.K))) (tests : List (Fin ops.length))
      (gram : Fin ops.length)
      (htr : Fam.trm i A = some j) (hl : FoldValid Fam i A (clsL A B cls) l)
      (hr : FoldValid Fam j B (clsR A B cls) r) (hne : ops ≠ [])
      (hs : (V.memberOf Fam i).SchemeSplits A B ops l.ops r.ops sch)
      (hvs : (V.memberOf Fam i).VSchemeSplits A B vops l.vops r.vops vsch) (hgram : ops.get gram = 1)
      (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : (V.memberOf Fam i).NMor [] (A ++ B),
        S.ω = opCoords (V := (V.memberOf Fam i).toShared) (A ++ B) ((V.memberOf Fam i).permOp (A ++ B) g) →
          ∃ q, (V.memberOf Fam i).stateMat (A ++ B) S = ops.get (tests.get q))
      (hW2 : ∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (V.memberOf Fam i).NMor [] (A ++ B),
        S.ω = opCoords (V := (V.memberOf Fam i).toShared) (A ++ B) ((V.memberOf Fam i).permOp (A ++ B) g) ∧
          (V.memberOf Fam i).stateMat (A ++ B) S = ops.get (tests.get q)) :
      FoldValid Fam i (A ++ B) cls (.node l r ops vops sch vsch (tests.map Fin.val) gram.val)

/-- A valid tree at a member of a family has a nonempty list of keys at its root. -/
theorem FoldValid.ops_ne_nil {Fam : VerFamily V.toLetters} {C : Type} [Fintype C] [DecidableEq C] {i : Fam.ι}
    {U : List (Fin V.pieces)} {cls : Fin U.length → C} {τ : V.FoldTree U} (hv : FoldValid Fam i U cls τ) :
    τ.ops ≠ [] := by
  cases hv with
  | leaf _ _ _ _ _ _ hne => exact hne
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne => exact hne

/-- A leaf of the tree of values evaluates to its value. -/
theorem JVTree_eval_leaf {d : ℕ} (P : Presentation d) (conj : P.K →+* P.K) (c : ℕ) (x : NodeVal P.K) :
    JVTree.eval P conj c (.leaf x) = x := rfl

/-- A join of the tree of values evaluates to the join of the values of its subtrees. -/
theorem JVTree_eval_node {d : ℕ} (P : Presentation d) (conj : P.K →+* P.K) (c : ℕ)
    (sch : List (List Term)) (vsch : List (List (VTerm P.K))) (tests : List ℕ) (gram : ℕ) (l r : JVTree P.K) :
    JVTree.eval P conj c (.node sch vsch tests gram l r) =
      joinVal P conj c sch vsch tests gram (JVTree.eval P conj c l) (JVTree.eval P conj c r) := rfl

/-- **The tree of intervals computes the values of the family of its word** (Section 15): for
a tree valid at the member `i`, with the corners at the members acting on the selected pieces (`hJ`, the hypothesis of
`VerFamily.juxt`), the values of the root are the tables and the vector tables of the family of projected ambient
vectors of its labels, the family of the node of the word at `i` (a corner family when the word is nonempty). The
word being live at `i`, the right half of a node is live at the member reached by its left half
(`VerFamily.LiveTransports`). -/
theorem foldTree_eval (Fam : VerFamily V.toLetters) (hcp : Fam.ClassParity) (hlt : Fam.LiveTransports)
    (hM : ∀ i, (V.memberOf Fam i).ActMul) (hA : ∀ i, (V.memberOf Fam i).ActAdj)
    (hJ : ∀ (i : Fam.ι) (A : List (Fin V.pieces)) (C : Type) [DecidableEq C] (cls : Fin A.length → C)
      (D : (V.memberOf Fam i).NMor [] A),
      D.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A cls) →
        ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D.1) = act laws V.pass A D.1)
    {C : Type} [Fintype C] [DecidableEq C] {i : Fam.ι} {U : List (Fin V.pieces)} {cls : Fin U.length → C}
    {τ : V.FoldTree U} (hv : FoldValid Fam i U cls τ) (hcls : ∀ a b, cls a = cls b → U.get a = U.get b)
    (D : (V.memberOf Fam i).NMor [] U)
    (hD : D.ω = opCoords (V := (V.memberOf Fam i).toShared) U ((V.memberOf Fam i).classAverageOp U cls)) :
    ∃ labs : List (List (ℕ × ℕ)),
      τ.toJV.eval (recPres L) R.conj (Fintype.card R.Reg) =
        (semTab R ((V.memberOf Fam i).labelFamily U D labs) τ.ops,
          vTab R ((V.memberOf Fam i).labelFamily U D labs) τ.vops, labs) ∧
      (∀ ℓ ∈ labs, ℓ.length = U.length) ∧
      IsNodeFamily laws ((V.memberOf Fam i).stateMat U D) ((V.memberOf Fam i).labelFamily U D labs) ∧
      LinearIndependent L.K ((V.memberOf Fam i).labelFamily U D labs) := by
  induction hv with
  | leaf i U cls x ops vops hne hlen hval =>
    obtain ⟨h1, h2, h3, h4⟩ := hval D hD
    refine ⟨x.2.2, ?_, hlen, h1, h4⟩
    rw [FoldTree.toJV_leaf, JVTree_eval_leaf]
    exact Prod.ext h2 (Prod.ext h3 rfl)
  | node i j cls l r ops vops sch vsch tests gram htr hl hr hne hs hvs hgram hW1 hW2 ihl ihr =>
    rename_i A B
    have hAB : (V.memberOf Fam i).LiveWord (A ++ B) := liveWord_of_corner (V := V.memberOf Fam i) hcls hD
    obtain ⟨D₁, hD₁⟩ := cornerFacts (V.memberOf Fam i) A C (clsL A B cls) (clsL_refines A B cls hcls)
      (VerComp.LiveWord.left hAB)
    obtain ⟨D₂, hD₂⟩ := cornerFacts (V.memberOf Fam j) B C (clsR A B cls) (clsR_refines A B cls hcls)
      (hlt.right htr hAB)
    obtain ⟨ℓ₁, hl_eq, hlen₁, hf₁, -⟩ := ihl (clsL_refines A B cls hcls) D₁ hD₁
    obtain ⟨ℓ₂, hr_eq, hlen₂, hf₂, -⟩ := ihr (clsR_refines A B cls hcls) D₂ hD₂
    have key := joinNode_evalN Fam hcp i j (hM i) (hA i) A B htr cls hcls D hD D₁ hD₁
      (hJ i A C (clsL A B cls) D₁ hD₁) D₂ hD₂ ℓ₁ ℓ₂ hlen₁ hlen₂ hf₁ hf₂ ops l.ops r.ops hl.ops_ne_nil
      hr.ops_ne_nil sch hs vops l.vops r.vops vsch hvs tests gram hgram hW1 hW2
    obtain ⟨hlen, hfam, hT, hVT, hli, -, -⟩ := key _ rfl
    refine ⟨_, ?_, hlen, hfam, hli⟩
    rw [FoldTree.toJV_node, JVTree_eval_node, hl_eq, hr_eq]
    rw [FoldTree.ops_node, FoldTree.vops_node]
    dsimp only [joinVal]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · convert hT using 2
    · convert hVT using 2

end VerificationData

end SymPlGH.Evaluation.Odd.Record
