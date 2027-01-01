module

public import SymPlGH.Evaluation.Odd.Record.ElemRepAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The family of a join over a representation

Lemma 15.24 (the kernels of `B^*WB - G` are intersected, giving an independent column matrix `K` of solutions, and
independent columns of the product are kept with their original ambient labels).

Over a representation `ρ` of the elements at a member `C`, at a node `A₁ ++ B₁` of a word of read pieces whose halves
carry corner families of the matrices `𝔇₁`, `𝔇₂`, read through a state `y` of the node with the block-group average as
fibre operator acting on chain composites as `𝔇₁ ⋆ 𝔇₂`:

* `PhaseComp.WordMap.tensor_span_join`, `PhaseComp.WordMap.candFam`, `PhaseComp.WordMap.candBlocks_eqC`,
  `PhaseComp.WordMap.candProgram_semTabC`, `PhaseComp.WordMap.candVVal_eq`: the candidates of a join on a word map and
  their tables.
* `PhaseComp.ElemRep.nodeTests_iff`, `PhaseComp.ElemRep.node_family`, `PhaseComp.ElemRep.join_projected`: **the
  compressed three-cycle tests are exact, and the flagged projected candidates form a corner family of the node**.
* `PhaseComp.ElemRep.joinTables_semTabC`, `PhaseComp.ElemRep.joinVal_specC`: the step of the fold at the join prints
  the tables at the keys, the vector tables and the labels of the family of projected candidates.
* `PhaseComp.ElemRep.corner_candFam_labels`, `PhaseComp.ElemRep.joinNode_evalC`: **the values of a join are those of
  the family of projected ambient vectors of the node**, linearly independent, of projected candidates, with the
  concatenated labels (Section 15).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws}

/-! ## The candidates of a join on a word map -/

namespace WordMap

open VerificationData (vlinePair vAt_vTab finProdFinEquiv_symm_val)

variable (ω : WordMap V)

/-- **The joined corner applied to `RL` lies in the span of the chain composites of the two families** (Lemma 15.24;
inside the tensor product of the two child bases): a matrix `Q` of `A₁ ++ B₁` acting on chain composites of
right-linear maps as `𝔇₁ ⋆ 𝔇₂`. -/
theorem tensor_span_join (A₁ B₁ : List (Fin V.pieces))
    (Q : Matrix (R.Reg × WordIdx R.letterDim (ω.w (A₁ ++ B₁))) (R.Reg × WordIdx R.letterDim (ω.w (A₁ ++ B₁))) L.K)
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (ω.w A₁)) (R.Reg × WordIdx R.letterDim (ω.w A₁)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (ω.w B₁)) (R.Reg × WordIdx R.letterDim (ω.w B₁)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      Q * ω.chainOn A₁ B₁ X₁ X₂ = ω.chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (ω.w A₁)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (ω.w B₁)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ X, R.RightLinVec laws X → 𝔇₁ * X ∈ Submodule.span L.K F₁)
    (hF₂ : ∀ X, R.RightLinVec laws X → 𝔇₂ * X ∈ Submodule.span L.K F₂)
    (Y : Matrix (R.Reg × WordIdx R.letterDim (ω.w (A₁ ++ B₁))) (R.Reg × Unit) L.K) (hY : R.RightLinVec laws Y) :
    Q * Y ∈ Submodule.span L.K (Set.image2 (fun f₁ f₂ => ω.chainOn A₁ B₁ f₁ f₂) F₁ F₂) := by
  let T : Matrix (R.Reg × WordIdx R.letterDim (ω.w (A₁ ++ B₁))) (R.Reg × Unit) L.K →ₗ[L.K]
      Matrix (R.Reg × WordIdx R.letterDim (ω.w (A₁ ++ B₁))) (R.Reg × Unit) L.K :=
    { toFun := fun M => Q * M, map_add' := fun M N => Matrix.mul_add _ _ _,
      map_smul' := fun k M => Matrix.mul_smul _ _ _ }
  let f := chainBil R (ω.w_append A₁ B₁)
  have hf : ∀ a b, f a b = ω.chainOn A₁ B₁ a b := fun a b => rfl
  have hspan := RightLinVec.mem_span_chainComp_cast laws (ω.w A₁) (ω.w B₁) _ (ω.w_append A₁ B₁) Y hY
  have hT := Submodule.mem_map_of_mem (f := T) hspan
  rw [Submodule.map_span] at hT
  refine (Submodule.span_le.mpr ?_) hT
  rintro _ ⟨_, ⟨⟨X₁, X₂⟩, ⟨h₁, h₂⟩, rfl⟩, rfl⟩
  change Q * ω.chainOn A₁ B₁ X₁ X₂ ∈ _
  rw [hjoin X₁ X₂ h₁ h₂, ← hf]
  have hm := Submodule.apply_mem_map₂ f (hF₁ X₁ h₁) (hF₂ X₂ h₂)
  rw [Submodule.map₂_span_span] at hm
  exact hm

/-- **The candidates of a join** on the word map: the chain composites `f₁ a ⋆ f₂ b`, numbered by
`finProdFinEquiv`. -/
abbrev candFam (A B : List (Fin V.pieces)) {n₁ n₂ : ℕ}
    (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (ω.w A)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (ω.w B)) (R.Reg × Unit) L.K) :
    Fin (n₁ * n₂) → Matrix (R.Reg × WordIdx R.letterDim (ω.w (A ++ B))) (R.Reg × Unit) L.K :=
  fun α => ω.chainOn A B (f₁ (finProdFinEquiv.symm α).1) (f₂ (finProdFinEquiv.symm α).2)

/-- **The candidate blocks of a scheme splitting keys on columns are the blocks of the candidates**, on the word
map. -/
theorem candBlocks_eqC (A B : List (Fin V.pieces)) {n₁ n₂ : ℕ}
    (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (ω.w A)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (ω.w B)) (R.Reg × Unit) L.K)
    (hf₁ : ∀ a, R.RightLinVec laws (f₁ a)) (hf₂ : ∀ b, R.RightLinVec laws (f₂ b))
    (Ks Ks₁ Ks₂) (sch : List (List Term)) (hs : ω.SchemeSplitsC A B Ks Ks₁ Ks₂ sch) (o : ℕ) :
    candBlocks (Fintype.card R.Reg) n₁ n₂ (semTabC R f₁ Ks₁) (semTabC R f₂ Ks₂) (sch.getD o []) =
      blocksOfC R (ω.candFam A B f₁ f₂) (Ks.getD o 0) := by
  funext α α' t t'
  have h := hs.2 o (f₁ (finProdFinEquiv.symm α').1) (f₁ (finProdFinEquiv.symm α).1)
    (f₂ (finProdFinEquiv.symm α').2) (f₂ (finProdFinEquiv.symm α).2) (hf₁ _) (hf₂ _) t t'
  simp only [linePairC, t.2, t'.2, and_self, dite_true, Fin.eta] at h
  simp only [blocksOfC, candFam]
  rw [h]
  simp only [candBlocks, candValue]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [blkAt_semTabC f₁ Ks₁ _ _ _ _ _ (finProdFinEquiv.symm α).1.2 (finProdFinEquiv.symm α').1.2,
    blkAt_semTabC f₂ Ks₂ _ _ _ _ _ (finProdFinEquiv.symm α).2.2 (finProdFinEquiv.symm α').2.2]
  simp only [linePairC, dite_eq_left (And.intro t.2 t'.2)]

/-- **The candidate program prints the blocks of the candidates at the keys on columns of the node**, on the word
map, for a scheme splitting the keys and families of right-linear members with tables at non-empty key lists. -/
theorem candProgram_semTabC (A B : List (Fin V.pieces)) {n₁ n₂ : ℕ}
    (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (ω.w A)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (ω.w B)) (R.Reg × Unit) L.K)
    (hf₁ : ∀ a, R.RightLinVec laws (f₁ a)) (hf₂ : ∀ b, R.RightLinVec laws (f₂ b))
    (Ks Ks₁ Ks₂) (hne₁ : Ks₁ ≠ []) (hne₂ : Ks₂ ≠ []) (sch : List (List Term))
    (hs : ω.SchemeSplitsC A B Ks Ks₁ Ks₂ sch) {N : ℕ} (hN : Ks.length = N) :
    (candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTabC R f₁ Ks₁, semTabC R f₂ Ks₂) =
      List.ofFn fun o : Fin N => encBlk (blocksOfC R (ω.candFam A B f₁ f₂) (Ks.getD o 0)) := by
  have hc := candProgram_correct (recPres L) (Fintype.card R.Reg) sch (semTabC R f₁ Ks₁) (semTabC R f₂ Ks₂)
  rw [hc]
  have hm₁ : memCount (K := (recPres L).K) (semTabC R f₁ Ks₁) = n₁ := memCount_semTabC f₁ Ks₁ hne₁
  have hm₂ : memCount (K := (recPres L).K) (semTabC R f₂ Ks₂) = n₂ := memCount_semTabC f₂ Ks₂ hne₂
  rw [hm₁, hm₂]
  apply List.ext_get (by rw [List.length_map, List.length_ofFn, hs.1, hN])
  intro o h1 h2
  have ho : o < sch.length := by simpa using h1
  have h := ω.candBlocks_eqC A B f₁ f₂ hf₁ hf₂ Ks Ks₁ Ks₂ sch hs o
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho, Option.getD_some] at h
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
  exact congrArg encBlk h

/-- **The vector blocks of the candidates of a splitting scheme** are read from the vector tables of the children,
on the word map. -/
theorem candVVal_eq (A B : List (Fin V.pieces)) {n₁ n₂ : ℕ}
    (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (ω.w A)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (ω.w B)) (R.Reg × Unit) L.K)
    (vops vops₁ vops₂) (vsch : List (List (VTerm L.K))) (hs : ω.VSchemeSplits A B vops vops₁ vops₂ vsch) (o : ℕ)
    (α : Fin (n₁ * n₂)) (t t' : ℕ) :
    candVVal n₂ (vTab R f₁ vops₁) (vTab R f₂ vops₂) (vsch.getD o []) α t t' =
      vlinePair R (ω.candFam A B f₁ f₂ α) (vops.getD o 0) t t' := by
  obtain ⟨ha, hb⟩ := finProdFinEquiv_symm_val α
  rw [hs.2 o]
  unfold candVVal
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  have h₁ := vAt_vTab f₁ vops₁ e.1.1 (α / n₂) e.1.2.1 e.1.2.2.1 (ha ▸ (finProdFinEquiv.symm α).1.isLt)
  have h₂ := vAt_vTab f₂ vops₂ e.1.2.2.2 (α % n₂) t t' (hb ▸ (finProdFinEquiv.symm α).2.isLt)
  rw [h₁, h₂]
  congr 4

end WordMap

/-! ## The corner family of a join over a representation -/

namespace ElemRep

open VerificationData (classThreeCycles classThreeCycles_classEven fixed_of_compressed_trace rightLinVec_sum selFam
  kerFam span_selFam testArr_mulVec_eq_zero_iff testMatrix testMatrix_mulVec_eq_zero_iff gam_eq rhs_eq isUnit_gam
  gtr_sel blocksOf_joinC vlinePair vlinePair_sum_smul semTabC_reindex isCornerFamily_reindex vTab_reindex
  get_cast_of_eq_map finProdFinEquiv_symm_val)
open VerShared (classAverageOp permOp opCoords blockAverageOp blockAverage_idem)

variable {A : PhaseAction V} {C : PhaseComp A} {ρ : ElemRep A} {G : List (Fin V.pieces) → Prop}

variable (ρ C) in
/-- **The compressed three-cycle equations** in the representation (Lemma 15.24; the kernels of `B^*WB - G` are
intersected): for coefficients `x` of candidates `c`, `c_i^* W (∑ x_j c_j) = c_i^* (∑ x_j c_j)` for the left and the
right action `W` of the state of every class three-cycle. -/
def NodeTests (U : List (Fin V.pieces)) {Cl : Type} [DecidableEq Cl] (cls : Fin U.length → Cl) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) (R.Reg × Unit) L.K) (x : Fin n → L.K) : Prop :=
  ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] U, S.ω = opCoords U (V.permOp U g) →
    ∀ i, R.adj (c i) * (ρ.rep U S.1 * ∑ j, x j • c j) = R.adj (c i) * ∑ j, x j • c j ∧
      R.adj (c i) * (ρ.repR U S.1 * ∑ j, x j • c j) = R.adj (c i) * ∑ j, x j • c j

/-- **The compressed tests are exact** (Section 15) in the representation, on a word of read pieces: on
combinations of candidates fixed by both actions of the unit state, the compressed three-cycle equations hold iff the
combination is fixed by the corner projection on columns. -/
theorem nodeTests_iff (hA : A.Laws) (hρ : ρ.Laws C G) (U : List (Fin V.pieces)) (hU : C.LiveWord U) {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (D : C.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) (R.Reg × Unit) L.K) (x : Fin n → L.K)
    (h1 : ∀ S₁ : C.NMor [] U, S₁.ω = opCoords U 1 → ρ.rep U S₁.1 * ∑ j, x j • c j = ∑ j, x j • c j)
    (h1R : ∀ S₁ : C.NMor [] U, S₁.ω = opCoords U 1 → ρ.repR U S₁.1 * ∑ j, x j • c j = ∑ j, x j • c j) :
    ρ.NodeTests C U cls c x ↔ ρ.cor U D.1 * ∑ j, x j • c j = ∑ j, x j • c j := by
  have hfix := corner_fixed_iff hA hρ U hU cls hcls D hD (∑ j, x j • c j) h1 h1R
  constructor
  · intro ht
    refine hfix.mpr fun g hg S hS => ⟨?_, ?_⟩
    · refine fixed_of_compressed_trace (laws := laws) (ρ.rep U S.1) c x ?_ fun i => (ht g hg S hS i).1
      rw [R.adj_mul, Matrix.mul_assoc,
        adj_rep_mul_self hA hρ hU cls hcls (classThreeCycles_classEven cls hg) S hS h1]
    · refine fixed_of_compressed_trace (laws := laws) (ρ.repR U S.1) c x ?_ fun i => (ht g hg S hS i).2
      rw [R.adj_mul, Matrix.mul_assoc,
        adj_repR_mul_self hρ hU cls hcls (classThreeCycles_classEven cls hg) S hS h1R]
  · intro hv g hg S hS i
    obtain ⟨e1, e2⟩ := hfix.mp hv g hg S hS
    exact ⟨by rw [e1], by rw [e2]⟩

/-- **The candidates of a join are fixed by both actions of the unit state** in the representation (they are fixed by
the corner projection of the joined corner state, whose fibre operator is fixed by the unit on both sides), on a word
of read pieces. -/
theorem node_unit_fix (hA : A.Laws) (hρ : ρ.Laws C G) (A₁ B₁ : List (Fin V.pieces)) (hU : C.LiveWord (A₁ ++ B₁))
    {Cl : Type} [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl) (y : C.NMor [] (A₁ ++ B₁))
    (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      ρ.cor (A₁ ++ B₁) y.1 * ρ.wm.chainOn A₁ B₁ X₁ X₂ = ρ.wm.chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ f ∈ F₁, R.RightLinVec laws f ∧ 𝔇₁ * f = f)
    (hF₂ : ∀ f ∈ F₂, R.RightLinVec laws f ∧ 𝔇₂ * f = f) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁))) (R.Reg × Unit) L.K)
    (hc : ∀ j, ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, c j = ρ.wm.chainOn A₁ B₁ f₁ f₂) (x : Fin n → L.K) :
    (∀ S₁ : C.NMor [] (A₁ ++ B₁), S₁.ω = opCoords (A₁ ++ B₁) 1 →
      ρ.rep (A₁ ++ B₁) S₁.1 * ∑ j, x j • c j = ∑ j, x j • c j) ∧
    ∀ S₁ : C.NMor [] (A₁ ++ B₁), S₁.ω = opCoords (A₁ ++ B₁) 1 →
      ρ.repR (A₁ ++ B₁) S₁.1 * ∑ j, x j • c j = ∑ j, x j • c j := by
  have hQ : ρ.cor (A₁ ++ B₁) y.1 * ∑ j, x j • c j = ∑ j, x j • c j := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨f₁, h₁, f₂, h₂, e⟩ := hc j
    rw [Matrix.mul_smul, e, hjoin f₁ f₂ (hF₁ f₁ h₁).1 (hF₂ f₂ h₂).1, (hF₁ f₁ h₁).2, (hF₂ f₂ h₂).2]
  exact ⟨fun S₁ hS₁ => rep_mul_fix_cor hA hρ hU hS₁ hy (blockAverage_idem A₁ B₁ cls) hQ,
    fun S₁ hS₁ => repR_mul_fix_cor hA hρ hU hS₁ hy (Matrix.mul_one _) hQ⟩

/-- **The family of a join** in the representation (Lemma 15.24; the kernels are intersected, giving an independent
column matrix `K` of solutions), on a word of read pieces: through a state `y` of `A₁ ++ B₁` with the block-group
average as fibre operator acting on chain composites as `𝔇₁ ⋆ 𝔇₂`, for candidates `c_j = f₁ ⋆ f₂` from families of the
halves, spanning all such chain composites, and coefficient vectors `K_k` that solve the compressed tests and span all
their solutions, the combinations `g_k = ∑ K_{kj} c_j` are right-linear, fixed by the corner `𝔇`, and span `𝔇 RL`. -/
theorem node_family (hA : A.Laws) (hρ : ρ.Laws C G) (A₁ B₁ : List (Fin V.pieces)) (hU : C.LiveWord (A₁ ++ B₁))
    {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      ρ.cor (A₁ ++ B₁) y.1 * ρ.wm.chainOn A₁ B₁ X₁ X₂ = ρ.wm.chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ f ∈ F₁, R.RightLinVec laws f ∧ 𝔇₁ * f = f)
    (hF₂ : ∀ f ∈ F₂, R.RightLinVec laws f ∧ 𝔇₂ * f = f)
    (hF₁s : ∀ X, R.RightLinVec laws X → 𝔇₁ * X ∈ Submodule.span L.K F₁)
    (hF₂s : ∀ X, R.RightLinVec laws X → 𝔇₂ * X ∈ Submodule.span L.K F₂) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁))) (R.Reg × Unit) L.K)
    (hc : ∀ j, ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, c j = ρ.wm.chainOn A₁ B₁ f₁ f₂)
    (hcs : ∀ f₁ ∈ F₁, ∀ f₂ ∈ F₂, ρ.wm.chainOn A₁ B₁ f₁ f₂ ∈ Submodule.span L.K (Set.range c))
    {m : ℕ} (K : Fin m → Fin n → L.K) (hKsol : ∀ k, ρ.NodeTests C (A₁ ++ B₁) cls c (K k))
    (hKspan : ∀ x, ρ.NodeTests C (A₁ ++ B₁) cls c x → x ∈ Submodule.span L.K (Set.range K)) :
    (∀ k, R.RightLinVec laws (∑ j, K k j • c j) ∧
      ρ.cor (A₁ ++ B₁) D.1 * ∑ j, K k j • c j = ∑ j, K k j • c j) ∧
    ∀ X, R.RightLinVec laws X →
      ρ.cor (A₁ ++ B₁) D.1 * X ∈ Submodule.span L.K (Set.range fun k => ∑ j, K k j • c j) := by
  have hcRL : ∀ j, R.RightLinVec laws (c j) := fun j => by
    obtain ⟨f₁, h₁, f₂, h₂, e⟩ := hc j
    rw [e]
    exact ρ.wm.rightLinVec_chainOn A₁ B₁ (hF₁ f₁ h₁).1 (hF₂ f₂ h₂).1
  have h1 := node_unit_fix hA hρ A₁ B₁ hU cls y hy 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁ hF₂ c hc
  have hiff := fun x => nodeTests_iff hA hρ (A₁ ++ B₁) hU cls hcls D hD c x (h1 x).1 (h1 x).2
  refine ⟨fun k => ⟨rightLinVec_sum _ _ _ fun j _ => hcRL j, (hiff (K k)).mp (hKsol k)⟩, fun X hX => ?_⟩
  set Y := ρ.cor (A₁ ++ B₁) D.1 * X
  have hYRL : R.RightLinVec laws Y := rightLinVec_cor_nmor hA hρ D hX
  have hQY : ρ.cor (A₁ ++ B₁) y.1 * Y = Y := by
    simp only [Y]
    rw [← Matrix.mul_assoc, cor_mul_cor hA hρ (wordProd_corner_block A₁ B₁ hU cls hcls D hD y hy).2
      (wordProd_corner_block A₁ B₁ hU cls hcls D hD y hy).1]
  have hYc : Y ∈ Submodule.span L.K (Set.range c) := by
    rw [← hQY]
    refine (Submodule.span_le.mpr ?_) (ρ.wm.tensor_span_join A₁ B₁ _ 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁s hF₂s Y hYRL)
    rintro _ ⟨f₁, h₁, f₂, h₂, rfl⟩
    exact hcs f₁ h₁ f₂ h₂
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp hYc
  have hDY : ρ.cor (A₁ ++ B₁) D.1 * Y = Y := by
    simp only [Y]
    rw [← Matrix.mul_assoc, cor_corner_idem hA hρ hU cls hcls D hD]
  have ht : ρ.NodeTests C (A₁ ++ B₁) cls c x := (hiff x).mpr (by rw [hx]; exact hDY)
  have hmem := Submodule.mem_map_of_mem (f := Fintype.linearCombination L.K c) (hKspan x ht)
  rw [Submodule.map_span, ← Set.range_comp, Fintype.linearCombination_apply] at hmem
  change Y ∈ _
  rw [← hx]
  convert hmem using 3
  funext k
  simp [Fintype.linearCombination_apply]

/-- **The compressed tests by a list of test operators** in the representation: when the list contains the left and
the right actions of the states of the class three-cycles and consists of such actions and of identities, the tests
of `NodeTests` are those of the list. -/
theorem nodeTests_iff_list (U : List (Fin V.pieces)) {Cl : Type} [DecidableEq Cl] (cls : Fin U.length → Cl)
    {n r : ℕ} (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) (R.Reg × Unit) L.K)
    (W : Fin r → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) L.K)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] U, S.ω = opCoords U (V.permOp U g) →
      (∃ q, ρ.rep U S.1 = W q) ∧ ∃ q, ρ.repR U S.1 = W q)
    (hW2 : ∀ q, W q = 1 ∨ ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] U, S.ω = opCoords U (V.permOp U g) ∧
      (ρ.rep U S.1 = W q ∨ ρ.repR U S.1 = W q)) (x : Fin n → L.K) :
    ρ.NodeTests C U cls c x ↔ testMatrix R c W *ᵥ x = 0 := by
  rw [testMatrix_mulVec_eq_zero_iff]
  constructor
  · intro h q i
    rcases hW2 q with e | ⟨g, hg, S, hS, e | e⟩
    · rw [e, Matrix.one_mul]
    · rw [← e]
      exact (h g hg S hS i).1
    · rw [← e]
      exact (h g hg S hS i).2
  · intro h g hg S hS i
    obtain ⟨⟨q, e⟩, ⟨q', e'⟩⟩ := hW1 g hg S hS
    refine ⟨?_, ?_⟩
    · rw [e]
      exact h q i
    · rw [e']
      exact h q' i

/-- **The projected candidates** in the representation (Lemma 15.24; the projection of `B` onto the common fixed space
is `BK(K^*GK)^{-1}K^*G`): at a node `A₁ ++ B₁` of a word of read pieces with candidates `c_j` (chain composites of the
families of the halves spanning all of them) and the representations `W_q` of the states of the class three-cycles,
the projection `𝔇 c_α` of every candidate is the combination of the flagged candidates with the coefficients `coef α`
computed from the blocks of the Gram and of the tests; the flagged projected candidates form a corner family of the
node. -/
theorem join_projected (hA : A.Laws) (hρ : ρ.Laws C G) (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      ρ.cor (A₁ ++ B₁) y.1 * ρ.wm.chainOn A₁ B₁ X₁ X₂ = ρ.wm.chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ f ∈ F₁, R.RightLinVec laws f ∧ 𝔇₁ * f = f)
    (hF₂ : ∀ f ∈ F₂, R.RightLinVec laws f ∧ 𝔇₂ * f = f)
    (hF₁s : ∀ X, R.RightLinVec laws X → 𝔇₁ * X ∈ Submodule.span L.K F₁)
    (hF₂s : ∀ X, R.RightLinVec laws X → 𝔇₂ * X ∈ Submodule.span L.K F₂) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁))) (R.Reg × Unit) L.K)
    (hc : ∀ j, ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, c j = ρ.wm.chainOn A₁ B₁ f₁ f₂)
    (hcs : ∀ f₁ ∈ F₁, ∀ f₂ ∈ F₂, ρ.wm.chainOn A₁ B₁ f₁ f₂ ∈ Submodule.span L.K (Set.range c)) {q : ℕ}
    (W : Fin q → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁)))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁))) L.K)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) →
        (∃ r, ρ.rep (A₁ ++ B₁) S.1 = W r) ∧ ∃ r, ρ.repR (A₁ ++ B₁) S.1 = W r)
    (hW2 : ∀ r, W r = 1 ∨ ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧
        (ρ.rep (A₁ ++ B₁) S.1 = W r ∨ ρ.repR (A₁ ++ B₁) S.1 = W r)) :
    (∀ α, ρ.cor (A₁ ++ B₁) D.1 * c α =
      ∑ j, coef R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α j • selFam c j) ∧
    IsCornerFamily laws (ρ.cor (A₁ ++ B₁) D.1) (fun s => ρ.cor (A₁ ++ B₁) D.1 *
      c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s)) := by
  have hcRL : ∀ j, R.RightLinVec laws (c j) := fun j => by
    obtain ⟨f₁, h₁, f₂, h₂, e⟩ := hc j
    rw [e]
    exact ρ.wm.rightLinVec_chainOn A₁ B₁ (hF₁ f₁ h₁).1 (hF₂ f₂ h₂).1
  have hadj : R.adj (ρ.cor (A₁ ++ B₁) D.1) = ρ.cor (A₁ ++ B₁) D.1 := cor_corner_adj hA hρ cls hcls D hD
  have hidem : ρ.cor (A₁ ++ B₁) D.1 * ρ.cor (A₁ ++ B₁) D.1 = ρ.cor (A₁ ++ B₁) D.1 :=
    cor_corner_idem hA hρ hU cls hcls D hD
  -- the kernel family of the flagged candidates
  have hnode := node_family hA hρ A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁ hF₂ hF₁s hF₂s (selFam c)
    (fun j => hc _) (fun f₁ h₁ f₂ h₂ => by rw [span_selFam (laws := laws) c]; exact hcs f₁ h₁ f₂ h₂)
    (kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)))
    (fun k => (nodeTests_iff_list (A₁ ++ B₁) cls (selFam c) W hW1 hW2 _).mpr
      ((testMatrix_mulVec_eq_zero_iff (selFam c) W _).mpr ((testArr_mulVec_eq_zero_iff c W _).mp
        (testArr_mulVec_kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) k))))
    (fun x hx => mem_span_kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) x
      ((testArr_mulVec_eq_zero_iff c W x).mpr ((testMatrix_mulVec_eq_zero_iff (selFam c) W x).mp
        ((nodeTests_iff_list (A₁ ++ B₁) cls (selFam c) W hW1 hW2 x).mp hx))))
  obtain ⟨hgfix, hgspan⟩ := hnode
  -- the projection of each candidate
  have hproj : ∀ α, ρ.cor (A₁ ++ B₁) D.1 * c α =
      ∑ j, coef R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α j • selFam c j := by
    intro α
    have hsolve : gam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) *ᵥ
        lam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α =
          rhs R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α := by
      simp only [lam]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_gam (laws := laws) c W), Matrix.one_mulVec]
    have hp := eq_proj_of_gram laws (ρ.cor (A₁ ++ B₁) D.1) hadj (kerFam c W) (fun k => (hgfix k).2) (c α)
      (hgspan _ (hcRL α)) (lam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α) (fun i => by
        have := congrFun hsolve i
        rw [gam_eq] at this
        rw [← rhs_eq c W α i, ← this]
        rfl)
    rw [← hp]
    simp only [kerFam, coef, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  refine ⟨hproj, ⟨fun s => ⟨rightLinVec_cor_nmor hA hρ D (hcRL _), by rw [← Matrix.mul_assoc, hidem]⟩, ?_⟩⟩
  -- spanning
  have hgram : hgram R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) =
      gramMat R (fun α => ρ.cor (A₁ ++ B₁) D.1 * c α) := by
    ext α β
    simp only [JoinCore.hgram, gramMat, Matrix.of_apply, hproj, trForm_sum_sum, gtr_sel]
  intro X hX
  have hspan := span_flagSel laws (fun α => ρ.cor (A₁ ++ B₁) D.1 * c α) _ hgram
  change ρ.cor (A₁ ++ B₁) D.1 * X ∈ Submodule.span L.K (Set.range fun s =>
    (fun α => ρ.cor (A₁ ++ B₁) D.1 * c α)
      ((flagSel (JoinCore.hgram R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)))).get s))
  rw [hspan]
  refine (Submodule.span_le.mpr ?_) (hgspan X hX)
  rintro _ ⟨k, rfl⟩
  change kerFam c W k ∈ _
  rw [show kerFam c W k = ρ.cor (A₁ ++ B₁) D.1 * kerFam c W k from ((hgfix k).2).symm]
  simp only [kerFam, Matrix.mul_sum, Matrix.mul_smul]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- **The step of the fold at a join prints the tables, at keys on columns, of the family of projected candidates**
in the representation (Lemma 15.24): the halves `A₁`, `B₁` carry corner families `f₁`, `f₂` of `𝔇₁`,
`𝔇₂` with their tables at the key lists `Ks₁`, `Ks₂` (non-empty); the node, a word of read pieces, is read through `y`
acting on chain composites as `𝔇₁ ⋆ 𝔇₂`; the scheme splits the keys `Ks` of the node, numbered by `Fin N`; the test
keys are the matrices `W`, the representations of exactly the class three-cycles, and the Gram key is `1`. Then the
step prints the tables at `Ks` of the flagged projected candidates `𝔇 (f₁ a ⋆ f₂ b)`, a corner family of the node. -/
theorem joinTables_semTabC (hA : A.Laws) (hρ : ρ.Laws C G) (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      ρ.cor (A₁ ++ B₁) y.1 * ρ.wm.chainOn A₁ B₁ X₁ X₂ = ρ.wm.chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    {n₁ n₂ : ℕ} (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) (R.Reg × Unit) L.K)
    (hf₁ : IsCornerFamily laws 𝔇₁ f₁) (hf₂ : IsCornerFamily laws 𝔇₂ f₂)
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁)))))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁))))
    (hne₁ : Ks₁ ≠ []) (hne₂ : Ks₂ ≠ []) (sch : List (List Term)) (hs : ρ.wm.SchemeSplitsC A₁ B₁ Ks Ks₁ Ks₂ sch)
    {N : ℕ} (hN : Ks.length = N) (tests : List (Fin N)) (gram : Fin N) (hgram : Ks.getD gram 0 = mkey R 1)
    (W : Fin tests.length → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁)))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁))) L.K)
    (hWk : ∀ q, Ks.getD (tests.get q) 0 = mkey R (W q))
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) →
        (∃ q, ρ.rep (A₁ ++ B₁) S.1 = W q) ∧ ∃ q, ρ.repR (A₁ ++ B₁) S.1 = W q)
    (hW2 : ∀ q, W q = 1 ∨ ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧
        (ρ.rep (A₁ ++ B₁) S.1 = W q ∨ ρ.repR (A₁ ++ B₁) S.1 = W q)) :
    let c := ρ.wm.candFam A₁ B₁ f₁ f₂
    let f := fun s => ρ.cor (A₁ ++ B₁) D.1 * c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s)
    joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
        (semTabC R f₁ Ks₁) (semTabC R f₂ Ks₂) = semTabC R f Ks ∧
      IsCornerFamily laws (ρ.cor (A₁ ++ B₁) D.1) f := by
  intro c f
  have hcRL₁ : ∀ a, R.RightLinVec laws (f₁ a) := fun a => (hf₁.1 a).1
  have hcRL₂ : ∀ b, R.RightLinVec laws (f₂ b) := fun b => (hf₂.1 b).1
  obtain ⟨hproj, hfam⟩ := join_projected hA hρ A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin (Set.range f₁)
    (Set.range f₂) (by rintro _ ⟨a, rfl⟩; exact hf₁.1 a) (by rintro _ ⟨b, rfl⟩; exact hf₂.1 b) hf₁.2 hf₂.2 c
    (fun α => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
    (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      refine Submodule.subset_span ⟨finProdFinEquiv (a, b), ?_⟩
      simp [c, WordMap.candFam])
    W hW1 hW2
  refine ⟨?_, hfam⟩
  let Bs : Fin N → Blocks L.K (Fintype.card R.Reg) (n₁ * n₂) := fun o => blocksOfC R c (Ks.getD o 0)
  have hct := ρ.wm.candProgram_semTabC A₁ B₁ f₁ f₂ hcRL₁ hcRL₂ Ks Ks₁ Ks₂ hne₁ hne₂ sch hs hN
  have hBg : Bs gram = blocksOf R c 1 := by
    show blocksOfC R c (Ks.getD gram 0) = blocksOf R c 1
    rw [hgram, blocksOfC_mkey]
  have hT : testsOf (recPres L) (Fintype.card R.Reg) Bs tests = fun r => blocksOf R c (W r) := by
    funext r
    show blocksOfC R c (Ks.getD (tests.get r) 0) = blocksOf R c (W r)
    rw [hWk, blocksOfC_mkey]
  have hΓ : IsUnit (gam R.conj (Bs gram) (testsOf (recPres L) (Fintype.card R.Reg) Bs tests)).det := by
    rw [hBg, hT]
    exact isUnit_gam (laws := laws) c W
  have hcore := coreProgram_correct (recPres L) R.conj (Fintype.card R.Reg) Bs tests gram hΓ
  rw [hBg, hT] at hcore
  have hj : joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
      (semTabC R f₁ Ks₁) (semTabC R f₂ Ks₂) =
      (coreProgram (recPres L) R.conj (Fintype.card R.Reg)).run
        (coreIn (recPres L) (Fintype.card R.Reg) Bs tests gram) := by
    simp only [joinTables]
    rw [hct]
  rw [hj, hcore]
  have hout : ∀ o : Fin N, outBlocks R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) (Bs o) =
      blocksOfC R f (Ks.getD o 0) := fun o =>
    (blocksOf_joinC c W (ρ.cor (A₁ ++ B₁) D.1) hproj (Ks.getD o 0)).symm
  simp only [hout]
  apply List.ext_get (by simp [semTabC, hN])
  intro o h1 h2
  have ho : o < Ks.length := by simpa [semTabC] using h2
  simp [semTabC, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho]

/-- **The values of a join, at keys acting on columns**, in the representation (Lemma 15.24): under
the hypotheses of `joinTables_semTabC` and a scheme splitting the vectors, the values of the join are the tables at
the keys and the vector tables of the family of projected candidates `f`, a corner family, and its labels are the
concatenated labels of the selected candidates. -/
theorem joinVal_specC (hA : A.Laws) (hρ : ρ.Laws C G) (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      ρ.cor (A₁ ++ B₁) y.1 * ρ.wm.chainOn A₁ B₁ X₁ X₂ = ρ.wm.chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    {n₁ n₂ : ℕ} (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) (R.Reg × Unit) L.K)
    (hf₁ : IsCornerFamily laws 𝔇₁ f₁) (hf₂ : IsCornerFamily laws 𝔇₂ f₂)
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁)))))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁))))
    (hne₁ : Ks₁ ≠ []) (hne₂ : Ks₂ ≠ []) (sch : List (List Term)) (hs : ρ.wm.SchemeSplitsC A₁ B₁ Ks Ks₁ Ks₂ sch)
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁))) (R.Reg × Unit) L.K))
    (vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × Unit) L.K))
    (vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) (R.Reg × Unit) L.K))
    (vsch : List (List (VTerm L.K))) (hvs : ρ.wm.VSchemeSplits A₁ B₁ vops vops₁ vops₂ vsch)
    {N : ℕ} (hN : Ks.length = N) (tests : List (Fin N)) (gram : Fin N) (hgram : Ks.getD gram 0 = mkey R 1)
    (W : Fin tests.length → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁)))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁))) L.K)
    (hWk : ∀ q, Ks.getD (tests.get q) 0 = mkey R (W q))
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) →
        (∃ q, ρ.rep (A₁ ++ B₁) S.1 = W q) ∧ ∃ q, ρ.repR (A₁ ++ B₁) S.1 = W q)
    (hW2 : ∀ q, W q = 1 ∨ ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧
        (ρ.rep (A₁ ++ B₁) S.1 = W q ∨ ρ.repR (A₁ ++ B₁) S.1 = W q))
    (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) :
    let c := ρ.wm.candFam A₁ B₁ f₁ f₂
    let sel := sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))
    let f := fun s => ρ.cor (A₁ ++ B₁) D.1 * c (sel.get s)
    let ci := ((candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTabC R f₁ Ks₁, semTabC R f₂ Ks₂),
      (tests.map Fin.val, gram.val))
    joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
        (semTabC R f₁ Ks₁) (semTabC R f₂ Ks₂) = semTabC R f Ks ∧
      IsCornerFamily laws (ρ.cor (A₁ ++ B₁) D.1) f ∧
      nodeVTab R.conj (Fintype.card R.Reg) (memCount (semTabC R f₂ Ks₂)) (vTab R f₁ vops₁) (vTab R f₂ vops₂) vsch
        ((s1Program (recPres L) (Fintype.card R.Reg)).run ci) ((c2Program (recPres L) R.conj (Fintype.card R.Reg)).run ci) =
        vTab R f vops ∧
      nodeLabels (memCount (semTabC R f₂ Ks₂)) ℓ₁ ℓ₂ ((s2Program (recPres L) R.conj (Fintype.card R.Reg)).run ci) =
        sel.map fun α : Fin (n₁ * n₂) => ℓ₁.getD (α.val / n₂) [] ++ ℓ₂.getD (α.val % n₂) [] := by
  intro c sel f ci
  have hT := joinTables_semTabC hA hρ A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin f₁ f₂ hf₁ hf₂ Ks Ks₁ Ks₂ hne₁ hne₂
    sch hs hN tests gram hgram W hWk hW1 hW2
  dsimp only at hT
  have hcRL₁ : ∀ a, R.RightLinVec laws (f₁ a) := fun a => (hf₁.1 a).1
  have hcRL₂ : ∀ b, R.RightLinVec laws (f₂ b) := fun b => (hf₂.1 b).1
  obtain ⟨hproj, -⟩ := join_projected hA hρ A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin (Set.range f₁)
    (Set.range f₂) (by rintro _ ⟨a, rfl⟩; exact hf₁.1 a) (by rintro _ ⟨b, rfl⟩; exact hf₂.1 b) hf₁.2 hf₂.2 c
    (fun α => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
    (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      refine Submodule.subset_span ⟨finProdFinEquiv (a, b), ?_⟩
      simp [c, WordMap.candFam])
    W hW1 hW2
  -- the candidate tables and the input of the core
  let Bs : Fin N → Blocks L.K (Fintype.card R.Reg) (n₁ * n₂) := fun o => blocksOfC R c (Ks.getD o 0)
  have hct := ρ.wm.candProgram_semTabC A₁ B₁ f₁ f₂ hcRL₁ hcRL₂ Ks Ks₁ Ks₂ hne₁ hne₂ sch hs hN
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
    change _ = vlinePair R (ρ.cor (A₁ ++ B₁) D.1 * c (sel.get σ)) (vops.getD o 0) t t'
    rw [hproj, vlinePair_sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show vsch[o] = vsch.getD o [] by simp [List.getD_eq_getElem?_getD, ho],
      ρ.wm.candVVal_eq A₁ B₁ f₁ f₂ vops vops₁ vops₂ vsch hvs o]
  · rw [show ci = coreIn (recPres L) (Fintype.card R.Reg) Bs tests gram from hci, hs2, hm₂]
    simp only [nodeLabels, List.map_map]
    rfl

/-- **The projected candidate of a join is the projected ambient vector of the concatenated labels** in the
representation (Section 15): the corner of the node absorbs the juxtaposed corners `x₁`, `x₂` of the halves. -/
theorem corner_candFam_labels (hA : A.Laws) (hρ : ρ.Laws C G) (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ a b, cls a = cls b → (A₁ ++ B₁).get a = (A₁ ++ B₁).get b)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (x₁ : A.St A₁) (x₂ : A.St B₁)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      ρ.cor (A₁ ++ B₁) y.1 * ρ.wm.chainOn A₁ B₁ X₁ X₂ = ρ.wm.chainOn A₁ B₁ (ρ.cor A₁ x₁ * X₁) (ρ.cor B₁ x₂ * X₂))
    (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) (hℓ₁ : ∀ ℓ ∈ ℓ₁, ℓ.length = (ρ.wm.w A₁).length)
    (α : Fin (ℓ₁.length * ℓ₂.length)) :
    ρ.cor (A₁ ++ B₁) D.1 * ρ.wm.candFam A₁ B₁ (ρ.labelFamily A₁ x₁ ℓ₁) (ρ.labelFamily B₁ x₂ ℓ₂) α =
      ρ.cor (A₁ ++ B₁) D.1 *
        ambVec laws (ρ.wm.w (A₁ ++ B₁)) (ℓ₁.getD (α.val / ℓ₂.length) [] ++ ℓ₂.getD (α.val % ℓ₂.length) []) := by
  obtain ⟨ha, hb⟩ := finProdFinEquiv_symm_val α
  have hga : ℓ₁.getD (α.val / ℓ₂.length) [] = ℓ₁.get (finProdFinEquiv.symm α).1 := by
    rw [← ha, List.getD_eq_getElem _ _ (finProdFinEquiv.symm α).1.isLt]
    rfl
  have hgb : ℓ₂.getD (α.val % ℓ₂.length) [] = ℓ₂.get (finProdFinEquiv.symm α).2 := by
    rw [← hb, List.getD_eq_getElem _ _ (finProdFinEquiv.symm α).2.isLt]
    rfl
  rw [hga, hgb]
  change _ * ρ.wm.chainOn A₁ B₁ (ρ.cor A₁ x₁ * ambVec laws (ρ.wm.w A₁) (ℓ₁.get _))
    (ρ.cor B₁ x₂ * ambVec laws (ρ.wm.w B₁) (ℓ₂.get _)) = _
  rw [← hjoin _ _ (rightLinVec_ambVec laws _ _) (rightLinVec_ambVec laws _ _), ← Matrix.mul_assoc,
    cor_mul_cor_right hA hρ (wordProd_corner_block A₁ B₁ hU cls hcls D hD y hy).2
      (wordProd_corner_block A₁ B₁ hU cls hcls D hD y hy).1,
    ρ.wm.chainOn_ambVec A₁ B₁ _ _ (hℓ₁ _ (List.get_mem _ _))]

/-- **The values of a join at keys acting on columns, over a representation** (Section 15): with the
corner families of the labels `ℓ₁`, `ℓ₂` cut by the representations of `x₁`, `x₂` on the halves, joined through a state
`y` of the block-group average, on a word of read pieces, the values of the join are the tables at the keys, the
vector tables and the labels of the family of projected ambient vectors of the node, a corner family; its labels are
the concatenated labels of the selected candidates. The family is linearly independent (the selected candidates are
the flagged columns of their trace Gram, Lemma 15.24), each of its members is a projected candidate, and each of its
labels is a label of the left half followed by one of the right half. -/
theorem joinNode_evalC (hA : A.Laws) (hρ : ρ.Laws C G) (A₁ B₁ : List (Fin V.pieces)) {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ a b, cls a = cls b → (A₁ ++ B₁).get a = (A₁ ++ B₁).get b) (hU : C.LiveWord (A₁ ++ B₁))
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (x₁ : A.St A₁) (x₂ : A.St B₁)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      ρ.cor (A₁ ++ B₁) y.1 * ρ.wm.chainOn A₁ B₁ X₁ X₂ = ρ.wm.chainOn A₁ B₁ (ρ.cor A₁ x₁ * X₁) (ρ.cor B₁ x₂ * X₂))
    (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) (hℓ₁ : ∀ ℓ ∈ ℓ₁, ℓ.length = (ρ.wm.w A₁).length)
    (hℓ₂ : ∀ ℓ ∈ ℓ₂, ℓ.length = (ρ.wm.w B₁).length)
    (hf₁ : IsCornerFamily laws (ρ.cor A₁ x₁) (ρ.labelFamily A₁ x₁ ℓ₁))
    (hf₂ : IsCornerFamily laws (ρ.cor B₁ x₂) (ρ.labelFamily B₁ x₂ ℓ₂))
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁)))))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁))))
    (hne₁ : Ks₁ ≠ []) (hne₂ : Ks₂ ≠ []) (sch : List (List Term))
    (hs : ρ.wm.SchemeSplitsC A₁ B₁ Ks Ks₁ Ks₂ sch)
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁))) (R.Reg × Unit) L.K))
    (vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A₁)) (R.Reg × Unit) L.K))
    (vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w B₁)) (R.Reg × Unit) L.K))
    (vsch : List (List (VTerm L.K))) (hvs : ρ.wm.VSchemeSplits A₁ B₁ vops vops₁ vops₂ vsch)
    {N : ℕ} (hN : Ks.length = N) (tests : List (Fin N)) (gram : Fin N) (hgram : Ks.getD gram 0 = mkey R 1)
    (W : Fin tests.length → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁)))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (A₁ ++ B₁))) L.K)
    (hWk : ∀ q, Ks.getD (tests.get q) 0 = mkey R (W q))
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) →
        (∃ q, ρ.rep (A₁ ++ B₁) S.1 = W q) ∧ ∃ q, ρ.repR (A₁ ++ B₁) S.1 = W q)
    (hW2 : ∀ q, W q = 1 ∨ ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧
        (ρ.rep (A₁ ++ B₁) S.1 = W q ∨ ρ.repR (A₁ ++ B₁) S.1 = W q))
    (labs : List (List (ℕ × ℕ)))
    (hlabs : labs = nodeLabels (memCount (semTabC R (ρ.labelFamily B₁ x₂ ℓ₂) Ks₂)) ℓ₁ ℓ₂
      ((s2Program (recPres L) R.conj (Fintype.card R.Reg)).run
        ((candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTabC R (ρ.labelFamily A₁ x₁ ℓ₁) Ks₁,
          semTabC R (ρ.labelFamily B₁ x₂ ℓ₂) Ks₂), (tests.map Fin.val, gram.val)))) :
    let f₁ := ρ.labelFamily A₁ x₁ ℓ₁
    let f₂ := ρ.labelFamily B₁ x₂ ℓ₂
    let ci := ((candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTabC R f₁ Ks₁, semTabC R f₂ Ks₂),
      (tests.map Fin.val, gram.val))
    (∀ ℓ ∈ labs, ℓ.length = (ρ.wm.w (A₁ ++ B₁)).length) ∧
      IsCornerFamily laws (ρ.cor (A₁ ++ B₁) D.1) (ρ.labelFamily (A₁ ++ B₁) D.1 labs) ∧
      joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
          (semTabC R f₁ Ks₁) (semTabC R f₂ Ks₂) = semTabC R (ρ.labelFamily (A₁ ++ B₁) D.1 labs) Ks ∧
      nodeVTab R.conj (Fintype.card R.Reg) (memCount (semTabC R f₂ Ks₂)) (vTab R f₁ vops₁) (vTab R f₂ vops₂) vsch
          ((s1Program (recPres L) (Fintype.card R.Reg)).run ci) ((c2Program (recPres L) R.conj (Fintype.card R.Reg)).run ci) =
        vTab R (ρ.labelFamily (A₁ ++ B₁) D.1 labs) vops ∧
      LinearIndependent L.K (ρ.labelFamily (A₁ ++ B₁) D.1 labs) ∧
      (∀ k, ∃ α, ρ.labelFamily (A₁ ++ B₁) D.1 labs k = ρ.cor (A₁ ++ B₁) D.1 * ρ.wm.candFam A₁ B₁ f₁ f₂ α) ∧
      ∀ ℓ ∈ labs, ∃ a ∈ ℓ₁, ∃ b ∈ ℓ₂, ℓ = a ++ b := by
  intro f₁ f₂ ci
  have h := joinVal_specC hA hρ A₁ B₁ hU cls hcls D hD y hy (ρ.cor A₁ x₁) (ρ.cor B₁ x₂) hjoin f₁ f₂ hf₁ hf₂
    Ks Ks₁ Ks₂ hne₁ hne₂ sch hs vops vops₁ vops₂ vsch hvs hN tests gram hgram W hWk hW1 hW2 ℓ₁ ℓ₂
  have hT := h.1
  have hfam := h.2.1
  have hVT := h.2.2.1
  have hlab : labs = (sel₂ R.conj (blocksOf R (ρ.wm.candFam A₁ B₁ f₁ f₂) 1)
      (fun r => blocksOf R (ρ.wm.candFam A₁ B₁ f₁ f₂) (W r))).map
      fun α : Fin (ℓ₁.length * ℓ₂.length) => ℓ₁.getD (α.val / ℓ₂.length) [] ++ ℓ₂.getD (α.val % ℓ₂.length) [] :=
    hlabs.trans h.2.2.2
  have hlen : (sel₂ R.conj (blocksOf R (ρ.wm.candFam A₁ B₁ f₁ f₂) 1)
      (fun r => blocksOf R (ρ.wm.candFam A₁ B₁ f₁ f₂) (W r))).length = labs.length := by
    rw [hlab, List.length_map]
  have hfg : ∀ k, ρ.labelFamily (A₁ ++ B₁) D.1 labs (Fin.cast hlen k) =
      ρ.cor (A₁ ++ B₁) D.1 * ρ.wm.candFam A₁ B₁ f₁ f₂
        ((sel₂ R.conj (blocksOf R (ρ.wm.candFam A₁ B₁ f₁ f₂) 1)
          (fun r => blocksOf R (ρ.wm.candFam A₁ B₁ f₁ f₂) (W r))).get k) := by
    intro k
    rw [corner_candFam_labels hA hρ A₁ B₁ hU cls hcls D hD y hy x₁ x₂ hjoin ℓ₁ ℓ₂ hℓ₁]
    change ρ.cor (A₁ ++ B₁) D.1 * ambVec laws (ρ.wm.w (A₁ ++ B₁)) (labs.get (Fin.cast hlen k)) = _
    rw [get_cast_of_eq_map hlab hlen k]
  have c2 := isCornerFamily_reindex hlen _ _ _ hfg hfam
  have c3 := (semTabC_reindex hlen _ _ hfg Ks).symm
  have c4 := (vTab_reindex hlen _ _ hfg vops).symm
  -- the selected projected candidates are linearly independent (the flagged columns of their trace Gram)
  have hli : LinearIndependent L.K (fun s => ρ.cor (A₁ ++ B₁) D.1 *
      ρ.wm.candFam A₁ B₁ f₁ f₂ ((sel₂ R.conj (blocksOf R (ρ.wm.candFam A₁ B₁ f₁ f₂) 1)
        (fun r => blocksOf R (ρ.wm.candFam A₁ B₁ f₁ f₂) (W r))).get s)) := by
    obtain ⟨hproj, -⟩ := join_projected hA hρ A₁ B₁ hU cls hcls D hD y hy
      (ρ.cor A₁ x₁) (ρ.cor B₁ x₂) hjoin (Set.range f₁) (Set.range f₂)
      (by rintro _ ⟨a, rfl⟩; exact hf₁.1 a) (by rintro _ ⟨b, rfl⟩; exact hf₂.1 b) hf₁.2 hf₂.2
      (ρ.wm.candFam A₁ B₁ f₁ f₂) (fun α => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
      (by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        refine Submodule.subset_span ⟨finProdFinEquiv (a, b), ?_⟩
        simp [WordMap.candFam])
      W hW1 hW2
    have hgram : JoinCore.hgram R.conj (blocksOf R (ρ.wm.candFam A₁ B₁ f₁ f₂) 1)
        (fun r => blocksOf R (ρ.wm.candFam A₁ B₁ f₁ f₂) (W r)) =
        gramMat R (fun α => ρ.cor (A₁ ++ B₁) D.1 * ρ.wm.candFam A₁ B₁ f₁ f₂ α) := by
      ext α β
      simp only [JoinCore.hgram, gramMat, Matrix.of_apply, hproj, trForm_sum_sum, gtr_sel]
    exact linearIndependent_flagSel _ _ hgram
  have c5 : LinearIndependent L.K (ρ.labelFamily (A₁ ++ B₁) D.1 labs) := by
    have e : ρ.labelFamily (A₁ ++ B₁) D.1 labs =
        (fun k => ρ.labelFamily (A₁ ++ B₁) D.1 labs (Fin.cast hlen k)) ∘ Fin.cast hlen.symm := by
      funext k
      simp [Function.comp]
    rw [e]
    refine LinearIndependent.comp ?_ _ (Fin.cast_injective _)
    simp only [hfg]
    exact hli
  have c6 : ∀ k, ∃ α, ρ.labelFamily (A₁ ++ B₁) D.1 labs k =
      ρ.cor (A₁ ++ B₁) D.1 * ρ.wm.candFam A₁ B₁ f₁ f₂ α := by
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
  rw [List.length_append, ρ.wm.w_append, List.length_append, hℓ₁ a ha, hℓ₂ b hb]

end ElemRep

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
