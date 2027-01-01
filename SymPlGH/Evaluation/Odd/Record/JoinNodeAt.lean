module

public import SymPlGH.Evaluation.Odd.Record.NodeKernelAt
public import SymPlGH.Evaluation.Odd.Record.JoinNode

@[expose] public section

attribute [local simp] Function.swap

/-!
# The family of a join at a member: projected candidates

The proof of Lemma 15.24, Section 15 (with $B$ having independent spanning columns of
$V$ and $G=B^*B$, the kernels of $B^*WB-G$ are intersected, giving an independent column matrix $K$ of
solutions; the projection of $B$ onto the common fixed space is $BK(K^*GK)^{-1}K^*G$; the independent columns
of this product are kept with their original ambient labels, and the retained vectors are projections of
individual ambient columns, by $P P_V=P$), Theorem 15.20 (every saved basis column is one ambient projected
coordinate).

At a member `C` of the phase calculation over an abstract action, at a node `A₁ ++ B₁` of a word of read pieces with
candidates `c_j` (chain composites of the families of the halves, spanning all of them) and the actions `W_q` of the
class three-cycles, the computation of `JoinCore` on the blocks of the candidates returns the blocks of the family
`f_s = 𝔇 c_{α_s}` of projected candidates: `𝔇 c_α` has the coefficients `coef α` over the flagged candidates, and the
flagged projected candidates form a corner family of the node (`PhaseComp.join_projected`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinAlg JoinCore
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (selFam kerFam span_selFam linearIndependent_selFam testArr_mulVec_eq_zero_iff
  testMatrix_mulVec_eq_zero_iff gam_eq rhs_eq isUnit_gam classThreeCycles)
open VerShared (classAverageOp permOp opCoords chainOn blockAverageOp rightLinVec_chainOn)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **The projected candidates** at a member (Lemma 15.24; the projection of `B` onto the
common fixed space is `BK(K^*GK)^{-1}K^*G`): at a node `A₁ ++ B₁` of a word of read pieces with candidates `c_j`
(chain composites of the families of the halves spanning all of them) and the actions `W_q` of the class three-cycles,
the projection `𝔇 c_α` of every candidate is the combination of the flagged candidates with the coefficients `coef α`
computed from the blocks of the Gram and of the tests; the flagged projected candidates form a corner family of the
node. -/
theorem join_projected (hA : A.Laws) (hAL : C.ActionLaws) (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    (F₁ : Set (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K))
    (F₂ : Set (Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K))
    (hF₁ : ∀ f ∈ F₁, R.RightLinVec laws f ∧ 𝔇₁ * f = f)
    (hF₂ : ∀ f ∈ F₂, R.RightLinVec laws f ∧ 𝔇₂ * f = f)
    (hF₁s : ∀ X, R.RightLinVec laws X → 𝔇₁ * X ∈ Submodule.span L.K F₁)
    (hF₂s : ∀ X, R.RightLinVec laws X → 𝔇₂ * X ∈ Submodule.span L.K F₂) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K)
    (hc : ∀ j, ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, c j = chainOn A₁ B₁ f₁ f₂)
    (hcs : ∀ f₁ ∈ F₁, ∀ f₂ ∈ F₂, chainOn A₁ B₁ f₁ f₂ ∈ Submodule.span L.K (Set.range c)) {q : ℕ}
    (W : Fin q → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) L.K)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) → ∃ r, stateMat (A₁ ++ B₁) S = W r)
    (hW2 : ∀ r, ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧ stateMat (A₁ ++ B₁) S = W r) :
    (∀ α, stateMat (A₁ ++ B₁) D * c α =
      ∑ j, coef R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α j • selFam c j) ∧
    IsCornerFamily laws (stateMat (A₁ ++ B₁) D) (fun s => stateMat (A₁ ++ B₁) D *
      c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s)) := by
  have hcRL : ∀ j, R.RightLinVec laws (c j) := fun j => by
    obtain ⟨f₁, h₁, f₂, h₂, e⟩ := hc j
    rw [e]
    exact rightLinVec_chainOn A₁ B₁ (hF₁ f₁ h₁).1 (hF₂ f₂ h₂).1
  have hadj : R.adj (stateMat (A₁ ++ B₁) D) = stateMat (A₁ ++ B₁) D := stateMat_corner_adj hAL cls hcls D hD
  have hidem : stateMat (A₁ ++ B₁) D * stateMat (A₁ ++ B₁) D = stateMat (A₁ ++ B₁) D :=
    stateMat_corner_idem hAL hU cls hcls D hD
  -- the kernel family of the flagged candidates
  have hnode := node_family hA hAL A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin F₁ F₂ hF₁ hF₂ hF₁s hF₂s (selFam c)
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
  have hproj : ∀ α, stateMat (A₁ ++ B₁) D * c α =
      ∑ j, coef R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α j • selFam c j := by
    intro α
    have hsolve : gam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) *ᵥ
        lam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α =
          rhs R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α := by
      simp only [lam]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_gam (laws := laws) c W), Matrix.one_mulVec]
    have hp := eq_proj_of_gram laws (stateMat (A₁ ++ B₁) D) hadj (kerFam c W) (fun k => (hgfix k).2) (c α)
      (hgspan _ (hcRL α)) (lam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α) (fun i => by
        have := congrFun hsolve i
        rw [gam_eq] at this
        rw [← rhs_eq c W α i, ← this]
        rfl)
    rw [← hp]
    simp only [kerFam, coef, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  refine ⟨hproj, ⟨fun s => ⟨rightLinVec_stateMat_mul hA D (hcRL _), by rw [← Matrix.mul_assoc, hidem]⟩, ?_⟩⟩
  -- spanning
  have hgram : hgram R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) =
      gramMat R (fun α => stateMat (A₁ ++ B₁) D * c α) := by
    ext α β
    simp only [JoinCore.hgram, gramMat, Matrix.of_apply, hproj, trForm_sum_sum, VerificationData.gtr_sel]
  intro X hX
  have hspan := span_flagSel laws (fun α => stateMat (A₁ ++ B₁) D * c α) _ hgram
  change stateMat (A₁ ++ B₁) D * X ∈ Submodule.span L.K (Set.range fun s =>
    (fun α => stateMat (A₁ ++ B₁) D * c α)
      ((flagSel (JoinCore.hgram R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)))).get s))
  rw [hspan]
  refine (Submodule.span_le.mpr ?_) (hgspan X hX)
  rintro _ ⟨k, rfl⟩
  change kerFam c W k ∈ _
  rw [show kerFam c W k = stateMat (A₁ ++ B₁) D * kerFam c W k from ((hgfix k).2).symm]
  simp only [kerFam, Matrix.mul_sum, Matrix.mul_smul]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
