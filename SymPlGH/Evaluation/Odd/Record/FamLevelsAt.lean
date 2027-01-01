module

public import SymPlGH.Evaluation.Odd.Record.FoldAssemblyAt
public import SymPlGH.Evaluation.Odd.Record.HeightLevelsAt

/-!
# The families of the nodes of a tree of intervals at the members of a family, bounded at their levels

See Section 15.

As `PhaseFamily.foldTree_eval`, for a tree whose joins have keys of the level of their number of leaves
(`VerShared.FoldTree.KeysAt`) and whose leaves have families of level `1` and labels with bounded entries
(`VerShared.FoldTree.LeavesAt`): the family of the root is of the level of the number of leaves of the tree and
its labels have bounded entries (`PhaseFamily.foldTree_eval_bounded`). At a join the bound is that of the family of
projected candidates at the sum of the levels of its halves (`PhaseComp.famBounded_join_level`), the actions of the
class three-cycles being test keys of the join.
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

namespace PhaseFamily

open VerificationData (JVTree_eval_leaf JVTree_eval_node)
open VerShared (FoldTree)
open VerShared (classAverageOp opCoords clsL clsR clsL_refines clsR_refines)

variable {V : VerShared R laws} {A : PhaseAction V} {F : PhaseFamily A}

/-- **The family of the root of a valid tree is bounded at its number of leaves** (Section 15): as
`foldTree_eval`, when the keys of every join are keys of the level of its number of leaves and every leaf, on a word
read at its member, has at most one piece, a family bounded at level `1` and labels with entries at most `cr`; the
labels of the root then have entries at most `cr`, and the word has at most as many letters as the tree has
leaves. -/
theorem foldTree_eval_bounded (hA : A.Laws) (hF : F.Laws) (hAL : ∀ i, (F.F i).ActionLaws) (hlive : LivePropagates F)
    {Cl : Type} [Fintype Cl] [DecidableEq Cl] {Kf D₀ B₀ T dmax cr : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax)
    (hKf : Height.famConst L R D₀ B₀ T dmax ≤ Kf) (S : List (Fin V.pieces) → NodeVal L.K → Prop)
    (hleaf : ∀ (i : F.ι) (U : List (Fin V.pieces)) (x : NodeVal L.K), S U x → (F.F i).LiveWord U →
      ∀ (cls : Fin U.length → Cl) (D : (F.F i).NMor [] U), D.ω = opCoords U (V.classAverageOp U cls) →
        U.length ≤ 1 ∧ Height.FamBounded Kf 1 (PhaseComp.labelFamily U D x.2.2) ∧
          ∀ ℓ ∈ x.2.2, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr)
    {i : F.ι} {U : List (Fin V.pieces)} {cls : Fin U.length → Cl} {τ : V.FoldTree U}
    (hv : FoldValid F i U cls τ) (hkeys : τ.KeysAt D₀ B₀ T) (hleaves : τ.LeavesAt S)
    (hcls : ∀ a b, cls a = cls b → U.get a = U.get b) (hU : (F.F i).LiveWord U) (D : (F.F i).NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) :
    ∃ labs : List (List (ℕ × ℕ)),
      τ.toJV.eval (recPres L) R.conj (Fintype.card R.Reg) =
        (semTab R (PhaseComp.labelFamily U D labs) τ.ops,
          vTab R (PhaseComp.labelFamily U D labs) τ.vops, labs) ∧
      (∀ ℓ ∈ labs, ℓ.length = U.length) ∧
      IsNodeFamily laws (PhaseComp.stateMat U D) (PhaseComp.labelFamily U D labs) ∧
      LinearIndependent L.K (PhaseComp.labelFamily U D labs) ∧ U.length ≤ τ.leafCount ∧
      Height.FamBounded Kf τ.leafCount (PhaseComp.labelFamily U D labs) ∧
      ∀ ℓ ∈ labs, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr := by
  induction hv with
  | leaf i U cls x ops vops hne hlen hval =>
    obtain ⟨h1, h2, h3, h4⟩ := hval hU D hD
    obtain ⟨hU1, hfb, hent⟩ := hleaf i U x hleaves hU cls D hD
    refine ⟨x.2.2, ?_, hlen, h1, h4, hU1, hfb, hent⟩
    rw [FoldTree.toJV_leaf, JVTree_eval_leaf]
    exact Prod.ext h2 (Prod.ext h3 rfl)
  | node i j cls l r ops vops sch vsch tests gram htr hl hr hne hs hvs hgram hW1 hW2 ihl ihr =>
    rename_i A₁ B₁
    obtain ⟨hkN, hkl, hkr⟩ := (FoldTree.keysAt_node l r ops vops sch vsch _ _).mp hkeys
    obtain ⟨hll, hlr⟩ := (FoldTree.leavesAt_node S l r ops vops sch vsch _ _).mp hleaves
    have hA₁ : (F.F i).LiveWord A₁ := PhaseComp.LiveWord.left hU
    have hB₁ : (F.F j).LiveWord B₁ := fun p hp => hlive i A₁ j htr p (PhaseComp.LiveWord.right hU p hp)
    obtain ⟨D₁, hD₁⟩ := PhaseComp.cornerFacts (C := F.F i) A₁ Cl (clsL A₁ B₁ cls)
      (clsL_refines A₁ B₁ cls hcls) hA₁
    obtain ⟨D₂, hD₂⟩ := PhaseComp.cornerFacts (C := F.F j) B₁ Cl (clsR A₁ B₁ cls)
      (clsR_refines A₁ B₁ cls hcls) hB₁
    obtain ⟨ℓ₁, hl_eq, hlen₁, hf₁, -, hσ₁, hb₁, he₁⟩ := ihl hkl hll (clsL_refines A₁ B₁ cls hcls) hA₁ D₁ hD₁
    obtain ⟨ℓ₂, hr_eq, hlen₂, hf₂, -, hσ₂, hb₂, he₂⟩ := ihr hkr hlr (clsR_refines A₁ B₁ cls hcls) hB₁ D₂ hD₂
    have key := joinNode_evalN hA hF hAL i j A₁ B₁ htr cls hcls hU hB₁ D hD D₁ hD₁ D₂ hD₂ ℓ₁ ℓ₂ hlen₁ hlen₂ hf₁ hf₂
      ops l.ops r.ops hl.ops_ne_nil hr.ops_ne_nil sch hs vops l.vops r.vops vsch hvs tests gram hgram (hW1 hU)
      (hW2 hU)
    obtain ⟨hlen, hfam, hT, hVT, hli, hrep, hcat⟩ := key _ rfl
    obtain ⟨y, hy, hjoin⟩ := juxt_corner_join hA hF hAL i j A₁ B₁ htr cls hcls hU hB₁ D₁ hD₁ D₂ hD₂
    have hσ : (A₁ ++ B₁).length ≤ l.leafCount + r.leafCount := by
      rw [List.length_append]
      omega
    have hfb := PhaseComp.famBounded_join_level (hAL i) A₁ B₁ hU (FoldTree.one_le_leafCount l)
      (FoldTree.one_le_leafCount r) hσ cls hcls D hD y hy _ _ hjoin _ _ hf₁ hf₂ hdmax hKf hb₁ hb₂
      (fun g hg S hS => by
        obtain ⟨q, hq⟩ := hW1 hU g hg S hS
        rw [hq]
        exact hkN _ (List.get_mem _ _)) _ hrep
    refine ⟨_, ?_, hlen, hfam, hli, hσ, hfb, ?_⟩
    · rw [FoldTree.toJV_node, JVTree_eval_node, hl_eq, hr_eq]
      rw [FoldTree.ops_node, FoldTree.vops_node]
      dsimp only [joinVal]
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · convert hT using 2
      · convert hVT using 2
    · intro ℓ hℓ p hp
      obtain ⟨a, ha, b, hb, rfl⟩ := hcat ℓ hℓ
      rcases List.mem_append.mp hp with hp | hp
      · exact he₁ a ha p hp
      · exact he₂ b hb p hp

end PhaseFamily

end SymPlGH.Evaluation.Odd.Record
