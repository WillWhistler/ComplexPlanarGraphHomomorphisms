module

public import SymPlGH.Paper.WireSystemRouteReplica
public import SymPlGH.Even.Direct.RetireOwner
public import SymPlGH.Even.Direct.IslandGramTree

/-!
# The laws of the base vectors at the wire system of the matrix of the datum

Lemma 14.13 provides a wire system with base vectors at the matrix of the datum itself
(`exists_routeWireSystem_of_finiteRawType`: the replay table of the route). These are its laws on the base vectors,
in the form in which the evaluation uses them:

* the readout on the dual of a displacement wire: at every colour `x` of the side, the diagonal block `P_xx` of the
  passage through the dual of the current of a base vector, applied to the base vector, is a nonzero constant times
  a listed readout of that side read at `x` (`RouteWireSystem.baseVector_readout`);
* the value of every closed tree of a side is a map of the system applied to a base vector: there are a vacuum of
  the bank of that side and a map from the dual of its current to the contour word of the tree, commuting with the
  passages of both colours, that sends the vacuum to the value (`RouteWireSystem.closedTree_baseVectorForm`);
* the Gram matrices of the closed trees of a side lie on finitely many lines
  (`RouteWireSystem.closedTree_gram_lines_finite`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.WireSystemRoute

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- **The readout on the dual of a displacement wire** (law (B2) of Lemma 14.13, at the matrix of the datum): for
every vacuum `ω` of the bank of the side `s` there are a listed readout `k` of that side on the dual of the current
of `ω` and a nonzero constant `c` such that, at every colour `x` of the side, the diagonal block `P_xx` of the
passage through that dual letter applied to the vacuum is `c` times the readout `k` read at `x`. -/
theorem RouteWireSystem.baseVector_readout (s : Bool) {ω : ℕ} (hω : ω ∈ (𝕋).vacua s) :
    ∃ k ∈ (𝕋).decoders s, ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
      ∀ x, x < (𝕋).q → ∀ a', a' < (𝕋).old.dim ((routeExtraction X).vacLetter ω) →
        ∑ a : Fin ((𝕋).old.dim ((routeExtraction X).vacLetter ω)),
            (𝕋).pass s ((routeExtraction X).vacLetter ω, true) x x a' a.val *
              (𝕋).old.coupon ω [] [((routeExtraction X).vacLetter ω, true)] [a.val] [] =
          c * (𝕋).old.coupon k [] [((routeExtraction X).vacLetter ω, true),
            ((if s then (𝕋).L.strandR else (𝕋).L.strandL), false)] [a', x] [] :=
  ⟨(routeExtraction X).vacDecoder ω, (routeExtraction X).decoderMem s ω hω,
    ((routeExtraction X).vacScale ω : (routeLetters X).K.K), Units.ne_zero _,
    fun x hx a' ha' => (routeExtraction X).vacuumFold s ω hω x hx a' ha'⟩

/-- **The value of a closed tree is a map of the system applied to a base vector** (laws (B4) and (B6) of
Lemma 14.13 in the form the evaluation uses, at the matrix of the datum): for every pure closed root tree `t` of a
side, well placed for the words `word`, whose decoder inputs are based at the source one, there are a vacuum `ω` of
the bank of that side and a map `J` from the dual of the current of `ω` to the contour word of the tree, commuting
with the passages of both colours, that sends the vacuum to the value of the tree. -/
theorem RouteWireSystem.closedTree_baseVectorForm (W : RouteWireSystem X) (word : ℕ → Word) (t : RootTree)
    (good : t.Good (𝕋) word)
    (inputsBased : ∀ g ∈ t.grafts, PathChain (𝕋).letterPath 1 (word g.input)) :
    ∃ ω ∈ (𝕋).vacua t.shore, ∃ J : List ℕ → List ℕ → (routeLetters X).K.K,
      (∀ s', IsNaturalMap (𝕋).old.dim (𝕋).q ((𝕋).pass s') [((routeExtraction X).vacLetter ω, true)]
        (t.portWord word) J) ∧
      ∀ y, Valid (𝕋).old.dim (t.portWord word) y →
        ∑ a : Fin ((𝕋).old.dim ((routeExtraction X).vacLetter ω)),
            (𝕋).old.coupon ω [] [((routeExtraction X).vacLetter ω, true)] [a.val] [] * J y [a.val] =
          t.state (𝕋) word y := by
  obtain ⟨ω, hω, range⟩ := W.islandCandidates t.shore word t rfl good
  have oldW : ∀ a ∈ t.portWord word, a.1 ∈ (𝕋).oldLetters := good.portWord_old (𝕋)
  have comp := (W.islands t.shore).completes ω hω (t.portWord word) oldW
    (W.oldWordCubes _ oldW (RootTree.portWord_based good inputsBased)) (t.state (𝕋) word)
    (RootTree.state_natural W.oldWordCubes good) range
  exact ⟨ω, hω, _, comp.2, fun y vy => comp.1 y vy⟩

/-- **The Gram matrices of the closed trees of a side lie on finitely many lines** (the second use of the laws
(B2) to (B6) of Lemma 14.13, at the matrix of the datum): the lines of the Gram matrices of the well placed pure
closed root trees of the side `s`, over all words, form a finite set. -/
theorem RouteWireSystem.closedTree_gram_lines_finite [DecidableEq (routeLetters X).K.K] (W : RouteWireSystem X)
    (s : Bool) :
    {ρ | ∃ (word : ℕ → Word) (t : RootTree), t.shore = s ∧ t.Good (𝕋) word ∧
      rayOf (t.gram (𝕋) word) = ρ}.Finite := by
  refine ((W.rayFamily s).finite.toFinset.finite_toSet.image counitRay).subset ?_
  rintro ρ ⟨word, t, rfl, good, rfl⟩
  rw [RootTree.rayOf_gram]
  refine ⟨_, ?_, rfl⟩
  rw [Finset.mem_coe]
  refine (W.rayFamily t.shore).graftsRay_mem word t.grafts fun g hg => ⟨good.decoders g hg, good.inputsOld g hg,
    fun l hl a ha => ?_⟩
  have cw := ((good.chains g hg).2 l hl).2.1
  unfold TreeAddrs.stripPart at ha
  split_ifs at ha
  · exact cw a ha
  · obtain ⟨b, hb, e⟩ := mem_dualWord_fst ha
    exact e ▸ cw b hb

end Route

end SymPlGH.Paper.WireSystemRoute
