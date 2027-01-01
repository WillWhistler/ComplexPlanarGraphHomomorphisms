module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeB2
public import SymPlGH.Evaluation.Odd.Chains.RealizeCutRange
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realized probes of the cell lie in the cuts of their words (Lemmas 15.16 and 15.17)

Lemma 15.16 (each probe is realized in `Wᵛ W Wᵛ W` through the wire cut by the position of
the slot of its own code), Lemma 15.17 (the probe is the two-sided cut algebra).

* `ShoreSide.sideRealize_cutRange`: the realization of the probe of a side is fixed by the cut of its letters `Y`
  by the position of the side, for a unitary `v`;
* `ChainData.inlHom_pairCut`: such a fixed map stays fixed on the words with more letters;
* `RNatCell.probeIncl_cutPair_false`, `probeIncl_cutPair_true`: **the realized inclusions of the left and the mirror
  probe at the cell are fixed by `cutPair` of their positions** (the right position `z^R_{r₀}` and the left position
  `z^L_{l₀}`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.ShoreSide

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (σ : ShoreSide F e pt q) (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)
  (pN : CPass O.res V σ.N) (hi : O.sort i = e σ.s) (hcpi : σ.HcPi O hV hp i pD pA pW pWv pN hi)
  {Y : BimCat (cornerRefFrobenius hV)} (v : (carrierData O.res σ.W hV hp pW).letter ⟶ Y)

/-- **The realization of the probe of a side is fixed by the cut of its letters `Y` by the position** (Section 15),
for a unitary `v`. -/
theorem sideRealize_cutRange (hv : v ≫ BimCat.adj v = 𝟙 _) (hv' : BimCat.adj v ≫ v = 𝟙 _) :
    σ.sideRealize O hV hp i pD pA pW pWv pN hi hcpi v ≫
        ((BimCat.dualObj Y ◁ unitLeft (BimCat.centralUnit (σ.pos O hV i) (σ.pos_central O hV i)) Y) ⊗ₘ
          (BimCat.dualObj Y ◁ unitLeft (BimCat.centralUnit (σ.pos O hV i) (σ.pos_central O hV i)) Y)) =
      σ.sideRealize O hV hp i pD pA pW pWv pN hi hcpi v := by
  have h := Chains.BimCat.ShorePackages.realize_cutRange _ (σ.hostZeta O hV hp pD pA) (σ.unitB O hV hp pA)
    (σ.carryCut O hV hp i pD pA pW pWv pN hi hcpi v) (σ.carryCut_iso O hV hp i pD pA pW pWv pN hi hcpi v hv)
  rw [σ.carryCut_range O hV hp i pD pA pW pWv pN hi hcpi v hv'] at h
  exact h

end SymPlGH.Evaluation.Odd.ShoreSide

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors ReadWords

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {L Ξ : Type} {B : L → C} {B' : Ξ → C} {act₁ : ActualClass (dagger B d)} {D₁ : ChainData (dagger B d) act₁}
  (act' : ActualClass (dagger (Sum.elim B B') d))
  (hact : ∀ {u w : ReadWords.Words B} (f : u ⟶ w), f ∈ act₁.actual → inlHom (B' := B') f ∈ act'.actual)
  (finite' : ActualFiniteRays act')

/-- **A map into `(Wᵛ W)(Wᵛ W)` fixed by the cuts of its letters `W` is fixed by them on the words with more
letters.** -/
theorem inlHom_pairCut {X : ReadWords.Words B} (r : X ⟶ (D₁.Wd ⊗ D₁.W) ⊗ (D₁.Wd ⊗ D₁.W))
    (pos : 𝟙_ (ReadWords.Words B) ⟶ 𝟙_ (ReadWords.Words B))
    (hr : r ≫ ((D₁.Wd ◁ unitLeft pos D₁.W) ⊗ₘ (D₁.Wd ◁ unitLeft pos D₁.W)) = r) :
    inlHom (B' := B') r ≫ (((D₁.inl act' hact finite').Wd ◁ unitLeft (inlHom (B' := B') pos)
        (D₁.inl act' hact finite').W) ⊗ₘ ((D₁.inl act' hact finite').Wd ◁ unitLeft (inlHom (B' := B') pos)
        (D₁.inl act' hact finite').W)) = inlHom (B' := B') r := by
  have h := congrArg (inlHom (B' := B')) hr
  rw [inlHom_comp, inlHom_tensorHom'] at h
  erw [inlHom_whiskerLeft, inlHom_unitLeft] at h
  exact h

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.ExtCY_2 Notation.UReal

/-- **The realized inclusion of the left probe lies in the cut of its word by the right position of the cell.** -/
theorem probeIncl_cutPair_false :
    ((UReal) false).incl ≫ (ExtCY).cutPair ((UReal) false).pos = ((UReal) false).incl := by
  refine ChainData.UnitRealization.incl_cutPair _ _ _ rfl ?_
  refine ChainData.inlHom_pairCut _ (fun f hf => ReadWords.extAct_inl _ _ _ _ _ f hf) _ _ _ ?_
  apply InducedCategory.hom_ext
  simp only [InducedCategory.comp_hom, ReadWords.tensorHom_hom, ReadWords.whiskerLeft_hom]
  have h := ShoreSide.sideRealize_cutRange Y.M.leftSide Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (Y.M.outerFamily.slotAt Y.O.sort true Y.lastSlotR) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
    (Y.M.outerFamily.sort_slotAt true Y.lastSlotR)
    (Y.M.shore_hcpi Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _ (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) _) (𝟙 _) (adj_id_iso _) (adj_id_coiso _)
  exact h

/-- **The realized inclusion of the mirror probe lies in the cut of its word by the left position of the cell.** -/
theorem probeIncl_cutPair_true :
    ((UReal) true).incl ≫ (ExtCY).cutPair ((UReal) true).pos = ((UReal) true).incl := by
  refine ChainData.UnitRealization.incl_cutPair _ _ _ rfl ?_
  refine ChainData.inlHom_pairCut _ (fun f hf => ReadWords.extAct_inl _ _ _ _ _ f hf) _ _ _ ?_
  apply InducedCategory.hom_ext
  simp only [InducedCategory.comp_hom, ReadWords.tensorHom_hom, ReadWords.whiskerLeft_hom]
  have h := ShoreSide.sideRealize_cutRange Y.M.rightSide Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (Y.M.outerFamily.slotAt Y.O.sort false Y.lastSlotL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
    (Y.M.outerFamily.sort_slotAt false Y.lastSlotL)
    (Y.M.shore_hcpiR Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _ (cpass_whole Y.O.res Y.M.DR)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
      (cpass_whole Y.O.res Y.M.AR) _)
    (Y.M.srcWire Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.L1))
    (Y.M.srcWire_iso Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.L1))
    (Y.M.srcWire_coiso Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.L1))
  exact h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
