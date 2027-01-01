module

public import SymPlGH.Evaluation.Odd.Fine.PaddedFamRule
public import SymPlGH.Evaluation.Odd.Fine.PresentCutTwo
public import SymPlGH.Evaluation.Odd.Fine.PaddedCommute

/-!
# The padding at a shore with the projection letters reads the maps of two cut letters (Lemma 15.16)

Lemma 15.16 (the construction of the lift: the projection induced by `P_B` on the word in `P`;
the padding: the free presentations of the cut probe through the padded words), on the words of shores on one wire
with the letters of the actual orthogonal projections (Lemma 15.16).

For shores on one wire and the padding of the probe letter of a shore in the words with the projection letters
(`Shores.extPadding`):

* `Shores.extPadding_tensor_readsL`, `Shores.extPadding_tensor_readsR`: **the presentations of `P ⊗ P` read the
  descent of a map `g` of the two cut letters by the matrix `Q`** that reads `g` in the two-fold presentations of the
  cut (`ReadsCut₂`, `ReadsCutRight₂`), when `g` commutes with the cabled host passage (`wordPadding_tensor_readsL`,
  `wordPadding_tensor_readsR`);
* `Shores.extPadding_presCommute`: the left and the right presentations of the padding commute
  (`wordPadding_presCommute`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains ReadWords Detectors

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

variable {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  (act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))))
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))} {τ : Type} (Sh : Shores act' τ)

variable {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (pP : CPass R V P) (s : τ)
  (ι : (Sh.sh s).S.X.DF.obj ⟶ FO R hV hp P pP) (iso : ι ≫ BimCat.adj ι = 𝟙 _)
  (range : BimCat.adj ι ≫ ι = unitLeft (Sh.sh s).S.G.p (FO R hV hp P pP))
  (pF : UnitCommutes (Sh.sh s).S.G.p (FO R hV hp P pP)) (hsd : (Sh.sh s).S.A.SnakeDual)

/-- **The padding of two letters at a shore with the projection letters reads the descent of a map of the two cut
letters by the map** (the construction of the lift in Lemma 15.16, in the padded coordinates of `P ⊗ P`): for a
map `g` of `D ⊗ D`
commuting with the cabled host passage and read as `Q` by the two-fold presentation of the cut. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadding_tensor_readsL
    {g : (Sh.sh s).S.X.DF.obj ⊗ (Sh.sh s).S.X.DF.obj ⟶ (Sh.sh s).S.X.DF.obj ⊗ (Sh.sh s).S.X.DF.obj}
    (hg : (Sh.sh s).S.X.HostComm₂ g) {Q : Matrix (Y × Y) (Y × Y) ℂ} (hQ : ReadsCut₂ R hV hp P pP ι g Q) :
    (PaddingPresentations.tensor (Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd)
      (Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd)).ReadsL
      (InducedCategory.homMk ((Sh.sh s).S.X.descend₂ ((Sh.sh s).S.X.letters₂ g)))
      (Coord.ofMat (X := ⟨Y⟩ ⊗ ⟨Y⟩) (Y := ⟨Y⟩ ⊗ ⟨Y⟩) Q) :=
  wordPadding_tensor_readsL R hV hp P pP ι (read := extRead act₀ Sh.read) (m := Sum.inl (.M s))
    (h := Sum.inl (.Md s)) (x := Sum.inl (.P s)) (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary
    (evMate (Sh.sh s).S.X.chiL) (evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF
    (Sh.sh s).S.M_supp (unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.extEA act₀ s).whiskerLeft_injective (Sh.extEA_evNorm act₀ s) e)
    (fun e => (Sh.extEA act₀ s).whiskerRight_md_injective (Sh.extEA_evNorm act₀ s) e) hQ
    (fun W => (Sh.sh s).S.X.padLeftMap₂_descend₂ (Sh.sh s).S.he hg W (Sh.sh s).S.A.Md)

/-- **The right padding of two letters at a shore with the projection letters reads the descent of a map of the two
cut letters by the map.** -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadding_tensor_readsR
    {g : (Sh.sh s).S.X.DF.obj ⊗ (Sh.sh s).S.X.DF.obj ⟶ (Sh.sh s).S.X.DF.obj ⊗ (Sh.sh s).S.X.DF.obj}
    (hg : (Sh.sh s).S.X.HostComm₂ g) {Q : Matrix (Y × Y) (Y × Y) ℂ}
    (hQ : ReadsCutRight₂ R hV hp P pP ι g Q) :
    (PaddingPresentations.tensor (Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd)
      (Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd)).ReadsR
      (InducedCategory.homMk ((Sh.sh s).S.X.descend₂ ((Sh.sh s).S.X.letters₂ g)))
      (Coord.ofMat (X := ⟨Y⟩ ⊗ ⟨Y⟩) (Y := ⟨Y⟩ ⊗ ⟨Y⟩) Q) :=
  wordPadding_tensor_readsR R hV hp P pP ι (read := extRead act₀ Sh.read) (m := Sum.inl (.M s))
    (h := Sum.inl (.Md s)) (x := Sum.inl (.P s)) (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary
    (evMate (Sh.sh s).S.X.chiL) (evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF
    (Sh.sh s).S.M_supp (unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.extEA act₀ s).whiskerLeft_injective (Sh.extEA_evNorm act₀ s) e)
    (fun e => (Sh.extEA act₀ s).whiskerRight_md_injective (Sh.extEA_evNorm act₀ s) e) hQ
    (fun W => (Sh.sh s).S.X.padRightMap₂_descend₂ (Sh.sh s).S.he hsd hg W)

/-- **The left and the right padded presentations of the probe letter of a shore with the projection letters
commute** (`PresCommute`; the padding of Lemma 15.16: the presentations iterate on `Pⁿ`). -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadding_presCommute :
    PaddingPresentations.PresCommute (Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd)
      (Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd) :=
  wordPadding_presCommute R hV hp P pP ι (read := extRead act₀ Sh.read) (m := Sum.inl (.M s))
    (h := Sum.inl (.Md s)) (x := Sum.inl (.P s)) (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary
    (evMate (Sh.sh s).S.X.chiL) (evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF
    (Sh.sh s).S.M_supp (unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.extEA act₀ s).whiskerLeft_injective (Sh.extEA_evNorm act₀ s) e)
    (fun e => (Sh.extEA act₀ s).whiskerRight_md_injective (Sh.extEA_evNorm act₀ s) e)

end SymPlGH.Evaluation.Odd.Fine
