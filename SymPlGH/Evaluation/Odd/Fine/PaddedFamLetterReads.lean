module

public import SymPlGH.Evaluation.Odd.Fine.PaddedFamRule
public import SymPlGH.Evaluation.Odd.Fine.ExtPadding

/-!
# The padding at a shore with the projection letters reads the descent of the cut of a carrier map (Lemma 15.16)

Lemma 15.16 (the construction of the lift: the projection `P_B` of one letter acting on the probe in
the middle; the padding: the free presentations of the cut probe through the padded words), on the words of shores
on one wire with the letters of the actual orthogonal projections (Lemma 15.16).

For shores on one wire and the padding of the probe letter of a shore in the words with the projection letters
(`Shores.extPadding`):

* `Shores.extPadding_readsL`, `Shores.extPadding_readsR`: **the presentations of the probe letter read the descent of
  the cut of a carrier map `Q` by `Q`**, when the cut commutes with the host passage (`wordPadding_readsL`,
  `wordPadding_readsR`).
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

/-- **The padding at a shore with the projection letters reads the descent of the cut of a carrier map by the map**
(the construction of the lift in Lemma 15.16, one letter): for a carrier map `Q` of the cut whose cut commutes
with the host
passage. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadding_readsL {Q : Matrix Y Y ℂ}
    (hQ : CodeFamily.Carrier.Hom P P Q) (hg : (Sh.sh s).S.X.HostComm (carrierCut R hV hp P pP ι hQ)) :
    (Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd).ReadsL
      (InducedCategory.homMk ((Sh.sh s).S.X.descend (carrierCut R hV hp P pP ι hQ)))
      (Coord.ofMat (X := ⟨Y⟩) (Y := ⟨Y⟩) Q) :=
  wordPadding_readsL R hV hp P pP ι (read := extRead act₀ Sh.read) (m := Sum.inl (.M s))
    (h := Sum.inl (.Md s)) (x := Sum.inl (.P s)) (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary
    (evMate (Sh.sh s).S.X.chiL) (evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF
    (Sh.sh s).S.M_supp (unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.extEA act₀ s).whiskerLeft_injective (Sh.extEA_evNorm act₀ s) e)
    (fun e => (Sh.extEA act₀ s).whiskerRight_md_injective (Sh.extEA_evNorm act₀ s) e) hQ
    (chiAdj_descend (Sh.sh s).S.X (Sh.sh s).S.he hg)

/-- **The right padding at a shore with the projection letters reads the descent of the cut of a carrier map by the
map.** -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadding_readsR {Q : Matrix Y Y ℂ}
    (hQ : CodeFamily.Carrier.Hom P P Q) (hg : (Sh.sh s).S.X.HostComm (carrierCut R hV hp P pP ι hQ)) :
    (Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd).ReadsR
      (InducedCategory.homMk ((Sh.sh s).S.X.descend (carrierCut R hV hp P pP ι hQ)))
      (Coord.ofMat (X := ⟨Y⟩) (Y := ⟨Y⟩) Q) :=
  wordPadding_readsR R hV hp P pP ι (read := extRead act₀ Sh.read) (m := Sum.inl (.M s))
    (h := Sum.inl (.Md s)) (x := Sum.inl (.P s)) (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary
    (evMate (Sh.sh s).S.X.chiL) (evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF
    (Sh.sh s).S.M_supp (unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.extEA act₀ s).whiskerLeft_injective (Sh.extEA_evNorm act₀ s) e)
    (fun e => (Sh.extEA act₀ s).whiskerRight_md_injective (Sh.extEA_evNorm act₀ s) e) hQ
    (evMateAdj_descend (Sh.sh s).S.X (Sh.sh s).S.he hsd hg)

end SymPlGH.Evaluation.Odd.Fine
