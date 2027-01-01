module

public import SymPlGH.Paper.Section15CutsWholeCalculus
public import SymPlGH.Evaluation.Odd.Record.PhaseActionAtoms

/-!
# Section 15.4: the member at an atom below a cut reads the calculus at the cut

For an atom `a` of the scalars of the whole lifts below a scalar idempotent `e`, cutting by `a` carries the calculus at
`e` (`wholeCutCalculus`) into the neutral maps at `a`, the actual maps of the member at `a` (`atomMember`), and it
carries tensor products to tensor products, `a` acting alike on both sides of every word of whole types. So the member
at `a` descends to the cut `e` (`wholeCutDescent`, `PhaseComp.toCut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

section Descent

variable (hW : W.Laws) {e : R.Reg → L.K} (he : W.Scalar e) (hee : R.prod e e = e)
include hW he

/-- **The cut by a scalar idempotent is the tensor product of the cuts**, on two maps of the calculus. -/
theorem cutMaps_ocut_tensor {z : R.Reg → L.K} (hz : W.Scalar z) (hzz : R.prod z z = z) {U V U' V' : List W.T}
    {f : R.OMap (W.wword U) (W.wword V)} {g : R.OMap (W.wword U') (W.wword V')} (hf : f ∈ cutMaps W e U V)
    (hg : g ∈ cutMaps W e U' V') :
    ocut R z (otensor laws f g) = otensor laws (ocut R z f) (ocut R z g) := by
  have hn := cutMaps_neutral hW he hf
  have hng := cutMaps_neutral hW he hg
  rw [otensor_ocut_left laws hz.1, otensor_ocut_right_of_proj hW hz hn.1 (ocomp_projWord_of_neutral hW hn) _
    hng.1.1, ocut_ocut laws, hzz]

end Descent

section Member

variable (hW : W.Laws) (S : VerShared R laws) {rd₀ : R.PieceReaders S.base} (Ch : W.LocalCharts rd₀)
  (c₀ : R.Reg → L.K) {e : R.Reg → L.K} (he : W.Scalar e) (hee : R.prod e e = e) (hes : R.star e = e)
  (hsc : ∀ x, R.LetterCentral laws x → ∃ k : L.K, R.prod e x = k • e)
  (hec : R.prod e c₀ = e) (hsplit : W.Split) (a : W.Atom) (ha : R.prod a.1 c₀ = a.1)
  (ρ : W.AtomReading Ch.ty S.spin S.parity a) (hρ : ρ.Laws) (hae : R.prod a.1 e = a.1)

include hae hec in
/-- **The member at an atom below the cut descends to the cut.** -/
theorem wholeCutDescent :
    CutDescent (atomMember S Ch c₀ hW hsplit a ha ρ hρ) (wholeCutCalculus hW S Ch c₀ he hee hes hsc) where
  comp_le := hae
  e_central := he.1
  e_idem := hee
  e_star := hes
  e_corner := hec
  maps_to {U V} f hf := by
    have hn := cutMaps_neutral hW he hf
    exact ⟨neutralMap_ocut hW a.2.1 hn,
      (ocut_ocut laws a.1 a.1 f).trans (congrArg (fun z => ocut R z f) a.2.2.2.1)⟩
  tensor {U V U' V'} f g hf hg := by
    exact (ocut_ocast_eq _ _ _ _).trans (congrArg (ocast R _ _) (cutMaps_ocut_tensor hW he a.2.1 a.2.2.2.1 hf hg))

end Member

end SymPlGH.Paper.Section15Steps
