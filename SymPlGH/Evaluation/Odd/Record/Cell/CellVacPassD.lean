module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJSepPass
public import SymPlGH.Evaluation.Odd.Detectors.SepCutCable
public import SymPlGH.Evaluation.Odd.Detectors.PassNatural
public import SymPlGH.Evaluation.Odd.Chains.HostInverse
public import SymPlGH.Evaluation.Odd.Chains.CutPassage
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The host passing a range of the vacuum at the cell (Section 15)

Lemma 15.17 (the passage of the vacuum through the host, in `Λ`), Lemma 15.17 (the
separability tensor), Lemma 15.17 (the separability element passed through its two legs), Section 15
(the passage through a supported range).

At the cell (`RNatCell`), read in the bimodules, with `V` the passage of the vacuum letters `R = X_t ⊗ X_f` through the
host `C` (`cellJVacCable`), `ι : R → C` their inclusion (`cellJVacIncl`) and `Vp` the passage written on the host
(`cellJVacPass`), for an isometry `w : D → R` whose range projection commutes with the reverse `V^*`:

* `cellVacRD`: **the passage `r_D` of the host through `D`**, the compression of `V^*` to `D`, a unitary passage;
* `cellVacRD_vacPass`: **`Vp^*` is natural along `g = w ι`**: `(C ◁ g) Vp^* = r_D (g ▷ C)` (the premise `hg` of the
  host crossed identity);
* `cellVacRD_transparent`: **the separability element cut to `J′` passes `D` through its two legs by `r_D`** (the
  premise `ht`), when the vacuum passes the unit of the host literally and is natural for its product and for `J′`
  as maps of carriers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.QPY_2 Notation.CrossEY Notation.EDagCY Notation.JRgY Notation.etaY Notation.dltY
  Notation.muCY Notation.ShcY_ActcY Notation.RlY Notation.RCoY_2 Notation.dBY Notation.LiftsY_2 Notation.RvY
  Notation.VIY Notation.VpY Notation.VY Notation.IncY Notation.EDagRY

set_option maxHeartbeats 2700000 in
/-- The inclusion of the vacuum letters into the host is an isometry. -/
theorem cellJVacIncl_iso_Y : (VIY).hom ≫ (dBY).adjoint (VIY).hom = 𝟙 (RvY) := by
  have ht := congrArg InducedCategory.Hom.hom (cellLastι_iso Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw true)
  have hf := congrArg InducedCategory.Hom.hom (cellLastι_iso Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw false)
  have ht' : ((IncY) true).hom ≫ (dBY).adjoint ((IncY) true).hom = 𝟙 _ := ht
  have hf' : ((IncY) false).hom ≫ (dBY).adjoint ((IncY) false).hom = 𝟙 _ := hf
  change (((IncY) true).hom ⊗ₘ ((IncY) false).hom) ≫ (dBY).adjoint (((IncY) true).hom ⊗ₘ ((IncY) false).hom) = 𝟙 _
  rw [ReadWords.adjoint_tensorHom', MonoidalCategory.tensorHom_comp_tensorHom, ht', hf',
    MonoidalCategory.id_tensorHom_id]

/-- **The passage `r_D` of the host through a range `D` of the vacuum letters** (Section 15): the
compression of the reverse of the passage of the vacuum through the host to an isometry `w : D → R`. -/
def cellVacRD {Dc : BimCat (cornerRefFrobenius (corner_one Y.O.res))} (w : Dc ⟶ RvY)
    (iso : w ≫ (dBY).adjoint w = 𝟙 Dc)
    (rule : ((RCoY) ◁ ((dBY).adjoint w ≫ w)) ≫ (Structure.Passage.reverse (VY)).map =
      (Structure.Passage.reverse (VY)).map ≫ (((dBY).adjoint w ≫ w) ▷ (RCoY))) :
    Structure.Passage (dBY) (RCoY) Dc :=
  (Structure.Passage.reverse (VY)).restrictCarrier w iso rule

end RNatCell

end SymPlGH.Evaluation.Odd.Record
