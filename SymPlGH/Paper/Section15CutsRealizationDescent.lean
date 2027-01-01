module

public import SymPlGH.Paper.Section15CutsCalculusDescent
public import SymPlGH.Evaluation.Odd.Record.PhaseTablesAt

/-!
# Section 15.4, the matrices at a cut: the realization and the densities at a cut, by descent

The matrices at a cut `e` are the matrices at a finer member `a ≤ e` of the cut maps (`PhaseComp.toCut`). The same
holds for a realization of the phase data: its maps at `e` are the maps of the calculus at `e` whose cut by `a` it
realizes, read through the cut by `a`. The densities of a shaped input at `e` are read at `e` as the product
densities read at `a` once they are the actions of states of the calculus at `e` whose cuts by `a` are realized states
read as multiples of the product densities.

* `PhaseComp.Realization.toCut`: the realization at the cut `e`.
* `CutDensities`: for every input of a realization at `a`, states of the calculus at `e` acting as the tree density and
  the cap density at `e`, whose cuts by `a` are realized and read as multiples of the product densities of its pair.
* `PhaseComp.Realizes.toCut`: **the densities at the cut `e` are read as multiples of the product densities**, the
  multiple vanishing only with the density at `e`, through the realization at `e`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {S : VerShared R laws}
variable {A : PhaseAction S} {e : R.Reg → L.K} {C : PhaseComp A} {K : CutCalculus A e}

namespace PhaseComp.Realization

variable {P : PhaseRecipe R laws} (D : CutDescent C K) (Rl : C.Realization P)

/-- **The realization at the cut `e`**, by descent from a realization at a finer member: the maps of the calculus at
`e` whose cut by the member is realized, read through that cut. -/
def toCut : (PhaseComp.toCut C K D).Realization P where
  dom U W := K.maps U W ⊓ (Rl.dom U W).comap (ocutLin C.comp (A.nw U) (A.nw W))
  dom_le _ _ _ hf := hf.1
  omega' U W := (Rl.omega' U W).comp (ocutLin C.comp (A.nw U) (A.nw W))
  id_mem U := ⟨K.id_mem U, Submodule.mem_comap.mpr <| by
    show ocut R C.comp (ocut R e (A.projWord U)) ∈ Rl.dom U U
    rw [D.ocut_cut]; exact Rl.id_mem U⟩
  mul_mem a := ⟨K.mul_mem a, Submodule.mem_comap.mpr <| by
    show ocut R C.comp (ocut R e (A.mul a)) ∈ Rl.dom _ _
    rw [D.ocut_cut]; exact Rl.mul_mem a⟩
  unit_mem a := ⟨K.unit_mem a, Submodule.mem_comap.mpr <| by
    show ocut R C.comp (ocut R e (A.unit a)) ∈ Rl.dom _ _
    rw [D.ocut_cut]; exact Rl.unit_mem a⟩
  symm_mem a c := ⟨K.symm_mem a c, Submodule.mem_comap.mpr <| by
    show ocut R C.comp (ocut R e (A.symm a c)) ∈ Rl.dom _ _
    rw [D.ocut_cut]; exact Rl.symm_mem a c⟩
  comp_mem f g hf hg := ⟨K.comp_mem f g hf.1 hg.1, Submodule.mem_comap.mpr <| by
    show ocut R C.comp (ocomp laws g f) ∈ Rl.dom _ _
    rw [D.ocut_ocomp_member f g hg.1]; exact Rl.comp_mem _ _ hf.2 hg.2⟩
  tensor_mem f g hf hg := ⟨K.tensor_mem f g hf.1 hg.1, Submodule.mem_comap.mpr <| by
    show ocut R C.comp _ ∈ Rl.dom _ _
    rw [D.tensor f g hf.1 hg.1]; exact Rl.tensor_mem _ _ hf.2 hg.2⟩
  adj_mem f hf := ⟨K.adj_mem f hf.1, Submodule.mem_comap.mpr <| by
    show ocut R C.comp (oadj laws f) ∈ Rl.dom _ _
    rw [CutDescent.ocut_oadj_cut (C := C) (K := K) f hf.1]; exact Rl.adj_mem _ hf.2⟩
  omega'_comp f g hf hg := by
    change Rl.omega' _ _ (ocut R C.comp (ocomp laws g f)) =
      Rl.omega' _ _ (ocut R C.comp g) * Rl.omega' _ _ (ocut R C.comp f)
    rw [D.ocut_ocomp_member f g hg.1]; exact Rl.omega'_comp _ _ hf.2 hg.2
  omega'_id U hU := by
    change Rl.omega' U U (ocut R C.comp (ocut R e (A.projWord U))) = 1
    rw [D.ocut_cut]; exact Rl.omega'_id U hU
  omega'_tensor f g hf hg := by
    change Rl.omega' _ _ (ocut R C.comp _) = Evaluation.Odd.Overlap.siteKron (Rl.omega' _ _ (ocut R C.comp f))
      (Rl.omega' _ _ (ocut R C.comp g))
    rw [D.tensor f g hf.1 hg.1]; exact Rl.omega'_tensor _ _ hf.2 hg.2
  omega'_adj f hf := by
    change Rl.omega' _ _ (ocut R C.comp (oadj laws f)) =
      Evaluation.Odd.Overlap.siteAdj P.conj' (Rl.omega' _ _ (ocut R C.comp f))
    rw [CutDescent.ocut_oadj_cut (C := C) (K := K) f hf.1]; exact Rl.omega'_adj _ hf.2
  omega'_faithful f hf h0 :=
    D.cut_injective f hf.1 (Rl.omega'_faithful _ hf.2 h0)
  omega'_even f hf := Rl.omega'_even _ hf.2
  omega'_mul a ha := by
    change Rl.omega' _ _ (ocut R C.comp (ocut R e (A.mul a))) = _
    rw [D.ocut_cut]; exact Rl.omega'_mul a ha
  omega'_unit a ha := by
    change Rl.omega' _ _ (ocut R C.comp (ocut R e (A.unit a))) = _
    rw [D.ocut_cut]; exact Rl.omega'_unit a ha
  omega'_symm a c ha hc := by
    change Rl.omega' _ _ (ocut R C.comp (ocut R e (A.symm a c))) = _
    rw [D.ocut_cut]; exact Rl.omega'_symm a c ha hc

theorem toCut_omega' (U W : List (Fin S.pieces)) (f : R.OMap (A.nw U) (A.nw W)) :
    (toCut D Rl).omega' U W f = Rl.omega' U W (ocut R C.comp f) := rfl

theorem mem_toCut_dom {U W : List (Fin S.pieces)} {f : R.OMap (A.nw U) (A.nw W)} :
    f ∈ (toCut D Rl).dom U W ↔ f ∈ K.maps U W ∧ ocut R C.comp f ∈ Rl.dom U W := Iff.rfl

end PhaseComp.Realization

variable {P : PhaseRecipe R laws} {E : TreeEncoding P}

/-- **The densities at the cut `e` come from the calculus at `e`**: for every input of a realization `Rl` at the finer
member `C`, there are states of the calculus at `e` whose actions are the compressed tree density and cap density of
the input at `e`, whose cuts by the member are realized states read as multiples of the product densities of its
pair. -/
structure CutDensities (D : CutDescent C K) (Rl : C.Realizes P E) : Prop where
  tree : ∀ (x : ShapedInput R) (hx : Rl.inputs x),
    ∃ y ∈ K.maps [] (Rl.pieceWord x),
      A.act (Rl.pieceWord x) y = (PhaseComp.toCut C K D).stateDensity (Rl.pieceWord x)
        (ocast R rfl (Rl.pieceWord_base x (Rl.inputs_dom x hx)).symm (Evaluation.Odd.Record.termOf R laws x.tree x.treeLabels)) ∧
      ocut R C.comp y ∈ Rl.realization.dom [] (Rl.pieceWord x) ∧
      ∃ c : P.L'.K, Rl.realization.omega' [] (Rl.pieceWord x) (ocut R C.comp y) =
        c • gradedDensity P.conj' (Rl.pieceWord x) fun s =>
          listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.1 (wordIdxNats s)
  cap : ∀ (x : ShapedInput R) (hx : Rl.inputs x),
    ∃ y ∈ K.maps [] (Rl.pieceWord x),
      A.act (Rl.pieceWord x) y = (PhaseComp.toCut C K D).costateDensity (Rl.pieceWord x)
        (ocast R (Rl.pieceWord_base x (Rl.inputs_dom x hx)).symm rfl (Evaluation.Odd.Record.termOf R laws x.caps x.capLabels)) ∧
      ocut R C.comp y ∈ Rl.realization.dom [] (Rl.pieceWord x) ∧
      ∃ c : P.L'.K, Rl.realization.omega' [] (Rl.pieceWord x) (ocut R C.comp y) =
        c • gradedDensity P.conj' (Rl.pieceWord x) fun s =>
          listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.2 (wordIdxNats s)

namespace PhaseComp.Realizes

variable (D : CutDescent C K) (Rl : C.Realizes P E) (hD : CutDensities D Rl)

/-- **The realization of the phase data at the cut `e`**: the realization by descent, the pieces, sites, inputs and
programs of `Rl`, and the densities of every input at `e` read as multiples of the product densities, the multiple
vanishing only with the density at `e`. -/
def toCut : (PhaseComp.toCut C K D).Realizes P E where
  realization := PhaseComp.Realization.toCut D Rl.realization
  pieceWord := Rl.pieceWord
  pieceWord_base := Rl.pieceWord_base
  selAt := Rl.selAt
  selAt_slot := Rl.selAt_slot
  pieceWord_sel := Rl.pieceWord_sel
  siteOf := Rl.siteOf
  spin_eq := Rl.spin_eq
  spin_dead := Rl.spin_dead
  parity_eq := Rl.parity_eq
  pair_word := Rl.pair_word
  base_eq := Rl.base_eq
  site_letter := Rl.site_letter
  inputs := Rl.inputs
  inputs_dom := Rl.inputs_dom
  tree_spans x hx := by
    obtain ⟨y, hyK, hact, hyd, c, hc⟩ := hD.tree x hx
    refine ⟨y, ⟨hyK, hyd⟩, hact, c, fun hc0 => ?_, hc⟩
    have h0 : ocut R C.comp y = 0 := Rl.realization.omega'_faithful _ hyd (by rw [hc, hc0, zero_smul])
    rw [← hact, D.cut_injective y hyK h0, map_zero]
  cap_spans x hx := by
    obtain ⟨y, hyK, hact, hyd, c, hc⟩ := hD.cap x hx
    refine ⟨y, ⟨hyK, hyd⟩, hact, c, fun hc0 => ?_, hc⟩
    have h0 : ocut R C.comp y = 0 := Rl.realization.omega'_faithful _ hyd (by rw [hc, hc0, zero_smul])
    rw [← hact, D.cut_injective y hyK h0, map_zero]
  overlapProgram := Rl.overlapProgram
  overlapProgram_run := Rl.overlapProgram_run

theorem toCut_inputs : (PhaseComp.Realizes.toCut D Rl hD).inputs = Rl.inputs := rfl

end PhaseComp.Realizes

end SymPlGH.Paper.Section15Steps
