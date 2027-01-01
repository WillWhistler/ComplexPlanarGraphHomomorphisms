module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomRealization
public import SymPlGH.Evaluation.Odd.Record.RealizationDataAt

/-!
# The data of an algebraic realization at the member of an atom

Lemma 15.24 (the phase data over the field `L′` chosen with the physical data, and one
realization in which the representative columns and the procedures for the spanning vectors are chosen), Lemma 15.16
(the members at the atoms).

At the member of an atom of the whole lifts, an injective embedding `j` of the field `L′` of phase data over the
complex embedding of the record field, intertwining the conjugations, whose image contains the fibre entries of the
diagrams of `Γ` read at the atom, gives the data of an algebraic realization of the member
(`WholeLifts.atomRealizationData`): the subcategory is the span of the diagrams, whose fibre entries lie in the image
of `j` because the fibre is linear over the complex embedding of the record field
(`WholeLifts.omega_genSpan_mem_range`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws} {S : VerShared R laws} {rd₀ : R.PieceReaders S.base} {Ch : W.LocalCharts rd₀}
  {c₀ : R.Reg → L.K}

/-- **The fibre entries of the span of the diagrams lie in a subring** containing the complex embedding of the record
field and the fibre entries of the diagrams read at the atom. -/
theorem omega_genSpan_mem_range {L' : ExactFieldPresentation} (j : L'.K →+* ℂ) (hW : W.Laws) (hsplit : W.Split)
    (e : W.Atom) (he : R.prod e.1 c₀ = e.1) (ρ : W.AtomReading Ch.ty S.spin S.parity e) (hρ : ρ.Laws)
    (Γ : GenData Ch) (hL : ∀ z, L.complexEmbedding z ∈ j.range)
    (halg : ∀ {U U' : List (Fin S.pieces)} (d : Diag Γ.gens U U') y x,
      (atomMember S Ch c₀ hW hsplit e he ρ hρ).omega U U' (cplx (d.phys e.1)) y x ∈ j.range)
    {U U' : List (Fin S.pieces)} {f : R.OMap (W.wword (U.map Ch.ty)) (W.wword (U'.map Ch.ty))}
    (hf : f ∈ genSpan Γ.gens e.1 U U') :
    ∀ y x, (atomMember S Ch c₀ hW hsplit e he ρ hρ).omega U U' (cplx f) y x ∈ j.range := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨d, rfl⟩ := hg
    exact halg d
  | zero =>
    intro y x
    erw [cplx_zero, map_zero]
    exact j.range.zero_mem
  | add g g' _ _ h h' =>
    intro y x
    erw [cplx_add, map_add, Matrix.add_apply]
    exact j.range.add_mem (h y x) (h' y x)
  | smul c g _ h =>
    intro y x
    erw [cplx_smul, map_smul, Matrix.smul_apply, smul_eq_mul]
    exact j.range.mul_mem (hL c) (h y x)

variable (S Ch c₀) in
/-- **The data of an algebraic realization at the member of an atom** (Section 15): an injective embedding `j` of
the field of phase data reading their embedding of the record field and their conjugation as those of the record
field and the complex conjugation, whose image contains the fibre entries of the diagrams of `Γ` read at the atom; the
subcategory is the span of these diagrams. -/
def atomRealizationData (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1)
    (ρ : W.AtomReading Ch.ty S.spin S.parity e) (hρ : ρ.Laws) (Γ : GenData Ch) (hΓ : Γ.gens.Laws)
    (P : PhaseRecipe R laws) (j : P.L'.K →+* ℂ) (hinj : Function.Injective j)
    (hι : ∀ z, j (P.ι z) = L.complexEmbedding z) (hconj : ∀ z, j (P.conj' z) = Star.star (j z))
    (halg : ∀ {U U' : List (Fin S.pieces)} (d : Diag Γ.gens U U') y x,
      (atomMember S Ch c₀ hW hsplit e he ρ hρ).omega U U' (cplx (d.phys e.1)) y x ∈ j.range) :
    (atomMember S Ch c₀ hW hsplit e he ρ hρ).RealizationData P where
  j := j
  j_injective := hinj
  j_ι := hι
  j_conj := hconj
  dom U U' := genSpan Γ.gens e.1 U U'
  dom_le U U' := genSpan_le_neutralAtSpan hW Γ hΓ e U U'
  id_mem U := phys_mem_genSpan e.1 (Diag.id (G := Γ.gens) U)
  mul_mem a := phys_mem_genSpan e.1 (Diag.mul (G := Γ.gens) a)
  unit_mem a := phys_mem_genSpan e.1 (Diag.unit (G := Γ.gens) a)
  symm_mem a c := phys_mem_genSpan e.1 (Diag.symm (G := Γ.gens) a c)
  comp_mem _ _ hf hg := genSpan_comp hg hf
  tensor_mem _ _ hf hg := genSpan_tensor hf hg
  adj_mem _ hf := genSpan_adj hf
  algebraic _ hf y x := RingHom.mem_range.mp
    (omega_genSpan_mem_range j hW hsplit e he ρ hρ Γ (fun z => ⟨P.ι z, hι z⟩) halg hf y x)

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
