module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail
public import SymPlGH.Evaluation.Odd.Record.CentralIdem

/-!
# The atom of the reading

Lemma 15.17 (the component `e` with `α ≤ e`), Lemma 15.24.

The reading `ζ_α` is a character on the central elements, so it takes the values `0` and `1` on central idempotents.
Below a self-adjoint idempotent scalar `h` of the whole lifts with `ζ_α(h) = 1`, a self-adjoint idempotent scalar
below `h` reading the block, of least rank, is an atom of the scalar algebra: a smaller one, or the rest of it, would
read the block with a smaller rank (`WholeLifts.exists_atom_reads`). The slot automorphisms of the slot group permute
the atoms (`WholeLifts.slotAtom`), and the atom moved by `α_g` reads the block after `α_g⁻¹`
(`WholeLifts.slotAtom_reads`): it is the member of the top label `g` (Section 15).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The reading of a central idempotent is `0` or `1`** (`ζ_α` is a character on the central elements). -/
theorem reading_idem (laws : R.Laws) {z : R.Reg → L.K} (hz : R.IsCentral z) (hzz : R.prod z z = z) :
    ∑ i, R.reading i * z i = 0 ∨ ∑ i, R.reading i * z i = 1 := by
  have h2 := laws.reading_mul z z hz hz
  rw [hzz] at h2
  have h3 : (∑ i, R.reading i * z i) * ((∑ i, R.reading i * z i) - 1) = 0 := by
    rw [mul_sub, ← h2, mul_one, sub_self]
  rcases mul_eq_zero.1 h3 with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h)

namespace WholeLifts

variable {W : R.WholeLifts laws}

/-- **The difference of two scalars is a scalar.** -/
theorem scalar_sub {z z' : R.Reg → L.K} (hz : W.Scalar z) (hz' : W.Scalar z') : W.Scalar (z - z') := by
  have h := W.scalar_add hz (W.scalar_smul (-1) hz')
  rwa [neg_one_smul, ← sub_eq_add_neg] at h

/-- **The atom of the reading** (Lemma 15.17: the simple component containing the block of the reading): below
a self-adjoint idempotent scalar `h` with `ζ_α(h) = 1` lies an atom `e` of the scalar algebra with `ζ_α(e) = 1`. -/
theorem exists_atom_reads {h : R.Reg → L.K} (hh : W.Scalar h) (hhs : R.star h = h) (hhh : R.prod h h = h)
    (hread : ∑ i, R.reading i * h i = 1) :
    ∃ e : W.Atom, R.prod e.1 h = e.1 ∧ ∑ i, R.reading i * e.1 i = 1 := by
  classical
  have hex : ∃ n, ∃ f, W.Scalar f ∧ R.star f = f ∧ R.prod f f = f ∧ R.prod f h = f ∧
      ∑ i, R.reading i * f i = 1 ∧ lrank f = n :=
    ⟨_, h, hh, hhs, hhh, hhh, hread, rfl⟩
  obtain ⟨f, hf, hfs, hff, hfh, hfr, hfn⟩ := Nat.find_spec hex
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hfr
  refine ⟨⟨f, hf, hfs, hff, hf0, fun g hg hgs hgg hfg => ?_⟩, hfh, hfr⟩
  by_contra hcon
  simp only [not_or] at hcon
  have hfC : R.IsCentralIdem f := ⟨hf.1, hff⟩
  have hgf : R.prod g f = g := (R.prod_comm_of_central hf.1 g).symm.trans hfg
  have hgh : R.prod g h = g := by rw [← hgf, R.prod_assoc laws, hfh]
  -- the rest of `f` beside `g`
  have hdC : R.IsCentral (f - g) := R.isCentral_sub hf.1 hg.1
  have hdf : R.prod (f - g) f = f - g := by rw [R.prod_sub_left', hff, hgf]
  have hdd : R.prod (f - g) (f - g) = f - g := by
    rw [R.prod_sub_right', hdf, R.prod_sub_left', hfg, hgg, sub_self, sub_zero]
  have hdh : R.prod (f - g) h = f - g := by rw [R.prod_sub_left', hfh, hgh]
  have hds : R.star (f - g) = f - g := by
    rw [sub_eq_add_neg, ← neg_one_smul L.K g, PhaseMember.star_add, PhaseMember.star_smul, map_neg, map_one, hfs,
      hgs]
  have hsum : ∑ i, R.reading i * g i + ∑ i, R.reading i * (f - g) i = 1 := by
    rw [← hfr, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
  rcases reading_idem laws hg.1 hgg with hg0 | hg1
  · -- the rest reads the block, with a smaller rank
    have hd1 : ∑ i, R.reading i * (f - g) i = 1 := by rw [hg0, zero_add] at hsum; exact hsum
    have hdne : f - g ≠ f := fun h' => hcon.1 (sub_eq_self.1 h')
    have hlt := rank_lt laws hfC ⟨hdC, hdd⟩ hdf hdne
    exact Nat.find_min hex (hfn ▸ hlt) ⟨f - g, scalar_sub hf hg, hds, hdd, hdh, hd1, rfl⟩
  · -- `g` reads the block, with a smaller rank
    have hlt := rank_lt laws hfC ⟨hg.1, hgg⟩ hgf hcon.2
    exact Nat.find_min hex (hfn ▸ hlt) ⟨g, hg, hgs, hgg, hgh, hg1, rfl⟩

/-- **The atom moved by a slot automorphism of the slot group** (Lemma 15.17: slot arrows act by such bijections). -/
def slotAtom (hW : W.Laws) (g : R.Perms) (hg : g ∈ W.slotGroup) (e : W.Atom) : W.Atom :=
  ⟨R.slotAction g *ᵥ e.1, W.availSet_slot hW g hg e.1 e.2⟩

/-- **The atom moved by `α_g` reads the block after `α_g⁻¹`** (Lemma 15.24: the member of the top label `g`). -/
theorem slotAtom_reads (hW : W.Laws) (g : R.Perms) (hg : g ∈ W.slotGroup) (e : W.Atom)
    (he : ∑ i, R.reading i * e.1 i = 1) : ∑ i, R.reading i * (R.slotAction g⁻¹ *ᵥ (slotAtom hW g hg e).1) i = 1 := by
  rw [show (slotAtom hW g hg e).1 = R.slotAction g *ᵥ e.1 from rfl, PhaseMember.slotAction_cancel_inv laws g e.1]
  exact he

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
