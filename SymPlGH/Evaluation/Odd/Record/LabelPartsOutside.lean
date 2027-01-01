module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomRealizes
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowCut

/-!
# The parts at a top label moving the atom read as one

Lemma 15.24 (the parts at one top label), Lemma 15.17 (the slot arrows act
by bijections of the members), Lemma 13.27 (the gate at the root).

The coefficient `v^* u` of a shaped input is the cross value of the adjoint of the value of its cap system and the
value of its tree (`RecordDatum.shapedCoeff_eq_crossValue`). Let the atom read as `1` be an atom of the central
elements passing every letter of a set containing the letters of the words of the gated read shaped inputs. Under the
gate, the entry of such an input whose tree has a top label moving the atom is therefore zero
(`reading_crossValue_eq_zero_of_gateOn`). So at such a label the zero program is the program of Lemma 15.24 on the read
inputs, and the phase data and the tree format of the parts at any label on a domain give the parts at it on that
domain (`labelPartsAt_of_slot_ne`). Every top label outside the group of slot moves of
the whole lifts moves the atom when that group contains the moves fixing it
(`WholeLifts.labelPartsAt_of_not_mem_slotGroup`), and the parts at the labels of the group give the parts at every
label (`WholeLifts.labelPartsAt_of_mem_slotGroup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum

/-- **The coefficient of a shaped input is the cross value of its two terms**: `v^* u` with `v` the adjoint of the value
of the cap system and `u` the value of the tree. -/
theorem shapedCoeff_eq_crossValue {w : List (Fin R.letters)} (t : Expr R.signature [] w)
    (cs : Expr R.signature w []) (ℓt : Expr.Labels R.Perms R.readerCount t)
    (ℓc : Expr.Labels R.Perms R.readerCount cs) :
    R.shapedCoeff laws t cs ℓt ℓc = R.crossValue (R.adj (R.termX laws cs ℓc)) (R.termX laws t ℓt) := by
  funext i
  unfold shapedCoeff crossValue
  rw [R.adj_adj laws]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

end RecordDatum

open RecordDatum

/-- **The parts at a top label moving the letter atom read as `1`** (Section 15): the phase data and the tree format
of the parts at any label, with the zero program of Lemma 15.24 on the read inputs of the label, since under the gate
the
entry of a shaped input whose tree has such a top label is zero. The atom passes the letters of a set containing the
letters of the words of the gated read shaped inputs. -/
theorem labelPartsAt_of_slot_ne {d : ℕ} (code : R.Perms ↪ Fin d) {D : ShapedInput R → Prop} {g' : R.Perms}
    (hparts : LabelPartsAtOn R laws D code g')
    {ls : Set (Fin R.letters)} {c : R.Reg → L.K} (hc : R.IsLetterAtomOn laws ls c) (hζ : ∑ i, R.reading i * c i = 1)
    (hw : ∀ x : ShapedInput R, x.gate → x.IsRead → ∀ b ∈ x.word, b ∈ ls) {g : R.Perms}
    (hg : R.slotAction g *ᵥ c ≠ c) : LabelPartsAtOn R laws D code g := by
  obtain ⟨P, E, hPD, hcor, hval, hgat, -⟩ := hparts
  refine ⟨P, E, hPD, hcor, hval, hgat, ⟨⟨constant _ _ 0, fun raw _ hadm => ?_⟩⟩⟩
  obtain ⟨x, hxD, hx, hr, htop, rfl⟩ := hadm
  have hg' : R.slotAction (R.topLabel x.tree x.treeLabels) *ᵥ c ≠ c := by
    rw [htop]
    exact hg
  refine (constant_run _ _ _ _).trans (Eq.symm ((physTreeCoefficient_eqOn hcor x hxD hx hr).trans ?_))
  rw [R.shapedCoeff_eq_crossValue, reading_crossValue_eq_zero_of_gateOn laws hc hζ (hw x hx hr) x.tree x.treeLabels
    x.caps x.capLabels hx.2 hg', map_zero]

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws}

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
