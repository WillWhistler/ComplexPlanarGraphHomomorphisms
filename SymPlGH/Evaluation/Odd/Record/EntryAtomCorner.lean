module

public import SymPlGH.Evaluation.Odd.Record.R.RNatEntryInputs
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomFamilySteps
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerAtomSlots
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterDom

/-!
# The phase inputs of the complete entries from the corner atom and the inputs of the labels at the atoms below it

Section 15, Lemmas 15.17 and 15.24.

At record inputs, with the datum `R⁺` with the wire adjoined, its whole lifts and a corner `c₀` that is an atom of the
scalars of the whole lifts passing the letters of a set and read as `1`, the phase inputs of the complete entries
(`EntryAtomInputs`) hold (`nonempty_entryAtomInputs_of_corner`) once every atom below the corner has the inputs of
every top label reading the block there (shared data, a corner passing their readers above the atom, the phase
inputs; the corner is the sum of the atoms of the class of the atom under the transport along the readers, the type
being fixed along live transport, H1): the reading atom is an atom below the corner read as `1`
(`WholeLifts.exists_atom_reads_below`), the group is the moves of the slot group fixing the corner, whose slot atoms
lie below the corner, and the moves fixing the letter atom read as `1` lie in it
(`WholeLifts.mem_inf_slotFix_of_corner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **The phase inputs of the complete entries from the corner atom** (Section 15,
Lemmas 15.17 and 15.24): from the wire
letters, the whole lifts of the datum with the wire adjoined, the corner atom `c₀` read as `1`,
a letter atom `c₁ ≤ c₀` of the datum read as `1` whose fixing moves lie in the slot group, and at every atom below the
corner the inputs of every top label reading the block there after `α_g⁻¹`, on the images of the shaped inputs with
natural letter caps (`wembLetterDom`). -/
theorem nonempty_entryAtomInputs_of_corner (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hW : W.Laws)
    (laws' : (I.datum.adjoinWire W).Laws) (b₀ : Fin I.datum.letters) (Wh : (I.datum.adjoinWire W).WholeLifts laws')
    [Fintype Wh.Atom] (hWh : Wh.Laws) (hsplit : Wh.Split) (lsW : Set (Fin (I.datum.adjoinWire W).letters))
    (c₀ : (I.datum.adjoinWire W).Reg → I.L.K) (hc₀ : (Wh.scalarLetterAlgebra hWh lsW).IsAtom c₀)
    (hζc₀ : ∑ i, (I.datum.adjoinWire W).reading i * c₀ i = 1) (snake : (I.datum.adjoinWire W).Snake)
    {ls : Set (Fin I.datum.letters)} {c₁ : I.datum.Reg → I.L.K} (hc : I.datum.IsLetterAtomOn I.laws ls c₁)
    (hζ : ∑ i, I.datum.reading i * c₁ i = 1)
    (hw : ∀ x : ShapedInput I.datum, x.gate → x.IsRead → ∀ b ∈ x.word, b ∈ ls)
    (hc₁ : (I.datum.adjoinWire W).prod c₀ c₁ = c₁) (hc₁0 : c₁ ≠ 0)
    (hstab : ∀ g, (I.datum.adjoinWire W).slotAction g *ᵥ c₁ = c₁ → g ∈ Wh.slotGroup)
    (lab : ∀ (e : Wh.Atom), (I.datum.adjoinWire W).prod e.1 c₀ = e.1 → ∀ g : I.datum.Perms,
      ∑ i, (I.datum.adjoinWire W).reading i * ((I.datum.adjoinWire W).slotAction g⁻¹ *ᵥ e.1) i = 1 →
        LabelInputs hWh hsplit e I.code g (wembLetterDom W I.laws)) :
    Nonempty (EntryAtomInputs I) := by
  classical
  obtain ⟨e₀, he₀, hζ₀⟩ := exists_atom_reads_below hWh hc₀ hζc₀
  let G : Subgroup I.datum.Perms := Wh.slotGroup ⊓ (I.datum.adjoinWire W).slotFix laws' c₀
  have hGW : G ≤ Wh.slotGroup := inf_le_left
  have hG : ∀ g ∈ G, (I.datum.adjoinWire W).slotAction g *ᵥ c₀ = c₀ := fun g hg =>
    (mem_slotFix (laws := laws')).1 (Subgroup.mem_inf.1 hg).2
  exact ⟨⟨W, hW, laws', b₀, Wh, inferInstance, hWh, hsplit, e₀, hζ₀, G, hGW, wembLetterDom W I.laws,
    fun x hx => wembLetterDom_wembInput W I.laws hx,
    fun g hg => lab _ (prod_slotAtom_of_fix hWh e₀ he₀ (hGW hg) (hG g hg)) g (slotAtom_reads hWh g (hGW hg) e₀ hζ₀),
    snake, ls, c₁, hc, hζ, hw,
    mem_inf_slotFix_of_corner hWh hc₀ hc₁ hc₁0 hstab⟩⟩

end SymPlGH.Evaluation.Odd.Record
