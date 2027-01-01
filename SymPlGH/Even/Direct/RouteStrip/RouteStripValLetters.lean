module

public import SymPlGH.Even.Direct.Route.RouteIslandDataL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripVal

/-!
# The letters of the strip values of the oracle at the strips

See Lemma 14.37, read at the lifts of the letters (Lemmas 13.25 and 14.37).

The strip value of a node and its genuine dual (`stripVal`: the two runs of the node, each followed by the empty word,
at an empty node the empty word first) has the selected word of the pair of the node and its genuine dual
(`den_stripVal_dual`). So when the oracle value at every strip is such a strip value, the node carrying the strip word,
its untyped letters at every strip entry are the far word and the reversed dual word (`hQl_of_stripVal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Letters

variable {L : ExactFieldPresentation} {R R₀ : RecordDatum L} {readers : Fin R₀.letters → ℕ}
  (PD : DecoProgram) (D : DecoReading R) (un : Fin R.letters → Fin R₀.letters)
  (hun : ∀ x, R.readerCount x = readers (un x))

/-- **The strip value of a node and its genuine dual has the selected word of the pair**: the run of the node followed
by the run of its genuine dual. -/
theorem den_stripVal_dual (j : ℕ) (g g' : R.Perms) (b : Bool) :
    (decoAlg PD D).den (stripVal (PD.len j) j g b j g' (!b)) =
      (decoAlg PD D).den (DecoSel.cat (.ref j g b) (.ref j g' (!b))) := by
  change DecoSel.den PD D _ = DecoSel.den PD D _
  unfold stripVal
  split_ifs <;> simp [DecoSel.den]

/-- **The untyped letters of the strip value at a strip entry are the far word and the reversed dual
word** (Lemma 14.37):
as `hQl_of_shape`, at the strip entries of an expansion `X` whose strip words are of good letters, when the oracle value
at every strip is the strip value (`stripVal`) of a node of the decorated program carrying the strip word, read at the
untyped letters of its datum letters, and its genuine dual. -/
theorem hQl_of_stripVal (ws : WordProgram) (X : CompressedExpansion R₀.signature) (stripL : ℕ → Bool)
    (stripOf : ℕ → Word → Word → Option (List (Fin R₀.letters))) (far dualL : Fin R₀.letters → Fin R₀.letters)
    (good : Fin R₀.letters → Prop) (hfar : ∀ a, good a → far a = a)
    (hdual : ∀ t : DecoLetter, good (un (D.lo t.1)) → un (D.lo (DecoLetter.dual t).1) = dualL (un (D.lo t.1)))
    (hgood : ∀ l s t W e, stripL l = true → X.table l (portWordAt ws s) (portWordAt ws t) = some e →
      stripOf l (portWordAt ws s) (portWordAt ws t) = some W → ∀ a ∈ W, good a)
    (Q : CExpr R₀.signature → (decoAlg PD D).Sel → Prop)
    (hQs : ∀ l s t σ, stripL l = true → Q (.table l s t) σ → ∃ (j : ℕ) (b : Bool) (g g' : R.Perms),
      σ = stripVal (PD.len j) j g b j g' (!b) ∧
        stripOf l (portWordAt ws s) (portWordAt ws t) = some (stripWord PD (fun x => un (D.lo x)) j b)) :
    ∀ l s t W σ e, stripL l = true → X.table l (portWordAt ws s) (portWordAt ws t) = some e →
      stripOf l (portWordAt ws s) (portWordAt ws t) = some W → Q (.table l s t) σ →
        TSel.letters (((decoAlg PD D).den σ).map (untypeLetter readers un hun)) =
          W.map far ++ (W.map dualL).reverse := by
  intro l s t W σ e hl he hW hq
  obtain ⟨j, b, g, g', rfl, hW'⟩ := hQs l s t σ hl hq
  rw [den_stripVal_dual PD D j g g' b]
  have hg := hgood l s t W e hl he hW
  obtain rfl : stripWord PD (fun x => un (D.lo x)) j b = W := Option.some.inj (hW'.symm.trans hW)
  have hgt : ∀ t ∈ decoWordAt PD j b, good (un (D.lo t.1)) := fun t ht =>
    hg _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  change TSel.letters ((((decoWordAt PD j b).map (D.selOf g)) ++ (decoWordAt PD j (!b)).map (D.selOf g')).map
    (untypeLetter readers un hun)) = _
  have e2 : (decoWordAt PD j (!b)).map (fun t => un (D.lo t.1)) =
      ((decoWordAt PD j b).map fun t => dualL (un (D.lo t.1))).reverse := by
    have h := map_decoWordAt_not_reverse PD j b (fun t => un (D.lo t.1))
    rw [← List.reverse_reverse ((decoWordAt PD j (!b)).map (fun t => un (D.lo t.1))), h]
    exact congrArg List.reverse (List.map_congr_left fun t ht => hdual t (hgt t ht))
  have e1 : (decoWordAt PD j b).map (fun t => un (D.lo t.1)) =
      (decoWordAt PD j b).map fun t => far (un (D.lo t.1)) :=
    List.map_congr_left fun t ht => (hfar _ (hgt t ht)).symm
  simp only [TSel.letters, List.map_append, List.map_map, Function.comp_def, untypeLetter, stripWord]
  simp only [DecoReading.selOf]
  rw [e1, e2]

end Letters

end SymPlGH.Record.Direct
