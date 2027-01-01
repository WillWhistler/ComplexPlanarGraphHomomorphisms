module

public import SymPlGH.Paper.Section17AnyPeriodCoords
public import SymPlGH.Paper.Section17AnyPeriodPalette
public import SymPlGH.Paper.Section17AnyPeriod
public import SymPlGH.Paper.PartsPrinted
public import SymPlGH.Paper.PrintedFirstB2S17b
public import SymPlGH.Paper.PrintedFirstB2S17c
public import SymPlGH.Paper.Section17HiddenStructureFull
public import SymPlGH.Paper.Section17BlockSizeAtCut
public import SymPlGH.Paper.EdgeAt
public import SymPlGH.Paper.Section17EdgeAtCutUniform
public import SymPlGH.Paper.Section17SlotsAtCut
public import SymPlGH.Paper.Section17DiagramNormalised
public import SymPlGH.Paper.Section17TableTheorem
public import SymPlGH.Paper.Section17ScaleComputable
public import SymPlGH.Paper.Section17RowTestsCliffordPhys

/-!
# Section 17 at any period: the printed statements

The standing hypotheses of Section 17 fix a period `ℓ` of the choice (`PeriodicLift.IsPeriod`), not necessarily the
full period `h` of the lift, and an odd `r₀ < ℓ` at which some moment is not zero. The reference residue enters every
statement through its moments, which are those of `r₀ mod gcd(ℓ, h)`, an odd residue below `h`
(`reference_mod_gcdPeriod`).

* Lemma 17.2 at the period `ℓ`, with the neutral terminals (degrees multiples of `ℓ`) and the residues `r, r' < ℓ`
  (`lemma_17_2_printed_at`).
* Lemma 17.8 at the period `ℓ` (`lemma_17_8_printed_at`).
* Lemma 17.9 at the period `ℓ` (`lemma_17_9_printed_at`).
* Lemma 17.16 in full at the period `ℓ`, for the calculus of the problem at `ℓ`: the runs of line letters at `ℓ`
  (residues modulo `ℓ` with a direction) of trivial total translation (`lemma_17_16_printed_full_at`).
* Lemmas 17.19, 17.20, 17.21, 17.22, 17.24 and 17.28 and Theorem 17.23 at the period `ℓ`, at every fermionic cut
  (`block_size_uniform_atPeriod`, `edge_atPeriod`, `edge_summands_uniform_atPeriod`, `slots_at_cut_atPeriod`,
  `diagram_normalised_atPeriod`, `cliffordRowTests_physFaceEntriesQ_atPeriod`, `lemma_17_28_atPeriod`,
  `theorem_17_23_atPeriod`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17AnyPeriod

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.Palette
open scoped BigOperators

/-- The full period of a lift is not zero. -/
local instance periodNeZeroAt {l r : ℕ} {D : Fin l → Fin r → ℂ} (L : PeriodicLift D) : NeZero L.period :=
  NeZero.of_pos L.period_pos

/-! ### Lemma 17.2 -/

section ClassTensors

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}

/-- **Lemma 17.2 (class tensors) at the period `ℓ`**: the class tensors are closed under gluing, rotation,
reflection and complex conjugation, and for each number of legs they lie on finitely many lines; the value on twin
classes of a gadget all of whose terminals are neutral (of degree a multiple of `ℓ`) is a class tensor; and so are,
for every `j`, the diagonal matrix of `μ(2j)`, and for odd `r, r'` below `ℓ` the functions `g_{r,r'}`. -/
theorem lemma_17_2_printed_at (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
    (scale : L.scale = 1) {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) :
    (∀ {a b c : ℕ} {f : (Fin (a + b) → Fin L.order) → ℂ} {g : (Fin (c + b) → Fin L.order) → ℂ},
      f ∈ (classLibrary L).values (a + b) → g ∈ (classLibrary L).values (c + b) →
        boundarySeamContraction f g ∈ (classLibrary L).values (a + c)) ∧
    (∀ {a b : ℕ} {f : (Fin (a + b) → Fin L.order) → ℂ}, f ∈ (classLibrary L).values (a + b) →
      (fun p : Fin (b + a) → Fin L.order => f (p ∘ finAddFlip)) ∈ (classLibrary L).values (b + a)) ∧
    (∀ {a : ℕ} {f : (Fin a → Fin L.order) → ℂ}, f ∈ (classLibrary L).values a →
      (fun p => f (p ∘ Fin.rev)) ∈ (classLibrary L).values a) ∧
    (∀ {m : ℕ} {f : (Fin m → Fin L.order) → ℂ}, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m) ∧
    (OrdinaryFRT M → ∀ m, (projectiveRay ℂ '' (classLibrary L).values m).Finite) ∧
    (∀ {w : List ℕ} {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ}, ClassNet ι L w d g →
      (∀ i : Fin w.length, ℓ ∣ d (w.get i)) →
        (fun y => g (namesOf L w y)) ∈ (classLibrary L).values w.length) ∧
    (∀ j : ℕ, (fun y : Fin 2 → Fin L.order => if y 1 = y 0 then liftMoment L (y 0) (2 * j) else 0) ∈
      (classLibrary L).values 2) ∧
    (∀ {r r' : ℕ}, Odd r → Odd r' → r < ℓ → r' < ℓ →
      (fun y : Fin 2 → Fin L.order => star (L.core (y 0) (y 1)) * liftMoment L (y 0) r *
        ∑ a'', L.core (y 1) a'' * star (liftMoment L a'' r')) ∈ (classLibrary L).values 2) := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, -⟩ := SymPlGH.Paper.PartsPrinted.lemma_17_2_printed_core L hdiag scale
  exact ⟨h1, h2, h3, h4, h5, fun h hper => classNet_mem_classLibrary_at L hℓ h hper, h7,
    fun hr hr' hrh hrh' => classTensor_g_at L hdiag hℓ hr hr' hrh hrh'⟩

end ClassTensors

/-! ### Lemmas 17.8 and 17.9 -/

section Translations

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M) (N : ℕ) {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀)
  (hrh₀ : r₀ < ℓ) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)

/-- **Lemma 17.8 (translations by a moment) at the period `ℓ`**, for a period `ℓ` of the choice and a reference odd
residue `r₀ < ℓ` with a nonzero moment, read through its moments. -/
theorem lemma_17_8_printed_at :
    type_of% (SymPlGH.Paper.PrintedFirstB2.lemma_17_8_printed_core L hdiag scale frt (N := N)
      (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)) :=
  SymPlGH.Paper.PrintedFirstB2.lemma_17_8_printed_core L hdiag scale frt (N := N)
    (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)

end Translations

section Vanishing

open PlanarCounting.Statement SymPlGH.GHStatement

/-- **Lemma 17.9 (vanishing; summands) at the period `ℓ`**: the vanishing at a zero moment vector, and, for a period
`ℓ` of the choice and a reference odd residue `r₀ < ℓ` with a nonzero moment read through its moments, the test of
the translations and the runs. -/
theorem lemma_17_9_printed_at :
    (∀ {q : ℕ} (P : Presentation q) (T : SymPlGH.Paper.TwinnedHadamard P.denotation.table)
      (input : PlaneGraphInput) (h : input.val.Valid) (w : Fin input.val.vertices),
      (∀ a, T.moment a (SymPlGH.Paper.vertexDegree (input.val.toGraph h) w) = 0) → value P input = 0) ∧
    (∀ {q : ℕ} (P : Presentation q)
      (Lf : SymPlGH.Assembly.OrdinaryLift fun x y =>
        P.field.complexEmbedding (Matrix.of P.interaction.table x y))
      (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
      (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)) {ℓ : ℕ}
      (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀) (_hrh₀ : r₀ < ℓ)
      (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0),
      type_of% (SymPlGH.Paper.PrintedFirstB2.lemma_17_9_printed_core.2 P Lf hdiag scale frt
        (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀))) :=
  ⟨SymPlGH.Paper.PrintedFirstB2.lemma_17_9_printed_core.1, fun P Lf hdiag scale frt _ hℓ _ hr₀ _ hW₀ =>
    SymPlGH.Paper.PrintedFirstB2.lemma_17_9_printed_core.2 P Lf hdiag scale frt
      (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ _) (live_mod_gcdPeriod hℓ hW₀)⟩

end Vanishing

/-! ### Lemma 17.16 -/

section Hidden

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} {ℓ : ℕ} (P : PaletteDataAt L ℓ)

/-- The runs of line letters at the period `ℓ` of trivial total translation. -/
def NeutralRunAt : Type := {w : List (LineLetter ℓ) // (w.map P.charge).prod = 1}

/-- The words of the runs at the period `ℓ`. -/
abbrev neutralRunsAt : NeutralRunAt P → List (LineLetter ℓ) := Subtype.val

/-- **Lemma 17.16 (the hidden structure) in full at the period `ℓ`**, for the calculus of the problem at `ℓ`: the
palette with field lines on states and the runs of line letters at `ℓ` (residues modulo `ℓ` with a direction) of
trivial total translation, read at the full period through their reduced letters, which carry the same states
(`lineTransport_reduce`). Every clause of Lemma 17.16 holds: (a), (b) with `SimpleWiresClause`, (HS1), and (c) with
(HS2) and (HS3). -/
theorem lemma_17_16_printed_full_at :
    type_of% (SymPlGH.Paper.PrintedFirstB2.lemma_17_16_full_words P.toPaletteData (P.reduceWords (neutralRunsAt P))
      (fun w => (P.neutral_reduceWords_iff (neutralRunsAt P) w).mp w.2)) :=
  SymPlGH.Paper.PrintedFirstB2.lemma_17_16_full_words P.toPaletteData (P.reduceWords (neutralRunsAt P))
    (fun w => (P.neutral_reduceWords_iff (neutralRunsAt P) w).mp w.2)

end Hidden

/-! ### Lemmas 17.19 to 17.28 at the cut -/

section Cut

open PlanarCounting.Statement SymPlGH.GHStatement

variable {q : ℕ} {P : Presentation q}
  (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)) {ℓ : ℕ}
  (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < ℓ)
  (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- **Lemma 17.19 (one summand size) at the period `ℓ`, at every fermionic cut**, for a period `ℓ` of the choice
and a reference odd residue `r₀ < ℓ` with a nonzero moment, read through its moments. -/
theorem block_size_uniform_atPeriod :
    type_of% (SymPlGH.Paper.Section17BlockSizeCut.block_size_uniform_at_core (Lf := Lf) (hdiag := hdiag)
      (scale := scale) (frt := frt) (hr₀ := odd_mod_gcdPeriod hℓ hr₀) (hrh₀ := mod_gcdPeriod_lt hℓ r₀)
      (hW₀ := live_mod_gcdPeriod hℓ hW₀)) :=
  SymPlGH.Paper.Section17BlockSizeCut.block_size_uniform_at_core (Lf := Lf) (hdiag := hdiag)
    (scale := scale) (frt := frt) (hr₀ := odd_mod_gcdPeriod hℓ hr₀) (hrh₀ := mod_gcdPeriod_lt hℓ r₀)
    (hW₀ := live_mod_gcdPeriod hℓ hW₀)

/-- **Lemma 17.20 (the edge) at the period `ℓ`, at every fermionic cut**, for a period `ℓ` of the choice and a
reference odd residue `r₀ < ℓ` with a nonzero moment, read through its moments. -/
theorem edge_atPeriod :
    type_of% (SymPlGH.Paper.EdgeCut.edge_at (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt)
      (hr₀ := odd_mod_gcdPeriod hℓ hr₀) (hrh₀ := mod_gcdPeriod_lt hℓ r₀) (hW₀ := live_mod_gcdPeriod hℓ hW₀)) :=
  SymPlGH.Paper.EdgeCut.edge_at (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt)
    (hr₀ := odd_mod_gcdPeriod hℓ hr₀) (hrh₀ := mod_gcdPeriod_lt hℓ r₀) (hW₀ := live_mod_gcdPeriod hℓ hW₀)

/-- **Lemma 17.20 (the edge), the summands, at the period `ℓ`, at every fermionic cut**, for a period `ℓ` of the
choice and a reference odd residue `r₀ < ℓ` with a nonzero moment, read through its moments. -/
theorem edge_summands_uniform_atPeriod :
    type_of% (SymPlGH.Paper.EdgeCut.edge_summands_uniform_at (Lf := Lf) (hdiag := hdiag) (scale := scale)
      (frt := frt) (hr₀ := odd_mod_gcdPeriod hℓ hr₀) (hrh₀ := mod_gcdPeriod_lt hℓ r₀)
      (hW₀ := live_mod_gcdPeriod hℓ hW₀)) :=
  SymPlGH.Paper.EdgeCut.edge_summands_uniform_at (Lf := Lf) (hdiag := hdiag) (scale := scale)
    (frt := frt) (hr₀ := odd_mod_gcdPeriod hℓ hr₀) (hrh₀ := mod_gcdPeriod_lt hℓ r₀)
    (hW₀ := live_mod_gcdPeriod hℓ hW₀)

/-- **Lemma 17.21 (slots, and closed values as traces) at the period `ℓ`, at every fermionic cut**, for a period
`ℓ` of the choice and a reference odd residue `r₀ < ℓ` with a nonzero moment, read through its moments. -/
theorem slots_at_cut_atPeriod :
    type_of% (SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.slots_at_cut_core (Lf := Lf) (hdiag := hdiag)
      (scale := scale) (frt := frt) (hr₀ := odd_mod_gcdPeriod hℓ hr₀) (hrh₀ := mod_gcdPeriod_lt hℓ r₀)
      (hW₀ := live_mod_gcdPeriod hℓ hW₀)) :=
  SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.slots_at_cut_core (Lf := Lf) (hdiag := hdiag)
    (scale := scale) (frt := frt) (hr₀ := odd_mod_gcdPeriod hℓ hr₀) (hrh₀ := mod_gcdPeriod_lt hℓ r₀)
    (hW₀ := live_mod_gcdPeriod hℓ hW₀)

/-- **Lemma 17.22 (the diagram) at the period `ℓ`**, for a period `ℓ` of the choice and a reference odd residue
`r₀ < ℓ` with a nonzero moment, read through its moments. -/
theorem diagram_normalised_atPeriod :
    type_of% (SymPlGH.Paper.Section17.diagram_normalised_core (Lf := Lf) (hdiag := hdiag) (scale := scale)
      (frt := frt) (hr₀ := odd_mod_gcdPeriod hℓ hr₀) (hrh₀ := mod_gcdPeriod_lt hℓ r₀)
      (hW₀ := live_mod_gcdPeriod hℓ hW₀)) :=
  SymPlGH.Paper.Section17.diagram_normalised_core (Lf := Lf) (hdiag := hdiag) (scale := scale)
    (frt := frt) (hr₀ := odd_mod_gcdPeriod hℓ hr₀) (hrh₀ := mod_gcdPeriod_lt hℓ r₀)
    (hW₀ := live_mod_gcdPeriod hℓ hW₀)

/-- **Theorem 17.23 (Table) at the period `ℓ`**, for a period `ℓ` of the choice and a reference odd residue
`r₀ < ℓ` with a nonzero moment, read through its moments. -/
theorem theorem_17_23_atPeriod :
    type_of% (SymPlGH.Paper.Section17Table.theorem_17_23_core (Lf := Lf) (hdiag := hdiag) (scale := scale)
      (frt := frt) (hr₀ := odd_mod_gcdPeriod hℓ hr₀) (hrh₀ := mod_gcdPeriod_lt hℓ r₀)
      (hW₀ := live_mod_gcdPeriod hℓ hW₀)) :=
  SymPlGH.Paper.Section17Table.theorem_17_23_core (Lf := Lf) (hdiag := hdiag) (scale := scale)
    (frt := frt) (hr₀ := odd_mod_gcdPeriod hℓ hr₀) (hrh₀ := mod_gcdPeriod_lt hℓ r₀)
    (hW₀ := live_mod_gcdPeriod hℓ hW₀)

/-- **Lemma 17.24 (Family), the row tests of the Clifford summands, at the period `ℓ`**, for a period `ℓ` of the
choice and a reference odd residue `r₀ < ℓ` with a nonzero moment, read through its moments. -/
theorem cliffordRowTests_physFaceEntriesQ_atPeriod :
    type_of% (SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.cliffordRowTests_physFaceEntriesQ (Lf := Lf)
      (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := odd_mod_gcdPeriod hℓ hr₀)
      (hrh₀ := mod_gcdPeriod_lt hℓ r₀) (hW₀ := live_mod_gcdPeriod hℓ hW₀)) :=
  SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.cliffordRowTests_physFaceEntriesQ (Lf := Lf)
    (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := odd_mod_gcdPeriod hℓ hr₀)
    (hrh₀ := mod_gcdPeriod_lt hℓ r₀) (hW₀ := live_mod_gcdPeriod hℓ hW₀)

/-- **Lemma 17.28 (Scale) at the period `ℓ`**, for a period `ℓ` of the choice and a reference odd residue `r₀ < ℓ`
with a nonzero moment, read through its moments. -/
theorem lemma_17_28_atPeriod :
    type_of% (SymPlGH.Paper.Section17Scale.lemma_17_28_core (Lf := Lf) (hdiag := hdiag) (scale := scale)
      (frt := frt) (hr₀ := odd_mod_gcdPeriod hℓ hr₀) (hrh₀ := mod_gcdPeriod_lt hℓ r₀)
      (hW₀ := live_mod_gcdPeriod hℓ hW₀)) :=
  SymPlGH.Paper.Section17Scale.lemma_17_28_core (Lf := Lf) (hdiag := hdiag) (scale := scale)
    (frt := frt) (hr₀ := odd_mod_gcdPeriod hℓ hr₀) (hrh₀ := mod_gcdPeriod_lt hℓ r₀)
    (hW₀ := live_mod_gcdPeriod hℓ hW₀)

end Cut

end SymPlGH.Paper.Section17AnyPeriod
