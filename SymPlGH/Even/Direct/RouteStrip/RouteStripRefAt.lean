module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandCoreStrips
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripMemo
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripVal

/-!
# The strip values of an oracle read by reference

See Lemma 14.37 (every island strip reads the two runs of one node under the unit), at the lifts of the letters.

At a strip table the value of the oracle is read by reference (`StripRefAt`): it is the strip value of a node of the
decorated program and its genuine dual (`stripVal`: the two runs of the node, each followed by the empty word, at an
empty node the empty word first), the node carrying the strip word of the coupon. A condition on the oracle values
paired with this one gives the strip hypothesis of the decorated strip handle by projection (`stripRefAt_hQs`), every
strip value it allows on a nonempty node reads the genuine dual in its second reference (`stripRefAt_hQd`), and an
oracle fitting under a condition with this shape at its word nodes fits under both (`oracleFits_stripRefAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr DecoProgram Letter Word portWordAt)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {α : Type}
  (ws : SymPlGH.Record.Direct.WordProgram) (PD : DecoProgram) (wl : Letter → α) (stripL : ℕ → Bool)
  (stripOf : ℕ → Word → Word → Option (List α))

/-- **The value at a strip table is read by reference** (Lemma 14.37): at a strip table the value is
the strip value of a
node `j` in one orientation and of its genuine dual (`stripVal`), and the node carries the strip word of the coupon;
nothing at the other nodes. -/
def StripRefAt : CExpr S → DecoSel R R.Perms → Prop
  | .table l s t, σ => stripL l = true → ∃ (j : ℕ) (b : Bool) (g g' : R.Perms),
      σ = SymPlGH.Record.Direct.stripVal (PD.len j) j g b j g' (!b) ∧
      stripOf l (portWordAt ws s) (portWordAt ws t) = some (stripWord PD wl j b)
  | _, _ => True

/-- **A condition paired with the reading by reference gives the strip hypothesis by projection.** -/
theorem stripRefAt_hQs (Q : CExpr S → DecoSel R R.Perms → Prop) :
    ∀ l s t σ, stripL l = true → (Q (.table l s t) σ ∧ StripRefAt (S := S) ws PD wl stripL stripOf (.table l s t) σ) →
      ∃ (j j' : ℕ) (b b' : Bool) (g g' : R.Perms), σ = SymPlGH.Record.Direct.stripVal (PD.len j) j g b j' g' b' ∧
        stripOf l (portWordAt ws s) (portWordAt ws t) = some (stripWord PD wl j b) :=
  fun _ _ _ _ hl hq => by
    obtain ⟨j, b, g, g', hσ, hW⟩ := hq.2 hl
    exact ⟨j, j, b, !b, g, g', hσ, hW⟩

/-- **A strip value allowed by the reading by reference on a nonempty node reads the genuine dual of the node in its
second reference.** -/
theorem stripRefAt_hQd (Q : CExpr S → DecoSel R R.Perms → Prop) :
    ∀ l s t σ, stripL l = true → (Q (.table l s t) σ ∧ StripRefAt (S := S) ws PD wl stripL stripOf (.table l s t) σ) →
      ∀ (j j' : ℕ) (b b' : Bool) (g g' : R.Perms), σ = SymPlGH.Record.Direct.stripVal (PD.len j) j g b j' g' b' →
        PD.len j ≠ 0 → j' = j ∧ b' = !b := by
  intro l s t σ hl hq j j' b b' g g' hσ hj
  obtain ⟨j₀, b₀, g₀, g₀', hσ₀, -⟩ := hq.2 hl
  rw [hσ₀] at hσ
  unfold SymPlGH.Record.Direct.stripVal at hσ
  rw [ite_eq_right hj] at hσ
  by_cases h0 : PD.len j₀ = 0
  · rw [ite_eq_left h0] at hσ
    obtain ⟨h, -⟩ := DecoSel.cat.inj hσ
    cases h
  · rw [ite_eq_right h0] at hσ
    obtain ⟨ha, hb⟩ := DecoSel.cat.inj hσ
    obtain ⟨ha1, -⟩ := DecoSel.cat.inj ha
    obtain ⟨hb1, -⟩ := DecoSel.cat.inj hb
    obtain ⟨e1, -, e2⟩ := DecoSel.ref.inj ha1
    obtain ⟨e3, -, e4⟩ := DecoSel.ref.inj hb1
    exact ⟨e3.symm.trans e1, by rw [← e4, ← e2]⟩

/-- **An oracle fitting under a condition, read by reference at its word nodes, fits under both** (Lemma 14.37). -/
theorem oracleFits_stripRefAt {R₀ : RecordDatum L} {wp : CExpr R₀.signature → List ℕ} {A : SelAlg R}
    {O : ℕ → A.Sel} {Q : CExpr R₀.signature → A.Sel → Prop} (SR : CExpr R₀.signature → A.Sel → Prop)
    (c : CExpr R₀.signature) (off : ℕ) (h : OracleFits wp A O Q c off)
    (hs : ShapesAt (R := R₀) (fun c' off' => SR c' (O off')) c off) :
    OracleFits wp A O (fun c' σ => Q c' σ ∧ SR c' σ) c off :=
  oracleFits_and_shapes c off h hs

end SymPlGH.Evaluation.Odd.Record
