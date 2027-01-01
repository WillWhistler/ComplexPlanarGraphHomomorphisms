module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandForm
public import SymPlGH.Even.Direct.IslandEnlarged

/-!
# The enlarged recipe of an island owner is an island core

Lemma 14.37 (at a node t = (t_1 ... t_k) Lambda with a fixed local map, ttilde is
Lambda applied inside the two rails; at a word subdivision ttilde is the subdivision formula with t
replaced by ttilde; at the root of the tree ttilde = u).

The enlarged recipe `islandJE` of an island owner (Even/Direct/IslandEnlarged) is in the form `IslandCoreR` of the
cores read by the probe evaluator (`islandCoreR_islandJE`), when the labels of its five kinds of coupon on the strand of
the island are closure, local (the unit and the split of the enlarged COPY), strip and leaf labels and its decoders are
admitted by `decOK`; its translation into the record is then an island core (`islandCoreC_translate`). Translated at
addresses of a word program that reads the words of its enlarged ports, its word subdivisions have the targets of their
strip coupons between their two outer words (`probeWords_islandJE`), the condition `ProbeWords` of the probe
evaluator. The coupons of the five shapes start no strand read by a variable of the text (their outputs on the physical
rails are not reader-line letters, Lemmas 14.36 and 14.37): they have no fresh flags in the node
tables, and they translate to
plain tables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (TreeAddrs EnlargedAddrs WordProgram IslandShape IslandAddrs StripLink GraftedDecoder
  islandJE CExpr NodeTables couponExpr translateRecipeAt portWordAt enlargedLegWord Word couponExpr_of_none
  freshReadOf_eq_none)

section Form

variable (closeL localL stripL leafL : ℕ → Bool) (decOK : ℕ → ℕ → ℕ → Prop)
  (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram) (lab : IslandShape → ℕ) (A : ℕ)

/-- An enlarged branch is in the enlarged form, when the labels of the strip and leaf shapes on the strand `A` of the
island are strip and leaf labels and its decoder is admitted. -/
theorem enlargedR_enlargedBranch (hsl : ∀ Y, stripL (lab (.sl A Y)) = true)
    (hdl : ∀ Z, leafL (lab (.dl A Z)) = true) {dec j : ℕ} (hdec : decOK dec ta.empty (ta.decWord j)) :
    ∀ (k : ℕ) (links : List StripLink),
      EnlargedR localL stripL leafL decOK (ta.enlargedBranch ea ws lab A dec j k links)
  | _, [] => EnlargedR.decLeaf hdec (hdl _)
  | k, _ :: rest => EnlargedR.strip (hsl _) (enlargedR_enlargedBranch hsl hdl hdec (k + 1) rest)

/-- **The enlarged COPY of the legs is in the enlarged form** (a node with two child ports at every split), when the
label of the split on the strand `A` of the island is a local label, the labels of the strip and leaf shapes on `A` are
strip and leaf labels and the decoders of the grafts are admitted. -/
theorem enlargedR_enlargedComb (hdp : localL (lab (.dp A)) = true) (hsl : ∀ Y, stripL (lab (.sl A Y)) = true)
    (hdl : ∀ Z, leafL (lab (.dl A Z)) = true) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), gs ≠ [] →
      (∀ i (hi : i < gs.length), decOK (gs.get ⟨i, hi⟩).decoder ta.empty (ta.decWord (j + i))) →
      EnlargedR localL stripL leafL decOK (ta.enlargedComb ea ws lab A j gs)
  | _, [], h, _ => absurd rfl h
  | j, [g], _, hd =>
      enlargedR_enlargedBranch localL stripL leafL decOK ta ea ws lab A hsl hdl (hd 0 (by simp)) 0 g.links
  | j, g :: g' :: gs, _, hd =>
      EnlargedR.node hdp
        (EnlargedR.tensor
          (enlargedR_enlargedBranch localL stripL leafL decOK ta ea ws lab A hsl hdl (hd 0 (by simp)) 0 g.links)
          (enlargedR_enlargedComb hdp hsl hdl (j + 1) (g' :: gs) (List.cons_ne_nil _ _) fun i hi => by
            have := hd (i + 1) (by simpa using hi)
            simpa [Nat.add_assoc, Nat.add_comm 1 i] using this))

/-- **The enlarged recipe of an island owner is in the form of an island core** (Lemma 14.37), when the labels of the
five shapes on the strand `A` of the island are closure, local, strip and leaf labels, the closure at its current and
chart, and the decoders of the grafts are admitted. -/
theorem islandCoreR_islandJE (ad : IslandAddrs) (N chartL : ℕ) (hcl : closeL (lab (.cl A N chartL)) = true)
    (hcu : localL (lab (.cu A)) = true) (hdp : localL (lab (.dp A)) = true)
    (hsl : ∀ Y, stripL (lab (.sl A Y)) = true) (hdl : ∀ Z, leafL (lab (.dl A Z)) = true)
    {gs : List GraftedDecoder} (hgs : gs ≠ [])
    (hdec : ∀ i (hi : i < gs.length), decOK (gs.get ⟨i, hi⟩).decoder ta.empty (ta.decWord i)) :
    IslandCoreR closeL localL stripL leafL decOK (islandJE ta ea ws lab A ad N chartL gs) :=
  ⟨hcl, EnlargedR.node hcu (enlargedR_enlargedComb localL stripL leafL decOK ta ea ws lab A hdp hsl hdl
    0 gs hgs fun i hi => by simpa using hdec i hi)⟩

end Form

section Words

variable {L : ExactFieldPresentation} {R : RecordDatum L} {closeL localL stripL : ℕ → Bool}
  {NT : NodeTables R.signature} {ta : TreeAddrs} {ea : EnlargedAddrs} {ws ws' : WordProgram} {ra : ℕ → ℕ}
  {lab : IslandShape → ℕ} {A : ℕ}

end Words

end SymPlGH.Evaluation.Odd.Record
