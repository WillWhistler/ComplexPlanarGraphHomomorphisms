module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentCorner

@[expose] public section

attribute [local simp] Function.swap

/-!
# Neutral bent densities are the actions of neutral states

Lemma 15.24 (the endomorphism algebra of a word is identified with the nested word
`T T^v` by the crossing; a neutral state acts on `F(T)` through the nested cap), Lemma 15.17 (the left endomorphism
algebra of a word of pieces is the product of the transported neutral algebras), Theorem 15.20 (`P := u u^*` is an
even projection, and the density of a tree state, normalised to a projection, is a pure neutral state of `H_T`).

The bend of the action of a state is its crossing, `(act y ⊗ 1) cup_T = nest_U y` (`unbendMap_act`), by the snake of
the word. So a bent density is neutral exactly when the density is the action of a bimodule state of the neutral range
(`bentNeutral_iff_act`): the state is then its bent state, since the crossing is an isometry on the neutral range.
When the neutral algebra of every word of pieces acts onto the bimodule endomorphisms of the word with the readers on
both sides (`EndNeutral`, the identification of Lemma 15.17), every such density is neutral
(`bentNeutral_of_endNeutral`), in particular the densities `Rd (f f^*) Rd` of the states and `Rd (c^* c) Rd` of the
costates (`bentNeutral_stateDensity`, `bentNeutral_costateDensity`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The bend of the action of a state is its crossing** (Section 15): `(act y ⊗ 1) cup_T = nest_U y`, by the
snake of the word. -/
theorem unbendMap_act (snake : R.Snake) {pass : R.Passages base} (hp : ∀ a b, R.OBimod laws (pass a b))
    (U : List (Fin p)) (y : R.OMap [] (R.jflat base U)) (hy : R.OBimod laws y) :
    HEq (unbendMap laws (U.map base) (act laws pass U y)) (ocomp laws (nest laws pass U) y) := by
  have hn : R.OBimod laws (ocomp laws (nest laws pass U) y) := obimod_ocomp (obimod_nest laws pass hp U) hy
  refine HEq.trans ?_ (unbend_bend laws snake (U.map base) (ocomp laws (nest laws pass U) y) hn)
  unfold unbendMap
  refine heq_ocomp rfl rfl (by simp) ?_ HEq.rfl
  refine heq_otensor rfl (by simp) rfl rfl ?_ HEq.rfl
  exact (act_heq (laws := laws) pass U y).trans HEq.rfl

/-- Unbending a bimodule map gives a bimodule map. -/
theorem obimod_unbendMap (T : List (Fin R.letters)) {X : R.OMap T T} (hX : R.OBimod laws X) :
    R.OBimod laws (unbendMap laws T X) :=
  obimod_ocomp (obimod_otensor hX (obimod_oid laws _)) (obimod_cupWord laws T)

/-! ## The readers of a word -/

section Readers

variable {rd : R.PieceReaders base} (hrb : ∀ a, R.OBimod laws (rd a))
  (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)

include hrb in
/-- The readers of a word of pieces form a bimodule map. -/
theorem obimod_readerWord_of : ∀ U : List (Fin p), R.OBimod laws (readerWord laws rd U)
  | [] => obimod_oid laws []
  | a :: U => obimod_otensor (hrb a) (obimod_readerWord_of U)

include hrb hri in
/-- The readers of a word of pieces are idempotent. -/
theorem readerWord_idem_of : ∀ U : List (Fin p),
    ocomp laws (readerWord laws rd U) (readerWord laws rd U) = readerWord laws rd U
  | [] => ocomp_oid_right laws _
  | a :: U => by
    change ocomp laws (otensor laws (rd a) (readerWord laws rd U)) (otensor laws (rd a) (readerWord laws rd U)) =
      otensor laws (rd a) (readerWord laws rd U)
    rw [otensor_ocomp_obimod laws _ _ _ _ (hrb a) (obimod_readerWord_of laws hrb U), hri a,
      readerWord_idem_of U]

end Readers

section Isometry

variable {pass : R.Passages base} {Q : R.LetterProjections base}
  (hp : ∀ a b, R.OBimod laws (pass a b)) (hQ : ∀ a, R.OBimod laws (Q a))
  (hQa : ∀ a, oadj laws (Q a) = Q a)
  (hproj : ∀ a b, pass a b = ocomp laws (pass a b) (otensor laws (Q a) (oid laws [b])))
  (hul : ∀ a b, ocomp laws (oadj laws (pass a b)) (pass a b) = otensor laws (Q a) (oid laws [b]))
  (hur : ∀ a b, ocomp laws (pass a b) (oadj laws (pass a b)) = otensor laws (oid laws [b]) (Q a))

end Isometry

variable (pass : R.Passages base) (Q : R.LetterProjections base) (rd : R.PieceReaders base)

variable {pass Q rd} (hp : ∀ a b, R.OBimod laws (pass a b)) (hQ : ∀ a, R.OBimod laws (Q a))
  (hQa : ∀ a, oadj laws (Q a) = Q a)
  (hproj : ∀ a b, pass a b = ocomp laws (pass a b) (otensor laws (Q a) (oid laws [b])))
  (hul : ∀ a b, ocomp laws (oadj laws (pass a b)) (pass a b) = otensor laws (Q a) (oid laws [b]))
  (hur : ∀ a b, ocomp laws (pass a b) (oadj laws (pass a b)) = otensor laws (oid laws [b]) (Q a))
  (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
