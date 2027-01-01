module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Band

/-!
# Rule 2 at a letter of a crossing wrap regrouped at its outer letter (Lemma 14.51)

In the proof of Lemma 14.51 a string wrapping a disc with a port crossed by the string is taken letter by letter from
the outside in: Rule 2 is applied once for each letter, the map `Ω` of each letter including its cup and its crossings
with the colour wires of the port. When the value at the lifts of the term of a disc is, on equal words, that of the
gate `G` of its outer letter followed by the identities of the letter and its dual around a disc `W` (the wrap by the
rest of the string), the value of the disc at a station is `Ω` of the gate at the value of `W` at the image of the
station under the matching of the dual letter (`stationRow_letter_step`). The maps of the letters compose
(`stationRow_letter_cons`).

* `stationRow_letter_step`: **Rule 2 at the outer letter of a regrouped disc**;
* `stationRow_letter_cons`: the maps of the letters compose along the string.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

set_option maxHeartbeats 1600000 in
/-- **Rule 2 at the outer letter of a regrouped disc** (Lemma 14.51, once for each letter from the outside in): let the
value at the lifts of the term `E` of a disc at the labels `μ` be, on equal words, that of the gate `G` of its outer
letter `fa` (dual `da`) followed by the identities of the letter and its dual around a disc `W : uX → wX`, at
consistent labels `ℓ`. The letters of the front being lines, the value of the disc at the station `c` is `Ω` (the map of
the wrap with the gate `G`) of the value of `W` at the image `c₂` of `c` under the matching of the dual letter. -/
theorem stationRow_letter_step {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {P v uX wX : List (Fin n)} (fa da : Fin n)
    (E : Expr S P v) (μ : Expr.Labels R.Perms readers E) (G : Expr S P ([fa] ++ (uX ++ [da])))
    (W : Expr S uX wX)
    (ℓ : Expr.Labels R.Perms readers
      (Expr.comp G (Expr.tensor (Expr.id (S := S) [fa]) (Expr.tensor W (Expr.id [da])))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp G (Expr.tensor (Expr.id [fa]) (Expr.tensor W (Expr.id [da])))) ℓ)
    (hv : v = [fa] ++ (wX ++ [da]))
    (hU : HEq (T.unitL laws mat A readers hreaders ρ E μ)
      (T.unitL laws mat A readers hreaders ρ
        (Expr.comp G (Expr.tensor (Expr.id (S := S) [fa]) (Expr.tensor W (Expr.id [da])))) ℓ))
    (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers) (htX : tX.letters = wX)
    (hw : TSel.letters ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) = v)
    (hl : ∀ x ∈ T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ),
      M.isLine x.1)
    (c c₂ : Fin M.blocks) (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j] c = some c₂) :
    stationRow ML T mat A readers hreaders ρ E μ ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) hw c =
      wrapMap ML T mat A readers hreaders
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ P ρ * 1) ρ G ℓ.2.1 1 1))
        ρ (leftLift T.σ (wX ++ [da]) ρ) (Expr.top W ℓ.2.2.2.2.2.1) fa da uX i j c c₂
        (stationRow ML T mat A readers hreaders (leftLift T.σ [da] ρ) W ℓ.2.2.2.2.2.1 tX htX c₂) := by
  rw [stationRow_eq_of_heq_unitL ML ρ hv E _ μ ℓ hU _ hw c]
  exact rule2 hA hT ρ fa da G W ℓ hc i j tX htX hl c c₂ hc₂

end SymPlGH.Paper.StepsDiscs
