module

public import SymPlGH.Even.Direct.Elim.ElimOwnerInnerStarts

/-!
# The ends of an owner read by start variables are typed

Lemma 14.34 (an occurrence starts the strands of its outputs, each read by a
start reader), Lemma 14.37, at the typed datum (Lemma 14.37: the start reader of a label reads its
start letter at its lift).

An end of a coupon of an owner recipe read by a start variable, the segment of its letter a letter node, is typed by
the unit (`endTyped_readerEnd`) when the variable reads the letter of the end at the lift of the end in its coupon
expression: the start readers read every start mark of the node, and the mark of the carried position reading the
segment of the end has the label of its letter. The output letters of an occurrence of empty input are read so, at the
places of the output (`readerLift_occ`), also at a decoder off its leg (`readerLift_dec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {NT : NodeTables R₀.signature} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
  {st : ℕ × ℕ → H × Fin R₀.letters} {tw : ℕ → H} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}

/-- **An end of a coupon read by a start variable is typed by the unit** Lemmas 14.34 and 14.37: the variable
of the carried position reading the segment of the end, a start mark of the node, reads the letter of the end at the
lift of the end in its coupon expression, and the segment of the end is a letter node. -/
theorem endTyped_readerEnd
    (hdual : ∀ x : Letter,
      RT.letterSort (T.lo (T.σ (X.letterOf x)) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo 1 (X.letterOf x)))
    {r : Recipe} (hnd : r.addresses.Nodup) {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) {y : ℕ × ℕ} {b : Bool}
    (hy : y.1 = c.2.1 ∨ y.1 = c.2.2) (ρ : H) {mk : StartMarks} {cn : CExpr R₀.signature}
    (hcn : ∀ j < (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ).length,
      (varLifts T X ws cn ρ)[j]? = (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ)[j]?)
    (hreads : ReadsAt T X ws st mk cn ρ) {e : AccTerm × (ℕ × ℕ × Bool) × ℕ} (hmark : (carriedLabel P e, e.2.2) ∈ mk.1)
    (hseg : e.2.1 = segRef segs ra y) {j₀ : ℕ} (hvar : e.2.2 = atomVar ws NT ra cutsAt r c.2.2 + j₀)
    (hj₀ : j₀ < nVars (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2))) {p : Letter × (ℕ × ℕ)}
    (hn : P.node ((segs (ra y.1)).getD y.2 (0, false, false, 0)).1 = .letter p) {d : DecoLetter}
    (hdeco : decoWordAt P ((segs (ra y.1)).getD y.2 (0, false, false, 0)).1
      ((segs (ra y.1)).getD y.2 (0, false, false, 0)).2.1 = [d])
    (hlift : (varLifts T X ws (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2))
        (atomLift T X ws NT ra cutsAt r ρ c.2.2))[j₀]? = some (some (X.letterOf d.1),
        endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) (atomLift T X ws NT ra cutsAt r ρ y.1) (y, b))) :
    EndTyped T X ws NT ra cutsAt st tw P segs r ρ 1 (y, b) := by
  have hv : (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ)[e.2.2]? =
      some (some (X.letterOf d.1), endLift T X ws NT ra cutsAt r ρ (y, b)) := by
    rw [hvar, varLifts_coupon_atom r hnd c hc ρ j₀ hj₀, hlift, endLift_coupon_atom r hnd c hc ρ (y, b) hy]
  have hlt : e.2.2 < (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ).length :=
    (List.getElem?_eq_some_iff.mp hv).1
  have hst := hreads _ hmark _ _ ((hcn _ hlt).trans hv)
  have hlab : carriedLabel P e = d.2.1 := by
    unfold carriedLabel
    rw [hseg]
    simp only [segRef]
    rw [hdeco]
    rfl
  rw [hlab] at hst
  exact endTyped_of_start hdual (endDual_coupon_atom r hnd c hc (y, b) hy) ρ hn hdeco hst

/-- **The output letters of an occurrence of empty input are read at their places** in the output of the occurrence:
the variable `1 + i` reads the letter `i` at the lift of its place. -/
theorem readerLift_occ {c : ℕ × ℕ × ℕ} (hL : NT.listOne c.1 = false) {k : Fin R₀.signature.coupons}
    (hk : NT.occOf c.1 (ws.word (ra c.2.1)) (ws.word (ra c.2.2)) = some k)
    (hdl : decoderLeg NT ws c.1 (ra c.2.2) k = none) (hin : R₀.signature.input k = [])
    (hout : R₀.signature.output k = (ws.word (ra c.2.2)).map X.letterOf) {i : ℕ}
    (hi : i < (ws.word (ra c.2.2)).length) (ρ : H) :
    (varLifts T X ws (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) ρ)[1 + i]? =
      some (some (X.letterOf (ws.word (ra c.2.2))[i]),
        endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) ρ ((c.2.2, i), false)) := by
  have hce : couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2) = occExpr k := by
    simp [couponExpr, hL, hk, hdl]
  have hi' : i < (R₀.signature.output k).length := by rw [hout, List.length_map]; exact hi
  rw [hce, varLifts_occExpr_output T X ws k hin ρ i hi']
  simp [endLift, placeLift_eq_drop, outLettersC, portWordAt, hout]

/-- **The output letters of a decoder off its leg are read at their places** in the output of the occurrence. -/
theorem readerLift_dec {c : ℕ × ℕ × ℕ} (hL : NT.listOne c.1 = false) {k : Fin R₀.signature.coupons}
    (hk : NT.occOf c.1 (ws.word (ra c.2.1)) (ws.word (ra c.2.2)) = some k) {r' : ℕ}
    (hdl : decoderLeg NT ws c.1 (ra c.2.2) k = some r') (hin : R₀.signature.input k = [])
    (hout : R₀.signature.output k = (ws.word (ra c.2.2)).map X.letterOf)
    (hleg : R₀.signature.output k = (R₀.signature.output k).dropLast ++ (portWordAt ws (r', false)).map X.letterOf)
    {i : ℕ} (hi : i < (R₀.signature.output k).dropLast.length) (ρ : H) :
    (varLifts T X ws (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) ρ)[1 + i]? =
      some (some (X.letterOf ((ws.word (ra c.2.2)).getD i (0, false))),
        endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) ρ ((c.2.2, i), false)) := by
  have hce : couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2) = decoderExpr k r' := by
    simp [couponExpr, hL, hk, hdl]
  have hi' : i < (R₀.signature.output k).length := by
    have := (R₀.signature.output k).length_dropLast
    omega
  have hiw : i < (ws.word (ra c.2.2)).length := by rw [hout, List.length_map] at hi'; exact hi'
  rw [hce, varLifts_decoderExpr_output T X ws k hin r' hleg ρ i hi hi']
  simp [endLift, placeLift_eq_drop, outLettersC, portWordAt, hout, List.getElem?_eq_getElem hiw]

end Typed

end SymPlGH.Record.Direct
