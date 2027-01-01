module

public import SymPlGH.Even.Direct.TD.TDLeafBridges
public import SymPlGH.Even.Direct.Lifted.LiftedElimCap
public import SymPlGH.Even.Direct.Lifted.LiftedElimRotStep

/-!
# The runs of the lifted elimination typed at the typed datum

Lemmas 14.24, 14.34 and 14.37, on the elimination of Lemma 14.34, read at the lifts.

At the typed datum the running lift of a run of a port at the lifts is the lift of the port moved on the left by the
permutation of the letters of the runs before it (`runLiftL_rdTD`). With the ports read from the left lifts of their
words, a port of a row read at a right lift `ρ`, its right end at the left lift of the rest of the row, is at the left
lift of the row from the port on (`portLift_rowPortLift`). So a run of a state typed from the lifts of its ports read
at `ρ`, the members read at the twists `lf` of the leaves and `ν` of the frames, is typed at the typed datum at every
value of these twists (`runTypedL_of_segTyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Lifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram} (addr : ℕ → ℕ)

include T in
/-- **The permutation of the word of a row at the lifts** is that of its letters, when the output permutations are
those of the words. -/
theorem rowPermL_eq (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) :
    ∀ row : List (ℕ × Bool), rowPermL outP addr row = wordPerm T.σ (rowWordLetters X ws addr row)
  | [] => rfl
  | q :: row => by
      rw [rowPermL, rowPermL_eq hout row, portPermL_eq addr hout, rowWordLetters_cons, wordPerm_append]

/-- **A port of a row read at a right lift is at the left lift of the row from the port on**: the port read from the
left lift of its word, its right end at the left lift of the rest of the row. -/
theorem portLift_rowPortLift (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (row : List (ℕ × Bool))
    (ρ : H) {k : ℕ} (hk : k < row.length) :
    permLift (portPermL outP addr (row.getD k (0, false))) (permLift (rowPermL outP addr (row.drop (k + 1))) ρ) =
      rowPortLift T X ws addr row ρ k := by
  have hd : row.drop k = row.getD k (0, false) :: row.drop (k + 1) := by
    rw [List.getD_eq_getElem _ _ hk]
    exact List.drop_eq_getElem_cons hk
  simp only [permLift, rowPortLift, leftLift, hd, ← mul_assoc, ← mul_inv_rev]
  rw [rowPermL_eq T addr hout (row.drop (k + 1)), portPermL_eq addr hout, rowWordLetters_cons, wordPerm_append]

end Lifts

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **The running lift of a run at the lifts at the typed datum** is the lift of its port after the segments before
it. -/
theorem runLiftL_rdTD (pl : H → ℕ × Bool → H) (segs : ℕ → List (ℕ × Bool)) (lam : H) (q : ℕ × Bool) (j : ℕ) :
    (runLiftL P (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ) pl segs lam q j : H) =
      wordPerm T.σ (segsLetters lo P ((portSegsW segs q).take j)) * pl lam q := by
  unfold runLiftL MemberReading.afterSegs
  rw [after_rdTD]
  rfl

/-- **A run of a state at the lifts is typed at the typed datum** at every value whose leaves have twists `lf` and
whose frames have twists `ν`, when it is typed from the lift of its port read at `ρ`, the members read at `lf` and
`ν`: the port read from the left lift of its word, its right end at the left lift of the rest of the row. -/
theorem runTypedL_of_segTyped (X : CompressedExpansion R₀.signature) (hX : X.letterOf = lo) {ws : WordProgram}
    {outP : CExpr R₀.signature → H} (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (addr : ℕ → ℕ)
    (segs : ℕ → List (ℕ × Bool)) (row : List (ℕ × Bool)) (ρ : H) {k : ℕ} (hk : k < row.length) (j : ℕ) (m : AccTerm)
    {lf ν : ℕ → H}
    (h : SegTyped T X.letterOf st (fun h => (pv h).right) P (portSegsW segs (row.getD k (0, false)))
      (rowPortLift T X ws addr row ρ k) j (m.eval lf ν))
    {leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H} (hl : ∀ i, (leaf i).right = lf i)
    (hf : ∀ f, (fr f).right = ν f) :
    TypesPort T lo st (fun h => (pv h).right) P ((portSegsW segs (row.getD k (0, false))).getD j (0, false))
      ((id (runLiftL P (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ)
          (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs
          (permLift (rowPermL outP addr (row.drop (k + 1))) ρ) (row.getD k (0, false)) j) : H) *
        (m.eval leaf fr).right) := by
  subst hX
  rw [runLiftL_rdTD, right_eval_twists T hτ hl hf, portLift_rowPortLift T addr hout row ρ hk]
  exact h

end TD

end SymPlGH.Record.Direct
