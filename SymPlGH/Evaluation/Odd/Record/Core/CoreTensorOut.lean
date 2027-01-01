module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportSegment
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeLifted
public import SymPlGH.Evaluation.Odd.Record.Row.RowReach

/-!
# The output left blocks at the tensor products of a core

Lemma 14.36 (every requested column stays in `C_0`; a change of column at a tensor runs through
an old word), Lemmas 14.36 and 14.37, read in the labelled frame of Section 14.

An entry `(g, r)` representing a probe row at a selected word and a column `c` has the output left block of `r` as the
left block at `c` of the selected word (`ProbeTables.outLeft_of_represents_mrow`, from the support of the
representatives and of the probe rows). At a tensor product `f ⊗ g` whose right arm represents its probe row at the
lifts, on the typed selected output word of `g` at its left lift, of line letters, the output left block of a nonzero
entry of the right arm is therefore the left block at the column of a selected word of line letters read from the left
lift of the output of `g` (`CoreVisit.tensorOut_of_represents`, `coreTensor_hout`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-- **The output left block of a representing entry is the left block of the selected word**
(Lemmas 14.36 and 14.37): an
entry `(g, r)` representing the probe row of a matrix at a selected word and a column has the output left block of
`r` as the left block of the selected word at the column. -/
theorem ProbeTables.outLeft_of_represents_mrow (ML : MultLines M hsize) (P : ProbeTables M hsize Λ val)
    {u v : List (Fin R.letters)} (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (sv : SelWord R) (ev : sv.letters = v) (col : Fin M.blocks) {g₂ : Λ} {r' : Fin P.n}
    (h : P.Represents (some (some (g₂, r'))) (ML.mrow V sv ev col)) : M.leftOf sv col = some (P.outLeft r') := by
  obtain ⟨p, o, q, hne⟩ : ∃ p o q, P.rep r' p o q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact P.rep_ne r' (funext fun p => funext fun o => funext fun q => hall p o q)
  have hval : ML.mrow V sv ev col p o q = ((val g₂ : L.Kˣ) : L.K) * P.rep r' p o q := by
    rw [← h.2]
    rfl
  have hm : ML.mrow V sv ev col p o q ≠ 0 := by
    rw [hval]
    exact mul_ne_zero (Units.ne_zero _) hne
  obtain ⟨-, hq, hb⟩ := ML.mrow_ne_zero V sv ev col p o q hm
  rw [← hq, hb, (P.rep_support r' p o q hne).2]

section Tensor

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  (T : LiftedLetters R n H) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (ML : MultLines M hsize)
  (Wk : CoreWalk R S H d mv Z) (Ev : CoreEval Wk M hsize Λ val)

/-- **The output left block at a tensor product from the row of its right arm** (Section 14 and Lemma 14.36): when the
entry of the right arm `g` of a tensor product at a column represents a probe row at the typed selected
output word of `g` at its left lift, of line letters, a nonzero entry has its output left block as the left block at
the column of a selected word of line letters read from the left lift of the output of `g`. -/
theorem CoreVisit.tensorOut_of_represents (w : CoreVisit.Of Wk) (f g : CExpr S) {W : List (Fin n)}
    (hW : Wk.outP g = wordPerm T.σ W) (col : Fin M.blocks) (z : Z) (g₂ : Λ) (r' : Fin Ev.P.n) (tv : TSel readers)
    (htv : tv.map Sigma.fst = W) {u : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim (T.word W (leftLift T.σ W w.row.ρ))) (R.Reg × WordIdx R.letterDim u) L.K)
    (hrep : Ev.P.Represents (CoreVisit.entryOf Wk Ev (CoreVisit.armTR Wk w f g) z col)
      (ML.mrow V (T.selWord readers hreaders tv (leftLift T.σ W w.row.ρ))
        (T.letters_selWord readers hreaders tv _ htv) col))
    (hl : ∀ x ∈ T.selWord readers hreaders tv (leftLift T.σ W w.row.ρ), M.isLine x.1)
    (he : CoreVisit.entryOf Wk Ev (CoreVisit.armTR Wk w f g) z col = some (some (g₂, r'))) :
    ∃ (W : List (Fin n)) (posW : (i : Fin (T.word W (leftLift T.σ W w.row.ρ)).length) →
        Fin (R.readerCount ((T.word W (leftLift T.σ W w.row.ρ)).get i))),
      leftLift T.σ W w.row.ρ = permLift (Wk.outP g) w.row.ρ ∧
      (∀ x ∈ T.word W (leftLift T.σ W w.row.ρ), M.isLine x) ∧
      M.leftOf (selectedAt (T.word W (leftLift T.σ W w.row.ρ)) posW) col = some (Ev.P.outLeft r') := by
  have hlet := T.letters_selWord readers hreaders tv (leftLift T.σ W w.row.ρ) htv
  obtain ⟨posW, hpos⟩ := exists_selectedAt (T.word W (leftLift T.σ W w.row.ρ))
    (T.selWord readers hreaders tv (leftLift T.σ W w.row.ρ)) hlet
  refine ⟨W, posW, by rw [hW]; rfl, ?_, ?_⟩
  · intro x hx
    rw [← hlet] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hl y hy
  · rw [hpos]
    rw [he] at hrep
    exact Ev.P.outLeft_of_represents_mrow ML V _ hlet col hrep

variable {N q : ℕ} {Wk' : CoreWalk R S H d mv (Fin N → Fin q)} (Ev' : CoreEval Wk' M hsize Λ val)
  (leafL : ℕ → Bool) (nC : ℕ) (carries : Fin S.coupons → Bool) (p₀ : CoreVisit.Of Wk' × ℕ × ℕ)
  (D : (Fin N → Fin q) → Prop)

end Tensor

end SymPlGH.Evaluation.Odd.Record
