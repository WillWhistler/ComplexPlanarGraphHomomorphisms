module

public import SymPlGH.Paper.Section14StepsDualCarrier

/-!
# Numbered strings and their duals (Lemma 14.38(c))

A numbered letter of a family of label wires (`NumLetter`): a carrier `X`, a projection `Θ` on
`N ⊗ X` commuting with both actions, and a bijection `λ` of the simple summands of `N` such that the
range of `Θ` is zero between `γ` and `γ'` unless `γ' = λ(γ)`, and has the multiplicity one then.

* `NumLetter.concat`: the string `X X'` of two letters, with the projection `(Θ ⊗ 1) P_X⁻¹(1 ⊗ Θ')P_X`,
  is a letter with the composed matching `λ' ∘ λ` (Lemma 14.38(b));
* `NumLetter.dual`: the dual `X^∨` with the mate `Θ^∨` is a letter with the inverse matching
  (Lemma 14.33);
* `numString`, `dualNumString`: the string of a nonempty list of letters, and the string of the duals of
  its letters in the reverse order;
* `numString_matching`, `dualNumString_matching` (**Lemma 14.38(c)**): a pure numbered string has the
  composite of the matchings of its letters, and its dual has the inverse bijection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDualStrings

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsSingleParts
open SymPlGH.Paper.StepsFamilySingle SymPlGH.Paper.StepsNumberedStrings SymPlGH.Paper.StepsStringsFamily
open SymPlGH.Paper.StepsNumberedMultiplicities SymPlGH.Paper.StepsDualParts SymPlGH.Paper.StepsDualCarrier
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
  (W : Wedderburn (famAlg R))

/-- **A numbered letter**: a carrier `X` of the family, a projection `Θ` on `N ⊗ X` commuting with
both actions, and its matching `λ`: the range of `Θ` is zero between `γ` and `γ'` unless
`γ' = λ(γ)`, and has the multiplicity one then. -/
structure NumLetter where
  X : Type
  [fX : Fintype X]
  [dX : DecidableEq X]
  P : F.Carrier X
  Θ : Matrix (Fin k × X) (Fin k × X) ℂ
  comm : (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass P sort R.ι) Θ
  idem : Θ * Θ = Θ
  lam : W.B ≃ W.B
  mult : ∀ b c, pairMult (famAlg R) W (F.compPass P sort R.ι) (LinearMap.range Θ.mulVecLin) b c =
    if c = lam b then 1 else 0

attribute [instance] NumLetter.fX NumLetter.dX

variable {R W}

/-- **The string of two letters** (Lemma 14.38(b)): on the carrier `X X'`, the projection
`(Θ ⊗ 1) P_X⁻¹ (1 ⊗ Θ') P_X`, with the composed matching `λ' ∘ λ`. -/
def NumLetter.concat (l m : NumLetter R W) : NumLetter R W where
  X := l.X × m.X
  P := l.P.tensor m.P
  Θ := reNg (l.Θ ⊗ₖ (1 : Matrix m.X m.X ℂ)) * strTg (F.compPass l.P sort R.ι) m.Θ
  comm := (fam_string_multiplicity R full W l.P m.P l.Θ l.comm l.idem m.Θ m.comm m.idem).1
  idem := (fam_string_multiplicity R full W l.P m.P l.Θ l.comm l.idem m.Θ m.comm m.idem).2.1
  lam := l.lam.trans m.lam
  mult := fun b c => by
    rw [string_mult_bij _ _ _ (fam_string_multiplicity R full W l.P m.P l.Θ l.comm l.idem m.Θ m.comm
      m.idem).2.2 m.lam m.mult b c, l.mult]
    simp only [Equiv.trans_apply, Equiv.symm_apply_eq]
    congr

/-- **The dual letter** (Lemma 14.33): the dual carrier `X^∨` with the mate `Θ^∨`, which has the
inverse matching. -/
def NumLetter.dual (l : NumLetter R W) : NumLetter R W where
  X := l.X
  P := dualCarrier l.P
  Θ := cupMate (famAlg R) (F.compPass l.P sort R.ι) l.Θ
  comm := fam_cupMate_commutes R full l.P l.comm
  idem := cupMate_idem (famPass R full l.P).proj (famPass R full l.P).iso (famPass R full l.P).coiso
    (famPass R full l.P).unit (fam_unit_inNum R) (fam_rightLinear R l.P l.comm) l.comm.1.1 l.idem
  lam := l.lam.symm
  mult := fam_dual_matching R full l.P W l.comm l.idem l.lam l.mult

/-- **The string of a nonempty list of letters** `l, m₁, …, m_r`: `l (m₁ (⋯ m_r))`. -/
def numString : NumLetter R W → List (NumLetter R W) → NumLetter R W
  | l, [] => l
  | l, m :: rest => l.concat full (numString m rest)

/-- The composite of the matchings of the letters, the first letter applied first. -/
def compMatching : NumLetter R W → List (NumLetter R W) → W.B ≃ W.B
  | l, [] => l.lam
  | l, m :: rest => l.lam.trans (compMatching m rest)

theorem numString_lam (l : NumLetter R W) (L : List (NumLetter R W)) :
    (numString full l L).lam = compMatching l L := by
  induction L generalizing l with
  | nil => rfl
  | cons m rest ih => simp only [numString, compMatching, NumLetter.concat, ih]

/-- **The dual of a string**: the string of the duals of its letters in the reverse order. -/
def dualNumString (l : NumLetter R W) (L : List (NumLetter R W)) : NumLetter R W :=
  match (l :: L).reverse.map (NumLetter.dual full) with
  | [] => (NumLetter.dual full l)
  | d :: ds => numString full d ds

theorem compMatching_append (l : NumLetter R W) (L : List (NumLetter R W)) (m : NumLetter R W) :
    compMatching l (L ++ [m]) = (compMatching l L).trans m.lam := by
  induction L generalizing l with
  | nil => rfl
  | cons a rest ih => simp only [List.cons_append, compMatching, ih, Equiv.trans_assoc]

theorem compMatching_dual_reverse : ∀ (l : NumLetter R W) (L : List (NumLetter R W)),
    ∀ d ds, (l :: L).reverse.map (NumLetter.dual full) = d :: ds →
      compMatching d ds = (compMatching l L).symm
  | l, [], d, ds, h => by
      simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | l, m :: rest, d, ds, h => by
      have e : (l :: m :: rest).reverse.map (NumLetter.dual full) =
          (m :: rest).reverse.map (NumLetter.dual full) ++ [NumLetter.dual full l] := by
        simp [List.reverse_cons]
      rw [e] at h
      obtain ⟨d', ds', h'⟩ : ∃ d' ds', (m :: rest).reverse.map (NumLetter.dual full) = d' :: ds' := by
        cases hh : (m :: rest).reverse.map (NumLetter.dual full) with
        | nil => simp at hh
        | cons d' ds' => exact ⟨d', ds', rfl⟩
      rw [h', List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [compMatching_append, compMatching_dual_reverse m rest d' ds' h']
      simp only [compMatching]
      ext b
      simp [NumLetter.dual]

theorem dualNumString_lam (l : NumLetter R W) (L : List (NumLetter R W)) :
    (dualNumString full l L).lam = (compMatching l L).symm := by
  unfold dualNumString
  split
  · rename_i h; simp at h
  · rename_i d ds h
    rw [numString_lam, compMatching_dual_reverse full l L d ds h]

/-- **Lemma 14.38(c), the string**: a pure numbered string, the string of the letters `l, m₁, …, m_r`,
has the composite of their matchings: its multiplicity at `(γ, γ')` is one if `γ'` is the image of
`γ` under the composite and zero otherwise. -/
theorem numString_matching (l : NumLetter R W) (L : List (NumLetter R W)) (b c : W.B) :
    pairMult (famAlg R) W (F.compPass (numString full l L).P sort R.ι)
      (LinearMap.range (numString full l L).Θ.mulVecLin) b c =
        if c = compMatching l L b then 1 else 0 := by
  rw [(numString full l L).mult, numString_lam]

/-- **Lemma 14.38(c), the dual**: the dual of a pure numbered string, the string of the duals of its
letters in the reverse order, has the inverse bijection. -/
theorem dualNumString_matching (l : NumLetter R W) (L : List (NumLetter R W)) (c b : W.B) :
    pairMult (famAlg R) W (F.compPass (dualNumString full l L).P sort R.ι)
      (LinearMap.range (dualNumString full l L).Θ.mulVecLin) c b =
        if b = (compMatching l L).symm c then 1 else 0 := by
  rw [(dualNumString full l L).mult, dualNumString_lam]

/-- **A numbered part as a letter** (Lemma 14.32): for a decomposition of a carrier `X` by the wire
`L_s` as in Lemma 14.32, the numbered part `Θ_j` with its matching. -/
def numberedLetter {Y : Type} [Fintype Y] [DecidableEq Y] (s : σ) (P : F.Carrier Y)
    (θ : Matrix Y (F.X s × Y) ℂ) (hθ : CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor P) P θ)
    (herm : ∀ a, (NumWires.decQ θ a).IsHermitian)
    (idem : ∀ a, NumWires.decQ θ a * NumWires.decQ θ a = NumWires.decQ θ a)
    (sum : ∑ a, NumWires.decQ θ a = 1) (rank : ∀ a, (NumWires.decQ θ a).rank ≤ 1)
    (Q' : F.X s → Matrix Y Y ℂ) (carried : (famWires R full).IsCarried (F.compPass P sort R.ι) θ Q')
    (rank' : ∀ a, (Q' a).rank ≤ 1) (hcard : Fintype.card Y = Fintype.card (F.X s))
    (j : Fin (F.slotCount sort s)) : NumLetter R W where
  X := Y
  P := P
  Θ := (famWires R full).Theta θ j
  comm := fam_Theta_commutes R full s P θ hθ j
  idem := by rw [((famWires R full).Theta_parts θ herm idem sum).2.2.1 j j]; simp
  lam := ((StepsNumberedPieces.fam_numberedParts_matching R full W s P θ hθ herm idem sum rank Q' carried
    rank' hcard).2.2 j).choose
  mult := ((StepsNumberedPieces.fam_numberedParts_matching R full W s P θ hθ herm idem sum rank Q' carried
    rank' hcard).2.2 j).choose_spec.2

end SymPlGH.Paper.StepsDualStrings
