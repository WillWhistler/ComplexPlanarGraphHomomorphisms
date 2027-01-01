module

public import SymPlGH.Even.Record.ActionReaderRight
public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
public import SymPlGH.Evaluation.Odd.Record.MoritaLinesLift

/-!
# The lines of the even record datum

See Section 13.

On the old letters with the opened readers of their actions (`withActionReaders`), the reader of a
letter `a` at the slot `i` of its sort `s` is `Θ_i = ∑_x R(h_(i,x)) ⊗ ρ_x` with the coordinate
idempotents `h_(i,x) = γ_i(e_x)`, and:

* `actionReader_star`: `Θ_i c^* = ∑_x (L(h_(i,x)) ⊗ 1) c^* (ρ_x ⊗ 1)` for the compressed passage `c`
  of the frame through the letter (the identity behind the right linearity, Lemma 13.23);
* `evenReader_carried`: in the right-free coordinates `c Θ_i c^* = ∑_x' E'_x' ⊗ L(h_(i,x'))`, the
  carried fibres `E'_x' = ∑_x B_(x'x) ρ_x` built from the passage of the code `s` through the
  letter (Lemma 13.23);
* `evenTwoSidedLine`: a letter whose fibres `ρ_x` and carried fibres `E'_x` are projections of rank at
  most one (Lemma 13.23: `E_J W = ℂ v_J`, carried to itself by `τ_r`; Lemma 13.23: `W P_g`, carried to
  `P_g W`) is two-sided of rank one, hence a partial Morita line of multiplicity one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- **The opened reader of a natural action against the inverse passage**, entrywise
(Lemma 13.23): `∑ₓ (R(h_(i,x)) ⊗ ρₓ) c' = ∑ₓ (L(h_(i,x)) ⊗ 1) c' (ρₓ ⊗ 1)`. -/
theorem openedActionReader_star {Y : Type} [Fintype Y] [DecidableEq Y] {P : F.Carrier Y} {s : σ}
    (ρ : F.Reader P s) (i : Fin (F.slotCount sort s)) (t : Fin k) (y y' : Y) (w : Fin k) :
    ∑ x, ∑ u, ∑ y₁, rightMulM (F.compMulOf sort R.ι) (slotIdem R s i x) t u * ρ.proj x y y₁ *
        (F.compPass P sort R.ι)ᴴ (u, y₁) (y', w) =
      ∑ x, ∑ u, ∑ y₂, leftMulM (F.compMulOf sort R.ι) (slotIdem R s i x) t u *
        (F.compPass P sort R.ι)ᴴ (u, y) (y₂, w) * ρ.proj x y₂ y' := by
  rw [slotIdem_eq_compSlotCols]
  set j := F.slotAt sort s i
  calc ∑ x, ∑ u, ∑ y₁, rightMulM (F.compMulOf sort R.ι) (fun a => compSlotCols R s j a x) t u *
          ρ.proj x y y₁ * (F.compPass P sort R.ι)ᴴ (u, y₁) (y', w)
      = ∑ x, ∑ u, rightMulM (F.compMulOf sort R.ι) (fun a => compSlotCols R s j a x) t u *
          ∑ w₂, ∑ x₁, ∑ y₂, (F.compPass (F.lineCarrier s) sort R.ι)ᴴ (u, x) (x₁, w₂) *
            (F.compPass P sort R.ι)ᴴ (w₂, y) (y₂, w) * ρ.proj x₁ y₂ y' := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
        rw [← reader_coaction_apply R ρ u x y y' w, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ w₂, ∑ x₁, ∑ y₂, (∑ u, ∑ x, rightMulM (F.compMulOf sort R.ι)
          (fun a => compSlotCols R s j a x) t u * (F.compPass (F.lineCarrier s) sort R.ι)ᴴ (u, x) (x₁, w₂)) *
          ((F.compPass P sort R.ι)ᴴ (w₂, y) (y₂, w) * ρ.proj x₁ y₂ y') := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.2.1, p.1),
          fun q => (q.2.2.2.2, q.2.2.2.1, q.1, q.2.1, q.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
        rw [← compSlotCols_leftMul]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The opened reader against the inverse passage**, matrix form. -/
theorem actionReader_star {Y : Type} [Fintype Y] [DecidableEq Y] {P : F.Carrier Y} {s : σ}
    (ρ : F.Reader P s) (i : Fin (F.slotCount sort s)) :
    actionReader (F.compMulOf sort R.ι) (slotIdem R s i) ρ.proj * (F.compPass P sort R.ι)ᴴ =
      ∑ x, (leftMulM (F.compMulOf sort R.ι) (slotIdem R s i x) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (F.compPass P sort R.ι)ᴴ * (ρ.proj x ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
  ext ⟨t, y⟩ ⟨y', w⟩
  have st := openedActionReader_star R ρ i t y y' w
  have L : (actionReader (F.compMulOf sort R.ι) (slotIdem R s i) ρ.proj * (F.compPass P sort R.ι)ᴴ) (t, y) (y', w)
      = ∑ x, ∑ u, ∑ y₁, rightMulM (F.compMulOf sort R.ι) (slotIdem R s i x) t u * ρ.proj x y y₁ *
          (F.compPass P sort R.ι)ᴴ (u, y₁) (y', w) := by
        simp only [actionReader, Matrix.mul_apply, Matrix.sum_apply, kroneckerMap_apply,
          Fintype.sum_prod_type, Finset.sum_mul]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun p => (p.2.2, p.1, p.2.1), fun q => (q.2.1, q.2.2, q.1),
          fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk])
  have Rr : (∑ x, (leftMulM (F.compMulOf sort R.ι) (slotIdem R s i x) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (F.compPass P sort R.ι)ᴴ * (ρ.proj x ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))) (t, y) (y', w) =
      ∑ x, ∑ u, ∑ y₂, leftMulM (F.compMulOf sort R.ι) (slotIdem R s i x) t u *
          (F.compPass P sort R.ι)ᴴ (u, y) (y₂, w) * ρ.proj x y₂ y' := by
        simp only [Matrix.sum_apply, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [L, Rr]
  exact st

variable (letters : ℕ) (oldDim : Fin letters → ℕ) (carrier : ∀ x, F.Carrier (Fin (oldDim x)))
  (dual : Fin letters → Fin letters)

/-- The even record datum on the old letters with the opened readers of their actions. -/
abbrev evenActionData (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
    (rd : ∀ a, F.Reader (carrier a) (I.letterSort a)) : ComplexRecordData :=
  evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)

/-- **(Lemma 13.23) at the even datum**: in the right-free coordinates the opened reader of a letter is
`∑_x' E'_x' ⊗ L(h_(i,x'))`, with the carried fibres of the reader through the passage of the code of
its sort. -/
theorem evenReader_carried (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (p : ∀ s, F.X s)
    (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
    (rd : ∀ a, F.Reader (carrier a) (I.letterSort a))
    (laws : (evenActionData R letters oldDim carrier dual I rd).Laws) (a : Fin letters)
    (i : Fin (F.slotCount sort (I.letterSort a))) :
    (evenActionData R letters oldDim carrier dual I rd).passage a *
        (evenActionData R letters oldDim carrier dual I rd).reader a i *
        ((evenActionData R letters oldDim carrier dual I rd).passage a)ᴴ =
      ∑ x', ComplexRecordData.carriedFibre ((carrier a).pass (I.letterSort a)) (rd a).proj x' ⊗ₖ
        (evenActionData R letters oldDim carrier dual I rd).leftMul (slotIdem R (I.letterSort a) i x') := by
  have hpass : (evenActionData R letters oldDim carrier dual I rd).passage a =
      F.compPass (carrier a) sort R.ι := ofOld_passage letters oldDim carrier dual sort R.ι a
  refine ComplexRecordData.carried_of_star laws a
    (Matrix.of fun t x => slotIdem R (I.letterSort a) i x t) ((carrier a).pass (I.letterSort a)) ?_
    (rd a).proj _ ?_
  · rw [hpass]
    exact slotPointed_passes R full p (carrier a) (I.letterSort a) i
  · rw [hpass]
    exact actionReader_star R (rd a) i

/-- **The letters of the even datum whose fibres and carried fibres have rank at most one are
two-sided lines** (Lemma 13.23). -/
theorem evenTwoSidedLine (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (p : ∀ s, F.X s)
    (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
    (rd : ∀ a, F.Reader (carrier a) (I.letterSort a))
    (laws : (evenActionData R letters oldDim carrier dual I rd).Laws)
    (U : (evenActionData R letters oldDim carrier dual I rd).ReferenceUnits) (a : Fin letters)
    (rank : ∀ x, ((rd a).proj x).rank ≤ 1)
    (carriedIdem : ∀ x, ComplexRecordData.carriedFibre ((carrier a).pass (I.letterSort a)) (rd a).proj x *
      ComplexRecordData.carriedFibre ((carrier a).pass (I.letterSort a)) (rd a).proj x =
        ComplexRecordData.carriedFibre ((carrier a).pass (I.letterSort a)) (rd a).proj x)
    (carriedRank : ∀ x,
      (ComplexRecordData.carriedFibre ((carrier a).pass (I.letterSort a)) (rd a).proj x).rank ≤ 1) :
    ComplexRecordData.TwoSidedLine U a := by
  set S := F.slotPointed R full p (I.letterSort a)
  have hidem : ∀ i x, (evenActionData R letters oldDim carrier dual I rd).prod
      (slotIdem R (I.letterSort a) i x) (slotIdem R (I.letterSort a) i x) = slotIdem R (I.letterSort a) i x := by
    intro i x
    funext t
    refine (S.mul i x x t).trans ?_
    split_ifs with hx
    · rfl
    · exact (hx rfl).elim
  have hsum : ∀ i, ∑ x, slotIdem R (I.letterSort a) i x = (evenActionData R letters oldDim carrier dual I rd).unit := by
    intro i
    exact funext fun t => (Finset.sum_apply t _ _).trans (S.unit i t)
  exact ComplexRecordData.twoSidedLine_of_actionForms U laws a (slotIdem R (I.letterSort a)) (rd a).proj
    hidem hsum (fun x => by have h := (rd a).orth x x; simp only [ite_true] at h; exact h) rank (fun i => rfl)
    (slotIdem R (I.letterSort a)) _ hidem hsum carriedIdem carriedRank
    (evenReader_carried R letters oldDim carrier dual full p I rd laws a)

/-- **The even record datum in an exact field with its Morita lines** (Lemma 13.23): the letters
`isLine` whose fibres and carried fibres are projections of rank at most one are the lines. -/
theorem exists_even_moritaLines (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (p : ∀ s, F.X s)
    (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
    (rd : ∀ a, F.Reader (carrier a) (I.letterSort a))
    (laws : (evenActionData R letters oldDim carrier dual I rd).Laws)
    (alg : ∀ z ∈ (evenActionData R letters oldDim carrier dual I rd).entries, IsAlgebraic ℚ z)
    (isLine : Fin letters → Prop)
    (rank : ∀ a, isLine a → ∀ x, ((rd a).proj x).rank ≤ 1)
    (carriedIdem : ∀ a, isLine a → ∀ x,
      ComplexRecordData.carriedFibre ((carrier a).pass (I.letterSort a)) (rd a).proj x *
        ComplexRecordData.carriedFibre ((carrier a).pass (I.letterSort a)) (rd a).proj x =
          ComplexRecordData.carriedFibre ((carrier a).pass (I.letterSort a)) (rd a).proj x)
    (carriedRank : ∀ a, isLine a → ∀ x,
      (ComplexRecordData.carriedFibre ((carrier a).pass (I.letterSort a)) (rd a).proj x).rank ≤ 1)
    (Fld : PlanarCounting.Statement.ExactFieldPresentation) (S : Finset ℂ)
    (algS : ∀ z ∈ S, IsAlgebraic ℚ z) :
    ∃ (L : PlanarCounting.Statement.ExactFieldPresentation) (φ : Fld.K →ₐ[ℚ] L.K) (f : ℂ → L.K)
      (conj : L.K →+* L.K),
      (∀ x, L.complexEmbedding (φ x) = Fld.complexEmbedding x) ∧
      (∀ z ∈ (evenActionData R letters oldDim carrier dual I rd).entries, L.complexEmbedding (f z) = z) ∧
      (∀ z ∈ S, L.complexEmbedding (f z) = z) ∧
      ∃ rlaws : ((evenActionData R letters oldDim carrier dual I rd).lift L f conj).Laws,
        ∃ ML : MoritaLines ((evenActionData R letters oldDim carrier dual I rd).lift L f conj) rlaws,
          ML.isLine = isLine :=
  ComplexRecordData.exists_lift_moritaLines _ laws alg isLine
    (fun U a ha => evenTwoSidedLine R letters oldDim carrier dual full p I rd laws U a (rank a ha)
      (carriedIdem a ha) (carriedRank a ha)) Fld S algS

end SymPlGH.Even.Record
