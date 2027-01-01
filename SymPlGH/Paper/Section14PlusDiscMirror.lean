module

public import SymPlGH.Paper.Section14StepsPrintedDirections
public import SymPlGH.Paper.Section14DiscRules
public import SymPlGH.Paper.Section14PlusDiscDirections

/-!
# The directions of the station rows at a fixed bound on the ports

The bank covers the selected front at its actual lift. Its nonzero representatives together with zero
give one list of directions for all the rows, independent of the term, labelling, lift and station.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs SymPlGH.Paper.StepsDirections
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H}
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize}

/-- The row at a station is one of the vectors of Lemma 14.56. -/
theorem stationRow_mem_discVecs {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act)
    {N : ℕ} (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (μ : Expr.Labels R.Perms readers e)
    (hu : u.length ≤ N) (tw : TSel readers) (hw : tw.letters = v)
    (hl : ∀ y ∈ T.selWord readers hreaders tw (leftLift T.σ v ρ), M.isLine y.1) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ e μ tw hw c ∈ discVecs T laws mat A readers hreaders M ML N := by
  refine ⟨ρ, u, v, e, μ, hu, _, T.letters_selWord readers hreaders tw _ hw, hl, c, ?_⟩
  rw [stationRow, mul_one, T.typedVal_one hA]

/-- A single injective enumeration of directions covers all the station rows at the given port bound.
The label and the input twist are both taken to be the identity in the conclusion. -/
theorem stationRow_directions_of_bank {N : ℕ} (hbank : T.ProbeRowBankL mat A readers hreaders ML N) :
    ∃ (r : ℕ) (dir : Fin r → M.PRow), Function.Injective dir ∧
      ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (μ : Expr.Labels R.Perms readers e), u.length ≤ N →
        ∀ (tw : TSel readers) (hw : tw.letters = v),
          (∀ y ∈ T.selWord readers hreaders tw (leftLift T.σ v ρ), M.isLine y.1) → ∀ c : Fin M.blocks,
            lineDir L.K (stationRow ML T mat A readers hreaders ρ e μ tw hw c) ∈ Set.range dir := by
  obtain ⟨nb, brep, -, -, -, -, -, hrows⟩ := hbank
  let D : Set M.PRow := insert 0 (Set.range fun i => lineDir L.K (brep i))
  have hD : D.Finite := (Set.finite_range _).insert _
  obtain ⟨r, ⟨d⟩⟩ := hD.exists_equiv_fin
  refine ⟨r, fun i => (d.symm i).val, Subtype.val_injective.comp d.symm.injective, ?_⟩
  intro ρ u v e μ hu tw hw hl c
  let x := stationRow ML T mat A readers hreaders ρ e μ tw hw c
  have hx : lineDir L.K x ∈ D := by
    have hr : InLinesP brep x :=
      hrows ρ e μ hu 1 1 _ (T.letters_selWord readers hreaders tw _ hw) hl c
    rcases hr with h0 | ⟨a, i, ha, hi⟩
    · exact Or.inl (by rw [h0, lineDir_zero])
    · exact Or.inr ⟨i, (lineDir_eq_iff _ _).mpr (by rw [hi, projectiveRay_smul_nonzero L.K a ha])⟩
  exact ⟨d ⟨_, hx⟩, congrArg Subtype.val (d.symm_apply_apply ⟨_, hx⟩)⟩

end SymPlGH.Paper.Section14Record
