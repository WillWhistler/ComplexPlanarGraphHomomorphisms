module

public import SymPlGH.Paper.Section14RingTrace
public import SymPlGH.Paper.Section14RingLegs
public import SymPlGH.Paper.Section14RingPositiveTable
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftKernelRigidRoute

/-!
# The ring of four discs in the family of the labelled frame (Lemma 14.55)

Over the untyped signature of the route with the mirrors of its coupon types (`routeMirrors`) and genuine cups and caps
(`LoopCaps`), the ring of four copies of a disc `D : u → v`, closed round its left by the cup and the pairing of its
port and enclosed in the loops of the numbered word `W` of a station, is a closed expression. Its block record
(`ringTable`) is zero or a scaled member of the family of the labelled frame (`routeClosedRecord_mem`), and at the leg
tuple of the labels of two tuples (`ringLegs`) it is a positive multiple of the trace of the product of the operators
`𝔓_{Δ,ω}` at the two tuples (`ringTable_legs`).

`ring_table` (**Lemma 14.55**, the table and the identity): there is a table `Υ`, zero or a scaled member of the
family, with nonnegative entries, such that `tr(𝔓_{Δ,ω}(μ) 𝔓_{Δ,ω}(ν)) = Υ(ρ(μ, ν))` for all labels `μ, ν` of the disc,
`ρ` the leg tuple of the ring.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.StepsRing
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped ComplexOrder

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (C₀ : EvenDatumCore K' e names dimOf)
  (laws₀ : (C₀.datum f conj).Laws)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A)

/-- **The ring of a disc at a station** of the route: the ring of four copies of the disc closed round its left and
enclosed in the loops of the numbered word `W` of the station. -/
abbrev ringTestE {u v : List (Fin (2 * names.length))}
    (D : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v) (W : List (Fin (2 * names.length))) :
    SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] [] :=
  K.loopS W (ringClosed K (routeMirrors C f conj s C₀ laws₀) D (routeMirrors_good C f conj s C₀ laws₀ D))

/-- The mask of the ring at a station: the nodes of the mirror images. -/
abbrev ringTestMask {u v : List (Fin (2 * names.length))}
    (D : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v) (W : List (Fin (2 * names.length))) :
    ℕ → Bool :=
  loopM W (ringClosed K (routeMirrors C f conj s C₀ laws₀) D (routeMirrors_good C f conj s C₀ laws₀ D))
    (ringClosedMask K (routeMirrors C f conj s C₀ laws₀) D (routeMirrors_good C f conj s C₀ laws₀ D))

/-- **The labels of the ring at a station** at two labellings of the disc. -/
abbrev ringTestL {u v : List (Fin (2 * names.length))}
    (D : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v) (W : List (Fin (2 * names.length)))
    (pos : (i : Fin ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).get i)))
    (μ ν : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers D) :
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers
      (ringTestE C f conj s laws C₀ laws₀ A K D W) :=
  K.loopLS hreaders W (leftLift (routeLifted C f conj s).σ W 1) pos
    (ringClosedL K (routeMirrors C f conj s C₀ laws₀) D (routeMirrors_good C f conj s C₀ laws₀ D) μ ν)

/-- **The table of the ring** (Lemma 14.55, 'The base point'): the block record of the ring at a station. -/
abbrev ringTable {u v : List (Fin (2 * names.length))}
    (D : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v) (W : List (Fin (2 * names.length))) :=
  routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr (ringTestE C f conj s laws C₀ laws₀ A K D W)
    (ringTestMask C f conj s laws C₀ laws₀ A K D W)

/-- **The map `ρ`** (Lemma 14.55, 'The map ρ'): the leg tuple of the labels of the ring at two labellings. -/
abbrev ringLegs {u v : List (Fin (2 * names.length))}
    (D : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v) (W : List (Fin (2 * names.length)))
    (pos : (i : Fin ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).get i)))
    (μ ν : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers D) :=
  routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr (ringTestE C f conj s laws C₀ laws₀ A K D W)
    (ringTestL C f conj s laws C₀ laws₀ A readers hreaders K D W pos μ ν)

/-- **The table of the ring at the leg tuple of two labellings** (Lemma 14.55, 'Its value', 'The base point'): a
positive multiple of `tr(𝔓_{Δ,ω}(μ) 𝔓_{Δ,ω}(ν))`, the multiple depending on the station alone. -/
theorem ringTable_legs (hA : TwistLaws (C.datum f conj) A act) (hT : TwistsLetters A (routeLifted C f conj s) laws)
    (M : MoritaLines (C.datum f conj) laws) (W : List (Fin (2 * names.length)))
    (pos : (i : Fin ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).get i)))
    (hline : ∀ x ∈ (routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1), M.isLine x)
    {ω : Fin M.blocks}
    (hω : M.leftOf (selectedAt ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)) pos)
      M.readingBlock = some ω)
    {u v : List (Fin (2 * names.length))} (D : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v)
    (μ ν : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers D) :
    L.complexEmbedding (ringTable C f conj s laws CL C₀ laws₀ A act readers hreaders code hr K D W
        (ringLegs C f conj s laws CL C₀ laws₀ A readers hreaders code hr K D W pos μ ν)) =
      L.complexEmbedding ((routeLifted C f conj s).selWeight M W (leftLift (routeLifted C f conj s).σ W 1) pos ω
          M.readingBlock * ((M.size ω : L.K) ^ 2)⁻¹) *
        (discP (routeLifted C f conj s) laws (routeMatM C₀ f conj) A readers hreaders M
            (leftLift (routeLifted C f conj s).σ W 1) ω D μ *
          discP (routeLifted C f conj s) laws (routeMatM C₀ f conj) A readers hreaders M
            (leftLift (routeLifted C f conj s).σ W 1) ω D ν).trace := by
  unfold ringTable ringLegs
  rw [routeClosedRecord_legs]
  exact ringTest_record_eq K (routeMirrors C f conj s C₀ laws₀) hA hT M W pos hline hω D
    (routeMirrors_good C f conj s C₀ laws₀ D) μ ν

/-- **Lemma 14.55** (Step 14, the ring of four discs), the table and the identity: for a disc `D` and a station
`(leftLift W 1, ω)` reached from the base point by the numbered word `W`, there is a table `Υ` that is zero or a scaled
member of the family of the labelled frame, with nonnegative entries, such that
`tr(𝔓_{Δ,ω}(μ) 𝔓_{Δ,ω}(ν)) = Υ(ρ(μ, ν))` for all labellings `μ, ν` of the disc, `ρ` the leg tuple of the ring
(`ringLegs`). -/
theorem ring_table (hA : TwistLaws (C.datum f conj) A act) (hT : TwistsLetters A (routeLifted C f conj s) laws)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d)
    (finite : (projectiveRay (L.toMatrixValuePresentation q).K '' (twPlanarFamily CL A act).functions (q * q)).Finite)
    (M : MoritaLines (C.datum f conj) laws) (W : List (Fin (2 * names.length)))
    (pos : (i : Fin ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).get i)))
    (hline : ∀ x ∈ (routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1), M.isLine x)
    {ω : Fin M.blocks}
    (hω : M.leftOf (selectedAt ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)) pos)
      M.readingBlock = some ω)
    {u v : List (Fin (2 * names.length))} (D : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v) :
    ∃ Υ : (Fin (∑ j, CL.legWidth ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr
        (ringTestE C f conj s laws C₀ laws₀ A K D W)).kind j)) → Fin q) → L.K,
      (Υ = 0 ∨ Υ ∈ (twPlanarFamily CL A act).scaled.functions _) ∧ (∀ t, 0 ≤ L.complexEmbedding (Υ t)) ∧
      ∀ μ ν : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers D,
        (discP (routeLifted C f conj s) laws (routeMatM C₀ f conj) A readers hreaders M
            (leftLift (routeLifted C f conj s).σ W 1) ω D μ *
          discP (routeLifted C f conj s) laws (routeMatM C₀ f conj) A readers hreaders M
            (leftLift (routeLifted C f conj s).σ W 1) ω D ν).trace =
          L.complexEmbedding (Υ (ringLegs C f conj s laws CL C₀ laws₀ A readers hreaders code hr K D W pos μ ν)) := by
  set c := (routeLifted C f conj s).selWeight M W (leftLift (routeLifted C f conj s).σ W 1) pos ω M.readingBlock *
    ((M.size ω : L.K) ^ 2)⁻¹ with hc
  have hcpos : 0 < L.complexEmbedding c := ringTest_weight_pos (T := routeLifted C f conj s) M W pos hline hω
  have hc0 : c ≠ 0 := fun h0 => by rw [h0, map_zero] at hcpos; exact lt_irrefl _ hcpos
  set F := ringTable C f conj s laws CL C₀ laws₀ A act readers hreaders code hr K D W with hF
  have hmF := routeClosedRecord_mem C f conj s laws CL C₀ A act readers hreaders code hr hA mate hf₀ hf φ hφ H hrd
    (ringTestE C f conj s laws C₀ laws₀ A K D W) (ringTestMask C f conj s laws C₀ laws₀ A K D W)
  have hm : c⁻¹ • F = 0 ∨ c⁻¹ • F ∈ (twPlanarFamily CL A act).scaled.functions _ := by
    rcases hmF with h0 | ⟨b, hb, g, hg, hbg⟩
    · left
      change c⁻¹ • F = 0
      rw [show F = 0 from h0, smul_zero]
    · right
      refine ⟨(show (L.toMatrixValuePresentation q).K from c⁻¹) * b, mul_ne_zero (inv_ne_zero hc0) hb, g, hg, ?_⟩
      change c⁻¹ • F = _
      rw [show F = b • g from hbg]
      funext t
      exact (mul_assoc (show (L.toMatrixValuePresentation q).K from c⁻¹) b (g t)).symm
  have hval : ∀ μ ν, L.complexEmbedding ((c⁻¹ • F)
      (ringLegs C f conj s laws CL C₀ laws₀ A readers hreaders code hr K D W pos μ ν)) =
      (discP (routeLifted C f conj s) laws (routeMatM C₀ f conj) A readers hreaders M
          (leftLift (routeLifted C f conj s).σ W 1) ω D μ *
        discP (routeLifted C f conj s) laws (routeMatM C₀ f conj) A readers hreaders M
          (leftLift (routeLifted C f conj s).σ W 1) ω D ν).trace := by
    intro μ ν
    rw [Pi.smul_apply, smul_eq_mul, map_mul, hF, ringTable_legs C f conj s laws CL C₀ laws₀ A act readers hreaders
      code hr K hA hT M W pos hline hω D μ ν, ← mul_assoc, map_inv₀, inv_mul_cancel₀ (ne_of_gt hcpos), one_mul]
  obtain ⟨Υ, hΥ, hnn, hagree⟩ := positive_table_on_image (twPlanarFamily CL A act) finite
    (show (L.toMatrixValuePresentation q).K →+* ℂ from L.complexEmbedding) hm
    (fun t => ∃ μ ν, ringLegs C f conj s laws CL C₀ laws₀ A readers hreaders code hr K D W pos μ ν = t)
    (by
      rintro t ⟨μ, ν, rfl⟩
      change 0 ≤ L.complexEmbedding ((c⁻¹ • F)
        (ringLegs C f conj s laws CL C₀ laws₀ A readers hreaders code hr K D W pos μ ν))
      rw [hval]
      exact trace_discP_mul_nonneg _ laws _ A readers hreaders M _ ω D μ ν)
  refine ⟨Υ, hΥ, hnn, fun μ ν => ?_⟩
  change _ = L.complexEmbedding (Υ (ringLegs C f conj s laws CL C₀ laws₀ A readers hreaders code hr K D W pos μ ν))
  rw [hagree _ ⟨μ, ν, rfl⟩, hval]

/-- **The labels of the ring at a station are copies of the labels of the disc at the two tuples**, the disc at the
inner lift `leftLift W 1`. -/
theorem copies_ringTestL (W : List (Fin (2 * names.length)))
    (pos : (i : Fin ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).get i)))
    {u v : List (Fin (2 * names.length))} (D : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v) :
    EntryCopies (fun p : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers D ×
        SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers D =>
        kenc (routeLifted C f conj s) code hr 1 (ringTestE C f conj s laws C₀ laws₀ A K D W)
          (ringTestL C f conj s laws C₀ laws₀ A readers hreaders K D W pos p.1 p.2))
      (fun p => kenc (routeLifted C f conj s) code hr (leftLift (routeLifted C f conj s).σ W 1) D p.1 ++
        kenc (routeLifted C f conj s) code hr (leftLift (routeLifted C f conj s).σ W 1) D p.2) := by
  have h1 := copies_loopLS K code hr hreaders W 1 (leftLift (routeLifted C f conj s).σ W 1) pos
    (ringClosed K (routeMirrors C f conj s C₀ laws₀) D (routeMirrors_good C f conj s C₀ laws₀ D))
  have h2 := copies_closeStringL K code hr (readers := readers) (leftLift (routeLifted C f conj s).σ W 1) u
    (ringE (routeLifted C f conj s) (routeMirrors C f conj s C₀ laws₀) D (routeMirrors_good C f conj s C₀ laws₀ D))
  have h3 := copies_ringEL (routeLifted C f conj s) code hr (routeMirrors C f conj s C₀ laws₀)
    (leftLift (routeLifted C f conj s).σ W 1) D (routeMirrors_good C f conj s C₀ laws₀ D)
  exact ((h1.comp fun p : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers D ×
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers D =>
      ringClosedL K (routeMirrors C f conj s C₀ laws₀) D (routeMirrors_good C f conj s C₀ laws₀ D) p.1 p.2).trans
      (h2.comp fun p : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers D ×
        SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers D =>
        ringEL (routeLifted C f conj s) (routeMirrors C f conj s C₀ laws₀) D
          (routeMirrors_good C f conj s C₀ laws₀ D) p.1 p.2)).trans h3

/-- **The map `ρ` commutes with the operation** (Lemma 14.55, 'The map ρ'): on a preserved domain of tuples with a
labelling of the disc at each whose kinds and codes commute with an idempotent operation `op`, block by block, the
leg tuples of the ring at two tuples commute with `op` at every block: the leg tuple at the combinations of three pairs
of tuples is `op` applied to the leg tuples at the three pairs, place by place. -/
theorem ringLegs_combine {op : Fin q → Fin q → Fin q → Fin q} (hidem : ∀ x, op x x x = x)
    (W : List (Fin (2 * names.length)))
    (pos : (i : Fin ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).get i)))
    {u v : List (Fin (2 * names.length))} (D : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v)
    {N : ℕ} (Dom : (Fin N → Fin q) → Prop)
    (lab : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers D)
    (hdisc : Comm3 (BlockRel (code := code) CL op)
      (fun z => kenc (routeLifted C f conj s) code hr (leftLift (routeLifted C f conj s).σ W 1) D (lab z))
      (combineTuple op) Dom)
    (z₁ z₂ z₃ z₁' z₂' z₃' : Fin N → Fin q) (d₁ : Dom z₁) (d₂ : Dom z₂) (d₃ : Dom z₃) (d₁' : Dom z₁')
    (d₂' : Dom z₂') (d₃' : Dom z₃') (j : Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity
      (ringTestE C f conj s laws C₀ laws₀ A K D W))) :
    blocksOf (fun j => CL.legWidth ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr
        (ringTestE C f conj s laws C₀ laws₀ A K D W)).kind j))
      (ringLegs C f conj s laws CL C₀ laws₀ A readers hreaders code hr K D W pos (lab (combineTuple op z₁ z₂ z₃))
        (lab (combineTuple op z₁' z₂' z₃'))) j =
      fun i => op
        (blocksOf (fun j => CL.legWidth ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr
          (ringTestE C f conj s laws C₀ laws₀ A K D W)).kind j))
          (ringLegs C f conj s laws CL C₀ laws₀ A readers hreaders code hr K D W pos (lab z₁) (lab z₁')) j i)
        (blocksOf (fun j => CL.legWidth ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr
          (ringTestE C f conj s laws C₀ laws₀ A K D W)).kind j))
          (ringLegs C f conj s laws CL C₀ laws₀ A readers hreaders code hr K D W pos (lab z₂) (lab z₂')) j i)
        (blocksOf (fun j => CL.legWidth ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr
          (ringTestE C f conj s laws C₀ laws₀ A K D W)).kind j))
          (ringLegs C f conj s laws CL C₀ laws₀ A readers hreaders code hr K D W pos (lab z₃) (lab z₃')) j i) := by
  let lab2 : (Fin N → Fin q) × (Fin N → Fin q) → _ := fun x =>
    ringTestL C f conj s laws C₀ laws₀ A readers hreaders K D W pos (lab x.1) (lab x.2)
  have hG : Comm3 (BlockRel (code := code) CL op)
      (fun x : (Fin N → Fin q) × (Fin N → Fin q) =>
        kenc (routeLifted C f conj s) code hr (leftLift (routeLifted C f conj s).σ W 1) D (lab x.1) ++
          kenc (routeLifted C f conj s) code hr (leftLift (routeLifted C f conj s).σ W 1) D (lab x.2))
      (fun x₁ x₂ x₃ => (combineTuple op x₁.1 x₂.1 x₃.1, combineTuple op x₁.2 x₂.2 x₃.2))
      (fun x => Dom x.1 ∧ Dom x.2) :=
    Comm3.append (SymPlGH.Evaluation.Odd.Record.Expr.arity D) (fun x => length_kenc _ code hr _ D _)
      (hdisc.comp Prod.fst _ _ (fun _ _ _ _ _ _ => rfl) (fun _ h => h.1))
      (hdisc.comp Prod.snd _ _ (fun _ _ _ _ _ _ => rfl) (fun _ h => h.2))
  have hF := Comm3.of_copies (blockRel_diag code CL hidem) hG
    ((copies_ringTestL C f conj s laws C₀ laws₀ A readers hreaders code hr K W pos D).comp
      fun x : (Fin N → Fin q) × (Fin N → Fin q) => (lab x.1, lab x.2))
  have hrel := hF (z₁, z₁') (z₂, z₂') (z₃, z₃') ⟨d₁, d₁'⟩ ⟨d₂, d₂'⟩ ⟨d₃, d₃'⟩ j.val
  have hdec : ∀ x : (Fin N → Fin q) × (Fin N → Fin q),
      CL.atomBlock code ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr (ringTestE C f conj s laws C₀ laws₀ A K D W)).kind j) ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr (ringTestE C f conj s laws C₀ laws₀ A K D W)).codes (lab2 x) j) =
        some (blocksOf (fun j => CL.legWidth ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr (ringTestE C f conj s laws C₀ laws₀ A K D W)).kind j)) ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr (ringTestE C f conj s laws C₀ laws₀ A K D W)).legTuple (lab2 x)) j) :=
    fun x => (routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr (ringTestE C f conj s laws C₀ laws₀ A K D W)).decodes_legTuple (lab2 x) j
  have hk : ∀ x : (Fin N → Fin q) × (Fin N → Fin q),
      (kenc (routeLifted C f conj s) code hr 1 (ringTestE C f conj s laws C₀ laws₀ A K D W) (lab2 x))[j.val]? = some ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr (ringTestE C f conj s laws C₀ laws₀ A K D W)).kind j, (routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr (ringTestE C f conj s laws C₀ laws₀ A K D W)).codes (lab2 x) j) := by
    intro x
    rw [kenc_getElem? _ code hr 1 (ringTestE C f conj s laws C₀ laws₀ A K D W) _ j.val j.isLt]
    rfl
  have := hrel ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr (ringTestE C f conj s laws C₀ laws₀ A K D W)).kind j) _ _ _ _ (hk _) (hk _) (hk _) (hk _) _ _ _ (hdec _) (hdec _) (hdec _)
  rw [hdec] at this
  exact Option.some.inj this

/-- **The map `ρ` commutes with the operation**, as a map of pairs of tuples: the leg tuple of the ring at the
combinations of three pairs is the combination of the leg tuples. -/
theorem ringLegs_combineTuple {op : Fin q → Fin q → Fin q → Fin q} (hidem : ∀ x, op x x x = x)
    (W : List (Fin (2 * names.length)))
    (pos : (i : Fin ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).get i)))
    {u v : List (Fin (2 * names.length))} (D : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v)
    {N : ℕ} (Dom : (Fin N → Fin q) → Prop)
    (lab : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers D)
    (hdisc : Comm3 (BlockRel (code := code) CL op)
      (fun z => kenc (routeLifted C f conj s) code hr (leftLift (routeLifted C f conj s).σ W 1) D (lab z))
      (combineTuple op) Dom)
    (z₁ z₂ z₃ z₁' z₂' z₃' : Fin N → Fin q) (d₁ : Dom z₁) (d₂ : Dom z₂) (d₃ : Dom z₃) (d₁' : Dom z₁')
    (d₂' : Dom z₂') (d₃' : Dom z₃') :
    ringLegs C f conj s laws CL C₀ laws₀ A readers hreaders code hr K D W pos (lab (combineTuple op z₁ z₂ z₃))
        (lab (combineTuple op z₁' z₂' z₃')) =
      combineTuple op (ringLegs C f conj s laws CL C₀ laws₀ A readers hreaders code hr K D W pos (lab z₁) (lab z₁'))
        (ringLegs C f conj s laws CL C₀ laws₀ A readers hreaders code hr K D W pos (lab z₂) (lab z₂'))
        (ringLegs C f conj s laws CL C₀ laws₀ A readers hreaders code hr K D W pos (lab z₃) (lab z₃')) :=
  eq_of_blocksOf fun j => (ringLegs_combine C f conj s laws CL C₀ laws₀ A readers hreaders code hr K hidem W
    pos D Dom lab hdisc z₁ z₂ z₃ z₁' z₂' z₃' d₁ d₂ d₃ d₁' d₂' d₃' j).trans (funext fun _ => rfl)

/-- **Lemma 14.55** (Step 14, the ring of four discs) in the labelled frame of the route: for a disc `D`, a station
`(leftLift W 1, ω)` reached from the base point by the numbered word `W`, an idempotent operation `op` and a preserved
domain `Dom` of tuples with a labelling `lab` of the disc whose kinds and codes commute with `op`, there are a table `Υ`
that is zero or a scaled member of the family of the labelled frame, with nonnegative entries, and a map `ρ` of pairs
of tuples that commutes with `op` on `Dom`, such that `tr(𝔓_{Δ,ω}(z) 𝔓_{Δ,ω}(z')) = Υ(ρ(z, z'))` for all
`z, z'` of `Dom`. -/
theorem lemma_14_55_route (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d)
    (finite : (projectiveRay (L.toMatrixValuePresentation q).K '' (twPlanarFamily CL A act).functions (q * q)).Finite)
    (M : MoritaLines (C.datum f conj) laws) (W : List (Fin (2 * names.length)))
    (pos : (i : Fin ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).get i)))
    (hline : ∀ x ∈ (routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1), M.isLine x)
    {ω : Fin M.blocks}
    (hω : M.leftOf (selectedAt ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)) pos)
      M.readingBlock = some ω)
    {u v : List (Fin (2 * names.length))} (D : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v)
    {op : Fin q → Fin q → Fin q → Fin q} (hidem : ∀ x, op x x x = x) {N : ℕ} (Dom : (Fin N → Fin q) → Prop)
    (lab : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers D)
    (hdisc : Comm3 (BlockRel (code := code) CL op)
      (fun z => kenc (routeLifted C f conj s) code hr (leftLift (routeLifted C f conj s).σ W 1) D (lab z))
      (combineTuple op) Dom) :
    ∃ (Υ : (Fin (∑ j, CL.legWidth ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr
        (ringTestE C f conj s laws C₀ laws₀ A K D W)).kind j)) → Fin q) → L.K)
      (ρ : (Fin N → Fin q) → (Fin N → Fin q) → Fin (∑ j, CL.legWidth ((routeClosedCoding C f conj s laws CL C₀
        readers hreaders code hr (ringTestE C f conj s laws C₀ laws₀ A K D W)).kind j)) → Fin q),
      (Υ = 0 ∨ Υ ∈ (twPlanarFamily CL A act).scaled.functions _) ∧ (∀ t, 0 ≤ L.complexEmbedding (Υ t)) ∧
      (∀ z₁ z₂ z₃ z₁' z₂' z₃', Dom z₁ → Dom z₂ → Dom z₃ → Dom z₁' → Dom z₂' → Dom z₃' →
        ρ (combineTuple op z₁ z₂ z₃) (combineTuple op z₁' z₂' z₃') =
          combineTuple op (ρ z₁ z₁') (ρ z₂ z₂') (ρ z₃ z₃')) ∧
      ∀ z z', Dom z → Dom z' →
        (discP (routeLifted C f conj s) laws (routeMatM C₀ f conj) A readers hreaders M
            (leftLift (routeLifted C f conj s).σ W 1) ω D (lab z) *
          discP (routeLifted C f conj s) laws (routeMatM C₀ f conj) A readers hreaders M
            (leftLift (routeLifted C f conj s).σ W 1) ω D (lab z')).trace = L.complexEmbedding (Υ (ρ z z')) := by
  obtain ⟨Υ, hΥ, hnn, hid⟩ := ring_table C f conj s laws CL C₀ laws₀ A act readers hreaders code hr K hA hT mate hf₀ hf
    φ hφ H hrd finite M W pos hline hω D
  exact ⟨Υ, fun z z' => ringLegs C f conj s laws CL C₀ laws₀ A readers hreaders code hr K D W pos (lab z) (lab z'),
    hΥ, hnn, fun z₁ z₂ z₃ z₁' z₂' z₃' d₁ d₂ d₃ d₁' d₂' d₃' => ringLegs_combineTuple C f conj s laws CL C₀ laws₀ A
      readers hreaders code hr K hidem W pos D Dom lab hdisc z₁ z₂ z₃ z₁' z₂' z₃' d₁ d₂ d₃ d₁' d₂' d₃',
    fun z z' _ _ => hid (lab z) (lab z')⟩

end SymPlGH.Record.Direct
