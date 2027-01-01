module

public import SymPlGH.Paper.Section17NumberFieldPrintedStrands

/-!
# Lemma 17.29 as printed, with every assertion of clause (b)

`lemma_17_29_printed_strands_full`: the conclusions of `lemma_17_29_printed_strands`, and, stated on the arrays, the
two remaining assertions of clause (b): the array of an adjoint is the conjugate transpose of the array (for the
given pairs of a coupon and its adjoint, `adj`), and the closed value of a map of a wire by each of the two cups of
the wire and its adjoint is still the trace over the coordinate spaces, as in Lemma 17.29 (the closures `clo` of the
matrix units, with the trace as their value at the given arrays: the equations (EQ3) of the proof).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs SymPlGH.Paper.LabelTables SymPlGH.Paper.Section17Scheme
open MvPolynomial
open scoped BigOperators

section PrintedFull

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (sl : Fin n → ℕ) (D : ℕ)
  {κ : Type} [Fintype κ] [DecidableEq κ] {β β' : κ → Type} [∀ q, Fintype (β q)] [∀ q, DecidableEq (β q)]
  [∀ q, Fintype (β' q)] [∀ q, DecidableEq (β' q)]
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **Lemma 17.29 (one number field), as printed, with every assertion of clause (b).** The conclusions of
`lemma_17_29_printed_strands`; and the array of an adjoint is still the conjugate transpose of the array, and the
closed value of every map of every wire by each of its two cups and its adjoint is still its trace. -/
theorem lemma_17_29_printed_strands_full
    (matC : ∀ k, Matrix (WordIdx (Strand.strandDim (d := d) sl) (S.output k)) (WordIdx (Strand.strandDim (d := d) sl) (S.input k)) ℂ)
    (tagC : ∀ a, Fin D → Matrix (Fin (Strand.strandDim (d := d) sl a)) (Fin (Strand.strandDim (d := d) sl a)) ℂ) (hC : ∀ a, ∑ i, tagC a i = 1)
    -- the slot form of every array
    (prog : Fin S.coupons → List (Move ℂ d × ZMod 2))
    (hR : Strand.RibbonFormS par sl matC fun k => (prog k).map Prod.fst)
    (hH : ∀ k, ∀ μ ∈ prog k, Strand.MoveHomog par μ)
    -- the local form on Clifford summands
    (cl : κ → Fin S.coupons) {dQ : ℕ} [NeZero dQ] (parQ : Fin dQ → ZMod 2)
    (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2)) (hHQ : ∀ p, ∀ μ ∈ progQ p, Strand.MoveHomog parQ μ)
    {Ω Ω' : κ → Type}
    (ix : ∀ q, WordIdx (Strand.strandDim (d := d) sl) (S.input (cl q)) → List (Fin dQ) × (Ω q × β q))
    (iy : ∀ q, WordIdx (Strand.strandDim (d := d) sl) (S.output (cl q)) → List (Fin dQ) × (Ω' q × β' q))
    (eqn : ∀ q, Fin 2 → Ω' q × β' q → Ω q × β q → Bool) (fx : ∀ q, Fin 2 → Ω' q × β' q → Ω q × β q → ZMod 4)
    (RC : ∀ q, Fin 2 → Matrix (β' q) (β q) ℂ)
    (hQ : ∀ q y x, matC (cl q) y x = ∑ τ : Fin 2,
      Strand.kern parQ ((progQ (q, τ)).map Prod.fst) (iy q y).1 (ix q x).1 *
        localBitPart (eqn q τ) (fx q τ) (RC q τ) (iy q y).2 (ix q x).2)
    -- the scheme of the section, read in the code legs (Lemma 17.24)
    (C : CodeFibre Φ Dp) (e : Fin D ≃ Fin Dp) (x₀ : J₀) {O : CodeOps F} (hO : OpsLiteral C O)
    (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite)
    (hL : LoopAverage C x₀)
    -- the adjoints: the array of an adjoint is the conjugate transpose
    {Adj : Type} (adj : Adj → Fin S.coupons × Fin S.coupons)
    (hio : ∀ a, S.input (adj a).2 = S.output (adj a).1) (hoi : ∀ a, S.output (adj a).2 = S.input (adj a).1)
    (hadj : ∀ a y x, matC (adj a).2 y x =
      starRingEnd ℂ (matC (adj a).1 (cast (congrArg (WordIdx (Strand.strandDim (d := d) sl)) (hio a)) x)
        (cast (congrArg (WordIdx (Strand.strandDim (d := d) sl)) (hoi a)) y)))
    -- the closures of the wires by their two cups and their adjoints (Lemma 17.29)
    {Wi : Type} (dimW : Wi → ℕ) (clo : ∀ W : Wi, Fin 2 → Fin (dimW W) → Fin (dimW W) → Expr S [] [])
    (hclo : ∀ W k i j, Expr.value (Strand.strandDim (d := d) sl) matC (clo W k i j) () () = if i = j then 1 else 0)
    -- finitely many tables of the scheme that are not zero
    (keep : List (LocalSchemeTableS sl D prog progQ (localPointS matC tagC RC) C e x₀))
    (hkeep : ∀ τ ∈ keep, ∃ t, evc (localPointS matC tagC RC) (τ.1.2 t) ≠ 0) :
    ∃ w : LocalCoordS β β' S d sl D prog progQ → ℂ, (∀ s, IsAlgebraic ℚ (w s)) ∧
      -- the identities with algebraic coefficients
      (∀ P : MvPolynomial (LocalCoordS β β' S d sl D prog progQ ⊕ LocalCoordS β β' S d sl D prog progQ) ℂ, AlgPoly P →
        evc (localPointS matC tagC RC) P = 0 → evc w P = 0) ∧
      (∀ s s', localPointS matC tagC RC s' = starRingEnd ℂ (localPointS matC tagC RC s) →
        w s' = starRingEnd ℂ (w s)) ∧
      -- (a)
      (∀ a, ∑ i, vecTag (coordTS w) a i = 1) ∧
      (∀ a i, (tagC a i)ᴴ = tagC a i → (vecTag (coordTS w) a i)ᴴ = vecTag (coordTS w) a i) ∧
      -- (b) the slot form
      (∀ k, (reprog prog (coordPS w) k).map (fun μ => (moveSkel μ.1, μ.2)) =
        (prog k).map (fun μ => (moveSkel μ.1, μ.2))) ∧
      (∀ k, ∀ μ ∈ reprog prog (coordPS w) k, Strand.MoveHomog par μ) ∧
      Strand.RibbonFormS par sl (vecMat (coordTS w)) (fun k => (reprog prog (coordPS w) k).map Prod.fst) ∧
      -- (b) the local form on Clifford summands
      (∀ p, (reprog progQ (coordQS w) p).map (fun μ => (moveSkel μ.1, μ.2)) =
        (progQ p).map (fun μ => (moveSkel μ.1, μ.2))) ∧
      (∀ p, ∀ μ ∈ reprog progQ (coordQS w) p, Strand.MoveHomog parQ μ) ∧
      (∀ q y x, vecMat (coordTS w) (cl q) y x = ∑ τ : Fin 2,
        Strand.kern parQ ((reprog progQ (coordQS w) (q, τ)).map Prod.fst) (iy q y).1 (ix q x).1 *
          localBitPart (eqn q τ) (fx q τ) (resMat (coordRS w) q τ) (iy q y).2 (ix q x).2) ∧
      -- (c) every table of the scheme
      (∀ τ : LocalSchemeTableS sl D prog progQ (localPointS matC tagC RC) C e x₀, ∃ μ : ℂ, (τ ∈ keep → μ ≠ 0) ∧
        ∀ t, evc w (τ.1.2 t) = μ * evc (localPointS matC tagC RC) (τ.1.2 t)) ∧
      -- (c) in particular the table `F` and the tables of the tests, as they are computed
      (∀ (ex : Expr S [] []) (hm : recordTable (Strand.strandDim (d := d) sl) D matC tagC ex D ∈ complexMeans C e (tagCount ex)),
        ∃ μ : ℂ, (recordLocalTableS sl D prog progQ matC tagC RC C e x₀ ex hm ∈ keep → μ ≠ 0) ∧ ∀ t,
          recordTable (Strand.strandDim (d := d) sl) D (vecMat (coordTS w)) (vecTag (coordTS w)) ex D t =
            μ * recordTable (Strand.strandDim (d := d) sl) D matC tagC ex D t) ∧
      -- (d)
      (∀ (ex : Expr S [] []) (κ₁ κ₂ : ℂ), IsAlgebraic ℚ κ₁ → IsAlgebraic ℚ κ₂ →
        κ₁ * Expr.value (Strand.strandDim (d := d) sl) matC ex () () = κ₂ →
        κ₁ * Expr.value (Strand.strandDim (d := d) sl) (vecMat (coordTS w)) ex () () = κ₂) ∧
      (∀ (ex : Expr S [] []) (d' : ℕ) (t : Fin (tagCount ex) → Fin d') (c : ℂ), IsAlgebraic ℚ c →
        recordTable (Strand.strandDim (d := d) sl) D matC tagC ex d' t = c →
        recordTable (Strand.strandDim (d := d) sl) D (vecMat (coordTS w)) (vecTag (coordTS w)) ex d' t = c) ∧
      -- (b) the array of an adjoint is the conjugate transpose
      (∀ a y x, vecMat (coordTS w) (adj a).2 y x =
        starRingEnd ℂ (vecMat (coordTS w) (adj a).1 (cast (congrArg (WordIdx (Strand.strandDim (d := d) sl)) (hio a)) x)
          (cast (congrArg (WordIdx (Strand.strandDim (d := d) sl)) (hoi a)) y))) ∧
      -- (b) the closed value of a map of a wire by each of its two cups and its adjoint is still the trace
      (∀ W k i j, Expr.value (Strand.strandDim (d := d) sl) (vecMat (coordTS w)) (clo W k i j) () () =
        if i = j then 1 else 0) ∧
      (∀ W k (X : Matrix (Fin (dimW W)) (Fin (dimW W)) ℂ),
        ∑ i, ∑ j, X i j * Expr.value (Strand.strandDim (d := d) sl) (vecMat (coordTS w)) (clo W k i j) () () =
          Matrix.trace X) := by
  obtain ⟨w, walg, pres, conjE, ha1, ha2, hb1, hb2, hb3, hb4, hb5, hb6, hc1, hc2, hd1, hd2⟩ :=
    lemma_17_29_printed_strands_core par sl D matC tagC hC prog hR hH cl parQ progQ hHQ ix iy eqn fx RC hQ C e x₀ hO
      finite hL keep hkeep
  have hcl : ∀ W k i j, Expr.value (Strand.strandDim (d := d) sl) (vecMat (coordTS w)) (clo W k i j) () () =
      if i = j then 1 else 0 := by
    intro W k i j
    have h := hd1 (clo W k i j) 1 (if i = j then 1 else 0) isAlgebraic_one
      (by split_ifs <;> simp [isAlgebraic_one, isAlgebraic_zero]) (by rw [one_mul, hclo])
    rwa [one_mul] at h
  refine ⟨w, walg, pres, conjE, ha1, ha2, hb1, hb2, hb3, hb4, hb5, hb6, hc1, hc2, hd1, hd2, fun a y x => ?_, hcl,
    fun W k X => ?_⟩
  · exact conjE (Sum.inl (.inl ⟨(adj a).1, cast (congrArg (WordIdx (Strand.strandDim (d := d) sl)) (hio a)) x,
      cast (congrArg (WordIdx (Strand.strandDim (d := d) sl)) (hoi a)) y⟩)) (Sum.inl (.inl ⟨(adj a).2, y, x⟩))
      (hadj a y x)
  · simp only [hcl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.trace,
      Matrix.diag]

end PrintedFull

end SymPlGH.Paper.Section17
