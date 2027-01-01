module

public import SymPlGH.Paper.Section17NumberFieldSlotForm

/-!
# Lemma 17.29 (b): the closures of the wires by their two cups stay the traces

Lemma 17.29 with the last assertion of clause (b) stated explicitly (`one_number_field_cups`): the closed value of a
map of a wire by each of the two cups of the wire and its adjoint is still the trace over the coordinate spaces, as in
Lemma 17.29. For finitely many wires `W`, each with coordinate spaces of dimension `dimW W`, the closed diagram
`clo W k i j` closes the matrix unit `E_{ij}` of the coordinate spaces of `W` by the cup `k` of the two cups of `W`
and its adjoint; its value is the trace `[i = j]` of the matrix unit (the equations (EQ3) of the proof). The new
arrays keep these values, and so, the closure being linear in the map, the closed value of every map `X` of the
coordinate spaces by each of the two cups is its trace `∑ i, X i i`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord
open MvPolynomial Matrix
open scoped BigOperators

section Main

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (D : ℕ)
  {κ : Type} [Fintype κ] [DecidableEq κ] {β β' : κ → Type} [∀ q, Fintype (β q)] [∀ q, DecidableEq (β q)]
  [∀ q, Fintype (β' q)] [∀ q, DecidableEq (β' q)]

/-- **Lemma 17.29 (one number field), with clause (b) in full and its closures**: the conclusions of
`one_number_field_local_form`, and the closed value of every map of every wire by each of the two cups of the wire and
its adjoint is still the trace over the coordinate spaces. -/
theorem one_number_field_cups
    (matC : ∀ k, Matrix (WordIdx (fun _ : Fin n => d) (S.output k)) (WordIdx (fun _ : Fin n => d) (S.input k)) ℂ)
    (tagC : ∀ _ : Fin n, Fin D → Matrix (Fin d) (Fin d) ℂ) (hC : ∀ a, ∑ i, tagC a i = 1)
    -- the slot form of every array
    (prog : Fin S.coupons → List (Move ℂ d × ZMod 2))
    (hR : Strand.RibbonForm par matC fun k => (prog k).map Prod.fst)
    (hH : ∀ k, ∀ μ ∈ prog k, Strand.MoveHomog par μ)
    -- the local form on Clifford summands
    (cl : κ → Fin S.coupons) {dQ : ℕ} [NeZero dQ] (parQ : Fin dQ → ZMod 2)
    (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2)) (hHQ : ∀ p, ∀ μ ∈ progQ p, Strand.MoveHomog parQ μ)
    {Ω Ω' : κ → Type}
    (ix : ∀ q, WordIdx (fun _ : Fin n => d) (S.input (cl q)) → List (Fin dQ) × (Ω q × β q))
    (iy : ∀ q, WordIdx (fun _ : Fin n => d) (S.output (cl q)) → List (Fin dQ) × (Ω' q × β' q))
    (eqn : ∀ q, Fin 2 → Ω' q × β' q → Ω q × β q → Bool) (fx : ∀ q, Fin 2 → Ω' q × β' q → Ω q × β q → ZMod 4)
    (RC : ∀ q, Fin 2 → Matrix (β' q) (β q) ℂ)
    (hQ : ∀ q y x, matC (cl q) y x = ∑ τ : Fin 2,
      Strand.kern parQ ((progQ (q, τ)).map Prod.fst) (iy q y).1 (ix q x).1 *
        localBitPart (eqn q τ) (fx q τ) (RC q τ) (iy q y).2 (ix q x).2)
    -- the tables of the scheme
    {Tab : Type} (ar dd : Tab → ℕ)
    (poly : ∀ τ, (Fin (ar τ) → Fin (dd τ)) →
      MvPolynomial (LocalCoord β β' S d D prog progQ ⊕ LocalCoord β β' S d D prog progQ) ℂ)
    (halg : ∀ τ t, AlgPoly (poly τ t)) (Sch : Tab → Prop)
    (hSch : ∀ τ, Sch τ → (∀ t, evc (localPoint matC tagC RC) (poly τ t) = 0) ∨
      ∃ r, evc (localPoint matC tagC RC) (poly τ r) ≠ 0 ∧
        ∀ s, IsAlgebraic ℚ (evc (localPoint matC tagC RC) (poly τ s) / evc (localPoint matC tagC RC) (poly τ r)))
    (keep : List Tab) (hkeep : ∀ τ ∈ keep, Sch τ ∧ ∃ t, evc (localPoint matC tagC RC) (poly τ t) ≠ 0)
    -- the closures of the wires by their two cups
    {Wi : Type} (dimW : Wi → ℕ) (clo : ∀ W : Wi, Fin 2 → Fin (dimW W) → Fin (dimW W) → Expr S [] [])
    (hclo : ∀ W k i j, Expr.value (fun _ => d) matC (clo W k i j) () () = if i = j then 1 else 0) :
    ∃ w : LocalCoord β β' S d D prog progQ → ℂ,
      ((∀ s, IsAlgebraic ℚ (w s)) ∧
        -- the identities with algebraic coefficients
        (∀ P : MvPolynomial (LocalCoord β β' S d D prog progQ ⊕ LocalCoord β β' S d D prog progQ) ℂ, AlgPoly P →
          evc (localPoint matC tagC RC) P = 0 → evc w P = 0) ∧
        (∀ s s', localPoint matC tagC RC s' = starRingEnd ℂ (localPoint matC tagC RC s) →
          w s' = starRingEnd ℂ (w s)) ∧
        -- (a)
        (∀ a, ∑ i, vecTag (coordT w) a i = 1) ∧
        (∀ a i, (tagC a i)ᴴ = tagC a i → (vecTag (coordT w) a i)ᴴ = vecTag (coordT w) a i) ∧
        -- (b) the slot form
        (∀ k, (reprog prog (coordP w) k).map (fun μ => (moveSkel μ.1, μ.2)) =
          (prog k).map (fun μ => (moveSkel μ.1, μ.2))) ∧
        (∀ k, ∀ μ ∈ reprog prog (coordP w) k, Strand.MoveHomog par μ) ∧
        Strand.RibbonForm par (vecMat (coordT w)) (fun k => (reprog prog (coordP w) k).map Prod.fst) ∧
        -- (b) the local form on Clifford summands
        (∀ p, (reprog progQ (coordQ w) p).map (fun μ => (moveSkel μ.1, μ.2)) =
          (progQ p).map (fun μ => (moveSkel μ.1, μ.2))) ∧
        (∀ p, ∀ μ ∈ reprog progQ (coordQ w) p, Strand.MoveHomog parQ μ) ∧
        (∀ q y x, vecMat (coordT w) (cl q) y x = ∑ τ : Fin 2,
          Strand.kern parQ ((reprog progQ (coordQ w) (q, τ)).map Prod.fst) (iy q y).1 (ix q x).1 *
            localBitPart (eqn q τ) (fx q τ) (resMat (coordR w) q τ) (iy q y).2 (ix q x).2) ∧
        -- (c)
        (∀ τ, Sch τ → ∃ μ : ℂ, (τ ∈ keep → μ ≠ 0) ∧
          ∀ t, evc w (poly τ t) = μ * evc (localPoint matC tagC RC) (poly τ t)) ∧
        -- (d)
        (∀ (e : Expr S [] []) (κ₁ κ₂ : ℂ), IsAlgebraic ℚ κ₁ → IsAlgebraic ℚ κ₂ →
          κ₁ * Expr.value (fun _ => d) matC e () () = κ₂ →
          κ₁ * Expr.value (fun _ => d) (vecMat (coordT w)) e () () = κ₂) ∧
        (∀ (e : Expr S [] []) (d' : ℕ) (t : Fin (tagCount e) → Fin d') (c : ℂ), IsAlgebraic ℚ c →
          recordTable (fun _ => d) D matC tagC e d' t = c →
          recordTable (fun _ => d) D (vecMat (coordT w)) (vecTag (coordT w)) e d' t = c)) ∧
      (∀ W k i j, Expr.value (fun _ => d) (vecMat (coordT w)) (clo W k i j) () () = if i = j then 1 else 0) ∧
      (∀ W k (X : Matrix (Fin (dimW W)) (Fin (dimW W)) ℂ),
        ∑ i, ∑ j, X i j * Expr.value (fun _ => d) (vecMat (coordT w)) (clo W k i j) () () = Matrix.trace X) := by
  obtain ⟨w, hw⟩ := one_number_field_local_form par D matC tagC hC prog hR hH cl parQ progQ hHQ ix iy eqn fx RC hQ
    ar dd poly halg Sch hSch keep hkeep
  have hd := hw.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc : ∀ W k i j, Expr.value (fun _ => d) (vecMat (coordT w)) (clo W k i j) () () = if i = j then 1 else 0 := by
    intro W k i j
    have h := hd (clo W k i j) 1 (if i = j then 1 else 0) isAlgebraic_one
      (by split_ifs <;> simp [isAlgebraic_one, isAlgebraic_zero]) (by rw [one_mul, hclo])
    rwa [one_mul] at h
  refine ⟨w, hw, hc, fun W k X => ?_⟩
  simp only [hc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.trace,
    Matrix.diag]

end Main

end SymPlGH.Paper.Section17
