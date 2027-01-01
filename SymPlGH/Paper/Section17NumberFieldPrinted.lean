module

public import SymPlGH.Paper.Section17NumberFieldSlotForm
public import SymPlGH.Paper.Section17NumberFieldScheme

/-!
# Lemma 17.29 as printed: the tables of the scheme of Section 17.7

`lemma_17_29_printed`: Lemma 17.29 (one number field) with clauses (a), (b) and (d) as in
`one_number_field_local_form`, and clause (c) at the tables of the scheme of the section. The unknowns are those of
the local forms (`LocalCoord`). The tables of the scheme are read in the fibre of the code legs (Lemma 17.29): a table
of `n` labels is a polynomial with algebraic coefficients in the unknowns and their conjugates whose value at the
given arrays is a reading of the code legs at the face label `x₀` or a mean of readings over the face labels
(`LocalSchemeTable`); the table `F` and the tables of the tests, taken as they are computed, as means over the face
labels of the tables at the single face labels, are such tables (`recordLocalTable`, for the record of a closed
expression whose record is a mean). The quotients `T(s)/T(r)` at a pivot of a table that is not zero are zero or
roots of unity, by Lemmas 17.29 and 12.3(a) (`complexReadings_ratios`): this is (EQ4) of the proof, and nothing about
the tables is assumed.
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

section Printed

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (D : ℕ)
  {κ : Type} [Fintype κ] [DecidableEq κ] {β β' : κ → Type} [∀ q, Fintype (β q)] [∀ q, DecidableEq (β q)]
  [∀ q, Fintype (β' q)] [∀ q, DecidableEq (β' q)]
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **A table of the scheme of Section 17.7, in the unknowns of the local forms**: at each tuple of `n` labels a
polynomial with algebraic coefficients in the unknowns and their conjugates, whose value at the given unknowns `z` is
a reading of the code legs at the face label `x₀` or a mean of readings over the face labels. -/
abbrev LocalSchemeTable {dQ : ℕ} (prog : Fin S.coupons → List (Move ℂ d × ZMod 2))
    (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2)) (z : LocalCoord β β' S d D prog progQ → ℂ)
    (C : CodeFibre Φ Dp) (e : Fin D ≃ Fin Dp) (x₀ : J₀) : Type :=
  {τ : Σ m : ℕ, (Fin m → Fin D) →
      MvPolynomial (LocalCoord β β' S d D prog progQ ⊕ LocalCoord β β' S d D prog progQ) ℂ //
    (∀ t, AlgPoly (τ.2 t)) ∧
      ((fun t => evc z (τ.2 t)) ∈ complexReadings C e x₀ τ.1 ∨ (fun t => evc z (τ.2 t)) ∈ complexMeans C e τ.1)}

/-- The record of a closed expression, in the unknowns of the local forms. -/
def recordLocalPoly {dQ : ℕ} (prog : Fin S.coupons → List (Move ℂ d × ZMod 2))
    (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2)) (ex : Expr S [] []) (t : Fin (tagCount ex) → Fin D) :
    MvPolynomial (LocalCoord β β' S d D prog progQ ⊕ LocalCoord β β' S d D prog progQ) ℂ :=
  rename (Sum.map Sum.inl Sum.inl) (recordPoly (fun _ => d) D ex D t)

theorem evc_recordLocalPoly {dQ : ℕ} (prog : Fin S.coupons → List (Move ℂ d × ZMod 2))
    (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2)) (u : LocalCoord β β' S d D prog progQ → ℂ)
    (ex : Expr S [] []) (t : Fin (tagCount ex) → Fin D) :
    evc u (recordLocalPoly D prog progQ ex t) =
      recordTable (fun _ => d) D (vecMat (coordT u)) (vecTag (coordT u)) ex D t := by
  unfold recordLocalPoly
  rw [evc_rename_inl, recordPoly_eval]
  rfl

theorem evc_recordLocalPoly_localPoint {dQ : ℕ} (prog : Fin S.coupons → List (Move ℂ d × ZMod 2))
    (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2))
    (matC : ∀ k, Matrix (WordIdx (fun _ : Fin n => d) (S.output k)) (WordIdx (fun _ : Fin n => d) (S.input k)) ℂ)
    (tagC : ∀ _ : Fin n, Fin D → Matrix (Fin d) (Fin d) ℂ) (RC : ∀ q, Fin 2 → Matrix (β' q) (β q) ℂ)
    (ex : Expr S [] []) (t : Fin (tagCount ex) → Fin D) :
    evc (localPoint (prog := prog) (progQ := progQ) matC tagC RC) (recordLocalPoly D prog progQ ex t) =
      recordTable (fun _ => d) D matC tagC ex D t := by
  rw [evc_recordLocalPoly]
  show recordTable (fun _ => d) D (vecMat (tableVec matC tagC)) (vecTag (tableVec matC tagC)) ex D t = _
  rw [vecMat_tableVec, vecTag_tableVec]

/-- **The record of a closed expression is a table of the scheme** when its value at the given arrays is a mean of
readings over the face labels, as for the table `F` and the tables of the tests. -/
def recordLocalTable {dQ : ℕ} (prog : Fin S.coupons → List (Move ℂ d × ZMod 2))
    (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2))
    (matC : ∀ k, Matrix (WordIdx (fun _ : Fin n => d) (S.output k)) (WordIdx (fun _ : Fin n => d) (S.input k)) ℂ)
    (tagC : ∀ _ : Fin n, Fin D → Matrix (Fin d) (Fin d) ℂ) (RC : ∀ q, Fin 2 → Matrix (β' q) (β q) ℂ)
    (C : CodeFibre Φ Dp) (e : Fin D ≃ Fin Dp) (x₀ : J₀) (ex : Expr S [] [])
    (hm : recordTable (fun _ => d) D matC tagC ex D ∈ complexMeans C e (tagCount ex)) :
    LocalSchemeTable D prog progQ (localPoint matC tagC RC) C e x₀ :=
  ⟨⟨tagCount ex, recordLocalPoly D prog progQ ex⟩,
    fun t => algPoly_rename (Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩)
      (recordPoly_alg _ D ex D t),
    Or.inr (by
      have h : (fun t => evc (localPoint (prog := prog) (progQ := progQ) matC tagC RC)
          (recordLocalPoly D prog progQ ex t)) = recordTable (fun _ => d) D matC tagC ex D :=
        funext fun t => evc_recordLocalPoly_localPoint D prog progQ matC tagC RC ex t
      rw [h]
      exact hm)⟩

/-- **Lemma 17.29 (one number field), as printed.** Let the arrays of the tensors of the list (`matC`) and the
operators of the labels (`tagC`, summing to the identity at each position) be complex, with the slot forms and the
local forms of Lemma 17.29 (`prog`, `progQ`, `RC`, as in `one_number_field_local_form`), and let the tables of the
scheme of the section be read in a fibre of code legs (Lemma 17.29) whose alphabet has finitely many rays of
diagrams at every boundary, with the loop average at `x₀`. There are algebraic values `w` of the unknowns with:

* every polynomial identity with algebraic coefficients in the unknowns and their conjugates kept;
* (a) the operators of the labels at each position sum to the identity, and each self-adjoint one stays so;
* (b) every array keeps its slot form and, on Clifford summands, its local form, with new fixed matrices of the same
  degrees and new residual matrices;
* (c) every table of the scheme (`LocalSchemeTable`), computed with the new arrays, is a multiple of the same table
  computed with the old ones, by a number that may be zero and is not zero for the tables of `keep`; in particular so
  is the record of every closed expression whose record is a mean of readings over the face labels (the table `F`
  and the tables of the tests, taken as they are computed);
* (d) every relation `κ₁ · val(D) = κ₂` with algebraic `κ₁`, `κ₂` is kept, and every algebraic entry of a record. -/
theorem lemma_17_29_printed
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
    -- the scheme of the section, read in the code legs (Lemma 17.29)
    (C : CodeFibre Φ Dp) (e : Fin D ≃ Fin Dp) (x₀ : J₀) {O : CodeOps F} (hO : OpsLiteral C O)
    (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite)
    (hL : LoopAverage C x₀)
    -- finitely many tables of the scheme that are not zero
    (keep : List (LocalSchemeTable D prog progQ (localPoint matC tagC RC) C e x₀))
    (hkeep : ∀ τ ∈ keep, ∃ t, evc (localPoint matC tagC RC) (τ.1.2 t) ≠ 0) :
    ∃ w : LocalCoord β β' S d D prog progQ → ℂ, (∀ s, IsAlgebraic ℚ (w s)) ∧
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
      -- (c) every table of the scheme
      (∀ τ : LocalSchemeTable D prog progQ (localPoint matC tagC RC) C e x₀, ∃ μ : ℂ, (τ ∈ keep → μ ≠ 0) ∧
        ∀ t, evc w (τ.1.2 t) = μ * evc (localPoint matC tagC RC) (τ.1.2 t)) ∧
      -- (c) in particular the table `F` and the tables of the tests, as they are computed
      (∀ (ex : Expr S [] []) (hm : recordTable (fun _ => d) D matC tagC ex D ∈ complexMeans C e (tagCount ex)),
        ∃ μ : ℂ, (recordLocalTable D prog progQ matC tagC RC C e x₀ ex hm ∈ keep → μ ≠ 0) ∧ ∀ t,
          recordTable (fun _ => d) D (vecMat (coordT w)) (vecTag (coordT w)) ex D t =
            μ * recordTable (fun _ => d) D matC tagC ex D t) ∧
      -- (d)
      (∀ (ex : Expr S [] []) (κ₁ κ₂ : ℂ), IsAlgebraic ℚ κ₁ → IsAlgebraic ℚ κ₂ →
        κ₁ * Expr.value (fun _ => d) matC ex () () = κ₂ →
        κ₁ * Expr.value (fun _ => d) (vecMat (coordT w)) ex () () = κ₂) ∧
      (∀ (ex : Expr S [] []) (d' : ℕ) (t : Fin (tagCount ex) → Fin d') (c : ℂ), IsAlgebraic ℚ c →
        recordTable (fun _ => d) D matC tagC ex d' t = c →
        recordTable (fun _ => d) D (vecMat (coordT w)) (vecTag (coordT w)) ex d' t = c) := by
  classical
  -- (EQ4): every table of the scheme is zero or has algebraic quotients at a pivot (Lemmas 17.29 and 12.3(a))
  have hSch : ∀ τ : LocalSchemeTable D prog progQ (localPoint matC tagC RC) C e x₀, (fun _ => True) τ →
      (∀ t, evc (localPoint matC tagC RC) (τ.1.2 t) = 0) ∨
        ∃ r, evc (localPoint matC tagC RC) (τ.1.2 r) ≠ 0 ∧
          ∀ s, IsAlgebraic ℚ (evc (localPoint matC tagC RC) (τ.1.2 s) /
            evc (localPoint matC tagC RC) (τ.1.2 r)) := by
    intro τ _
    rcases τ.2.2 with h | h
    · exact complexReadings_ratios hO finite h
    · exact complexReadings_ratios hO finite (complexMeans_sub_readings hL τ.1.1 h)
  obtain ⟨w, walg, pres, conjE, ha1, ha2, hb1, hb2, hb3, hb4, hb5, hb6, hc, hd1, hd2⟩ :=
    one_number_field_local_form par D matC tagC hC prog hR hH cl parQ progQ hHQ ix iy eqn fx RC hQ
      (fun τ : LocalSchemeTable D prog progQ (localPoint matC tagC RC) C e x₀ => τ.1.1) (fun _ => D)
      (fun τ => τ.1.2) (fun τ t => τ.2.1 t) (fun _ => True) hSch keep (fun τ hτ => ⟨trivial, hkeep τ hτ⟩)
  refine ⟨w, walg, pres, conjE, ha1, ha2, hb1, hb2, hb3, hb4, hb5, hb6, fun τ => hc τ trivial,
    fun ex hm => ?_, hd1, hd2⟩
  obtain ⟨μ, hμ, hm'⟩ := hc (recordLocalTable D prog progQ matC tagC RC C e x₀ ex hm) trivial
  refine ⟨μ, hμ, fun t => ?_⟩
  have h1 := hm' t
  simp only [recordLocalTable] at h1
  rw [evc_recordLocalPoly, evc_recordLocalPoly_localPoint] at h1
  exact h1

end Printed

end SymPlGH.Paper.Section17
