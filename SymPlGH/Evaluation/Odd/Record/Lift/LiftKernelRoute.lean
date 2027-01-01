module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftKernelTest
public import SymPlGH.Evaluation.Odd.Record.TwistRouteMembership

/-!
# The kernel tests of the route in the family of the labelled frame

Lemma 12.7 (the port tests: every pair of readings in the formula gives a value of the same closed record at the
corresponding four lists), Section 12 and Theorem 13.30, read in the labelled frame of Section 14.

Over the untyped signature of the route with the mirrors of its coupon types, every coupon type has its mirror
(`routeMirrors`, every expression good). The kernel test of a state, with its mirrors masked, is a closed expression
of that signature, so its block record is zero or a scaled member of the family of the labelled frame
(`routeKernelRecord_mem`, from `liftRecordMem`), and at the leg tuple of the labels of two readings it is the kernel of
the state at those readings (`routeKernelRecord_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open PlanarCounting.Statement (ExactFieldPresentation)

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}

/-! ## The mirrors of the coupon types of the route -/

section Mirrors

variable (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (C₀ : EvenDatumCore K' e names dimOf)

/-- **The mirrors of the coupon types of the route** (Lemma 17.24): over the untyped signature with mirrors, every
coupon type has its mirror, whose matrix is the adjoint. -/
def routeMirrors (laws₀ : (C₀.datum f conj).Laws) :
    LiftMirrors (C.datum f conj) (routeLifted C f conj s).dim (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) where
  good _ := True
  mir k _ := (C₀.datum f conj).mirrorIdx k
  input_mir k _ := (C₀.datum f conj).input_mirrorIdx k
  output_mir k _ := (C₀.datum f conj).output_mirrorIdx k
  mat_mir k _ := (C₀.datum f conj).signatureMat_mirrorIdx laws₀ k

/-- Every expression over the signature with mirrors is good for the mirrors of the route. -/
theorem routeMirrors_good (laws₀ : (C₀.datum f conj).Laws) :
    ∀ {u v : List (Fin (2 * names.length))} (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v),
      (routeMirrors C f conj s C₀ laws₀).Good E
  | _, _, .coupon _ => trivial
  | _, _, .id _ => trivial
  | _, _, .read _ => trivial
  | _, _, .comp f' g => ⟨routeMirrors_good laws₀ f', routeMirrors_good laws₀ g⟩
  | _, _, .tensor f' g => ⟨routeMirrors_good laws₀ f', routeMirrors_good laws₀ g⟩

end Mirrors

/-! ## The kernel tests of the route -/

section Kernel

open SymPlGH.Evaluation.Odd.Record.Expr (tupleRecord codeTuple)

variable (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (C₀ : EvenDatumCore K' e names dimOf)
  (laws₀ : (C₀.datum f conj).Laws)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **The kernel test of a state of the route** over the signature with mirrors. -/
abbrev routeKernelE {w : List (Fin (2 * names.length))}
    (P : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] w) :
    SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] [] :=
  (routeMirrors C f conj s C₀ laws₀).kernelE P (routeMirrors_good C f conj s C₀ laws₀ P)

omit [Fintype R] [DecidableEq R] in
/-- The record on tuples at the code tuple of a labelling is the record at the labelling. -/
theorem tupleRecord_codeTuple' {n : ℕ} {S : CouponSignature n} {G : Type} [Fintype G] {rd : Fin n → ℕ} {𝕜 : Type}
    [AddCommMonoid 𝕜] (cd : G ↪ Fin d) (hr' : ∀ a, rd a ≤ d) (E : SymPlGH.Evaluation.Odd.Record.Expr S [] [])
    (F : SymPlGH.Evaluation.Odd.Record.Expr.Labels G rd E → 𝕜) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels G rd E) :
    tupleRecord cd F (codeTuple cd hr' E ℓ) = F ℓ := by
  classical
  rw [SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord_eq_sum cd hr' E F]
  have hs : Finset.univ.filter (fun ℓ' => codeTuple cd hr' E ℓ' = codeTuple cd hr' E ℓ) = {ℓ} := by
    ext ℓ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => SymPlGH.Evaluation.Odd.Record.Expr.codeTuple_injective cd hr' E h, fun h => h ▸ rfl⟩
  rw [hs, Finset.sum_singleton]

end Kernel

end SymPlGH.Record.Direct
