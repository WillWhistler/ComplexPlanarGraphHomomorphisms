module

public import SymPlGH.Even.Direct.Route.RouteLiftNatural
public import SymPlGH.Evaluation.Odd.Record.TwistRouteMembership
public import SymPlGH.Evaluation.Odd.Record.LoopTransport

/-!
# The genuine cups and caps of the route as the kit of the loop transport

Theorem 14.1 (the genuine cups and caps are natural for every passage and its mate), Section 13 (the loop
transport: each genuine cap of a letter glued to its mirror; the lifted types match since the second side of each loop
is dual to the first, and the duals have the inverse permutation).

For the route, the untyped datum `C₀` read through the lifted letters of the typed datum `C` with the signature with
mirrors, the kit of the loop transport (`LoopCaps`) is `routeLoopCaps`: the dual letter is `dualAt`, the cup of the
pair word `a^∨ a` is the genuine cup of the untyped letter `a^∨` and its cap is the genuine cap of `a`, both kept in
the signature with mirrors (`RecordDatum.embedIdx`).

* `routeLiftNaturalM_cup`, `routeLiftNaturalM_cap`: at every right lift the kept genuine cups and caps are natural at
  the typed datum, read as the genuine cups and caps of the typed letters.
* `heq_pairCup`, `heq_pairCap`: a matrix with the entries of a genuine cup or cap is the matrix cup or cap of the pair
  word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The matrix cup and cap of a pair word from their entries -/

section PairMatrices

variable {L : ExactFieldPresentation} {n : ℕ} {d : Fin n → ℕ}

/-- **A matrix with the entries of a genuine cup is the matrix cup of the pair word.** -/
theorem heq_pairCup {u v : List (Fin n)} {x a : Fin n} (hu : u = []) (hv : v = [x, a])
    (M : Matrix (WordIdx d v) (WordIdx d u) L.K) (hM : ∀ o i, M o i = cupTable (idxList d v o) (idxList d u i)) :
    HEq M (pairCup (L := L) d x a) := by
  subst hu hv
  refine heq_of_eq ?_
  ext ⟨p, q, ⟨⟩⟩ ⟨⟩
  rw [hM]
  simp [idxList, cupTable, pairCup]

/-- **A matrix with the entries of a genuine cap is the matrix cap of the pair word.** -/
theorem heq_pairCap {u v : List (Fin n)} {x a : Fin n} (hu : u = [x, a]) (hv : v = [])
    (M : Matrix (WordIdx d v) (WordIdx d u) L.K) (hM : ∀ o i, M o i = capTable (idxList d v o) (idxList d u i)) :
    HEq M (pairCap (L := L) d x a) := by
  subst hu hv
  refine heq_of_eq ?_
  ext ⟨⟩ ⟨p, q, ⟨⟩⟩
  rw [hM]
  simp [idxList, capTable, pairCap]

end PairMatrices

/-! ## The kit of the route -/

section Route

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf))
  (C₀ : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)
  (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)

/-- **The kept genuine cups of the route are natural at the typed datum** (Theorem 14.1): at every right lift the
genuine cup of an untyped letter, a coupon type of the signature with mirrors, is the genuine cup of its typed
letter. -/
theorem routeLiftNaturalM_cup (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (b : Fin (2 * names.length))
    (ρ : Equiv.Perm R) :
    (C.datum f conj).LiftNatural laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
      ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A ρ
      ((C₀.datum f conj).embedIdx (datumCup (C₀.datum f conj) b)) := by
  have hin₀ : (routeSignatureM C₀ f conj).input ((C₀.datum f conj).embedIdx (datumCup (C₀.datum f conj) b)) = [] :=
    ((C₀.datum f conj).input_embedIdx _).trans (datumCup_input (C₀.datum f conj) b)
  have hout₀ : (routeSignatureM C₀ f conj).output ((C₀.datum f conj).embedIdx (datumCup (C₀.datum f conj) b)) =
      [b, dualAt b] :=
    ((C₀.datum f conj).output_embedIdx _).trans (datumCup_output (C₀.datum f conj) b)
  refine liftNatural_of_cupTable C f conj s laws A (routeMatM C₀ f conj) mate hA1 hf _ b hin₀ hout₀ ?_ ρ
  refine entries_eq_of_heq_idx (d := (routeLifted C f conj s).dim)
    (M := routeMatM C₀ f conj ((C₀.datum f conj).embedIdx (datumCup (C₀.datum f conj) b)))
    (M' := (C₀.datum f conj).cup b) hin₀ hout₀
    (((C₀.datum f conj).signatureMat_embedIdx _).trans
      (RecordDatum.heq_signatureMat_datumCup (R := C₀.datum f conj) b)) cupTable ?_
  rintro ⟨x, y, ⟨⟩⟩ ⟨⟩
  exact (C₀.cupsGenuine hf₀ b x y).trans (by simp [idxList, cupTable])

/-- **The kept genuine caps of the route are natural at the typed datum** (Theorem 14.1). -/
theorem routeLiftNaturalM_cap (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (b : Fin (2 * names.length))
    (ρ : Equiv.Perm R) :
    (C.datum f conj).LiftNatural laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
      ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A ρ
      ((C₀.datum f conj).embedIdx (datumCap (C₀.datum f conj) b)) := by
  have hin₀ : (routeSignatureM C₀ f conj).input ((C₀.datum f conj).embedIdx (datumCap (C₀.datum f conj) b)) =
      [dualAt b, b] :=
    ((C₀.datum f conj).input_embedIdx _).trans (datumCap_input (C₀.datum f conj) b)
  have hout₀ : (routeSignatureM C₀ f conj).output ((C₀.datum f conj).embedIdx (datumCap (C₀.datum f conj) b)) =
      [] :=
    ((C₀.datum f conj).output_embedIdx _).trans (datumCap_output (C₀.datum f conj) b)
  refine liftNatural_of_capTable C f conj s laws A (routeMatM C₀ f conj) mate hA1 hf _ b hin₀ hout₀ ?_ ρ
  refine entries_eq_of_heq_idx (d := (routeLifted C f conj s).dim)
    (M := routeMatM C₀ f conj ((C₀.datum f conj).embedIdx (datumCap (C₀.datum f conj) b)))
    (M' := (C₀.datum f conj).cap b) hin₀ hout₀
    (((C₀.datum f conj).signatureMat_embedIdx _).trans
      (RecordDatum.heq_signatureMat_datumCap (R := C₀.datum f conj) b)) capTable ?_
  rintro ⟨⟩ ⟨x, y, ⟨⟩⟩
  exact (C₀.capsGenuine hf₀ b x y).trans (by simp [idxList, capTable])

/-- **The kit of the loop transport at the route** (Section 13 and Theorem 14.1): the dual letter `dualAt`, the
genuine cup of the untyped letter `a^∨` into the pair word `a^∨ a` and the genuine cap of `a` out of it, kept in the
signature with mirrors; they are natural at every right lift. -/
def routeLoopCaps (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) :
    LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A where
  dual := dualAt
  cup a := (C₀.datum f conj).embedIdx (datumCup (C₀.datum f conj) (dualAt a))
  cap a := (C₀.datum f conj).embedIdx (datumCap (C₀.datum f conj) a)
  cup_input a := ((C₀.datum f conj).input_embedIdx _).trans (datumCup_input (C₀.datum f conj) (dualAt a))
  cup_output a := ((C₀.datum f conj).output_embedIdx _).trans ((datumCup_output (C₀.datum f conj) (dualAt a)).trans
    (congrArg (fun y => [dualAt a, y]) (EvenDatumCore.dualAt_dualAt a)))
  cap_input a := ((C₀.datum f conj).input_embedIdx _).trans (datumCap_input (C₀.datum f conj) a)
  cap_output a := ((C₀.datum f conj).output_embedIdx _).trans (datumCap_output (C₀.datum f conj) a)
  sigma_dual a := routeLifted_σ_mul_dualAt C f conj s mate a
  dim_dual a := by simp [routeLifted]
  cup_mat a := by
    have hin : (routeSignatureM C₀ f conj).input
        ((C₀.datum f conj).embedIdx (datumCup (C₀.datum f conj) (dualAt a))) = [] :=
      ((C₀.datum f conj).input_embedIdx _).trans (datumCup_input (C₀.datum f conj) (dualAt a))
    have hout : (routeSignatureM C₀ f conj).output
        ((C₀.datum f conj).embedIdx (datumCup (C₀.datum f conj) (dualAt a))) =
          [dualAt a, (C₀.datum f conj).dual (dualAt a)] :=
      ((C₀.datum f conj).output_embedIdx _).trans (datumCup_output (C₀.datum f conj) (dualAt a))
    refine heq_pairCup hin (hout.trans (congrArg (fun y => [dualAt a, y]) (EvenDatumCore.dualAt_dualAt a))) _ ?_
    refine entries_eq_of_heq_idx (d := (routeLifted C f conj s).dim)
      (M' := (C₀.datum f conj).cup (dualAt a)) hin hout
      (((C₀.datum f conj).signatureMat_embedIdx _).trans
        (RecordDatum.heq_signatureMat_datumCup (R := C₀.datum f conj) (dualAt a))) cupTable ?_
    rintro ⟨x, y, ⟨⟩⟩ ⟨⟩
    exact (C₀.cupsGenuine hf₀ (dualAt a) x y).trans (by simp [idxList, cupTable])
  cap_mat a := by
    have hin : (routeSignatureM C₀ f conj).input
        ((C₀.datum f conj).embedIdx (datumCap (C₀.datum f conj) a)) = [dualAt a, a] :=
      ((C₀.datum f conj).input_embedIdx _).trans (datumCap_input (C₀.datum f conj) a)
    have hout : (routeSignatureM C₀ f conj).output
        ((C₀.datum f conj).embedIdx (datumCap (C₀.datum f conj) a)) = [] :=
      ((C₀.datum f conj).output_embedIdx _).trans (datumCap_output (C₀.datum f conj) a)
    refine heq_pairCap hin hout _ ?_
    refine entries_eq_of_heq_idx (d := (routeLifted C f conj s).dim)
      (M' := (C₀.datum f conj).cap a) hin hout
      (((C₀.datum f conj).signatureMat_embedIdx _).trans
        (RecordDatum.heq_signatureMat_datumCap (R := C₀.datum f conj) a)) capTable ?_
    rintro ⟨⟩ ⟨x, y, ⟨⟩⟩
    exact (C₀.capsGenuine hf₀ a x y).trans (by simp [idxList, capTable])
  cup_natural a ρ := routeLiftNaturalM_cup C C₀ f conj s laws A mate hA1 hf₀ hf (dualAt a) ρ
  cap_natural a ρ := routeLiftNaturalM_cap C C₀ f conj s laws A mate hA1 hf₀ hf a ρ

end Route

end SymPlGH.Record.Direct
