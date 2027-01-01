module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapSandwich
public import SymPlGH.Evaluation.Odd.Record.BendTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The nested cups of a word as a composite of record terms

Lemma 15.23 (the reflected tree is bent by the genuine cups and caps), Lemma 13.25.
An opened map placed between opened identities is, at the unit, the map placed between identities
(`atUnit_otensor_oid_oid`). So when the cup of every letter is, at the unit, the value of a record term
(`LetterCupTerms`), the nested cup of every word is, at the unit, a composite of record terms
(`rootTermR_atUnit_cupWord`), and so is its adjoint, the nested cap.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **An opened map between opened identities, at the unit, is the map placed between identities.** -/
theorem atUnit_otensor_oid_oid (l r : List (Fin R.letters)) {u v : List (Fin R.letters)} (f : R.OMap u v) :
    atUnit (R.regAlgebra laws) (otensor laws (oid laws l) (otensor laws f (oid laws r))) =
      R.sandwich laws l r (atUnit (R.regAlgebra laws) f) := by
  rw [atUnit_otensor, R.tensorConj_eq_loop laws, atUnit_oid_one, R.extendRight_one, Matrix.one_mul,
    atUnit_otensor, R.tensorConj_eq_loop laws, atUnit_oid_one, R.loopMap_one, Matrix.mul_one]
  rfl

variable (R) in
/-- **The cup of every letter is, at the unit, the value of a record term.** -/
def LetterCupTerms : Prop :=
  ∀ a : Fin R.letters, ∃ (e : Expr R.signature [] [a, R.dual a]) (ℓ : Expr.Labels R.Perms R.readerCount e),
    R.termX laws e ℓ = atUnit (R.regAlgebra laws) (ocup laws a)

/-- **Composites of record terms and adjoints**, with recasts of their words (the root-free composites). -/
inductive TermR : ∀ {u v : List (Fin R.letters)},
    Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K → Prop
  | term {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e) :
      TermR (R.termX laws e ℓ)
  | mul {u v w : List (Fin R.letters)}
      {X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim v) L.K}
      {Y : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} :
      TermR X → TermR Y → TermR (X * Y)
  | cast {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
      {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} :
      TermR X → TermR (hu ▸ hv ▸ X : Matrix (R.Reg × WordIdx R.letterDim v') (R.Reg × WordIdx R.letterDim u') L.K)
  | adj {u v : List (Fin R.letters)}
      {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} :
      TermR X → TermR (R.adj X)

/-- A record term is a root record term. -/
theorem TermR.root_term_r {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} (h : TermR laws X) :
    R.RootTermR laws X := by
  induction h with
  | term e ℓ => exact RootTermR.term e ℓ
  | mul _ _ ihX ihY => exact RootTermR.mul ihX ihY
  | cast hu hv _ ih => exact RootTermR.cast hu hv ih
  | adj _ ih => exact RootTermR.adj ih

/-- The identity is a record term. -/
theorem termR_one (w : List (Fin R.letters)) :
    TermR laws (1 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) := by
  have h := TermR.term (laws := laws) (Expr.id w) (1 : R.Perms)
  simp only [R.atUnit_term_id laws, ↓reduceIte] at h
  exact h

/-- **Root-free composites placed between identities are root-free composites.** -/
theorem TermR.sandwich (l r : List (Fin R.letters)) {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} (h : TermR laws X) :
    TermR laws (R.sandwich laws l r X) := by
  induction h with
  | term e ℓ =>
    rw [← R.termX_sandwich (laws := laws) l r e ℓ]
    exact TermR.term _ _
  | mul _ _ ihX ihY =>
    rw [← R.sandwich_mul]
    exact TermR.mul ihX ihY
  | cast hu hv _ ih => subst hu hv; exact ih
  | adj _ ih =>
    rw [← R.adj_sandwich]
    exact TermR.adj ih

/-- The value at the unit of a cast map. -/
theorem atUnit_ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    atUnit (R.regAlgebra laws) (ocast R hu hv f) =
      (hu ▸ hv ▸ atUnit (R.regAlgebra laws) f :
        Matrix (R.Reg × WordIdx R.letterDim v') (R.Reg × WordIdx R.letterDim u') L.K) := by
  subst hu hv
  rfl

/-- **The nested cup of a word is, at the unit, a root-free composite of record terms.** -/
theorem termR_atUnit_cupWord (hC : R.LetterCupTerms laws) :
    ∀ w : List (Fin R.letters), TermR laws (atUnit (R.regAlgebra laws) (cupWord laws w))
  | [] => by
    have h := termR_one laws ([] : List (Fin R.letters))
    rw [← atUnit_oid_one laws []] at h
    exact h
  | a :: w => by
    obtain ⟨e, ℓ, he⟩ := hC a
    rw [cupWord, atUnit_ocast, ocomp, atUnit_compNode, atUnit_otensor_oid_oid, ← he]
    have hT : TermR laws (R.termX laws e ℓ : Matrix (R.Reg × WordIdx R.letterDim ([a] ++ ([] ++ [R.dual a])))
        (R.Reg × WordIdx R.letterDim []) L.K) := TermR.term e ℓ
    exact TermR.cast rfl (by simp [revDual_cons]) (TermR.mul ((termR_atUnit_cupWord hC w).sandwich laws [a] [R.dual a]) hT)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
