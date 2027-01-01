module

public import SymPlGH.Evaluation.Odd.Record.Legs.Datum

/-!
# The leg-expanded datum closed under adjoints

Lemmas 15.17 and 15.23 (the norms and kernels are doubled diagrams, a
term with its adjoint), Lemma 15.23.

`R.expandAdj X` has the reference, the letters, the passages, the readers, the cups and the caps of `R`; its coupons
are the coupons of the signature of `R` conjugated by the expansion maps of `X`, `iota_out ∘ k ∘ iota_in^*` (first
block), and their adjoints `iota_in ∘ k^* ∘ iota_out^*` on the exchanged words (second block). Every coupon then has
its adjoint as a coupon (`expandAdj_partner`). Its laws, snake identities and standard bends are those of `R`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Record.Legs
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The leg-expanded datum closed under adjoints**: the expanded coupons `iota_out ∘ k ∘ iota_in^*` and their
adjoints. -/
def expandAdj (X : R.LegExpansion) : RecordDatum L :=
  { R with
    coupons := R.signature.coupons + R.signature.coupons
    couponIn := fun j => if h : j.val < R.signature.coupons then X.flat (R.signature.input ⟨j.val, h⟩) else
      X.flat (R.signature.output ⟨j.val - R.signature.coupons, by omega⟩)
    couponOut := fun j => if h : j.val < R.signature.coupons then X.flat (R.signature.output ⟨j.val, h⟩) else
      X.flat (R.signature.input ⟨j.val - R.signature.coupons, by omega⟩)
    coupon := fun j =>
      if h : j.val < R.signature.coupons then by
        simp only [h, dite_true]
        exact X.couponMat ⟨j.val, h⟩
      else by
        simp only [h, dite_false]
        exact R.adj (X.couponMat ⟨j.val - R.signature.coupons, by omega⟩) }

variable {R} (X : R.LegExpansion)

theorem expandAdj_snake (h : R.Snake) : (R.expandAdj X).Snake := by
  obtain ⟨h1, h2⟩ := h; exact ⟨h1, h2⟩

theorem expandAdj_standardBends (h : R.StandardBends) : (R.expandAdj X).StandardBends := h

theorem expandAdj_lt (k : Fin R.signature.coupons) : k.val < (R.expandAdj X).coupons := by
  show k.val < R.signature.coupons + R.signature.coupons
  omega

theorem expandAdj_lt' (k : Fin R.signature.coupons) :
    k.val + R.signature.coupons < (R.expandAdj X).coupons := by
  show k.val + R.signature.coupons < R.signature.coupons + R.signature.coupons
  omega

theorem expandAdj_couponIn (k : Fin R.signature.coupons) :
    (R.expandAdj X).couponIn ⟨k.val, expandAdj_lt X k⟩ = X.flat (R.signature.input k) := by
  simp [expandAdj, k.2]

theorem expandAdj_couponOut (k : Fin R.signature.coupons) :
    (R.expandAdj X).couponOut ⟨k.val, expandAdj_lt X k⟩ = X.flat (R.signature.output k) := by
  simp [expandAdj, k.2]

theorem expandAdj_coupon_heq (k : Fin R.signature.coupons) :
    HEq ((R.expandAdj X).coupon ⟨k.val, expandAdj_lt X k⟩) (X.couponMat k) := by
  simp only [expandAdj, k.2, dite_true]
  exact heq_mpr _ _

theorem expandAdj_couponIn' (k : Fin R.signature.coupons) :
    (R.expandAdj X).couponIn ⟨k.val + R.signature.coupons, expandAdj_lt' X k⟩ = X.flat (R.signature.output k) := by
  have h : ¬ (k.val + R.signature.coupons < R.signature.coupons) := by omega
  simp [expandAdj, h]

theorem expandAdj_couponOut' (k : Fin R.signature.coupons) :
    (R.expandAdj X).couponOut ⟨k.val + R.signature.coupons, expandAdj_lt' X k⟩ = X.flat (R.signature.input k) := by
  have h : ¬ (k.val + R.signature.coupons < R.signature.coupons) := by omega
  simp [expandAdj, h]

theorem expandAdj_coupon_heq' (k : Fin R.signature.coupons) :
    HEq ((R.expandAdj X).coupon ⟨k.val + R.signature.coupons, expandAdj_lt' X k⟩) (R.adj (X.couponMat k)) := by
  have h : ¬ (k.val + R.signature.coupons < R.signature.coupons) := by omega
  have e : ∀ p, (⟨k.val + R.signature.coupons - R.signature.coupons, p⟩ : Fin R.signature.coupons) = k :=
    fun _ => Fin.ext (by simp)
  simp only [expandAdj, h, dite_false]
  refine (heq_mpr _ _).trans ?_
  rw [e]

theorem heq_adj {α β α' β' : Type} (hα : α = α') (hβ : β = β')
    {A : Matrix α β L.K} {A' : Matrix α' β' L.K} (h : HEq A A') : HEq (R.adj A) (R.adj A') := by
  subst hα hβ; cases h; rfl

/-- **The second-block coupon is the adjoint of the first-block coupon** (Lemma 15.23: a term with its adjoint). -/
theorem expandAdj_heq_adj (k : Fin R.signature.coupons) :
    HEq ((R.expandAdj X).coupon ⟨k.val + R.signature.coupons, expandAdj_lt' X k⟩)
      (R.adj ((R.expandAdj X).coupon ⟨k.val, expandAdj_lt X k⟩)) :=
  (expandAdj_coupon_heq' X k).trans (heq_adj (congrArg (WordIdx R.letterDim) (expandAdj_couponOut X k)).symm
    (congrArg (WordIdx R.letterDim) (expandAdj_couponIn X k)).symm (expandAdj_coupon_heq X k).symm)

/-- **The first-block coupon is the adjoint of the second-block coupon.** -/
theorem expandAdj_heq_adj' (hconj : ∀ z, R.conj (R.conj z) = z) (k : Fin R.signature.coupons) :
    HEq ((R.expandAdj X).coupon ⟨k.val, expandAdj_lt X k⟩)
      (R.adj ((R.expandAdj X).coupon ⟨k.val + R.signature.coupons, expandAdj_lt' X k⟩)) := by
  have hadj : ∀ {α β : Type} (A : Matrix α β L.K), R.adj (R.adj A) = A := by
    intro α β A; ext; simp [RecordDatum.adj, hconj]
  refine (expandAdj_coupon_heq X k).trans ?_
  rw [← hadj (X.couponMat k)]
  exact heq_adj (congrArg (WordIdx R.letterDim) (expandAdj_couponOut' X k)).symm
    (congrArg (WordIdx R.letterDim) (expandAdj_couponIn' X k)).symm (expandAdj_coupon_heq' X k).symm

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
