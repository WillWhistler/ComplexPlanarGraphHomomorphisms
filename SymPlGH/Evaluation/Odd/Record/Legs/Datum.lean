module

public import SymPlGH.Evaluation.Odd.Record.Legs.Words
public import SymPlGH.Evaluation.Odd.Record.StandardBends

/-!
# The leg-expanded record datum

See Section 15.

A leg expansion of a record datum `R` (`RecordDatum.LegExpansion`) gives every letter `a` a word `word a`
and a plain map `iso a : a → word a`; it is isometric when `iso a^* iso a = 1` for the adjoint of the datum.
The expanded datum `R.expand X Y` has the reference, the letters, the passages, the readers, the cups and the
caps of `R`, and as coupons the coupons of the signature of `R` (its coupons, cups and caps) conjugated by the
expansion maps: `iso_out ∘ k ∘ iso_in^*` for `X` (the first copy) and for `Y` (the second copy, used for the
planar reflection). Its laws, snake identities and standard bends are those of `R` (`expand_laws`,
`expand_snake`, `expand_standardBends`): none of them involves the coupons.

A plane expression over `R` expands to one over `R.expand X Y` (`RecordDatum.expandExpr`), and for an
isometric `X` the expansion intertwines the expansion maps (`RecordDatum.value_expandExpr`): a closed
expression keeps its value (`RecordDatum.value_expandExpr_closed`), a tree state `t` expands to
`iso_out ∘ t`, a cap system `c` to `c'` with `c' ∘ iso_in = c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Record.Legs SymPlGH.Evaluation.Odd.Record.Bend
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **A leg expansion of a record datum** (for Lemma 15.17): a word of letters and a plain map into it for every
letter. -/
structure LegExpansion where
  /-- The word of letters replacing a letter. -/
  word : Fin R.letters → List (Fin R.letters)
  /-- The map of a letter into its word. -/
  iso : ∀ a, Matrix (WordIdx R.letterDim (word a)) (Fin (R.letterDim a)) L.K

variable {R}

/-- **The expansion is isometric** (Lemma 15.17: `ι^* ι = I`), for the adjoint of the datum. -/
def LegExpansion.Isometric (X : R.LegExpansion) : Prop := ∀ a, R.adj (X.iso a) * X.iso a = 1

/-- The expanded word of a word. -/
abbrev LegExpansion.flat (X : R.LegExpansion) (u : List (Fin R.letters)) : List (Fin R.letters) :=
  flatWord X.word u

/-- The expansion map of a word: the tensor product of the maps of its letters. -/
abbrev LegExpansion.wordMap (X : R.LegExpansion) (u : List (Fin R.letters)) :
    Matrix (WordIdx R.letterDim (X.flat u)) (WordIdx R.letterDim u) L.K :=
  wordIso R.letterDim X.word X.iso u

/-- The expanded coupon of a coupon `k` of the signature of `R`: `iso_out ∘ k ∘ iso_in^*`. -/
def LegExpansion.couponMat (X : R.LegExpansion) (k : Fin R.signature.coupons) :
    Matrix (WordIdx R.letterDim (X.flat (R.signature.output k)))
      (WordIdx R.letterDim (X.flat (R.signature.input k))) L.K :=
  X.wordMap (R.signature.output k) * R.signatureMat k * R.adj (X.wordMap (R.signature.input k))

variable (R)

/-- **The leg-expanded datum** (Lemma 15.17): the coupons of the signature of `R` conjugated by the expansion
maps of `X` (first copy) and of `Y` (second copy); everything else is that of `R`. -/
def expand (X Y : R.LegExpansion) : RecordDatum L :=
  { R with
    coupons := R.signature.coupons + R.signature.coupons
    couponIn := fun j => if h : j.val < R.signature.coupons then X.flat (R.signature.input ⟨j.val, h⟩) else
      Y.flat (R.signature.input ⟨j.val - R.signature.coupons, by omega⟩)
    couponOut := fun j => if h : j.val < R.signature.coupons then X.flat (R.signature.output ⟨j.val, h⟩) else
      Y.flat (R.signature.output ⟨j.val - R.signature.coupons, by omega⟩)
    coupon := fun j =>
      if h : j.val < R.signature.coupons then by
        simp only [h, dite_true]
        exact X.couponMat ⟨j.val, h⟩
      else by
        simp only [h, dite_false]
        exact Y.couponMat ⟨j.val - R.signature.coupons, by omega⟩ }

variable {R} (X Y : R.LegExpansion)

theorem expand_dual_dual (h : ∀ a, R.dual (R.dual a) = a) : ∀ a, (R.expand X Y).dual ((R.expand X Y).dual a) = a :=
  h

/-- The index of the first-copy coupon of a coupon of the signature of `R`. -/
def expandIdx (k : Fin R.signature.coupons) : Fin (R.expand X Y).signature.coupons :=
  ⟨k.val, by
    show k.val < R.signature.coupons + R.signature.coupons + R.letters + R.letters
    omega⟩

theorem expandIdx_lt (k : Fin R.signature.coupons) : (expandIdx X Y k).val < (R.expand X Y).coupons := by
  show k.val < R.signature.coupons + R.signature.coupons
  omega

theorem expand_couponIn (k : Fin R.signature.coupons) :
    (R.expand X Y).couponIn ⟨k.val, expandIdx_lt X Y k⟩ = X.flat (R.signature.input k) := by
  simp [expand, k.2]

theorem expand_couponOut (k : Fin R.signature.coupons) :
    (R.expand X Y).couponOut ⟨k.val, expandIdx_lt X Y k⟩ = X.flat (R.signature.output k) := by
  simp [expand, k.2]

theorem expand_coupon_heq (k : Fin R.signature.coupons) :
    HEq ((R.expand X Y).coupon ⟨k.val, expandIdx_lt X Y k⟩) (X.couponMat k) := by
  simp only [expand, k.2, dite_true]
  exact heq_mpr _ _

variable {X}

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
