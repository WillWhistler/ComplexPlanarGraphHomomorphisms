module

public import SymPlGH.Evaluation.Odd.Record.Flatten
public import SymPlGH.Evaluation.Summation.TupleRecoding

/-!
# The terms of the record as tests of one frame

Theorem 12.10 (up to a common nonzero factor, `F` belongs to a family of Lemma 12.1),
Lemmas 13.19, 13.25 and 13.27 (the reference tree: completed coupons with the passages `c_Y`, the resolution
`Π_g` on every reference edge, the readers `Θ_i`, the split `δ` and the product of the frame),
Lemma 15.19, with the labels read through their slot images (Lemma 13.27,
`Summation.blockRecord`).

The record of a closed expression is assembled from its nodes (`Expr.term`): a completed coupon,
an identity or a reader on one letter, each with `Π_g` on its reference edge, the composition rule
and the tensor rule. `TermGadgets` collects one placed gadget for each of these steps, as closure
properties of a predicate `Realized` on labelled maps, and at the root a reading of a realized
closed map as a member of the scaled family on the slot images of the labels. The member vanishes
on blocks which are no slot images (`RootReading.slots_injective`).

* `realized_term`: every labelled term is realized.
* `blockRecord_mem`: the record of every closed expression, read on slot images, is zero or a
  member of the scaled family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {n : ℕ} {S : CouponSignature n} {G : Type}
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] {q d : ℕ}

/-- **A root reading**: a member `f` of the scaled family (or zero) on the block tuples, equal to
the coded record `r` at blocks which are the images of codes, and zero at blocks which are not. -/
structure RootReading (family : ClosedRecordFamily (L.toMatrixValuePresentation q)) {m : ℕ}
    (s : Fin m → ℕ) (β : ∀ j, Fin d → Option (Fin (s j) → Fin q)) (r : (Fin m → Fin d) → L.K)
    (f : (Fin (∑ j, s j) → Fin q) → L.K) : Prop where
  member : f = 0 ∨ f ∈ family.scaled.functions (∑ j, s j)
  decoded : ∀ z t, Decodes s β z t → f t = r z
  slots_injective : ∀ t, (¬ ∃ z, Decodes s β z t) → f t = 0

/-- **The gadgets of the record terms.** `Realized e T`: the labelled map `T` on the expression
`e` is realized by a placed gadget of the frame, with the reference running through it.
* `coupon`, `id`, `read`: the completed coupon, the identity wire and the reader, each with the
  resolution `Π_g` on its reference edge.
* `comp`: the composition rule (the split `δ`, the frame product, the cap on the middle word).
* `tensor`: the tensor rule (the split `δ`, the passage of the second branch past the first
  word, the frame product).
* `width`, `blocks`: the slot images of the labels of a closed expression, one block for each
  label, injective on codes.
* `root`: the reading of a realized closed map at `σ(h)` and `ζ` is a root reading of the
  record on tuples. -/
structure TermGadgets (family : ClosedRecordFamily (L.toMatrixValuePresentation q))
    (A : RegAlgebra Λ L.K) (dim : Fin n → ℕ) (P : ∀ a, RefPassage Λ (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (Pi : G → Matrix (Λ × Λ) (Λ × Λ) L.K) (readers : Fin n → ℕ)
    (Θ : ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) L.K)
    (comul : Matrix (Λ × Λ) Λ L.K) (h ζ : Λ → L.K) (code : G ↪ Fin d) where
  Realized : ∀ {u v : List (Fin n)} (e : Expr S u v),
    (Expr.Labels G readers e → Matrix (Λ × WordIdx dim v) ((Λ × Λ) × WordIdx dim u) L.K) → Prop
  coupon : ∀ k, Realized (Expr.coupon k)
    (fun g => Expr.resolve (Pi g) (Expr.refValue A dim P mat (Expr.coupon k)))
  id : ∀ w, Realized (Expr.id w) (fun g => Expr.resolve (Pi g) (Expr.refValue A dim P mat (Expr.id w)))
  read : ∀ a, Realized (Expr.read a) (fun ℓ => Expr.resolve (Pi ℓ.1) (leftExtend A (Θ a ℓ.2)))
  comp : ∀ {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) Tf Tg,
    Realized f Tf → Realized g Tg →
      Realized (Expr.comp f g) (fun ℓ => Expr.resolve (Pi ℓ.1) (compNode A (Tg ℓ.2.2) (Tf ℓ.2.1)))
  tensor : ∀ {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') Tf Tg,
    Realized f Tf → Realized g Tg →
      Realized (Expr.tensor f g) (fun ℓ => Expr.resolve (Pi ℓ.1)
        ((tensorNode A (wordPassage P u) (Tf ℓ.2.1) (Tg ℓ.2.2)).submatrix
          (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v'))
          (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u'))))
  width : ∀ e : Expr S [] [], Fin (Expr.arity e) → ℕ
  blocks : ∀ (e : Expr S [] []) j, Fin d → Option (Fin (width e j) → Fin q)
  blocks_injective : ∀ e j a a' x, blocks e j a = some x → blocks e j a' = some x → a = a'
  root : ∀ (e : Expr S [] []) T, Realized e T →
    ∃ f, RootReading family (width e) (blocks e)
      (Expr.tupleRecord code (fun ℓ => Expr.readRoot comul h ζ (T ℓ))) f

namespace TermGadgets

variable {family : ClosedRecordFamily (L.toMatrixValuePresentation q)}
  {A : RegAlgebra Λ L.K} {dim : Fin n → ℕ} {P : ∀ a, RefPassage Λ (Fin (dim a)) L.K}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K}
  {Pi : G → Matrix (Λ × Λ) (Λ × Λ) L.K} {readers : Fin n → ℕ}
  {Θ : ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) L.K}
  {comul : Matrix (Λ × Λ) Λ L.K} {h ζ : Λ → L.K} {code : G ↪ Fin d}

/-- Every labelled term of the record is realized. -/
theorem realized_term (T : TermGadgets family A dim P mat Pi readers Θ comul h ζ code) :
    ∀ {u v : List (Fin n)} (e : Expr S u v),
      T.Realized e (Expr.term A dim P mat Pi readers Θ e)
  | _, _, Expr.coupon k => T.coupon k
  | _, _, Expr.id w => T.id w
  | _, _, Expr.read a => T.read a
  | _, _, Expr.comp f g => T.comp f g _ _ (realized_term T f) (realized_term T g)
  | _, _, Expr.tensor f g => T.tensor f g _ _ (realized_term T f) (realized_term T g)

/-- A root reading is the block record. -/
theorem RootReading.eq_blockRecord {m : ℕ} {s : Fin m → ℕ} {β : ∀ j, Fin d → Option (Fin (s j) → Fin q)}
    (inj : ∀ j a a' x, β j a = some x → β j a' = some x → a = a') {r : (Fin m → Fin d) → L.K}
    {f : (Fin (∑ j, s j) → Fin q) → L.K} (reading : RootReading family s β r f) :
    f = blockRecord s β r := by
  funext t
  by_cases ex : ∃ z, Decodes s β z t
  · obtain ⟨z,dz⟩ := ex
    have ex' : ∃ z, Decodes s β z t := ⟨z,dz⟩
    rw [reading.decoded z t dz]
    unfold blockRecord
    simp only [ex', ↓reduceDIte]
    rw [Decodes.unique inj (Classical.choose_spec ex') dz]
  · rw [reading.slots_injective t ex]
    unfold blockRecord
    simp only [ex, ↓reduceDIte]

/-- **The record of a closed expression on slot images lies in the scaled family**
(Theorem 12.10 and Lemma 15.19). -/
theorem blockRecord_mem (T : TermGadgets family A dim P mat Pi readers Θ comul h ζ code)
    (e : Expr S [] []) :
    blockRecord (T.width e) (T.blocks e)
        (Expr.tupleRecord code (Expr.record A dim P mat Pi readers Θ comul h ζ e)) = 0 ∨
      blockRecord (T.width e) (T.blocks e)
        (Expr.tupleRecord code (Expr.record A dim P mat Pi readers Θ comul h ζ e)) ∈
        family.scaled.functions (∑ j, T.width e j) := by
  obtain ⟨f,reading⟩ := T.root e _ (T.realized_term e)
  have key : f = blockRecord (T.width e) (T.blocks e)
      (Expr.tupleRecord code (Expr.record A dim P mat Pi readers Θ comul h ζ e)) :=
    RootReading.eq_blockRecord (T.blocks_injective e) reading
  exact key ▸ reading.member

end TermGadgets

end SymPlGH.Evaluation.Odd.Record
