module

public import SymPlGH.Paper.Section14PlusCrossDualWord
public import SymPlGH.Paper.Section14PlusCrossDualWordId

/-! The bent law and plain passage through identity layers of a word crossing. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} (conj : L.K →+* L.K)
    {u v w : List (Fin R.letters)}

private theorem bentShape_of_layer_value {f g : Expr R.signature u v}
    (h : Expr.value R.letterDim R.signatureMat f = Expr.value R.letterDim R.signatureMat g)
    (hg : BentShape R.letterDim conj R.signatureMat g) :
    BentShape R.letterDim conj R.signatureMat f := by
  intro c c₁ Y hu hv
  subst u v
  rw [bentShape_iff] at hg
  rw [← h] at hg
  exact hg

theorem plainBent_comp_idOnly_left (f : Expr R.signature u v) (g : Expr R.signature v w)
    (hf : Expr.IdOnly f) (hg : Expr.PlainPass R g ∧ BentShape R.letterDim conj R.signatureMat g) :
    Expr.PlainPass R (.comp f g) ∧ BentShape R.letterDim conj R.signatureMat (.comp f g) := by
  have huv := Expr.IdOnly.eq f hf
  subst v
  obtain ⟨hp, he⟩ := plainValue_comp_idOnly_left f g hf hg.1
  exact ⟨hp, bentShape_of_layer_value conj (eq_of_heq he) hg.2⟩

theorem plainBent_comp_idOnly_right (f : Expr R.signature u v) (g : Expr R.signature v w)
    (hg : Expr.IdOnly g) (hf : Expr.PlainPass R f ∧ BentShape R.letterDim conj R.signatureMat f) :
    Expr.PlainPass R (.comp f g) ∧ BentShape R.letterDim conj R.signatureMat (.comp f g) := by
  have hvw := Expr.IdOnly.eq g hg
  subst w
  obtain ⟨hp, he⟩ := plainValue_comp_idOnly_right f g hg hf.1
  exact ⟨hp, bentShape_of_layer_value conj (eq_of_heq he) hf.2⟩

theorem plainBent_tensor_idNil_left (e : Expr R.signature u v)
    (he : Expr.PlainPass R e ∧ BentShape R.letterDim conj R.signatureMat e) :
    Expr.PlainPass R (.tensor (.id []) e) ∧
      BentShape R.letterDim conj R.signatureMat (.tensor (.id []) e) := by
  refine ⟨⟨trivial, he.1⟩, bentShape_of_layer_value conj ?_ he.2⟩
  ext i j
  simp only [Expr.value, submatrix_apply, kroneckerMap_apply,
    Matrix.one_apply_eq, one_mul]
  rfl


end SymPlGH.Paper.StepsDiscs
