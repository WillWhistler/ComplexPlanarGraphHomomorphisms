module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRead
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle
public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafExpansions
public import SymPlGH.Even.Direct.Compile.CompileCalculus

/-!
# The expansion of a word subdivision whose strip coupon is a read gate

Lemma 14.37.

When the entry of the strip coupon of a word subdivision `table l a b ; (id w₁ ⊗ (C ⊗ id w₂))` is the read gate of a
word `W` at the port `Q` (`readFold`), and the outer word `w₁` has the length of `W`, the expansion of the subdivision
is the read gate followed by the identities of the far word and of the reversed dual word around the expansion of the
child: its input word is `Q`, its output word is the far word, the output of the child and the reversed dual word, and
the input of the child is the inner port (`strip_expand_shape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr portWordAt castTarget castSource)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {ws : SymPlGH.Record.Direct.WordProgram}
  (far dualL : Fin R.letters → Fin R.letters)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
    Expr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))

/-- **The expansion of a word subdivision whose strip coupon is a read gate** (Lemma 14.37): its input word is the
port, its output word is the far word, the output of the child and the reversed dual word, the input of the child is
the inner port, and the expansion is the read gate followed by the identities around the child. -/
theorem strip_expand_shape {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {Cc : CExpr R.signature}
    {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) =
      some (E, ps))
    {Ec : Σ u v, OExpr R.signature u v} {pc : List ℕ} (hEc : CExpr.expandVars X ws Cc = some (Ec, pc))
    (W : List (Fin R.letters))
    (htab : ∀ e, X.table l (portWordAt ws a) (portWordAt ws b) = some e →
      ∃ hv : W.map far ++ (innerPort nextPort W ((portWordAt ws a).map X.letterOf) ++ (W.map dualL).reverse) =
          (portWordAt ws b).map X.letterOf,
        e = castTarget hv (readFold far dualL nextPort gate W ((portWordAt ws a).map X.letterOf)))
    (hlen : (portWordAt ws w₁).length = W.length) (hlen₂ : (portWordAt ws w₂).length = W.length) :
    E.1 = (portWordAt ws a).map X.letterOf ∧
      E.2.1 = W.map far ++ (Ec.2.1 ++ (W.map dualL).reverse) ∧
      Ec.1 = innerPort nextPort W ((portWordAt ws a).map X.letterOf) ∧
      ∃ eC : Expr R.signature (innerPort nextPort W ((portWordAt ws a).map X.letterOf)) Ec.2.1, HEq Ec.2.2 eC ∧
        HEq E.2.2 (Expr.comp (readFold far dualL nextPort gate W ((portWordAt ws a).map X.letterOf))
          (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))) := by
  obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
  obtain ⟨e₀, he₀, hEe, -, -⟩ := expandVars_table_size hf
  obtain ⟨hv, rfl⟩ := htab e₀ he₀
  obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, h₁, h₂, he', -⟩ := expandVars_tensor_inv hg
  obtain ⟨u₃, v₃, u₄, v₄, e₃, e₄, p₃, p₄, h₃, h₄, he₂, -⟩ := expandVars_tensor_inv h₂
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h₁ h₄
  obtain ⟨h₁, -⟩ := h₁
  obtain ⟨h₄, -⟩ := h₄
  rw [hEc, Option.some.injEq, Prod.mk.injEq] at h₃
  obtain ⟨rfl, -⟩ := h₃
  cases h₁
  cases h₄
  cases he₂
  cases he'
  -- the input of the strip coupon is the port, its output the input of the tensor product
  have hu : u = (portWordAt ws a).map X.letterOf := congrArg (fun E : Σ u v, OExpr R.signature u v => E.1) hEe
  have hvb := congrArg (fun E : Σ u v, OExpr R.signature u v => E.2.1) hEe
  simp only at hvb
  subst hu
  have he : HEq e (castTarget hv (readFold far dualL nextPort gate W ((portWordAt ws a).map X.letterOf))) :=
    (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hEe).2)).2
  have hcat := hv.trans hvb.symm
  have hl₁ : ((portWordAt ws w₁).map X.letterOf).length = (W.map far).length := by simp [hlen]
  obtain ⟨h₁', hrest⟩ := List.append_inj hcat.symm hl₁
  have hl₂ : ((portWordAt ws w₂).map X.letterOf).length = ((W.map dualL).reverse).length := by simp [hlen₂]
  obtain ⟨h₃', h₂'⟩ := List.append_inj' hrest.symm hl₂.symm
  clear hEe hf hg h₂ he₀ hEc
  generalize hq₁ : (portWordAt ws w₁).map X.letterOf = q₁ at *
  generalize hq₂ : (portWordAt ws w₂).map X.letterOf = q₂ at *
  subst h₁' h₂' h₃'
  clear htab
  generalize hB : (portWordAt ws b).map X.letterOf = B at *
  subst hv
  refine ⟨rfl, rfl, rfl, e₃, HEq.rfl, ?_⟩
  have he' : e = readFold far dualL nextPort gate W ((portWordAt ws a).map X.letterOf) := eq_of_heq he
  rw [he']

end SymPlGH.Evaluation.Odd.Record
