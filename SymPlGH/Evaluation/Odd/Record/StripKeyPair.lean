module

public import SymPlGH.Evaluation.Odd.Record.WalkVisitsVars
public import SymPlGH.Evaluation.Odd.Record.StripLeftLiftP
public import SymPlGH.Evaluation.Odd.Record.UnionTabShiftP

/-!
# The pair of a key of a word subdivision read by the programs

Lemma 14.36 (the decoration clause at the left outer identity), Lemma 14.34, in
the labelled frame of Lemmas 13.27 and 13.25.

A key of a word subdivision carries the offset of its root token and its right lift `ρ`. The root token is the first
token of the kind `2` at that offset (`stripRootOf_eq`); two tokens before it is the root of the tensor product of the
child and the right outer identity. When a program `topAt` reads, at the root token of every subterm of the root `c`,
the top label of the subterm on its part of a list `Y`, and the variables of a visit of the subdivision agree with `Y`
from the offset of the subdivision, the top label read at the key is the top label of the right arm on the list of the
visit, and the change of lift read at the key (`stripLeftLiftProgram`) is that of the left outer identity. So the pair of
the key lies in a subgroup when the pair of the right arm with the change of lift does (`stripKeyPair_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits)
open SymPlGH.Record.Direct.CompileProg (NB)
open EvenProg (SubAt rootAt)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] [Fintype H] {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms)
  (inProgram outP : CExpr S → H) {φ : H →* MulAut R.Perms} (Γ : Subgroup (R.Perms ⋊[φ] H))
  {E A G : Type} {eE : BitEncoding E} {eA : BitEncoding A} (eG : BitEncoding G)
  (toksP : Program E (List A) eE (listBitEncoding eA)) (kindP offAtP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))

omit [Fintype H] in
/-- **The top label read at the key of a word subdivision is the top label of its right arm**
(Lemmas 13.27 and 13.25): read two tokens before the root token at the offset of the key, when the
root token is the only token of the
kind `2` at its offset, `topAt` reads the top labels of the subterms of `c` on their parts of `Y`, and the variables
`yw` of a visit of the subdivision agree with `Y` from its offset. -/
theorem stripKeyTop_eq (e : E) (topAt : ℕ → H → R.Perms) {c : CExpr S} (Y : List (Fin d))
    (htopAt : ∀ (u : CExpr S) (q' v' : ℕ), SubAt c 0 0 u q' v' → ∀ ρ',
      topAt (rootAt q' u) ρ' = topCL code act inProgram outP u (Y.drop v') ρ')
    {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {Cc : CExpr S} {q v : ℕ}
    (hs : SubAt c 0 0 (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) q v)
    (hlt : rootAt q (CExpr.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) <
      (toksP.run e).length)
    (hk : kindP.run (e, rootAt q (CExpr.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))) = 2)
    (hinj : ∀ t' < (toksP.run e).length, kindP.run (e, t') = 2 →
      offAtP.run (e, t') = offAtP.run (e, rootAt q (CExpr.comp (.table l a b) (.tensor (.identity w₁)
        (.tensor Cc (.identity w₂))))) →
      t' = rootAt q (CExpr.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))
    (ρ : H) (yw : List (Fin d))
    (halign : ∀ j, j < nVars (CExpr.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) →
      yw[j]? = Y[v + j]?) :
    topAt (stripRootOf (toksP.run e).length (fun t => kindP.run (e, t)) (fun t => offAtP.run (e, t))
        (offAtP.run (e, rootAt q (CExpr.comp (.table l a b) (.tensor (.identity w₁)
          (.tensor Cc (.identity w₂)))))) - 2) ρ =
      topCL code act inProgram outP (.tensor Cc (.identity w₂))
        ((yw.drop (nVars (CExpr.table (S := S) l a b))).drop (nVars (CExpr.identity (S := S) w₁))) ρ := by
  rw [stripRootOf_eq _ _ _ hlt hk hinj]
  have hr : rootAt (q + 1 + 1) (CExpr.tensor Cc (CExpr.identity w₂)) =
      rootAt q (CExpr.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) - 2 := by
    simp only [rootAt, CExpr.tokens, List.length_append, List.length_singleton]
    omega
  have hsub : SubAt c 0 0 (CExpr.tensor Cc (CExpr.identity w₂)) (q + 1 + 1)
      (v + nVars (CExpr.table (S := S) l a b) + nVars (CExpr.identity (S := S) w₁)) :=
    SubAt.tens_r (SubAt.compR hs)
  have hal : VarsAlign (fun _ : Unit => Y) (CExpr.tensor Cc (CExpr.identity w₂))
      (fun _ => (yw.drop (nVars (CExpr.table (S := S) l a b))).drop (nVars (CExpr.identity (S := S) w₁)))
      (v + nVars (CExpr.table (S := S) l a b) + nVars (CExpr.identity (S := S) w₁)) :=
    VarsAlign.tens_r (VarsAlign.compR (Y := fun _ : Unit => Y) (y := fun _ => yw) (fun _ j hj => halign j hj))
  rw [← hr, htopAt _ _ _ hsub ρ, ← hal.topCL_eq code act inProgram outP () ρ]

end SymPlGH.Evaluation.Odd.Record
