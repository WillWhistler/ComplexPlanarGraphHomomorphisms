module

public import SymPlGH.Paper.Section14PlusDiscFamilyOffLeaf
public import SymPlGH.Paper.Section14PlusDiscFamilyOffPart
public import SymPlGH.Paper.Section14PlusDiscCOff

/-!
# The offset frame from token weights (Lemma 14.36)

The atom and identity weights are defined for all terms. A successful
expansion of the whole term guarantees the agreement of its frame with
the one using expansion arities, including all its subterm entries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CoreProg (wordLens)

variable {P : PlusData}

/-- The token weight of the compressed expression of a part. -/
def coPieceEcAr (Cat : PlusCatalogue P) (ws : WordProgram) (a : Section14Composite.Piece P) : ℕ :=
  ecAr (coLW (wordLens (Cat.plusProgram ws))) a.expr

/-- The weight of a string identity. -/
def coIdentEcAr (w : Word) : ℕ := coIdAr w.length

variable {Cat : PlusCatalogue P} {ws : WordProgram} {X : CompressedExpansion P.R.signature}
  (hw : EcLeafW (coLW (wordLens (Cat.plusProgram ws))) X (Cat.plusProgram ws))

include hw

/-- In a successful expansion all entries of the composite frame are correct. -/
theorem coFr_ecAr : ∀ (t : Term Letter (Section14Composite.Piece P))
    {E : Σ u v, Expr P.R.signature u v} {ps : List ℕ},
    CExpr.expandVars X (Cat.plusProgram ws) (flatten Cat ws t) = some (E, ps) →
      coFr (coPieceEcAr Cat ws) coIdentEcAr t =
        coFr (coPieceAr X (Cat.plusProgram ws)) (coIdentAr Cat ws X (Cat.plusProgram ws)) t
  | .atom a, _, _, h => by
      simp only [coFr]
      exact congrArg coLeaf ((arity_eq_ecAr hw _ h).symm.trans (arityC_eq _ h).symm)
  | .ident w, _, _, h => by
      simp only [coFr]
      exact congrArg coLeaf ((coAr_ident Cat ws w).symm.trans
        ((arity_eq_ecAr hw _ h).symm.trans (arityC_eq _ h).symm))
  | .comp f g, _, _, h => by
      obtain ⟨_, _, _, _, _, _, _, hf, hg, -, -⟩ := expandVars_comp_inv (by simpa [flatten] using h)
      rw [coFr, coFr, coFr_ecAr f hf, coFr_ecAr g hg]
  | .tensor f g, _, _, h => by
      obtain ⟨_, _, _, _, _, _, _, _, hf, hg, -, -⟩ := expandVars_tensor_inv (by simpa [flatten] using h)
      rw [coFr, coFr, coFr_ecAr f hf, coFr_ecAr g hg]

theorem coFr_arity_ecAr (t : Term Letter (Section14Composite.Piece P))
    {E : Σ u v, Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X (Cat.plusProgram ws) (flatten Cat ws t) = some (E, ps)) :
    (coFr (coPieceEcAr Cat ws) coIdentEcAr t).1 = Expr.arity E.2.2 := by
  rw [coFr_ecAr hw t h]
  exact (coFr_expand t h).1

theorem coLook_ecAr (t : Term Letter (Section14Composite.Piece P))
    {E : Σ u v, Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X (Cat.plusProgram ws) (flatten Cat ws t) = some (E, ps)) (p : List Step) :
    coLook p (coFr (coPieceEcAr Cat ws) coIdentEcAr t) =
      (t.sub p).map fun _ => (offAt E.2.2 p, subArity E.2.2 p) := by
  rw [coFr_ecAr hw t h]
  exact coLook_expand t h p

theorem coLook_disc_ecAr (Δ : Disc Letter (Section14Composite.Piece P))
    {E : Σ u v, Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) = some (E, ps))
    (p : List Step) :
    coLook p (((coDOps (plusKinds Cat ws) (coPieceEcAr Cat ws) coIdentEcAr Δ).foldl coStep []).headD coNil) =
      ((Δ.term (plusKinds Cat ws)).sub p).map fun _ => (offAt E.2.2 p, subArity E.2.2 p) := by
  rw [coDOps_run, List.headD_cons]
  exact coLook_ecAr hw _ h p


end SymPlGH.Paper.Section14Record
