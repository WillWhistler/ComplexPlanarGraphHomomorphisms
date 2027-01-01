module

public import SymPlGH.Paper.Section14PlusDiscC1Codes
public import SymPlGH.Paper.Section14CompositeExpansion

/-!
# The code of the arrangement of a construction (C1) of `D⁺` (Lemma 14.50, in the proof of Lemma 14.36)

The juxtaposition of the body of a construction (C1) of `D⁺`, written out and expanded, is a right-nested tensor
product of the expansions of its discs and of its legs, ending in the identity on the empty word; the expansion of a
leg on listed letters is the juxtaposition of the identities of its letters. So the arrangement of the body on the
expansion, read with mirrors, has a code (`plus_arrOf_some`), which decodes to the arrangement (`arrOf_decode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite

/-- The words of the identities of the letters of a word, one letter each. -/
def leafCode {n : ℕ} : List (Fin n) → List (List (Fin n))
  | [] => [[]]
  | [a] => [[a]]
  | a :: b :: w => [a] :: leafCode (b :: w)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem expandVars_identity_port (p : ℕ × Bool) {v : Word} (hv : portWordAt (Cat.plusProgram ws) p = v) :
    CExpr.expandVars P.X (Cat.plusProgram ws) (.identity p) =
      some (⟨v.map P.X.letterOf, v.map P.X.letterOf, Expr.id (v.map P.X.letterOf)⟩, []) := by
  subst v
  rfl

/-- **The expansion of a leg on listed letters** is the juxtaposition of the identities of its letters, whose words,
read with mirrors, are one letter each. -/
theorem expandVars_flatten_ident_code : ∀ (w : Word), Cat.Listed w →
    ∃ e : Expr P.R.signature (w.map P.X.letterOf) (w.map P.X.letterOf),
      CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws (.ident w)) =
        some (⟨w.map P.X.letterOf, w.map P.X.letterOf, e⟩, []) ∧
      idCode (P.R.toMirrors e) = some (leafCode (w.map P.X.letterOf))
  | [], _ => ⟨Expr.id [], expandVars_identity_port Cat ws (Cat.emptyAddr ws, false) (v := [])
      (by simp [portWordAt, Cat.word_emptyAddr ws]), rfl⟩
  | [a], hw => ⟨Expr.id [P.X.letterOf a], expandVars_identity_port Cat ws (Cat.leafAddr ws a, false) (v := [a])
      (by simp [portWordAt, Cat.word_leafAddr ws a (hw a (by simp))]), rfl⟩
  | a :: b :: w, hw => by
    obtain ⟨e', he', hc'⟩ := expandVars_flatten_ident_code (b :: w) (fun x h => hw x (List.mem_cons_of_mem _ h))
    refine ⟨Expr.tensor (Expr.id [P.X.letterOf a]) e', ?_, ?_⟩
    · change CExpr.expandVars P.X (Cat.plusProgram ws)
        (.tensor (.identity (Cat.leafAddr ws a, false)) (flatten Cat ws (.ident (b :: w)))) = _
      have hf := expandVars_identity_port Cat ws (Cat.leafAddr ws a, false) (v := [a])
        (by simp [portWordAt, Cat.word_leafAddr ws a (hw a (by simp))])
      rw [CExpr.expandVars, he', hf]
      rfl
    · change (idCode (P.R.toMirrors e')).map ([P.X.letterOf a] :: ·) = _
      rw [hc']
      rfl

/-- The legs of a body are on listed letters. -/
def Body.LegsListed : Body Letter (Piece P) → Prop
  | .nil => True
  | .disc _ r => Body.LegsListed r
  | .leg w r => Cat.Listed w ∧ Body.LegsListed r

/-- **The arrangement of the body of a construction (C1) of `D⁺` on its expansion, read with mirrors, has a code.** -/
theorem plus_arrOf_some (hw : Disc Letter (Piece P) → List (Fin P.R.letters) × List (Fin P.R.letters))
    (lw : List Letter → List (Fin P.R.letters)) :
    ∀ (b : Body Letter (Piece P)) {u v : List (Fin P.R.letters)} {eb : Expr P.R.signature u v} {pb : List ℕ},
      CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws (b.term (plusKinds Cat ws))) =
        some (⟨u, v, eb⟩, pb) → Body.LegsListed Cat b →
      ∃ a, arrOf hw lw b (P.R.toMirrors eb) = some a
  | .nil, u, v, eb, pb, he, _ => by
      obtain ⟨e, he', hc⟩ := expandVars_flatten_ident_code Cat ws [] (fun _ h => absurd h List.not_mem_nil)
      change CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws (.ident [])) = _ at he
      rw [he'] at he
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨hE, -⟩ := he
      cases hE
      exact ⟨_, by change (idCode (P.R.toMirrors e)).map _ = _; rw [hc]; rfl⟩
  | .disc d r, u, v, eb, pb, he, hl => by
      change CExpr.expandVars P.X (Cat.plusProgram ws)
        (.tensor (flatten Cat ws (d.term (plusKinds Cat ws))) (flatten Cat ws (r.term (plusKinds Cat ws)))) = _ at he
      obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, -, h₂, hE, -⟩ := expandVars_tensor_inv he
      cases hE
      obtain ⟨a, ha⟩ := plus_arrOf_some hw lw r h₂ hl
      exact ⟨_, by change (arrOf hw lw r (P.R.toMirrors e₂)).map _ = _; rw [ha]; rfl⟩
  | .leg w r, u, v, eb, pb, he, hl => by
      change CExpr.expandVars P.X (Cat.plusProgram ws)
        (.tensor (flatten Cat ws (.ident w)) (flatten Cat ws (r.term (plusKinds Cat ws)))) = _ at he
      obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, h₁, h₂, hE, -⟩ := expandVars_tensor_inv he
      cases hE
      obtain ⟨e, he', hc⟩ := expandVars_flatten_ident_code Cat ws w hl.1
      rw [he'] at h₁
      simp only [Option.some.injEq, Prod.mk.injEq] at h₁
      obtain ⟨hE₁, -⟩ := h₁
      cases hE₁
      obtain ⟨a, ha⟩ := plus_arrOf_some hw lw r h₂ hl.2
      exact ⟨_, by
        change (idCode (P.R.toMirrors e)).bind (fun ws' => (arrOf hw lw r (P.R.toMirrors e₂)).map _) = _
        rw [hc, ha]
        rfl⟩

end SymPlGH.Paper.Section14Record
