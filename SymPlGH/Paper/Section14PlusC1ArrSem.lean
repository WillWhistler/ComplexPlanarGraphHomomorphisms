module

public import SymPlGH.Paper.Section14PlusC1ArrMachine

/-!
# The code of the arrangement of a body of `D⁺` (proof of Lemma 14.36)

With no words at the discs and the legs, the code of the arrangement of the body of a construction (C1) of `D⁺` on its
expansion, read with mirrors, lists from the left a hole with the port and the front of every disc, read in the
letters, and a leg with the words of the letters of every leg, and ends with the word of no letter
(`plus_arrOf_eq`), where the expansion of every disc of the body has its port and its front as its words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The words of the expansions of the discs of a body are their ports and fronts**, read in the letters. -/
def BodyDiscWords : Body Letter (Piece P) → Prop
  | .nil => True
  | .disc d r => (∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws (d.term (plusKinds Cat ws))) = some (⟨u, v, e⟩, ps) →
        u = d.port.map P.X.letterOf ∧ v = (Disc.front (plusKinds Cat ws) d).map P.X.letterOf) ∧ BodyDiscWords r
  | .leg _ r => BodyDiscWords r

/-- No words at the discs. -/
def arrHw0 {W A : Type} {n : ℕ} : Disc W A → List (Fin n) × List (Fin n) := fun _ => ([], [])

/-- No words at the legs. -/
def arrLw0 {W : Type} {n : ℕ} : List W → List (Fin n) := fun _ => []

/-- **The code of the arrangement of a body of `D⁺` on its expansion, read with mirrors**, with no words at the discs
and the legs: the items `arrBodyItems` and the word of no letter. -/
theorem plus_arrOf_eq :
    ∀ (b : Body Letter (Piece P)) {u v : List (Fin P.R.letters)} {eb : Expr P.R.signature u v} {pb : List ℕ},
      CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws (b.term (plusKinds Cat ws))) =
        some (⟨u, v, eb⟩, pb) → Body.LegsListed Cat b → BodyDiscWords Cat ws b →
      arrOf arrHw0 arrLw0 b (P.R.toMirrors eb) = some (arrBodyItems Cat ws P.X.letterOf b, [[]])
  | .nil, u, v, eb, pb, he, _, _ => by
      obtain ⟨e, he', hc⟩ := expandVars_flatten_ident_code Cat ws [] (fun _ h => absurd h List.not_mem_nil)
      change CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws (.ident [])) = _ at he
      rw [he'] at he
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨hE, -⟩ := he
      cases hE
      change (idCode (P.R.toMirrors e)).map _ = _
      rw [hc]
      rfl
  | .disc d r, u, v, eb, pb, he, hl, hd => by
      change CExpr.expandVars P.X (Cat.plusProgram ws)
        (.tensor (flatten Cat ws (d.term (plusKinds Cat ws))) (flatten Cat ws (r.term (plusKinds Cat ws)))) = _ at he
      obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, h₁, h₂, hE, -⟩ := expandVars_tensor_inv he
      cases hE
      obtain ⟨rfl, rfl⟩ := hd.1 u₁ v₁ e₁ p₁ h₁
      have ha := plus_arrOf_eq r h₂ hl hd.2
      change (arrOf arrHw0 arrLw0 r (P.R.toMirrors e₂)).map _ = _
      rw [ha]
      rfl
  | .leg w r, u, v, eb, pb, he, hl, hd => by
      change CExpr.expandVars P.X (Cat.plusProgram ws)
        (.tensor (flatten Cat ws (.ident w)) (flatten Cat ws (r.term (plusKinds Cat ws)))) = _ at he
      obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, h₁, h₂, hE, -⟩ := expandVars_tensor_inv he
      cases hE
      obtain ⟨e, he', hc⟩ := expandVars_flatten_ident_code Cat ws w hl.1
      rw [he'] at h₁
      simp only [Option.some.injEq, Prod.mk.injEq] at h₁
      obtain ⟨hE₁, -⟩ := h₁
      cases hE₁
      have ha := plus_arrOf_eq r h₂ hl.2 hd
      change (idCode (P.R.toMirrors e)).bind (fun ws' => (arrOf arrHw0 arrLw0 r (P.R.toMirrors e₂)).map _) = _
      rw [hc, ha]
      rfl

end SymPlGH.Paper.Section14Record
