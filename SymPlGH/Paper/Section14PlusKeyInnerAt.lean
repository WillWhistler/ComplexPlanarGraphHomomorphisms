module

public import SymPlGH.Paper.Section14PlusKeyTop
public import SymPlGH.Paper.Section14PlusColourDrop

/-!
# A disc inside a disc at a position (proof of Lemma 14.36, Rule 1)

A labelled subexpression standing at a position `q` of a disc that stands at a position `p` of a labelled expression
stands at `p ++ q`, with the concatenated exterior word and the added coordinates (`DiscAt.trans`). The position
determines the subexpression, its labelling, its exterior word, its coordinate and its lift (`DiscAt.unique`). With the
readers at the coordinates `P` replaced by identities, the subexpression at the position is the subexpression with the
readers replaced at the shifted coordinates (`DiscAt.subAt_dropReads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

section Generic

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {σ : Fin n → H} {G : Type} {readers : Fin n → ℕ}
  {Z : Type}

/-- **A disc inside a disc at a position stands at the concatenated position**, with the concatenated exterior word
and the added coordinates. -/
theorem DiscAt.trans {u'' v'' : List (Fin n)} {e'' : Expr S u'' v''} {lab'' : Z → Expr.Labels G readers e''}
    {u' v' : List (Fin n)} {e' : Expr S u' v'} {lab' : Z → Expr.Labels G readers e'} {r' r'' : H} {q : List Step}
    {W' : List (Fin n)} {o' : ℕ} (hq : DiscAt σ e'' lab'' r' e' lab' q W' o' r'') :
    ∀ {r : H} {u v : List (Fin n)} {e : Expr S u v} {lab : Z → Expr.Labels G readers e} {p : List Step}
      {W : List (Fin n)} {o : ℕ}, DiscAt σ e' lab' r e lab p W o r' →
        DiscAt σ e'' lab'' r e lab (p ++ q) (W' ++ W) (o' + o) r'' := by
  intro r u v e lab p W o hp
  induction hp with
  | here r => simpa using hq
  | compL _ ih =>
      rw [List.cons_append, ← Nat.add_assoc]
      exact DiscAt.compL (ih hq)
  | compR _ ih =>
      rw [List.cons_append, ← Nat.add_assoc]
      exact DiscAt.compR (ih hq)
  | tensL _ ih =>
      rw [List.cons_append, ← List.append_assoc, ← Nat.add_assoc]
      exact DiscAt.tensL (ih hq)
  | tensR _ ih =>
      rw [List.cons_append, ← Nat.add_assoc]
      exact DiscAt.tensR (ih hq)

/-- **The exterior word and the coordinate of a position** of an expression (`([], 0)` off the expression). -/
def pathWO : {u v : List (Fin n)} → Expr S u v → List Step → List (Fin n) × ℕ
  | _, _, _, [] => ([], 0)
  | _, _, Expr.comp f _, Step.compL :: p => ((pathWO f p).1, (pathWO f p).2 + 1)
  | _, _, Expr.comp f g, Step.compR :: p => ((pathWO g p).1, (pathWO g p).2 + (1 + Expr.arity f))
  | _, _, Expr.tensor (v := v₁) (v' := v₂) f _, Step.tens_l :: p => ((pathWO f p).1 ++ v₂, (pathWO f p).2 + 1)
  | _, _, Expr.tensor f g, Step.tens_r :: p => ((pathWO g p).1, (pathWO g p).2 + (1 + Expr.arity f))
  | _, _, _, _ :: _ => ([], 0)

/-- **The exterior word and the coordinate of a disc are those of its position.** -/
theorem DiscAt.pathWO_eq {u' v' : List (Fin n)} {e' : Expr S u' v'} {lab' : Z → Expr.Labels G readers e'} {r r' : H}
    {u v : List (Fin n)} {e : Expr S u v} {lab : Z → Expr.Labels G readers e} {p : List Step} {W : List (Fin n)}
    {o : ℕ} (h : DiscAt σ e' lab' r e lab p W o r') : pathWO e p = (W, o) := by
  induction h with
  | here r => cases e' <;> rfl
  | compL _ ih => simp only [pathWO, ih]
  | compR _ ih => simp only [pathWO, ih]
  | tensL _ ih => simp only [pathWO, ih]
  | tensR _ ih => simp only [pathWO, ih]

/-- **The position determines the disc**: its subexpression with its labelling, its exterior word, its coordinate and
its lift. -/
theorem DiscAt.unique {u₁ v₁ : List (Fin n)} {e₁ : Expr S u₁ v₁} {lab₁ : Z → Expr.Labels G readers e₁}
    {u₂ v₂ : List (Fin n)} {e₂ : Expr S u₂ v₂} {lab₂ : Z → Expr.Labels G readers e₂} {r r₁ r₂ : H}
    {u v : List (Fin n)} {e : Expr S u v} {lab : Z → Expr.Labels G readers e} {p : List Step} {W₁ W₂ : List (Fin n)}
    {o₁ o₂ : ℕ} (h₁ : DiscAt σ e₁ lab₁ r e lab p W₁ o₁ r₁) (h₂ : DiscAt σ e₂ lab₂ r e lab p W₂ o₂ r₂) :
    (⟨u₁, v₁, e₁, lab₁⟩ : Σ u' : List (Fin n), Σ v' : List (Fin n), Σ e' : Expr S u' v',
        Z → Expr.Labels G readers e') = ⟨u₂, v₂, e₂, lab₂⟩ ∧ W₁ = W₂ ∧ o₁ = o₂ ∧ r₁ = r₂ := by
  have hs := h₁.subAt_eq.symm.trans h₂.subAt_eq
  have hw := h₁.pathWO_eq.symm.trans h₂.pathWO_eq
  obtain ⟨hW, ho⟩ := Prod.mk.inj hw
  refine ⟨Option.some.inj hs, hW, ho, ?_⟩
  rw [h₁.lift, h₂.lift, hW]

end Generic

section Drop

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {σ : Fin n → H} {G : Type} {readers : Fin n → ℕ}
  {Z : Type}

/-- **With the readers at the coordinates `P` replaced, the subexpression at the position of a disc is the disc with
the readers replaced at the coordinates shifted by the coordinate of the disc.** -/
theorem DiscAt.subAt_dropReads {u' v' : List (Fin n)} {e' : Expr S u' v'} {lab' : Z → Expr.Labels G readers e'}
    {r r' : H} {u v : List (Fin n)} {e : Expr S u v} {lab : Z → Expr.Labels G readers e} {p : List Step}
    {W : List (Fin n)} {o : ℕ} (h : DiscAt σ e' lab' r e lab p W o r') :
    ∀ (P Q : ℕ → Bool), (∀ i, Q i = P (i + o)) →
      subAt (dropReads P e) (fun z => dropLab P e (lab z)) p =
        some ⟨u', v', dropReads Q e', fun z => dropLab Q e' (lab' z)⟩ := by
  induction h with
  | here r =>
      intro P Q hQ
      have : Q = P := funext fun i => hQ i
      subst this
      exact subAt_nil _ _
  | compL _ ih =>
      intro P Q hQ
      exact ih (fun i => P (i + 1)) Q fun i => by rw [hQ i]; rfl
  | @compR r r' u v w f g lab p W o _ ih =>
      intro P Q hQ
      exact ih (fun i => P (i + (1 + Expr.arity f))) Q fun i => by rw [hQ i, Nat.add_assoc]
  | tensL _ ih =>
      intro P Q hQ
      exact ih (fun i => P (i + 1)) Q fun i => by rw [hQ i]; rfl
  | @tensR r r' u v u₂ v₂ f g lab p W o _ ih =>
      intro P Q hQ
      exact ih (fun i => P (i + (1 + Expr.arity f))) Q fun i => by rw [hQ i, Nat.add_assoc]

end Drop

end SymPlGH.Paper.Section14Record
