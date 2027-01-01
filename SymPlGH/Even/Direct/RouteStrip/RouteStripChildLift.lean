module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreStrip
public import SymPlGH.Even.Direct.Typed.TypedWordTabs
public import SymPlGH.Even.Direct.LiftSelTyped
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle

/-!
# The lift of the child of a word subdivision at the word table of its node

See Lemma 14.36 (at a word subdivision the child is read at `b_H`, the representative of the class
of `l^(-1)(c)`) and Lemma 14.32, at the typed datum of Lemma 13.25 with the keys of Lemma 14.37.

The class lookup of a typed copy of a node read in an orientation runs back over the untyped letters of the node in that
orientation (`tabNodeLift_typedAddr`). The right outer identity `(j, o)` of a word subdivision outputs the port word of
`j` in the orientation `o`, which is the untyped decorated word of `j` in the orientation `!o`
(`portWordAt_eraseDecorated`), so the output word of the subdivision ends in that word (`strip_out_suffix`). The child
of the subdivision sits at the left lift of the reversed dual word (`RouteStripRows`), the end of the output word, so
its lift is the class lookup of the typed copy of `j` in the orientation `!o` (`RouteStripRows.stripChild_lift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section Lookup

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (P : DecoProgram)

/-- **The class lookup of a typed copy of a node** runs back over the untyped letters of the node in the orientation of
the lookup. -/
theorem tabNodeLift_typedAddr (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {un : Letter → Fin R₀.letters}
    (hun : ∀ x l, un (tl x l) = lo x) (j : ℕ) (o : Bool) (l ρ : H) :
    tabNodeLift T.σ un (typedDecoProgram T lo tl P) (typedAddr j l) o ρ =
      leftLift T.σ (((decoWordAt P j o).map Prod.fst).map lo) ρ := by
  cases o
  · rw [tabNodeLift_typed_false T lo tl P un hmate hdual hun, leftLift,
      wordPerm_portLetters_false T lo P hmate j]
    simp [decoNodePerm, tabNodeLetters, decoWordAt]
  · rw [tabNodeLift_typed_true T lo tl P un hmate hdual hun, leftLift]
    simp [decoWordAt, tabNodeLetters]

/-- **The port word of a node in an orientation is its untyped decorated word in the opposite orientation.** -/
theorem portWordAt_eraseDecorated (j : ℕ) (o : Bool) :
    portWordAt (eraseDecorated P) (j, o) = (decoWordAt P j (!o)).map Prod.fst := by
  cases o
  · simp [portWordAt, decoWordAt, word_eraseDecorated]
  · simp [portWordAt, decoWordAt, ← word_eraseDecorated, SymPlGH.NativeOwner.WordNode.dualWord, DecoLetter.dual,
      List.map_reverse, Function.comp_def]

end Lookup

section Suffix

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}

/-- **The output word of a word subdivision ends in the port word of its right outer identity.** -/
theorem strip_out_suffix {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {Cc : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) =
      some (E, ps)) :
    ∃ pre, E.2.1 = pre ++ (portWordAt ws w₂).map X.letterOf := by
  obtain ⟨u, v, w, e, e', pf, pg, -, hg, rfl, -⟩ := expandVars_comp_inv hE
  obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, -, h₂, he', -⟩ := expandVars_tensor_inv hg
  obtain ⟨u₃, v₃, u₄, v₄, e₃, e₄, p₃, p₄, -, h₄, he₂, -⟩ := expandVars_tensor_inv h₂
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h₄
  obtain ⟨h₄, -⟩ := h₄
  have hv₄ : v₄ = (portWordAt ws w₂).map X.letterOf := (congrArg (fun E : Σ u v, OExpr S u v => E.2.1) h₄).symm
  have hv₂ : v₂ = v₃ ++ v₄ := congrArg (fun E : Σ u v, OExpr S u v => E.2.1) he₂
  have hw : w = v₁ ++ v₂ := congrArg (fun E : Σ u v, OExpr S u v => E.2.1) he'
  exact ⟨v₁ ++ v₃, by simp only [hw, hv₂, hv₄, List.append_assoc]⟩

end Suffix

section Child

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)} {L : ExactFieldPresentation} {f : ℂ → L.K}
  {conj : L.K →+* L.K} {s : Letter → Equiv.Perm R} {laws : (C.datum f conj).Laws} {q : ℕ}
  {CL : RecordCodeLegs (C.datum f conj) laws q} {C₀ : EvenDatumCore K' e names dimOf}
  {A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms}
  {readers : Fin (2 * names.length) → ℕ}
  {hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a}
  {d : ℕ} {code : (C.datum f conj).Perms ↪ Fin d} {hr : ∀ a, readers a ≤ d}
  {K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A}
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ} {S' : CouponSignature (2 * names.length)}
  {mv : (C.datum f conj).Perms → Equiv.Perm R → TSel readers → TSel readers}
  {N : ℕ} {Wk : CoreWalk (C.datum f conj) S' (Equiv.Perm R) d' mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {ok : Equiv.Perm R → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {op : Fin q → Fin q → Fin q → Fin q}

/-- **The child of a word subdivision sits at the left lift of the end of the output word**: of any word of the length
of the word of the subdivision that ends the output word of its rows. -/
theorem RouteStripRows.stripChild_lift {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
    {nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length))}
    {gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    {couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers}
    {good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop}
    {stripLen : CoreVisit.Of Wk → ℕ} {w : CoreVisit.Of Wk}
    {Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id w}
    {Rc : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id
      (stripChildOf Wk w)}
    (h : RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id far dualL
      nextPort gate couponOutL good stripLen w Rw Rc)
    {pre Z : List (Fin (2 * names.length))} (hv : Rw.v = pre ++ Z) (hZ : Z.length = stripLen w)
    {f₁ g₁ : CExpr S'} (hn : w.row.node = .comp f₁ g₁) :
    (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f₁ g₁)).row.ρ = leftLift (routeLifted C f conj s).σ Z w.row.ρ := by
  obtain ⟨W, Q, Y, eC, -, hvw, -, -, -, -, hlift, hlen, -⟩ := h
  have hZ' : Z = (W.map dualL).reverse := by
    rw [hv, ← List.append_assoc] at hvw
    exact (List.append_inj' hvw (by rw [hZ, hlen]; simp)).2
  have hc : stripChildOf Wk w = CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f₁ g₁) := by
    unfold stripChildOf
    rw [hn]
  rw [← hc]
  simpa [hZ'] using hlift

end Child

end SymPlGH.Record.Direct
