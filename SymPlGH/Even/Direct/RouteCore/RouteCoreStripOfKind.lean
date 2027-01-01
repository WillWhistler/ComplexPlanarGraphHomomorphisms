module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreVisitsOf
public import SymPlGH.Even.Direct.RouteStrip.RouteStripReads

/-!
# The visits of the kind `2` of the walk of a core are word subdivisions

Lemma 14.37 (the postfix tokens), Lemma 14.36 (the word tables of the word subdivisions).

A node whose kind is a strip is a composite (`exists_comp_of_coreKind_strip`). When the kinds of the subterms of an
expression are read off their root tokens, every visit reached in the walk of a core of the expression whose root token
has the kind code `2` is a composite of the strip kind (`coreReached_strip_of_kind`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH
open SymPlGH.Record.Direct (CExpr)

section StripKind

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L} {R : RecordDatum L}
  {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} [Group H] {readers : Fin R₀.letters → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {N q : ℕ} (Wk : CoreWalk R R₀.signature H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (leafL : ℕ → Bool) (nC : ℕ) (carries : Fin R₀.signature.coupons → Bool)

omit [Group H] in
/-- **A node of the strip kind is a composite.** -/
theorem exists_comp_of_coreKind_strip {localL stripL : ℕ → Bool} {s : CExpr R₀.signature}
    (h : coreKind localL stripL leafL s = .strip) : ∃ f g, s = .comp f g := by
  have hsc := isStripC_of_kind (localL := localL) (leafL := leafL) (s := s) (by rw [h]; rfl)
  cases s with
  | comp f g => exact ⟨f, g, rfl⟩
  | _ => exact absurd hsc (by simp [isStripC])

/-- **A reached visit whose root token has the kind code `2` is a word subdivision** (Lemmas 14.36 and 14.37): when
the kinds of the subterms of `c` are read at their root tokens and the root of the walk is a subterm of `c`, every
visit reached from the root with the kind code `2` at its root token is a composite of the strip kind. -/
theorem coreReached_strip_of_kind {localL stripL : ℕ → Bool} {c : CExpr R₀.signature} {q₀ w₀ : ℕ}
    (kindAt : ℕ → ℕ)
    (hkd : ∀ s q v, SubAt c q₀ w₀ s q v → kindAt (rootAt q s) = coreNodeKindCode (coreKind localL stripL leafL s))
    {p₀ : CoreVisit.Of Wk × ℕ × ℕ} (h₀ : ∃ vv, SubAt c q₀ w₀ p₀.1.row.node p₀.2.1 vv) :
    ∀ p, CoreReachedAt Wk Ev leafL nC carries p₀ p → kindAt (rootAt p.2.1 p.1.row.node) = 2 →
      ∃ f g, p.1.row.node = .comp f g ∧ coreKind localL stripL leafL (.comp f g) = .strip := by
  intro p hp h2
  obtain ⟨vv, hs⟩ := walkVisits_subAt carries (isLeafC leafL) (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node)
    (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.2.1) (CoreVisit.atCL Wk) (CoreVisit.atCR Wk Ev leafL nC carries)
    (CoreVisit.atTL Wk) (CoreVisit.atTR Wk Ev leafL nC carries) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) h₀ hp
  have hk := hkd _ _ _ hs
  rw [h2] at hk
  have hst : coreKind localL stripL leafL p.1.row.node = .strip := by
    revert hk
    cases coreKind localL stripL leafL p.1.row.node <;> simp [coreNodeKindCode]
  obtain ⟨f, g, hfg⟩ := exists_comp_of_coreKind_strip leafL hst
  exact ⟨f, g, hfg, hfg ▸ hst⟩

end StripKind

end SymPlGH.Evaluation.Odd.Record.EvenProg
