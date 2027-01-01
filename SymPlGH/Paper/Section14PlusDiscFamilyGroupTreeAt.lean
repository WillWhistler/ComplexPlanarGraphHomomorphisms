module

public import SymPlGH.Paper.Section14PlusDiscFamilyGroupTree
public import SymPlGH.Paper.Section14PlusDiscGeomSeamParts
public import SymPlGH.Paper.Section14PlusDiscLetterMap
public import SymPlGH.Paper.Section14RecordPlusValueNodes

/-! # Regrouping ports in the expansion of a record

A port with no atoms comes from an identity, tensor products of such ports
and scalar nodes. Its expansion therefore succeeds for any leg map and is
a tensor tree of identities, including ports of width zero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter) (K : RecordKit) (r : Record)

theorem envParts'_port {i a : ℕ} {t : Term Letter (Piece P)}
    (h : (Record.envParts' Cat leg cands K r i a).port = some t) :
    a < i ∧ (Record.partsAt' Cat leg cands K r a).port = some t := by
  unfold Record.envParts' at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

private theorem no_port_comp (ws : WordProgram) (na nb : NodeParts P) :
    (compParts Cat ws na nb).port = none := by
  unfold compParts
  split
  · split <;> rfl
  · rfl

private theorem no_port_regroup (ws : WordProgram) (na nb : NodeParts P) (T : Option (List Item)) :
    (regroupParts Cat ws na nb T).port = none := by
  unfold regroupParts
  split
  · split
    · rfl
    · exact no_port_comp Cat ws _ _
  · exact no_port_comp Cat ws _ _

private theorem nodePartsWith_port_isIdTree (ws : WordProgram)
    (leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rmd : Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P)))
    (env : ℕ → NodeParts P) (xs : ℕ → Option (CExpr P.R.signature))
    (ih : ∀ a u, (env a).port = some u → u.atoms = 0 → ∃ f, xs a = some f ∧ IsIdTree f)
    (i : ℕ) (e : ENode) {t : Term Letter (Piece P)}
    (ht : (nodePartsWith Cat ws leg K legs G rmd env i e).port = some t)
    (hz : t.atoms = 0) : ∃ f, Cat.nodePlus ws leg' K legs xs i e = some f ∧ IsIdTree f := by
  cases e <;> simp only [nodePartsWith, nodeParts] at ht
  case ident p => exact ⟨_, rfl, .identity _⟩
  case mtensor a b =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨ta, ha, tb, hb, rfl⟩ := ht
    simp only [Term.atoms, Nat.add_eq_zero_iff] at hz
    obtain ⟨fa, hfa, hta⟩ := ih a ta ha hz.1
    obtain ⟨fb, hfb, htb⟩ := ih b tb hb hz.2
    exact ⟨_, by simp only [PlusCatalogue.nodePlus, hfa, hfb, Option.map_some, Option.bind_some], .tensor hta htb⟩
  case scalar c a => exact ih a t ht hz
  case apply => rw [no_port_comp] at ht; cases ht
  case mcomp => rw [no_port_regroup] at ht; cases ht
  case placeCup =>
    split at ht
    · obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp ht
      cases u <;> simp only [portCup, Option.some.injEq, reduceCtorEq] at hu
      subst t
      simp [Term.atoms] at hz
    · cases ht
  case fixed | fixedMap =>
    split at ht
    · simp only [localParts, Option.some.injEq] at ht
      subst t
      cases hz
    · cases ht
  case cup =>
    cases ht
    cases hz
  case detached =>
    split at ht
    · split at ht <;> cases ht
    · cases ht
  all_goals first | cases ht | split at ht <;> cases ht

/-- A port without atoms has a successful expansion for every leg map. -/
theorem plusAt_isIdTree_of_partsAt'_port (leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    {j : ℕ} {t : Term Letter (Piece P)}
    (ht : (Record.partsAt' Cat leg cands K r j).port = some t)
    (hz : t.atoms = 0) : ∃ f, r.plusAt Cat leg' K j = some f ∧ IsIdTree f := by
  induction j using Nat.strong_induction_on generalizing t with
  | ind j ih =>
    by_cases hj : j < r.exprs.length
    · rw [partsAt'_eq_env Cat leg cands K r j hj] at ht
      rw [plusAt_eq Cat leg' K r j hj]
      refine nodePartsWith_port_isIdTree Cat leg K _ leg' _ _ _ _ _ ?_ j _ ht hz
      intro a u ha hu
      obtain ⟨haj, hpa⟩ := envParts'_port Cat leg cands K r ha
      simp only [haj, ↓reduceIte]
      exact ih a haj hpa hu
    · rw [partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hj)] at ht
      cases ht

/-- The unreduced expansion of a regrouping port is a tree of identities. -/
theorem partsAt'_port_isIdTree {j : ℕ} {t : Term Letter (Piece P)}
    (ht : (Record.partsAt' Cat leg cands K r j).port = some t)
    (hz : t.atoms = 0) : IsIdTree (Record.xAt Cat K r j) := by
  obtain ⟨f, hf, h⟩ := plusAt_isIdTree_of_partsAt'_port Cat leg cands K r
    (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) ht hz
  unfold Record.xAt
  rw [hf]
  exact h

theorem envParts'_port_isIdTree {i j : ℕ} {t : Term Letter (Piece P)}
    (ht : (Record.envParts' Cat leg cands K r i j).port = some t)
    (hz : t.atoms = 0) : IsIdTree (Record.xAt Cat K r j) :=
  partsAt'_port_isIdTree Cat leg cands K r (envParts'_port Cat leg cands K r ht).2 hz


end SymPlGH.Paper.Section14Composite
