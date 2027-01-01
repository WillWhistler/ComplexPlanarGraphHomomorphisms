module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingOccRead
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveSplice
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagKeptRoot

/-!
# The evaluations of the sites of a record are no atoms (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

The evaluation of a detached tree is the identity of the empty word beside the legs of its bank wire composed with its
island core, and that of a fixed tensor a composite (`specSite_eval_shape`). So no site of a record has an
occurrence, a selection, an identity or a selection beside an identity as its evaluation (`specSite_not_atom`), and the
holes of a context whose holes are sites of the record are no atoms (`holesNotAtoms_specSite`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The evaluation of a site of a record** is a composite, or an identity beside another expression. -/
theorem specSite_eval_shape {e e' : CExpr P.R.signature} (hS : Record.SpecSite Cat leg K Ev r e e') :
    (∃ a b, e' = .comp a b) ∨ ∃ w b, e' = .tensor (.identity w) b := by
  obtain ⟨i, hi, -, hq⟩ := hS
  rcases spec_cases (r := r) rfl hi with ⟨tr, w, hx⟩ | ⟨tr, s', g, hx⟩ | ⟨tr, s', g, hx⟩ <;> rw [hx] at hq
  · right
    simp only [evalNode, evalIsland, Option.bind_eq_some_iff] at hq
    obtain ⟨sg, -, hic⟩ := hq
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hic
    exact ⟨_, _, rfl⟩
  · left
    simp only [evalNode, evalFixed, Option.map_eq_some_iff] at hq
    obtain ⟨_, -, rfl⟩ := hq
    exact ⟨_, _, rfl⟩
  · left
    simp only [evalNode, evalFixed, Option.map_eq_some_iff] at hq
    obtain ⟨_, -, rfl⟩ := hq
    exact ⟨_, _, rfl⟩

/-- **No site of a record has an atom as its evaluation**: an occurrence, a selection, an identity, or a selection
beside an identity. -/
theorem specSite_not_atom {e e' : CExpr P.R.signature} (hS : Record.SpecSite Cat leg K Ev r e e') :
    (∀ k, e' ≠ .occ k) ∧ (∀ ls, e' ≠ .select ls) ∧ (∀ w, e' ≠ .identity w) ∧
      ∀ ls w, e' ≠ .tensor (.select ls) (.identity w) := by
  rcases specSite_eval_shape Cat Ev K r leg hS with ⟨a, b, rfl⟩ | ⟨w, b, rfl⟩
  · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

/-- **The holes of a context whose holes are sites of a record are no atoms.** -/
theorem holesNotAtoms_specSite :
    ∀ {Kc : SiteCtx P.R.signature}, Kc.HolesOK (Record.SpecSite Cat leg K Ev r) → Kc.HolesNotAtoms
  | .leaf _, _ => trivial
  | .hole _ _, h => specSite_not_atom Cat Ev K r leg h
  | .comp _ _, h => ⟨holesNotAtoms_specSite h.1, holesNotAtoms_specSite h.2⟩
  | .tensor _ _, h => ⟨holesNotAtoms_specSite h.1, holesNotAtoms_specSite h.2⟩

/-- **The holes of a context whose holes are sites of a record with their tags are no atoms.** -/
theorem holesNotAtoms_specSiteK {Kc : SiteCtx P.R.signature}
    (h : Kc.HolesOK (fun d d' => ∃ A A', Record.SpecSiteK Cat Ev K leg r d A d' A')) : Kc.HolesNotAtoms := by
  have hmono : ∀ {Kc : SiteCtx P.R.signature},
      Kc.HolesOK (fun d d' => ∃ A A', Record.SpecSiteK Cat Ev K leg r d A d' A') →
        Kc.HolesOK (Record.SpecSite Cat leg K Ev r) := by
    intro Kc
    induction Kc with
    | leaf _ => exact fun _ => trivial
    | hole d d' =>
        intro h
        obtain ⟨A, A', hk⟩ := h
        exact hk.specSite
    | comp f g ihf ihg => exact fun h => ⟨ihf h.1, ihg h.2⟩
    | tensor f g ihf ihg => exact fun h => ⟨ihf h.1, ihg h.2⟩
  exact holesNotAtoms_specSite Cat Ev K r leg (hmono h)

end SymPlGH.Paper.Section14Record
