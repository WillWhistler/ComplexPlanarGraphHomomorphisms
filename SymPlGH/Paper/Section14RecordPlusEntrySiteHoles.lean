module

public import SymPlGH.Paper.Section14RecordPlusEntrySiteStream
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeFixed

/-!
# The sites of a comparison through a common context (Lemma 14.37)

A public and a private expression built by one context (`SiteTm`) around different expressions in its holes
(`SiteTm.fill`) have the sites of the context (`SiteTm.sites`, at the sites of `siteFrom` at the holes). These are the sites of the holes, concatenated in
the order of the context, with every common leaf kept as it is. This holds when the public expression expands and no
composite of the context has a table first in its private form (`SiteTm.NoTable`). It is the comparison of
`siteFrom` node by node: a node of the expressions puts the same context around the expressions of its arguments
(`siteFrom_fill`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)

variable {d : ℕ} {n : ℕ} {S : CouponSignature n}

/-- **A context with holes** around compressed expressions. -/
inductive SiteTm (S : CouponSignature n)
  | leaf (c : CExpr S)
  | hole (k : ℕ)
  | comp (a b : SiteTm S)
  | tensor (a b : SiteTm S)

/-- The expression of a context with its holes filled. -/
def SiteTm.fill (f : ℕ → CExpr S) : SiteTm S → CExpr S
  | .leaf c => c
  | .hole k => f k
  | .comp a b => .comp (a.fill f) (b.fill f)
  | .tensor a b => .tensor (a.fill f) (b.fill f)

/-- An expression is not a table. -/
def NotTable : CExpr S → Prop
  | .table _ _ _ => False
  | _ => True

/-- **No composite of the context has a table first** in the filling `f'`. -/
def SiteTm.NoTable (f' : ℕ → CExpr S) : SiteTm S → Prop
  | .leaf _ => True
  | .hole _ => True
  | .comp a b => NotTable (a.fill f') ∧ a.NoTable f' ∧ b.NoTable f'
  | .tensor a b => a.NoTable f' ∧ b.NoTable f'

variable (X : CompressedExpansion S) (ws : WordProgram) (L : ℕ → Prop)
  (isl : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d)))

/-- **The sites of a context**: the sites `s` at its holes, every leaf kept as it is, concatenated. -/
def SiteTm.sites (s : ℕ → List (Option ℕ) × List (Option (Fin d))) : SiteTm S → List (Option ℕ) × List (Option (Fin d))
  | .leaf c => (reflSrc X ws c, reflForced X ws c)
  | .hole k => s k
  | .comp a b => catSites (a.sites s) (b.sites s)
  | .tensor a b => catSites (a.sites s) (b.sites s)

theorem not_special_of_notTable {a' b' : CExpr S} (h : NotTable a') :
    ¬ (∃ l s t e, CExpr.comp a' b' = .comp (.table l s t) e ∧ ¬ L l) := by
  rintro ⟨l, s, t, e, he, -⟩
  obtain ⟨rfl, -⟩ := CExpr.comp.inj he
  exact h

theorem expandVars_comp_isSome {f g : CExpr S} (h : (CExpr.expandVars X ws (.comp f g)).isSome) :
    (CExpr.expandVars X ws f).isSome ∧ (CExpr.expandVars X ws g).isSome := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i hf hg
    rw [hf, hg]
    exact ⟨rfl, rfl⟩
  · cases h

theorem expandVars_tensor_isSome {f g : CExpr S} (h : (CExpr.expandVars X ws (.tensor f g)).isSome) :
    (CExpr.expandVars X ws f).isSome ∧ (CExpr.expandVars X ws g).isSome := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i hf hg
    rw [hf, hg]
    exact ⟨rfl, rfl⟩
  · cases h

/-- **The comparison through a common context has the sites of the context**, when the public expression expands and
no composite of the context has a table first in its private form. -/
theorem siteFrom_fill (f f' : ℕ → CExpr S) (s : ℕ → List (Option ℕ) × List (Option (Fin d)))
    (hs : ∀ k, (CExpr.expandVars X ws (f k)).isSome → siteFrom X ws L isl (f k) (f' k) = s k) :
    ∀ T : SiteTm S, T.NoTable f' → (CExpr.expandVars X ws (T.fill f)).isSome →
      siteFrom X ws L isl (T.fill f) (T.fill f') = T.sites X ws s
  | .leaf c, _, _ => by
      simp only [SiteTm.fill, SiteTm.sites, siteFrom]
      exact pairSites_eq X ws _ _ c
  | .hole k, _, hE => hs k hE
  | .comp a b, h, hE => by
      obtain ⟨E, hE'⟩ := Option.isSome_iff_exists.mp hE
      obtain ⟨hA, hB⟩ := expandVars_comp_isSome X ws hE
      simp only [SiteTm.fill, SiteTm.sites] at hE' ⊢
      unfold siteFrom
      rw [pairSites_comp_of X ws _ _ (not_special_of_notTable L h.1) (E := E.1) (ps := E.2) (by rw [hE'])]
      exact congrArg₂ catSites (siteFrom_fill f f' s hs a h.2.1 hA) (siteFrom_fill f f' s hs b h.2.2 hB)
  | .tensor a b, h, hE => by
      obtain ⟨E, hE'⟩ := Option.isSome_iff_exists.mp hE
      obtain ⟨hA, hB⟩ := expandVars_tensor_isSome X ws hE
      simp only [SiteTm.fill, SiteTm.sites] at hE' ⊢
      unfold siteFrom
      have hns : ¬ (∃ l s t e, CExpr.tensor (a.fill f') (b.fill f') = .comp (.table l s t) e ∧ ¬ L l) := by
        rintro ⟨l, s, t, e, he, -⟩
        cases he
      rw [pairSites_tensor_of X ws _ _ hns (E := E.1) (ps := E.2) (by rw [hE'])]
      exact congrArg₂ catSites (siteFrom_fill f f' s hs a h.1 hA) (siteFrom_fill f f' s hs b h.2 hB)

/-- An expression without variables that expands is kept with no sites. -/
theorem refl_of_varKinds_nil {c : CExpr S} (hv : CExpr.varKinds c = []) :
    ((reflSrc X ws c, reflForced X ws c) : List (Option ℕ) × List (Option (Fin d))) = ([], []) := by
  have hv' : (CExpr.vars X ws c).length = 0 := by
    cases hE : CExpr.expandVars X ws c with
    | none => simp [CExpr.vars, hE]
    | some E =>
        have hl := CExpr.length_varKinds X ws c (E := E.1) (ps := E.2) (by rw [hE])
        simp only [CExpr.vars, hE, Option.map_some, Option.getD_some]
        rw [← hl, hv]
        rfl
  simp [reflSrc, reflForced, hv']

/-- An expression that expands is kept with as many sites as variables. -/
theorem refl_of_expands {c : CExpr S} (hE : (CExpr.expandVars X ws c).isSome) :
    ((reflSrc X ws c, reflForced X ws c) : List (Option ℕ) × List (Option (Fin d))) =
      ((List.range (CExpr.varKinds c).length).map some, List.replicate (CExpr.varKinds c).length none) := by
  obtain ⟨E, hE'⟩ := Option.isSome_iff_exists.mp hE
  have hl := CExpr.length_varKinds X ws c (E := E.1) (ps := E.2) (by rw [hE'])
  have hv' : (CExpr.vars X ws c).length = (CExpr.varKinds c).length := by
    simp only [CExpr.vars, hE', Option.map_some, Option.getD_some]
    exact hl.symm
  simp [reflSrc, reflForced, hv']

end SymPlGH.Paper.Section14Record
