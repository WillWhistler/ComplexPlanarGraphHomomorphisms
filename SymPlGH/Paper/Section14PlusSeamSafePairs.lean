module

public import SymPlGH.Paper.Section14PlusCapRule
public import SymPlGH.Paper.Section14PlusCapSafeRecord
public import SymPlGH.Paper.Section14CompositeRotationDiscSeam

/-!
# The pairings of the family with a given disc at the maps of rotated forms (Lemmas 14.36, 14.43)

The family of discs of a record with a rule `rmd` for the disc of a map of a rotated form (`partsFromWith`) is built
node by node as the family of Lemma 14.43; every other node is built as there. Where the rule keeps the pairing
invariant (`Disc.SafePairs`: every pairing is on old wires or closes a colour cap directly over a local tensor), every
disc of the family keeps it, and every disc listed in the pruned family of a disc of a node has a front of old letters.

* `Record.partsAtWith`, `partsAtWith_eq`: the parts of the node `i` of the family with the rule `rmd`;
* `Record.partsAtWith_safePairs`: **the pairing invariant at every node**, where the rule keeps it;
* `partsAtWith_plusDiscList_old`: every listed disc has a front of old letters, is valid and keeps the invariant.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- The rules for the disc of a map of a rotated form: from the disc of the map of the form, the node and the arguments
of `.rotMap`. -/
abbrev RotRule (P : PlusData) : Type :=
  Option (Disc Letter (Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ → Option (Disc Letter (Piece P))

/-- The parts of the node `i` of the expressions of a record, with the rule `rmd` at the maps of rotated forms. -/
noncomputable def Record.partsAtWith (K : RecordKit) (r : Record) (rmd : RotRule P) (i : ℕ) : NodeParts P :=
  (partsFromWith Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r) rmd 0 [] r.exprs).getD i
    ⟨none, none, none⟩

theorem partsFromWith_eq (ws : WordProgram) (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rmd : RotRule P) :
    ∀ (acc : List (NodeParts P)) (es : List ENode),
      partsFromWith Cat ws leg K legs G rmd acc.length acc es =
        foldApp (fun acc e => nodePartsWith Cat ws leg K legs G rmd (fun j => acc.getD j ⟨none, none, none⟩)
          acc.length e) acc es
  | _, [] => rfl
  | acc, e :: rest => by
      rw [partsFromWith]
      have := partsFromWith_eq ws K legs G rmd
        (acc ++ [nodePartsWith Cat ws leg K legs G rmd (fun j => acc.getD j ⟨none, none, none⟩) acc.length e]) rest
      simp only [List.length_append, List.length_singleton] at this
      rw [this]
      rfl

/-- **The parts of the node `i`** with the rule `rmd`, from those of the earlier nodes. -/
theorem partsAtWith_eq (K : RecordKit) (r : Record) (rmd : RotRule P) (i : ℕ) (hi : i < r.exprs.length) :
    Record.partsAtWith Cat leg K r rmd i = nodePartsWith Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r) rmd
      (fun j => if j < i then Record.partsAtWith Cat leg K r rmd j else ⟨none, none, none⟩) i r.exprs[i] := by
  unfold Record.partsAtWith
  have := partsFromWith_eq Cat leg r.program K (r.exprLegs K) (Record.gapPlan Cat K r) rmd [] r.exprs
  simp only [List.length_nil] at this
  rw [this, foldApp_getD _ _ _ hi, List.length_take, Nat.min_eq_left (by rw [length_foldApp]; omega)]
  congr 1
  funext j
  rw [getD_take]

/-- **With the seams, the parts are those of `partsFrom'`.** -/
theorem discAt'_eq_partsAtWith (cands : Bool → List Letter) (K : RecordKit) (r : Record) (i : ℕ) :
    Record.discAt' Cat leg cands K r i =
      (Record.partsAtWith Cat leg K r (rotMapDisc' Cat r.program leg cands K (r.exprLegs K)) i).disc := rfl

variable {K : RecordKit} {r : Record}

set_option maxHeartbeats 1800000 in
/-- **The pairing invariant at every node of the family with the rule `rmd`**, where the rule keeps it: every pairing
is on old wires or closes a colour cap directly over a local tensor. -/
theorem Record.partsAtWith_safePairs (hw : Cat.WiresOld) (ht : r.WellTyped K) (rmd : RotRule P)
    (hrmd : ∀ (dJ : Option (Disc Letter (Piece P))) (i tR tL j k : ℕ) (Δ : Disc Letter (Piece P)),
      rmd dJ i tR tL j k = some Δ →
      (∀ Δ', dJ = some Δ' → Disc.SafePairs (plusKinds Cat r.program) (fun a => a.1 ∈ Cat.oldNames) Δ') →
      Disc.SafePairs (plusKinds Cat r.program) (fun a => a.1 ∈ Cat.oldNames) Δ) :
    ∀ i, i < r.exprs.length →
      NodeParts.SafePairs Cat r.program (fun a => a.1 ∈ Cat.oldNames) (Record.partsAtWith Cat leg K r rmd i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  let Q : Letter → Prop := fun a => a.1 ∈ Cat.oldNames
  have env : ∀ a, NodeParts.SafePairs Cat r.program Q
      (if a < i then Record.partsAtWith Cat leg K r rmd a else ⟨none, none, none⟩) := by
    intro a
    split
    · next h => exact ih a h (lt_trans h hi)
    · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  have hnil : NodeParts.SafePairs Cat r.program Q ⟨none, none, none⟩ :=
    ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  rw [partsAtWith_eq Cat leg K r rmd i hi]
  generalize r.exprs[i] = e
  cases e with
  | fixed t s g | fixedMap t s g =>
    simp only [nodePartsWith, nodeParts]
    split
    · apply safePairs_of_disc rfl rfl
      simp [Disc.SafePairs, Body.SafePairs]
    · exact hnil
  | cup p | ident p =>
    simp [nodePartsWith, nodeParts, NodeParts.SafePairs, Disc.SafePairs, Body.SafePairs]
  | scalar _ a => exact env a
  | juxt a b | mtensor a b =>
    refine ⟨fun Δ e => ?_, fun bb e => ?_⟩
    · simp only [nodePartsWith, nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨da, hda, db, hdb, rfl⟩ := e
      simp only [Disc.SafePairs, Body.SafePairs]
      exact ⟨(env a).1 da hda, (env b).1 db hdb, trivial⟩
    · simp only [nodePartsWith, nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨ba, hba, bb', hbb, rfl⟩ := e
      exact Body.safePairs_append ba bb' ((env a).2 ba hba) ((env b).2 bb' hbb)
  | placeCup p a n =>
    simp only [nodePartsWith, nodeParts]
    split
    · refine ⟨fun Δ e => ?_, fun b e => ?_⟩
      · obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp e
        exact Disc.safePairs_insertCups _ _ _ _ _ ((env a).1 da hda)
      · obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp e
        rw [Body.SafePairs, Body.SafePairs]
        exact ⟨Disc.safePairs_insertCups _ _ _ _ _ ((env a).1 da hda), trivial⟩
    · exact hnil
  | rotate a k =>
    simp only [nodePartsWith, nodeParts]
    split
    · rename_i da c hda hc
      apply safePairs_of_disc rfl rfl
      rw [Disc.SafePairs]
      exact ⟨safePairs_wrapItems Cat r.program Q da c.1 ((env a).1 da hda),
        Or.inl (p36_old_turn Cat hw ht hc)⟩
    · exact hnil
  | close a n p =>
    simp only [nodePartsWith, nodeParts]
    split
    · rename_i da c hda hc
      apply safePairs_of_disc rfl rfl
      rw [Disc.SafePairs]
      exact ⟨(env a).1 da hda, Or.inl (p36_old_close Cat r.program hw p)⟩
    · exact hnil
  | bend a k =>
    simp only [nodePartsWith, nodeParts]
    split
    · rename_i da c hda hc
      apply safePairs_of_disc rfl rfl
      simp only [Disc.SafePairs, Body.SafePairs]
      exact ⟨(env a).1 da hda, trivial⟩
    · exact hnil
  | apply m a =>
    simp only [nodePartsWith, nodeParts]
    exact safePairs_compParts Cat r.program Q (env m).2
  | mcomp a m =>
    simp only [nodePartsWith, nodeParts]
    exact safePairs_regroupParts Cat r.program Q (env a).1 (env m).2
  | transport _ _ _ => exact hnil
  | detached t w =>
    simp only [nodePartsWith, nodeParts]
    split
    · split
      · next Δ hΔ =>
        exact safePairs_of_disc rfl rfl (safePairs_detached Cat r.program Q leg i hΔ)
      · exact hnil
    · exact hnil
  | rotMap tR tL j k =>
    simp only [nodePartsWith]
    split
    · next Δ hΔ =>
      exact safePairs_of_disc rfl rfl (hrmd _ i tR tL j k Δ hΔ (env j).1)
    · exact hnil

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {kit : RecordKit} {r : Record} {i : ℕ} {Ω : Type} {Δ : Disc Letter (Piece P)}
  {stations : Disc Letter (Piece P) → List Step → List Ω}

/-- **Every listed disc of the family with the rule `rmd` has only old letters in its front**, is valid and keeps the
pairing invariant, where the rule keeps it. -/
theorem partsAtWith_plusDiscList_old (hw : Cat.WiresOld) (ht : r.WellTyped kit) (rmd : RotRule P)
    (hrmd : ∀ (dJ : Option (Disc Letter (Piece P))) (i tR tL j k : ℕ) (Δ : Disc Letter (Piece P)),
      rmd dJ i tR tL j k = some Δ →
      (∀ Δ', dJ = some Δ' → Disc.SafePairs (plusKinds Cat r.program) (fun a => a.1 ∈ Cat.oldNames) Δ') →
      Disc.SafePairs (plusKinds Cat r.program) (fun a => a.1 ∈ Cat.oldNames) Δ)
    (hi : i < r.exprs.length) (hΔ : (Record.partsAtWith Cat leg kit r rmd i).disc = some Δ)
    (hv : Δ.Valid (plusKinds Cat r.program))
    (hf : ∀ a ∈ Δ.front (plusKinds Cat r.program), a.1 ∈ Cat.oldNames)
    {e : Disc Letter (Piece P) × List Step × Ω}
    (he : e ∈ plusDiscList Δ (readCapLeaf (fun a : Letter => a.1 ∈ Cat.oldNames)) stations) :
    (∀ a ∈ e.1.front (plusKinds Cat r.program), a.1 ∈ Cat.oldNames) ∧
    e.1.Valid (plusKinds Cat r.program) ∧
    e.1.SafePairs (plusKinds Cat r.program) (fun a => a.1 ∈ Cat.oldNames) := by
  have hs := (Section14Composite.Record.partsAtWith_safePairs Cat leg hw ht rmd hrmd i hi).1 Δ hΔ
  obtain ⟨δ, p, ω⟩ := e
  have hm := mem_family_of_mem_plusDiscList he
  exact ⟨front_of_mem_readCapPlus _ _ (fun _ h => h) hv hs hf he,
    (Disc.family_sub _ _ hv _ hm).2, safePairs_of_mem_family _ _ _ hs _ hm⟩

end SymPlGH.Paper.Section14Record
