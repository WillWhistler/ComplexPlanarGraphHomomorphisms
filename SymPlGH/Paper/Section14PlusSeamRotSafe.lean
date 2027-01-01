module

public import SymPlGH.Paper.Section14PlusSeamSafePairs

/-!
# The pairings of the disc of the map of a rotated form with the seams (Lemmas 14.36, 14.43)

The disc of the map of a rotated form with the seams (`rotMapDisc'`) is `rotDisc` with local tensors in their ports
(C1) between its wraps: it adds no pairing but that of `Y^∨` with `Y`, on the dual of the ports of nodes of the program,
so it keeps the pairing invariant (`rotMap'_safePairs`). Hence every disc of the family with the seams keeps it, and
every disc listed in the pruned family of a disc of a node has a front of old letters
(`partsAt'_plusDiscList_old`).

* `rotMapDisc'_eq_some`: the data of the disc of the map of a rotated form with the seams;
* `safePairs_seamDisc`, `safePairs_rotWraps'`, `safePairs_rotDisc'`, `rotMap'_safePairs`: the pairing invariant;
* `Record.partsAt'_safePairs`, `partsAt'_plusDiscList_old`: at the family with the seams.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter)

/-- **The data of the disc of the map of a rotated form with the seams**: as for `rotMapDisc`, with the seams `ss`
between the wraps. -/
theorem rotMapDisc'_eq_some {K : RecordKit} {legs : ℕ → Option (List Item × List Item)}
    {dJ : Option (Disc Letter (Piece P))} {i tR tL j k : ℕ} {Δ : Disc Letter (Piece P)}
    (h : rotMapDisc' Cat ws leg cands K legs dJ i tR tL j k = some Δ) :
    ∃ dJ' lR lL lJ cJ cR cL cLt cRt oR oL ss, dJ = some dJ' ∧ legs tR = some lR ∧ legs tL = some lL ∧
      legs j = some lJ ∧ splitItems ws k lJ.2 = some cJ ∧
      splitItems ws ((itemsWord ws lR.1).length - k) lR.1 = some cR ∧
      splitItems ws ((itemsWord ws lL.1).length - k) lL.1 = some cL ∧ splitItems ws k lL.2 = some cLt ∧
      splitItems ws k lR.2 = some cRt ∧ cJ.1.all (itemIsNode ws) = true ∧
      SideSpec Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cR.1)
        (itemsWord ws cRt.2) oR ∧
      SideSpec Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cL.1)
        (itemsWord ws cLt.2) oL ∧
      seamsOf Cat ws leg cands i oR oL (rotPorts Cat ws cJ.1) 1 ((rotPorts Cat ws cJ.1).length - 1) = some ss ∧
      Δ = rotDisc' Cat ws oR oL ss cJ.1 cJ.2 dJ' := by
  unfold rotMapDisc' at h
  split at h
  · rename_i dJ' lR lL lJ e2 e3 e4
    split at h
    · rename_i cJ cR cL cLt cRt f1 f2 f3 f4 f5
      split_ifs at h with hn
      split at h
      · rename_i oR oL g1 g2
        obtain ⟨ss, hss, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨dJ', lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, ss, rfl, e2, e3, e4, f1, f2, f3, f4, f5, hn,
          rotSidePieces_spec Cat ws leg g1, rotSidePieces_spec Cat ws leg g2, hss, rfl⟩
      · cases h
    · cases h
  · cases h

variable (Q : Letter → Prop)

/-- **A seam keeps the pairing invariant**: its local tensors are layers (C1) round the inner disc. -/
theorem safePairs_seamDisc (oR oL : Option (RotSide P)) (ss : Option (RotSide P) × Option (RotSide P))
    {Δ : Disc Letter (Piece P)} (h : Disc.SafePairs (plusKinds Cat ws) Q Δ) :
    Disc.SafePairs (plusKinds Cat ws) Q (seamDisc Cat oR oL ss Δ) := by
  obtain ⟨sR, sL⟩ := ss
  cases sR <;> cases sL <;>
    simp only [seamDisc, adjL, inclL, seamAdjR, seamInclR, Disc.SafePairs, Body.SafePairs, and_true] <;> exact h

theorem safePairs_rotWraps' (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)}
    (h : Disc.SafePairs (plusKinds Cat ws) Q Δ) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (L : List (ℕ × Bool)),
      Disc.SafePairs (plusKinds Cat ws) Q (rotWraps' Cat ws oR oL ss L Δ)
  | _, [] => h
  | _, [_] => h
  | ss, _ :: q' :: rest => by
      rw [rotWraps']
      exact safePairs_seamDisc Cat ws Q oR oL _ (safePairs_rotWraps' oR oL h ss.tail (q' :: rest))

/-- **The disc of a rotation with the seams adds one pairing**, on the dual of its initial port word. -/
theorem safePairs_rotDisc' (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (c₁ c₂ : List Item) (dJ : Disc Letter (Piece P)) (hJ : Disc.SafePairs (plusKinds Cat ws) Q dJ)
    (hQ : ∀ a ∈ WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)), Q a) :
    Disc.SafePairs (plusKinds Cat ws) Q (rotDisc' Cat ws oR oL ss c₁ c₂ dJ) := by
  unfold rotDisc'
  refine ⟨?_, Or.inl hQ⟩
  have hR : Disc.SafePairs (plusKinds Cat ws) Q (adjR Cat oR oL dJ) := by
    cases oR with
    | none => exact hJ
    | some sp => exact safePairs_layer Cat ws Q hJ
  have hL : Disc.SafePairs (plusKinds Cat ws) Q (adjL Cat oR oL (adjR Cat oR oL dJ)) := by
    cases oL with
    | none => exact hR
    | some sp => exact safePairs_layer Cat ws Q hR
  have hW := safePairs_rotWraps' Cat ws Q oR oL hL ss (rotPorts Cat ws c₁)
  have hIL : Disc.SafePairs (plusKinds Cat ws) Q (inclL Cat oR oL (rotWraps' Cat ws oR oL ss (rotPorts Cat ws c₁)
      (adjL Cat oR oL (adjR Cat oR oL dJ)))) := by
    cases oL with
    | none => exact hW
    | some sp => exact safePairs_layer Cat ws Q hW
  cases oR with
  | none => exact hIL
  | some sp => exact safePairs_layer Cat ws Q hIL

/-- **The disc of the map of a rotated form with the seams keeps the pairing invariant**, the node test supplying the
hypothesis on its paired word. -/
theorem rotMap'_safePairs {K : RecordKit} {legs : ℕ → Option (List Item × List Item)}
    {dJ : Option (Disc Letter (Piece P))} {i tR tL j k : ℕ} {Δ : Disc Letter (Piece P)}
    (hQ : ∀ c : List Item, c.all (itemIsNode ws) = true →
      ∀ a ∈ WordNode.dualWord (Cat.pws ws (Cat.ports ws c)), Q a)
    (hΔ : rotMapDisc' Cat ws leg cands K legs dJ i tR tL j k = some Δ)
    (hJ : ∀ Δ', dJ = some Δ' → Disc.SafePairs (plusKinds Cat ws) Q Δ') :
    Disc.SafePairs (plusKinds Cat ws) Q Δ := by
  obtain ⟨dJ', lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, ss, rfl, -, -, -, -, -, -, -, -, hn, -, -, -, rfl⟩ :=
    rotMapDisc'_eq_some Cat ws leg cands hΔ
  exact safePairs_rotDisc' Cat ws Q oR oL ss cJ.1 cJ.2 dJ' (hJ dJ' rfl) (hQ cJ.1 hn)

variable {K : RecordKit} {r : Record}

/-- **The pairing invariant at every node of the family with the seams.** -/
theorem Record.partsAt'_safePairs (hw : Cat.WiresOld) (ht : r.WellTyped K) :
    ∀ i, i < r.exprs.length →
      NodeParts.SafePairs Cat r.program (fun a => a.1 ∈ Cat.oldNames)
        (Record.partsAtWith Cat leg K r (rotMapDisc' Cat r.program leg cands K (r.exprLegs K)) i) :=
  Record.partsAtWith_safePairs Cat leg hw ht _ fun _ _ _ _ _ _ _ hΔ hJ =>
    rotMap'_safePairs Cat r.program leg cands _ (p36_old_rotDisc Cat r.program hw) hΔ hJ

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter)
  {kit : RecordKit} {r : Record} {i : ℕ} {Ω : Type} {Δ : Disc Letter (Piece P)}
  {stations : Disc Letter (Piece P) → List Step → List Ω}

/-- **Every listed disc of the family with the seams has only old letters in its front**, is valid and keeps the
pairing invariant. -/
theorem partsAt'_plusDiscList_old (hw : Cat.WiresOld) (ht : r.WellTyped kit) (hi : i < r.exprs.length)
    (hΔ : (Record.partsAtWith Cat leg kit r (rotMapDisc' Cat r.program leg cands kit (r.exprLegs kit)) i).disc = some Δ)
    (hv : Δ.Valid (plusKinds Cat r.program))
    (hf : ∀ a ∈ Δ.front (plusKinds Cat r.program), a.1 ∈ Cat.oldNames)
    {e : Disc Letter (Piece P) × List Step × Ω}
    (he : e ∈ plusDiscList Δ (readCapLeaf (fun a : Letter => a.1 ∈ Cat.oldNames)) stations) :
    (∀ a ∈ e.1.front (plusKinds Cat r.program), a.1 ∈ Cat.oldNames) ∧
    e.1.Valid (plusKinds Cat r.program) ∧
    e.1.SafePairs (plusKinds Cat r.program) (fun a => a.1 ∈ Cat.oldNames) :=
  partsAtWith_plusDiscList_old Cat leg hw ht _ (fun _ _ _ _ _ _ _ hΔ hJ =>
    rotMap'_safePairs Cat r.program leg cands _ (p36_old_rotDisc Cat r.program hw) hΔ hJ) hi hΔ hv hf he

end SymPlGH.Paper.Section14Record
