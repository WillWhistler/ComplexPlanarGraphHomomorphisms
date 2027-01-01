module

public import SymPlGH.Paper.Section14PlusC1CapCup
public import SymPlGH.Paper.Section14PlusC1BandShape

/-!
# The parts of the pairings in the discs of the nodes (Lemma 14.36)

The parts of the pairings of a disc stay parts of pairings where the disc stands inside a larger one: after a
construction (C1) (`PCapB.append_left`, `PCapB.append_right`), inside the wraps by the duals of items
(`PCap.into_wrapItems`), and inside the disc of the map of a rotated form with the seams (`PCap.into_rotDisc'`), whose
own part is the nested caps at `pairPartSteps` (`PCap.rotDisc'_own`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

section Generic

variable {W A : Type}

theorem PCapB.append_left {bb : Body W A} :
    ∀ {ba : Body W A} {P : List Step} {pp : A}, PCapB ba P pp → PCapB (ba.append bb) P pp
  | _, _, _, .disc h => .disc h
  | _, _, _, .discR h => .discR (PCapB.append_left h)
  | _, _, _, .legR h => .legR (PCapB.append_left h)

theorem PCapB.append_right : ∀ {ba bb : Body W A} {P : List Step} {pp : A},
    PCapB bb P pp → PCapB (ba.append bb) (tensRs ba.items.length ++ P) pp
  | .nil, _, _, _, h => by simpa [Body.append, Body.items, tensRs] using h
  | .disc d r, _, _, _, h => by
      simp only [Body.append, Body.items, List.length_cons, tensRs, List.cons_append]
      exact .discR (PCapB.append_right h)
  | .leg w r, _, _, _, h => by
      simp only [Body.append, Body.items, List.length_cons, tensRs, List.cons_append]
      exact .legR (PCapB.append_right h)

theorem PCap.into_layer {U : List W} {lam : Term W A} {Δ : Disc W A} {Q : List Step} {pp : A}
    (h : PCap Δ Q pp) : PCap (.local U (some lam) (.disc Δ .nil)) ([Step.compR, Step.tens_l] ++ Q) pp :=
  .bodyL (.disc h)

end Generic

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-! ## The wraps by the duals of items -/

theorem PCap.into_wrapItems : ∀ (items : List Item) {Δ : Disc Letter (Piece P)} {Q : List Step} {pp : Piece P},
    PCap Δ Q pp → PCap (wrapItems Cat ws Δ items) (p36WrapSteps items.length ++ Q) pp
  | [], _, _, _, h => by simpa [wrapItems, p36WrapSteps] using h
  | it :: rest, Δ, Q, pp, h => by
      have := PCap.into_wrapItems rest
        (PCap.wrap (p := []) (Y := WordNode.dualWord (discLetters Cat ws [it]))
        (chi := .ident (WordNode.dualWord (discLetters Cat ws [it]))) h)
      simp only [wrapItems, List.length_cons, p36WrapSteps]
      rw [p36WrapSteps_comm'] at this
      simpa using this

/-! ## The disc of the map of a rotated form with the seams -/

theorem PCap.into_inclR (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} {Q : List Step} {pp : Piece P}
    (h : PCap Δ Q pp) : PCap (inclR oR oL Δ) (inclPre oR ++ Q) pp := by
  cases oR <;> simp only [inclR, inclPre, List.nil_append, List.cons_append] <;>
    first | exact h | exact .bodyL (.disc h)

theorem PCap.into_inclL (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} {Q : List Step} {pp : Piece P}
    (h : PCap Δ Q pp) : PCap (inclL Cat oR oL Δ) (inclPre oL ++ Q) pp := by
  cases oL <;> simp only [inclL, inclPre, List.nil_append, List.cons_append] <;>
    first | exact h | exact .bodyL (.disc h)

theorem PCap.into_adjL (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} {Q : List Step} {pp : Piece P}
    (h : PCap Δ Q pp) : PCap (adjL Cat oR oL Δ) (inclPre oL ++ Q) pp := by
  cases oL <;> simp only [adjL, inclPre, List.nil_append, List.cons_append] <;>
    first | exact h | exact .bodyL (.disc h)

theorem PCap.into_adjR (oR oL : Option (RotSide P)) {Δ : Disc Letter (Piece P)} {Q : List Step} {pp : Piece P}
    (h : PCap Δ Q pp) : PCap (adjR Cat oR oL Δ) (inclPre oR ++ Q) pp := by
  cases oR <;> simp only [adjR, inclPre, List.nil_append, List.cons_append] <;>
    first | exact h | exact .bodyL (.disc h)

theorem PCap.into_seamDisc (oR oL : Option (RotSide P)) (sp : Option (RotSide P) × Option (RotSide P))
    {Δ : Disc Letter (Piece P)} {Q : List Step} {pp : Piece P} (h : PCap Δ Q pp) :
    PCap (seamDisc Cat oR oL sp Δ) (seamPre sp ++ Q) pp := by
  simp only [seamDisc, seamPre, List.append_assoc]
  refine PCap.into_adjL _ _ (PCap.into_inclL _ _ ?_)
  rcases sp with ⟨s1, s2⟩
  cases s1 <;> simp only [seamAdjR, seamInclR, inclPre, List.nil_append, List.cons_append] <;>
    first | exact h | exact .bodyL (.disc (.bodyL (.disc h)))

theorem PCap.into_rotWraps' (oR oL : Option (RotSide P)) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (ps : List (ℕ × Bool)) {Δ : Disc Letter (Piece P)}
      {Q : List Step} {pp : Piece P}, PCap Δ Q pp →
      PCap (rotWraps' Cat ws oR oL ss ps Δ) (seamInnerSteps ss ps.length ++ Q) pp
  | _, [], _, _, _, h => by simpa [rotWraps', seamInnerSteps] using h
  | _, [q], _, _, _, h => by
      simp only [rotWraps', rotWrap, seamInnerSteps, List.length_singleton, List.cons_append, List.nil_append]
      exact .wrap h
  | ss, q :: q' :: rest, _, _, _, h => by
      simp only [rotWraps', rotWrap, List.length_cons, seamInnerSteps, List.cons_append, List.nil_append,
        List.append_assoc]
      exact .wrap (PCap.into_seamDisc _ _ _ (PCap.into_rotWraps' oR oL ss.tail (q' :: rest) h))

/-- **The parts of the pairings of the disc of the map of the form** in the disc of the map of a rotated form with the
seams. -/
theorem PCap.into_rotDisc' (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (c₁ c₂ : List Item) {dJ : Disc Letter (Piece P)} {Q : List Step} {pp : Piece P} (h : PCap dJ Q pp) :
    PCap (rotDisc' Cat ws oR oL ss c₁ c₂ dJ) (rotInnerPath oR oL ss (rotPorts Cat ws c₁).length ++ Q) pp := by
  simp only [rotDisc', rotInnerPath, List.append_assoc, List.cons_append, List.nil_append]
  exact .pairing (PCap.into_inclR _ _ (PCap.into_inclL _ _ (PCap.into_rotWraps' _ _ _ _
    (PCap.into_adjL _ _ (PCap.into_adjR _ _ h)))))

/-- **The own part of the disc of the map of a rotated form with the seams**: the nested caps of the leaf ports of the
letters of the ports of the first items. -/
theorem PCap.rotDisc'_own (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (c₁ c₂ : List Item) (dJ : Disc Letter (Piece P)) :
    PCap (rotDisc' Cat ws oR oL ss c₁ c₂ dJ) pairPartSteps
      ⟨.pairing, Cat.capPorts ws (leafPorts Cat ws (Cat.pws ws (Cat.ports ws c₁))),
        WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)) ++ Cat.pws ws (Cat.ports ws c₁), []⟩ :=
  .pair

end SymPlGH.Paper.Section14Composite
