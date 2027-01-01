module

public import SymPlGH.Paper.Section14PlusDiscGeomSeamLiftNodes
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamRelR
public import SymPlGH.Paper.Section14PlusDiscGeomSeamSound

/-!
# The keys of the discs with seams are those of the discs, moved (Lemma 14.36)

Seams of the precise form, every seam directly over a wrap (`SeamRel2`), are seams over wraps (`SeamRel2.toW`). Where the
wires of the seams exist, the parts of every node with the seams are so related to those without
(`Record.seamPartsRel_of`), and the keys of the disc with seams of a node are those of its disc, each position moved
past the seams by `liftPos` (`Record.wrapKeys'_eq_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

section Generic

variable {W A : Type} {K : Kinds W A} {Q₂ : Term W A → Term W A → Prop}

mutual
/-- **Seams of the precise form are seams over wraps.** -/
theorem SeamRel2.toW {d' d : Disc W A} : SeamRel2 K Q₂ d' d → SeamRelW d' d
  | .local p lam hb => .local p lam (BodyRel2.toW hb)
  | .wrap p X chi hd => .wrap p X chi (SeamRel2.toW hd)
  | .bend X => .bend X
  | .pairing L Y R pp hd => .pairing L Y R pp (SeamRel2.toW hd)
  | .bendFront p X hd => .bendFront p X (SeamRel2.toW hd)
  | .seam p p₁ l₁ l₂ hd hl hw => by
      obtain ⟨q, X, chi, d₀, rfl⟩ := hw
      have hp : p = q := by
        rw [hl.2.2.2.2.2.2.2.2.2.2.1, SeamRel2.port hd]
        rfl
      subst hp
      exact .seam p₁ l₁ l₂ p X chi d₀ (SeamRel2.toW hd)

theorem BodyRel2.toW {b' b : Body W A} : BodyRel2 K Q₂ b' b → BodyRelW b' b
  | .nil => .nil
  | .disc hd hr => .disc (SeamRel2.toW hd) (BodyRel2.toW hr)
  | .leg w hr => .leg w (BodyRel2.toW hr)
end

end Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

theorem orel_mono {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {x : Option α} {y : Option β}, Option.Rel R x y → Option.Rel S x y
  | _, _, .none => .none
  | _, _, .some hr => .some (h _ _ hr)

/-- **Where the wires of the seams exist, the parts with the seams have seams over wraps inserted into those
without.** -/
theorem Record.seamPartsRel_of (hS : SeamWiresExist Cat r.program cands) : Record.SeamPartsRel Cat K r leg cands := by
  have hF := partsFromWith_relR (Cat := Cat) (ws := r.program) (leg := leg) (rotAt := Record.RotAt r) K
    (r.exprLegs K) (Record.gapPlan Cat K r) (rotMapDisc' Cat r.program leg cands K (r.exprLegs K))
    (fun dJ' dJ h i tR tL j k hi =>
      rotMapDisc'_relR Cat r.program leg (Record.RotAt r) cands hS K (r.exprLegs K) h i tR tL j k hi)
    0 r.exprs (fun n e he tR tL j k hr => ⟨tR, tL, j, k, by rw [Nat.zero_add, he, hr]⟩) List.Forall₂.nil
  intro j
  unfold Record.partsAt' Record.partsAt
  rcases Nat.lt_or_ge j (partsFrom Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r) 0 [] r.exprs).length
    with hj | hj
  · rw [List.getD_eq_getElem _ _ (hF.length_eq ▸ hj), List.getD_eq_getElem _ _ hj]
    obtain ⟨h1, h2, h3⟩ := hF.get (i := j) (hF.length_eq ▸ hj) hj
    exact ⟨orel_mono (fun _ _ h => SeamRel2.toW h) h1, orel_mono (fun _ _ h => BodyRel2.toW h) h2, h3⟩
  · rw [List.getD_eq_default _ _ (hF.length_eq ▸ hj), List.getD_eq_default _ _ hj]
    exact ⟨.none, .none, rfl⟩

/-- **The keys of the disc with seams of a node are those of its disc, each position moved past the seams.** -/
theorem Record.wrapKeys'_eq_map (hR : Record.SeamPartsRel Cat K r leg cands) {i o : ℕ}
    {Δ' Δ : Disc Letter (Piece P)} (hΔ' : Record.discAt' Cat leg cands K r i = some Δ')
    (hΔ : Record.discAt Cat leg K r i = some Δ) :
    Record.wrapKeys' Cat K r leg cands i o = (Record.wrapKeys Cat K r leg i o).map fun y => (liftPos Δ Δ' y.1, y.2) := by
  unfold Record.wrapKeys' Record.wrapKeys
  rw [(Record.wrapEs'_lift Cat K r leg cands hR i o).1 Δ' Δ hΔ' hΔ]
  unfold liftE
  rw [List.filterMap_map, List.map_filterMap]
  congr 1
  funext e
  simp only [Function.comp_apply]
  split_ifs <;> rfl

end SymPlGH.Paper.Section14Composite
