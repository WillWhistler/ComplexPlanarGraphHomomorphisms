module

public import SymPlGH.Paper.Section14CompositeRotationDisc
public import SymPlGH.Paper.Section14CompositeSourcesNodes
public import SymPlGH.Paper.Section14RecordPlusValueNodes
public import SymPlGH.Paper.Section14RecordKitCatalogueRotCovers
public import SymPlGH.Paper.Section14RecordKitDetachedReadsMain
public import SymPlGH.Paper.Section14RecordKitCatalogueFormsCovered
public import SymPlGH.Paper.Section14RecordAssemblyConcrete

/-!
# The sides of a rotation are read at the matrix of the datum (Section 14.10, Lemma 14.43, 'The map of a form')

At the matrix of the datum the inverse map `β` of the string `Q` of a node of the program past a bank wire `b` goes from
the carried wire `w = rotWire s Q b` followed by `Q` to `Q` followed by `b`. Its side of a rotation is read
(`concreteCat_rotSidePieces_isSome`): `w` is spelled as the dual bank current `N` that the transport across the
spelled string of `Q` makes of the current of `b`, the transport across the dual string brings `N` back to the bank
current of `b`, the inclusion of `w` at its side and the adjoint of the inclusion of `b` at that side are in the
catalogue. A node of the expressions that is a side of a rotation (the identity of the string of `Q`, or that
inverse map) therefore gives its side, read on the cuts of its items, whenever the first items of the target of the
map of the form spell the dual of `Q` (`concreteCat_rotSide_isSome`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Decision.Even.Exist
open SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (r : ℕ)

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- The operations of the kit on forms carry a bank wire by `rotWire`. -/
theorem concreteFormOps_rotWire : (concreteFormOps X r).rotWire = rotWire X :=
  routeFormOps_cast_rotWire X r (recordKit_bank_eq X r).symm

/-- **The side of a rotation at a bank wire is read** at the matrix of the datum: from the carried wire to the bank
wire, across the spelled string of `Q`. -/
theorem concreteCat_rotSidePieces_isSome (ws : WordProgram)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature)
    {s : Bool} {b : ℕ} (hb : b ∈ (routeBanks X).banks s) (Q : Word) (i ji ja : ℕ) :
    (rotSidePieces (concreteCat X) ws leg (recordKit X r) i ji ja ((concreteCat X).flatW Q)
      [(recordKit X r).wire (rotWire X s Q b)] [(recordKit X r).wire b]).isSome := by
  set w := rotWire X s Q b with hw
  obtain ⟨hω, -⟩ := bankWire_digits hb
  obtain ⟨-, hl, hwb, hv, -⟩ := rotWire_facts hb Q
  set ω := (routeBanks X).vacOf b
  set E := routeExtraction X
  have hflat : (concreteCat X).flatW Q = expandW (routeBlocks X).wl Q := flatWord_eq_expandW _ Q
  have hwl : (concreteCat X).wl ((recordKit X r).wire w) =
      [(E.transported (expandW (routeBlocks X).wl Q) (E.vacLetter ω), true)] := by
    show (routeBlocks X).wl w = _
    rw [(routeBanks X).bankWord s w hwb, hv, hl]
  have hnn : (concreteCat X).wl ((recordKit X r).wire b) = [(E.vacLetter ω, true)] :=
    (routeBanks X).bankWord s b hb
  have hold : ∀ a ∈ expandW (routeBlocks X).wl Q, a.1 ∈ (𝕋).oldLetters := expandW_old (routeBlocks X) Q
  have hold' : ∀ a ∈ WordNode.dualWord (expandW (routeBlocks X).wl Q), a.1 ∈ (𝕋).oldLetters := by
    intro a ha
    simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    exact hold a' ha'
  have hbank := vacLetter_bankLetter hω
  have hback : E.transported (WordNode.dualWord (expandW (routeBlocks X).wl Q))
      (E.transported (expandW (routeBlocks X).wl Q) (E.vacLetter ω)) = E.vacLetter ω :=
    E.transportedDual s _ hω _ hold (expandW_based (routeBlocks X) Q)
  have tr₁ := routeTrW X (routeTyping X) (expandW (routeBlocks X).wl Q) hold (E.vacLetter ω) hbank
  have hN : E.transported (expandW (routeBlocks X).wl Q) (E.vacLetter ω) ∈ (routeLetters X).bankLetterList := tr₁.2
  have tr₂ := routeTrW X (routeTyping X) (WordNode.dualWord (expandW (routeBlocks X).wl Q)) hold' _ hN
  have hdual : (concreteCat X).trW (WordNode.dualWord ((concreteCat X).flatW Q))
      (E.transported (expandW (routeBlocks X).wl Q) (E.vacLetter ω)) = E.vacLetter ω := by
    rw [hflat]
    show trW (routeTr (routeKeyData X (routeTyping X))) _ _ = _
    rw [tr₂.1]
    exact hback
  have hfwd : (concreteCat X).trW ((concreteCat X).flatW Q) (E.vacLetter ω) =
      E.transported (expandW (routeBlocks X).wl Q) (E.vacLetter ω) := by
    rw [hflat]
    exact tr₁.1
  have hs' : (concreteCat X).side ((recordKit X r).wire w) = s := by
    obtain ⟨ω', hω', eω⟩ := List.mem_map.mp hwb
    show (plusCatalogue X (routeBlocks X) (routeBanks X)).side (w, false) = s
    rw [hw, ← eω]
    exact side_bankBlock X s hω'
  have hinc : ((concreteCat X).inclusion ((concreteCat X).side ((recordKit X r).wire w))
      ((recordKit X r).wire w)).isSome :=
    plusCatalogue_inclusion_side_isSome X (routeBlocks X) (routeBanks X) (mem_bankWires hwb)
  have hadj : ((concreteCat X).inclusionAdj ((concreteCat X).side ((recordKit X r).wire w))
      ((recordKit X r).wire b)).isSome :=
    plusCatalogue_inclusionAdj_side_isSome X (routeBlocks X) (routeBanks X) (mem_bankWires hwb) (b' := b)
      (by show b ∈ (routeBanks X).banks ((concreteCat X).side ((recordKit X r).wire w)); rw [hs']; exact hb)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hinc
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hadj
  have hcond : (∃ w', (recordKit X r).wire w = (recordKit X r).wire w') ∧
      (∃ w', (recordKit X r).wire b = (recordKit X r).wire w') ∧
      (concreteCat X).bank ((concreteCat X).trW (WordNode.dualWord ((concreteCat X).flatW Q))
        (E.transported (expandW (routeBlocks X).wl Q) (E.vacLetter ω))) ∧
      (concreteCat X).trW ((concreteCat X).flatW Q) ((concreteCat X).trW
        (WordNode.dualWord ((concreteCat X).flatW Q)) (E.transported (expandW (routeBlocks X).wl Q) (E.vacLetter ω))) =
        E.transported (expandW (routeBlocks X).wl Q) (E.vacLetter ω) ∧
      (concreteCat X).wl ((recordKit X r).wire b) = [((concreteCat X).trW (WordNode.dualWord ((concreteCat X).flatW Q))
        (E.transported (expandW (routeBlocks X).wl Q) (E.vacLetter ω)), true)] := by
    refine ⟨⟨w, rfl⟩, ⟨b, rfl⟩, ?_, ?_, ?_⟩
    · rw [hdual]; exact hbank
    · rw [hdual, hfwd]
    · rw [hdual]; exact hnn
  unfold rotSidePieces
  dsimp only
  rw [hwl]
  dsimp only
  split_ifs
  simp [PlusCatalogue.occAt, hx, hy]

variable {X r}

/-- **A node that is a side of a rotation gives its side** at the matrix of the datum: the identity of the string of
the node `p`, or the inverse map `β` of that string past a bank wire, read on the cuts of its items after the carried
letters, when the first items `c₁` of the target of the map of the form spell the dual of the string. -/
theorem concreteCat_rotSide_isSome {dimE : ℕ → ℕ} {wk : ℕ → Word}
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) {R : Record}
    (hpc : PieceHyps (concreteCat X) R.program dimE) (hwl : ∀ a, (concreteCat X).wl a = wholeWord wk a)
    {t p k : ℕ} (hk : k = (R.program.word p).length) (s : Bool) (o : Option ℕ)
    (ho : OptBank (fun s b => (recordKit X r).bank s ((recordKit X r).wire b)) s o)
    (ht : R.exprs[t]? = some (rotSideNode (concreteFormOps X r) s (R.program.word p) p o))
    {lX cX cXt : List Section14Record.Item × List Section14Record.Item} {c₁ : List Section14Record.Item} (hl : R.exprLegs (recordKit X r) t = some lX)
    (hc : splitItems R.program ((itemsWord R.program lX.1).length - k) lX.1 = some cX)
    (hct : splitItems R.program k lX.2 = some cXt) (hJ : ∀ it ∈ c₁, it.InProgram R.program)
    (hY : itemsWord R.program cXt.1 = WordNode.dualWord (itemsWord R.program c₁)) (i ji ja : ℕ) :
    (rotSidePieces (concreteCat X) R.program leg (recordKit X r) i ji ja
      (WordNode.dualWord ((concreteCat X).pws R.program ((concreteCat X).ports R.program c₁)))
      (itemsWord R.program cX.1) (itemsWord R.program cXt.2)).isSome := by
  rw [legs_at ht] at hl
  have hc1 := (splitItems_words R.program hc).1
  obtain ⟨hct1, hct2⟩ := splitItems_words R.program hct
  cases o with
  | none =>
      simp only [rotSideNode, ENode.legs, Option.some.injEq] at hl
      subst hl
      simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, Section14Record.Item.word, List.append_nil] at hc1 hct2
      rw [← hk, Nat.sub_self, List.take_zero] at hc1
      rw [hk, List.drop_length] at hct2
      have e1 : itemsWord R.program cX.1 = [] := hc1
      have e2 : itemsWord R.program cXt.2 = [] := hct2
      rw [e1, e2]
      simp [rotSidePieces]
  | some b =>
      have hb : b ∈ (routeBanks X).banks s := recordKit_bank_iff.mp (ho b rfl)
      simp only [rotSideNode, concreteFormOps_rotWire, concreteFormOps_rotInv, ENode.legs, Bool.not_true,
        Option.some.injEq] at hl
      subst hl
      have hsrc : ((recordKit X r).transport (R.program.word p) (rotWire X s (R.program.word p) b) true).src =
          [(recordKit X r).wire (rotWire X s (R.program.word p) b)] ++ R.program.word p :=
        rotWire_src r hb _
      have htgt : ((recordKit X r).transport (R.program.word p) (rotWire X s (R.program.word p) b) true).tgt =
          R.program.word p ++ [(recordKit X r).wire b] :=
        rotWire_tgt r hb _
      have hk1 : kitItems R.program p false
          ([(recordKit X r).wire (rotWire X s (R.program.word p) b)] ++ R.program.word p) =
          [Section14Record.Item.wire ((recordKit X r).wire (rotWire X s (R.program.word p) b)),
            Section14Record.Item.node p false] := by
        simp [kitItems]
      have hk2 : kitItems R.program p true (R.program.word p ++ [(recordKit X r).wire b]) =
          [Section14Record.Item.node p false, Section14Record.Item.wire ((recordKit X r).wire b)] := by
        simp [kitItems]
      rw [hsrc, hk1] at hc1
      rw [htgt, hk2] at hct1 hct2
      have eQ : (R.program.word p).length = k := hk.symm
      have e1 : itemsWord R.program cX.1 = [(recordKit X r).wire (rotWire X s (R.program.word p) b)] := by
        rw [hc1]; simp [itemsWord, Section14Record.Item.word, eQ]
      have e2 : itemsWord R.program cXt.2 = [(recordKit X r).wire b] := by
        rw [hct2]; simp [itemsWord, Section14Record.Item.word, ← eQ]
      have e3 : itemsWord R.program cXt.1 = R.program.word p := by
        rw [hct1]; simp [itemsWord, Section14Record.Item.word, ← eQ]
      have hd : WordNode.dualWord ((concreteCat X).pws R.program ((concreteCat X).ports R.program c₁)) =
          (concreteCat X).flatW (R.program.word p) := by
        rw [pws_ports hpc hwl c₁ hJ, ← flatW_dual hwl, ← hY, e3]
      rw [e1, e2, hd]
      exact concreteCat_rotSidePieces_isSome X r R.program leg hb (R.program.word p) i ji ja

end Route

end SymPlGH.Paper.Section14Composite
