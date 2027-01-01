module

public import SymPlGH.Paper.Section14RecordKitCorrespondBoxes
public import SymPlGH.Paper.Section14RecordKitCorrespondGather

/-!
# The gather maps of the kit of the record (proof of Lemma 14.23, `Boxes`, juxtaposition)

The kit of the record names the gather map of four optional vacua `N₁'`, `N₁`, `N₂'`, `N₂` by the label
`entGatherTag`: the normalization of the four factors (`gatherExpr`), the map of `exists_gather`. Read on the bank
wire types, the fixed tensor at this label goes from the string of the two gathered base vectors (the vacua of the
normalization, `vnormF`) to the string of the four, commutes with the passages of both colours at the kit, and sends
the two base vectors to the constant `c_G` of the normalization (`vnormScale`) times the four (`recordKit_gather`).

Lemma 14.13 and the proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Cert (dimsOf)
open scoped BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- The four factors of a gather map. -/
abbrev gatherFactors (oR₁ oL₁ oR₂ oL₂ : Option ℕ) : List (Option ℕ × Bool) :=
  [(oR₁, true), (oL₁, false), (oR₂, true), (oL₂, false)]

/-- The gathered right vacuum. -/
abbrev gatherVacR (oR₁ oL₁ oR₂ oL₂ : Option ℕ) : Option ℕ :=
  ((routeExtraction X).vnormF ((routeExtraction X).fuseAddrsOf [] (routeExtraction X).vacLetters [] [])
    (gatherWords X) (gatherFactors oR₁ oL₁ oR₂ oL₂)).1

/-- The gathered left vacuum. -/
abbrev gatherVacL (oR₁ oL₁ oR₂ oL₂ : Option ℕ) : Option ℕ :=
  ((routeExtraction X).vnormF ((routeExtraction X).fuseAddrsOf [] (routeExtraction X).vacLetters [] [])
    (gatherWords X) (gatherFactors oR₁ oL₁ oR₂ oL₂)).2

/-- The constant of a gather map. -/
abbrev gatherScale (oR₁ oL₁ oR₂ oL₂ : Option ℕ) : (routeLetters X).K.K :=
  (routeExtraction X).vnormScale ((routeExtraction X).fuseAddrsOf [] (routeExtraction X).vacLetters [] [])
    (gatherWords X) (gatherFactors oR₁ oL₁ oR₂ oL₂)

variable {X}

theorem mem_optVacua {s : Bool} {o : Option ℕ} (h : ∀ ω ∈ o, ω ∈ (𝕋).vacua s) : o ∈ gatherOptVacua X s := by
  cases o with
  | none => exact List.mem_cons_self
  | some ω => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (h ω rfl))

variable (X)

/-- **The gather map of the kit of the record** (Lemma 14.13, juxtaposition): for optional vacua `N₁'`, `N₁`, `N₂'`,
`N₂` of the right, left, right and left banks, the gathered vacua lie in the right and left banks, the constant `c_G`
is not zero, and the fixed tensor of the kit at the label of the gather map, from the base vectors of the gathered
vacua to those of the four, commutes with the passages of both colours at the kit and sends the two base vectors to
`c_G` times the four. -/
theorem recordKit_gather (r : ℕ) (oR₁ oL₁ oR₂ oL₂ : Option ℕ) (hR₁ : ∀ ω ∈ oR₁, ω ∈ (𝕋).vacua true)
    (hL₁ : ∀ ω ∈ oL₁, ω ∈ (𝕋).vacua false) (hR₂ : ∀ ω ∈ oR₂, ω ∈ (𝕋).vacua true)
    (hL₂ : ∀ ω ∈ oL₂, ω ∈ (𝕋).vacua false) :
    gatherScale X oR₁ oL₁ oR₂ oL₂ ≠ 0 ∧ (∀ ω ∈ gatherVacR X oR₁ oL₁ oR₂ oL₂, ω ∈ (𝕋).vacua true) ∧
      (∀ ω ∈ gatherVacL X oR₁ oL₁ oR₂ oL₂, ω ∈ (𝕋).vacua false) ∧
      (∀ s, IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass s)
        (bankWord true (gatherVacR X oR₁ oL₁ oR₂ oL₂) ++ bankWord false (gatherVacL X oR₁ oL₁ oR₂ oL₂))
        ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂))
        ((recordKit X r).A.coupon (entGatherTag X oR₁ oL₁ oR₂ oL₂)
          (bankWord true (gatherVacR X oR₁ oL₁ oR₂ oL₂) ++ bankWord false (gatherVacL X oR₁ oL₁ oR₂ oL₂))
          ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)))) ∧
      ∀ u, Valid (kit (routeBlocks X)).dim
          ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) u →
        sumOver (kit (routeBlocks X)).dim
          (bankWord true (gatherVacR X oR₁ oL₁ oR₂ oL₂) ++ bankWord false (gatherVacL X oR₁ oL₁ oR₂ oL₂)) (fun u' =>
          (recordKit X r).A.coupon (entGatherTag X oR₁ oL₁ oR₂ oL₂)
            (bankWord true (gatherVacR X oR₁ oL₁ oR₂ oL₂) ++ bankWord false (gatherVacL X oR₁ oL₁ oR₂ oL₂))
            ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) u u' *
          vacProd (routeBanks X).vac
            (bankWord true (gatherVacR X oR₁ oL₁ oR₂ oL₂) ++ bankWord false (gatherVacL X oR₁ oL₁ oR₂ oL₂)) u') =
          (routeLetters X).K.complexEmbedding (gatherScale X oR₁ oL₁ oR₂ oL₂) *
            vacProd (routeBanks X).vac
              ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) u := by
  set E := routeExtraction X
  have fits := E.fuseFits_more (ws := []) (rs := []) (rows := []) (by simp) (by simp)
  set F := E.fuseAddrsOf [] E.vacLetters [] []
  set ws := gatherWords X
  set fs := gatherFactors oR₁ oL₁ oR₂ oL₂
  have ok : ReplayTable.FoldedExtraction.FactorsOK (𝕋) fs := by
    intro p hp
    simp only [fs, gatherFactors, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact fun ω e => hR₁ ω (Option.mem_def.mpr e)
    · exact fun ω e => hL₁ ω (Option.mem_def.mpr e)
    · exact fun ω e => hR₂ ω (Option.mem_def.mpr e)
    · exact fun ω e => hL₂ ω (Option.mem_def.mpr e)
  obtain ⟨G, ⟨den, natG⟩, feed⟩ := E.nfeeds_vnormE fits fs ok
  have okF := E.factorOK_vnormF fits fs ok
  set oR := (E.vnormF F ws fs).1
  set oL := (E.vnormF F ws fs).2
  have hR : ∀ ω ∈ oR, ω ∈ (𝕋).vacua true := fun ω h => okF.1 ω (Option.mem_def.mp h)
  have hL : ∀ ω ∈ oL, ω ∈ (𝕋).vacua false := fun ω h => okF.2 ω (Option.mem_def.mp h)
  have vacs : ∀ o ∈ ([oR, oL] : List (Option ℕ)), ∀ ω ∈ o, ∃ s, ω ∈ (𝕋).vacua s := by
    intro o ho ω hω
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨true, hR ω hω⟩
    · exact ⟨false, hL ω hω⟩
  have vacs₄ : ∀ o ∈ fs.map Prod.fst, ∀ ω ∈ o, ∃ s, ω ∈ (𝕋).vacua s := by
    intro o ho ω hω
    simp only [fs, gatherFactors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact ⟨true, hR₁ ω hω⟩
    · exact ⟨false, hL₁ ω hω⟩
    · exact ⟨true, hR₂ ω hω⟩
    · exact ⟨false, hL₂ ω hω⟩
  have wIn : E.vacW oR ++ E.vacW oL = baseWord X (oR.toList ++ oL.toList) := by
    have := vlistW_eq_baseWord (X := X) [oR, oL]
    simpa [ReplayTable.FoldedExtraction.vlistW] using this
  have lOut : ((oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList)) =
      (fs.map Prod.fst).flatMap Option.toList := by
    simp [fs, gatherFactors, List.append_assoc]
  have wOut : E.vlistW (fs.map Prod.fst) =
      baseWord X ((oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList)) := by
    rw [vlistW_eq_baseWord, lOut]
  have lIn : oR.toList ++ oL.toList = ([oR, oL] : List (Option ℕ)).flatMap Option.toList := by simp
  have bIn : (routeBanks X).BankWord (bankWord true oR ++ bankWord false oL) :=
    bankWord_append (bankWord_bank hR) (bankWord_bank hL)
  have bOut : (routeBanks X).BankWord
      ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) :=
    bankWord_append (bankWord_append (bankWord_bank hR₁) (bankWord_bank hL₁))
      (bankWord_append (bankWord_bank hR₂) (bankWord_bank hL₂))
  have vIn : (bankWord true oR ++ bankWord false oL).map (fun N => (routeBanks X).vacOf N.1) =
      oR.toList ++ oL.toList := by
    rw [List.map_append, bankWord_vacs, bankWord_vacs]
  have vOut : ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)).map
      (fun N => (routeBanks X).vacOf N.1) = (oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList) := by
    rw [List.map_append, List.map_append, List.map_append, bankWord_vacs, bankWord_vacs, bankWord_vacs,
      bankWord_vacs]
  have eIn : expandW (routeBlocks X).wl (bankWord true oR ++ bankWord false oL) = E.vacW oR ++ E.vacW oL := by
    rw [(routeBanks X).expandW_bank bIn, vIn, wIn]
  have eOut : expandW (routeBlocks X).wl
      ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) =
      E.vlistW (fs.map Prod.fst) := by
    rw [(routeBanks X).expandW_bank bOut, vOut, wOut]
  have hw : ((gatherExpr X oR₁ oL₁ oR₂ oL₂).src (gatherWords X), (gatherExpr X oR₁ oL₁ oR₂ oL₂).tgt (gatherWords X)) =
      (expandW (routeBlocks X).wl (bankWord true oR ++ bankWord false oL),
        expandW (routeBlocks X).wl ((bankWord true oR₁ ++ bankWord false oL₁) ++
          (bankWord true oR₂ ++ bankWord false oL₂))) := by
    rw [eIn, eOut, ← den.1, ← den.2.1]
    rfl
  have oldIn := baseWord_old (X := X) (vs := oR.toList ++ oL.toList) (by
    intro ω hω
    rcases List.mem_append.mp hω with h | h
    · exact ⟨true, hR ω (Option.mem_toList.mp h)⟩
    · exact ⟨false, hL ω (Option.mem_toList.mp h)⟩)
  have oldOut := baseWord_old (X := X) (vs := (oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList)) (by
    rw [lOut]
    intro ω hω
    obtain ⟨o, ho, hωo⟩ := List.mem_flatMap.mp hω
    exact vacs₄ o ho ω (Option.mem_toList.mp hωo))
  have hc : ∀ y x, Valid (kit (routeBlocks X)).dim
        ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) y →
      Valid (kit (routeBlocks X)).dim (bankWord true oR ++ bankWord false oL) x →
      (recordKit X r).A.coupon (entGatherTag X oR₁ oL₁ oR₂ oL₂) (bankWord true oR ++ bankWord false oL)
        ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) y x =
        (routeLetters X).K.complexEmbedding (G y x) := by
    intro y x vy vx
    rw [recordAlphabet_coupon_gather X r (mem_optVacua hR₁) (mem_optVacua hL₁) (mem_optVacua hR₂)
      (mem_optVacua hL₂) _ _ hw (valid_record X r vy) (valid_record X r vx), expandI_old, expandI_old,
      (routeBanks X).expandI_bank bOut vy, (routeBanks X).expandI_bank bIn vx]
    congr 1
    have vy' := valid_expandI (dimE := (𝕋).alphabet.dim) (wl := (routeBlocks X).wl) (valid_record X r vy)
    have vx' := valid_expandI (dimE := (𝕋).alphabet.dim) (wl := (routeBlocks X).wl) (valid_record X r vx)
    rw [expandI_old, (routeBanks X).expandI_bank bOut vy, eOut] at vy'
    rw [expandI_old, (routeBanks X).expandI_bank bIn vx, eIn] at vx'
    exact den.2.2.1 y x vy' vx'
  refine ⟨vnormScale_ne_zero F ws fs, hR, hL, fun s => ?_, fun u vu => ?_⟩
  · have n := natG _ (mem_strandPasses (X := X) s)
    rw [← eIn, ← eOut] at n
    have n' := kit_natural_of_table (routeBlocks X) s
      (isNaturalMap_old_of_alphabet (by rw [eIn, wIn]; exact oldIn) (by rw [eOut, wOut]; exact oldOut) n)
    refine IsNaturalMap.congr_valid (fun y x vy vx => ?_) n'
    rw [(routeBanks X).expandI_bank bOut vy, (routeBanks X).expandI_bank bIn vx, hc y x vy vx]
  · have vu' : Valid (𝕋).alphabet.dim (E.vlistW (fs.map Prod.fst)) u := by
      have h := valid_expandI (dimE := (𝕋).alphabet.dim) (wl := (routeBlocks X).wl) (valid_record X r vu)
      rw [expandI_old, (routeBanks X).expandI_bank bOut vu, eOut] at h
      exact h
    have f := feed u vu'
    rw [vlistS_eq_baseState _ vacs₄ u vu', ← lOut, wIn, (𝕋).sumOver_old_dim _ oldIn] at f
    have L₀ := congrArg (routeLetters X).K.complexEmbedding f
    simp only [SymPlGH.Record.Direct.map_sumOver, map_mul] at L₀
    rw [(routeBanks X).vacProd_bank bOut vu, vOut, ← L₀]
    rw [sumOver_congr _ _ fun u' vu'' => by
        rw [hc u u' vu vu'', (routeBanks X).vacProd_bank bIn vu'', vIn],
      (routeBanks X).sumOver_bank bIn, vIn]
    refine sumOver_congr _ _ fun u' vu'' => ?_
    congr 2
    have v2 : Valid (𝕋).alphabet.dim (E.vlistW [oR, oL]) u' := by
      have := valid_alphabet_of_old oldIn vu''
      rw [← wIn] at this
      simpa [ReplayTable.FoldedExtraction.vlistW] using this
    rw [vlistS_eq_baseState _ vacs u' v2, ← lIn]

end Route

end SymPlGH.Paper.Section14RecordKit
