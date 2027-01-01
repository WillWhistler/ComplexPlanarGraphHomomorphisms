module

public import SymPlGH.Paper.Section14PlusRotRegroupPieces
public import SymPlGH.Paper.Section14PlusReaderLawsAtPlus
public import SymPlGH.Paper.Section14PlusInclusionAdjNatural
public import SymPlGH.Paper.Section14RecordPlusEntryEvalTable
public import SymPlGH.Paper.Section14RecordPlusEntryEvalLift
public import SymPlGH.Paper.Section14PlusTransReaderPair
public import SymPlGH.Paper.Section14RecordKitCatalogueCovers
public import SymPlGH.Paper.Section14RecordAssemblyConcrete
public import SymPlGH.Paper.Section14PlusDetachedLifts

/-!
# The inclusions of the bank wires at the expansion (proof of Lemma 14.36, with Lemma 14.43)

At the catalogue of the expansion at the matrix of the datum (`concreteCat`), an inclusion (or its adjoint) of a wire
spelled as a dual current `(M, true)` is that of a bank wire of its side in its own orientation, at a current of a
bank (`plus_inclusion_bank`, `plus_inclusionAdj_bank`). Its coupon is natural at every lift, and
its node is untwisted: the bank currents and the colours have permutation one (Lemma 14.24). So with one
key it is right-linear and commutes with the left action (`plus_inclusion_occ`, `plus_inclusionAdj_occ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝐃𝐭" => plusPTData X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))

/-- **A wire of an inclusion spelled as a dual current is a bank wire of its side in its own orientation**, at a current
of a bank. -/
theorem plus_wire_bank {s : Bool} {c : Letter} {M : ℕ} (hb : c.1 ∈ (routeBanks X).banks s)
    (hw : (concreteCat X).wl c = [(M, true)]) :
    c = (c.1, false) ∧ M ∈ (routeLetters X).bankLetterList := by
  have hB := (routeBanks X).bankWord s c.1 hb
  obtain ⟨b, o⟩ := c
  cases o with
  | false =>
      refine ⟨rfl, ?_⟩
      have e : (concreteCat X).wl (b, false) = (routeBlocks X).wl b := by
        show flatLetter (routeBlocks X).wl (b, false) = _
        simp [flatLetter]
      rw [e, hB] at hw
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hw
      rw [← hw]
      exact vacLetter_bankLetter ((routeBanks X).bankVac s b hb)
  | true =>
      exfalso
      have e : (concreteCat X).wl (b, true) = WordNode.dualWord ((routeBlocks X).wl b) := by
        show flatLetter (routeBlocks X).wl (b, true) = _
        simp [flatLetter]
      rw [e, hB] at hw
      simp [WordNode.dualWord] at hw

/-- The colour letters have permutation one at the expansion. -/
theorem plusSigma_colourLetter (s c : Bool) :
    (𝐃𝐭).σ ((plusX X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).letterOf ((concreteCat X).colourLetter s c)) = 1 := by
  cases c
  · exact plusSigma_colour X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) s false
  · exact plusSigma_colour X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) s true

/-- **The node of an inclusion of a wire spelled as a dual bank current is untwisted.** -/
theorem plus_inclusion_twist {s : Bool} {c : Letter} {M : ℕ} {k : Fin (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.coupons}
    (hk : (concreteCat X).inclusion s c = some k) (hw : (concreteCat X).wl c = [(M, true)])
    (hM : M ∈ (routeLetters X).bankLetterList) (ρ : (𝐃𝐭).H) :
    nodeTwist (𝐃𝐭).σ ((plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.input k)
      ((plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.output k) ρ = 1 := by
  obtain ⟨hin, hout⟩ := (concreteCat X).inclusion_words s c k hk
  rw [hw] at hin
  have hin' : (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.input k = _ := hin
  have hout' : (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.output k = _ := hout
  refine nodeTwist_colours _ _ _ ?_ ?_ ρ
  · intro a ha
    rw [hin'] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact plusSigma_bankCurrent X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) hM true
    · exact absurd ha List.not_mem_nil
  · intro a ha
    rw [hout'] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact plusSigma_colourLetter s true
    rcases List.mem_cons.mp ha with rfl | ha
    · exact plusSigma_colourLetter s false
    · exact absurd ha List.not_mem_nil

/-- **The node of the adjoint of an inclusion of a wire spelled as a dual bank current is untwisted.** -/
theorem plus_inclusionAdj_twist {s : Bool} {c : Letter} {M : ℕ}
    {k : Fin (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.coupons}
    (hk : (concreteCat X).inclusionAdj s c = some k) (hw : (concreteCat X).wl c = [(M, true)])
    (hM : M ∈ (routeLetters X).bankLetterList) (ρ : (𝐃𝐭).H) :
    nodeTwist (𝐃𝐭).σ ((plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.input k)
      ((plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.output k) ρ = 1 := by
  obtain ⟨hin, hout⟩ := (concreteCat X).inclusionAdj_words s c k hk
  rw [hw] at hout
  have hin' : (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.input k = _ := hin
  have hout' : (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.output k = _ := hout
  refine nodeTwist_colours _ _ _ ?_ ?_ ρ
  · intro a ha
    rw [hin'] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact plusSigma_colourLetter s true
    rcases List.mem_cons.mp ha with rfl | ha
    · exact plusSigma_colourLetter s false
    · exact absurd ha List.not_mem_nil
  · intro a ha
    rw [hout'] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact plusSigma_bankCurrent X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) hM true
    · exact absurd ha List.not_mem_nil

set_option maxHeartbeats 8000000 in
/-- **The inclusion of a wire spelled as a dual current, with one key, is right-linear and commutes with the left
action** at the expansion. -/
theorem plus_inclusion_occ {s : Bool} {c : Letter} {M : ℕ}
    {k : Fin (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.coupons}
    (hk : (concreteCat X).inclusion s c = some k) (hw : (concreteCat X).wl c = [(M, true)]) (ws : WordProgram)
    (κ : PlusVarKey) :
    RLc (𝐃𝐭) (plusX X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) ws (.occ k) [κ] ∧
      LCc (𝐃𝐭) (plusX X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) ws (.occ k) [κ] := by
  have hb : c.1 ∈ (routeBanks X).banks s :=
    plusCatalogue_inclusion_bank X (routeBlocks X) (routeBanks X) (Option.isSome_iff_exists.mpr ⟨k, hk⟩)
  obtain ⟨hc, hM⟩ := plus_wire_bank hb hw
  have hk' : (concreteCat X).inclusion s (c.1, false) = some k := hc ▸ hk
  have hnat := plusInclusion_liftNatural X (routeBlocks X) (routeBanks X) s c.1 hk'
  have hnat' : ∀ ρ, (𝐃𝐭).R.LiftNatural (𝐃𝐭).laws (𝐃𝐭).dim (𝐃𝐭).σ (𝐃𝐭).P (𝐃𝐭).mat (𝐃𝐭).B ρ k := fun ρ => hnat ρ
  have hB : ∀ t, (𝐃𝐭).B t * (𝐃𝐭).R.adj ((𝐃𝐭).B t) = 1 :=
    fun t => (plusTwist_laws X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).mul_adj t
  have hB1 : (𝐃𝐭).B 1 = 1 := plusTwist_unit X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
  have ht : ∀ ρ, nodeTwist (𝐃𝐭).σ ((plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.input k)
      ((plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.output k) ρ = 1 :=
    fun ρ => plus_inclusion_twist hk hw hM ρ
  exact ⟨rLc_occ hB k hnat' κ, lCc_occ hB hB1 k hnat' ht κ⟩

set_option maxHeartbeats 8000000 in
/-- **The adjoint of the inclusion of a wire spelled as a dual current, with one key, is right-linear and commutes with
the left action** at the expansion. -/
theorem plus_inclusionAdj_occ {s : Bool} {c : Letter} {M : ℕ}
    {k : Fin (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.coupons}
    (hk : (concreteCat X).inclusionAdj s c = some k) (hw : (concreteCat X).wl c = [(M, true)]) (ws : WordProgram)
    (κ : PlusVarKey) :
    RLc (𝐃𝐭) (plusX X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) ws (.occ k) [κ] ∧
      LCc (𝐃𝐭) (plusX X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) ws (.occ k) [κ] := by
  have hb : c.1 ∈ (routeBanks X).banks s :=
    plusCatalogue_inclusionAdj_bank X (routeBlocks X) (routeBanks X) (Option.isSome_iff_exists.mpr ⟨k, hk⟩)
  obtain ⟨hc, hM⟩ := plus_wire_bank hb hw
  obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp (plusCatalogue_inclusion_isSome X (routeBlocks X) (routeBanks X) s hb)
  have hk' : (concreteCat X).inclusionAdj s (c.1, false) = some k := hc ▸ hk
  have hnat := plusInclusionAdj_liftNatural X (routeBlocks X) (routeBanks X) s c.1 hk₀ hk'
  have hnat' : ∀ ρ, (𝐃𝐭).R.LiftNatural (𝐃𝐭).laws (𝐃𝐭).dim (𝐃𝐭).σ (𝐃𝐭).P (𝐃𝐭).mat (𝐃𝐭).B ρ k := fun ρ => hnat ρ
  have hB : ∀ t, (𝐃𝐭).B t * (𝐃𝐭).R.adj ((𝐃𝐭).B t) = 1 :=
    fun t => (plusTwist_laws X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).mul_adj t
  have hB1 : (𝐃𝐭).B 1 = 1 := plusTwist_unit X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
  have ht : ∀ ρ, nodeTwist (𝐃𝐭).σ ((plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.input k)
      ((plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.output k) ρ = 1 :=
    fun ρ => plus_inclusionAdj_twist hk hw hM ρ
  exact ⟨rLc_occ hB k hnat' κ, lCc_occ hB hB1 k hnat' ht κ⟩

end SymPlGH.Paper.Section14Record
