module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapFeed
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapPair
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPosRot

/-!
# The fronts of the discs of a closed flattened root (Lemma 14.36)

The cap block supplies the inserted coordinates at every pairing, a rotation included
(`compressedRoot_frontFeedPair`), and the flattened expression of a closed disc carries the output letter of each
subdisc to a reader at its front coordinate by a move with trivial permutation (`compressedRoot_frontFeeds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.WalkTransport SymPlGH.Even.Record SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

variable {D : PlusData} (Cat : PlusCatalogue D) (ws : WordProgram)
    (hd : ∀ a, D.X.letterOf (dualLetter a) = D.R.dual (D.X.letterOf a))
    (hc : ∀ w, D.X.cap w = some (readCap D.X.letterOf (letterCapOf D.X.letterOf hd) w))
    (tab : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
    {RT : RecordDatum D.L} {H : Type} [Group H]
    (T : LiftedLetters RT D.R.letters H) {k : ℕ} (code : RT.Perms ↪ Fin k) (act : H → RT.Perms → RT.Perms)
    (inp outp : CExpr D.R.signature → H)
    (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (ρ : H) (y : List (Fin k))
    (hact : ∀ a, act a 1 = 1)

set_option quotPrecheck false
set_option hygiene false
local notation "𝔻" => Disc Letter (Section14Composite.Piece D)
local notation "𝕂" => plusKinds Cat ws
local notation "𝕎" => Cat.plusProgram ws
local notation "𝔽" => flatten Cat ws
local notation "𝐜𝐮" => letterCupOf (R := D.R) D.X.letterOf hd
local notation "𝐰𝐜" => wordCoords (𝕎) D.X (turnCoords D.X (𝐜𝐮) (𝕎))
local notation "𝐭𝐥" => turnLetters D.X (𝕎) (𝐜𝐮) tab
local notation "𝐟" c => FeedsTurn (R₀ := D.R) T code act inp outp D.X (𝕎) passes ρ c y
  (fun b j => ∃ m, ((𝐰𝐜) c)[m]? = some j ∧ (b,m) ∈ (𝐭𝐥) c 0 0)

variable {c : CExpr D.R.signature} {E : Σ u v, OExpr D.R.signature u v} {ps : List ℕ}
  {Δ : 𝔻} {dimE : ℕ → ℕ}

include hc hact in
/-- The actual cap block supplies the inserted coordinates in every pairing, including a rotation. -/
theorem compressedRoot_frontFeedPair (he : CExpr.expandVars D.X 𝕎 c = some (E, ps))
    (hp : PlusPairings Cat ws Δ) :
    FrontFeedPair Cat ws (𝐟 c) c (plusCapV Cat ws hd E.2.2) Δ := by
  refine frontFeedPair_of_sources Cat ws T code act inp outp passes ρ c y _ he hact hp ?_
  intro p d L Y R a _ hsub hL hshape
  exact compressedCap_feeds Cat ws hd hc tab T code act inp outp passes ρ y hact
    (Z := d) (Lw := L) (Rw := R) (Y := Y) (a := a) hsub he hL hshape

theorem frontFeed_pair_src_length (h : PieceHyps Cat ws dimE)
    (hv : Δ.Valid 𝕂) (hden : PartsDen Cat ws (Δ.term 𝕂))
    {d : 𝔻} {L Y R : Word} {a : Section14Composite.Piece D} {p : List Step}
    (hm : (.pairing d L Y R a, p) ∈ Δ.family) (o : ℕ) :
    (runSrc 𝕎 a.expr o).length = (Y ++ dualStr 𝕂 Y).length := by
  obtain ⟨hs,hv'⟩ := Disc.family_sub 𝕂 Δ hv _ hm
  have ha : PartsDen Cat ws (.atom a) := by
    have hδ : PartsDen Cat ws ((Disc.pairing d L Y R a).term 𝕂) := partsDen_at_sub hden hs
    rw [Disc.term] at hδ
    exact (partsDen_tensor_iff.mp (partsDen_tensor_iff.mp (partsDen_comp_iff.mp hδ).2).2).1
  have ht : CExpr.Typed D.X 𝕎 a.expr ((Y ++ dualStr 𝕂 Y).map D.X.letterOf) ([].map D.X.letterOf) :=
    expandVars_at_parts h ha (by trivial) hv'.2.2.2.1 hv'.2.2.2.2
  rw [(typed_lengths _ o ht).1, List.length_map]

include hc hact in
/-- The flattened expression of a closed disc carries each subdisc's output letter
to a reader at its assigned front coordinate, by a move with trivial permutation. -/
theorem compressedRoot_frontFeeds (leaf : 𝔻 → Bool)
    (h : PieceHyps Cat ws dimE) (hv : Δ.Valid 𝕂) (hfront : Δ.front 𝕂 = [])
    (hden : PartsDen Cat ws (Δ.term 𝕂)) (hp : PlusPairings Cat ws Δ)
    (he : CExpr.expandVars D.X 𝕎 (𝔽 (Δ.term 𝕂)) = some (E, ps))
    {δ : 𝔻} {p : List Step} (hm : (δ,p) ∈ discPrunedFamily leaf Δ) :
    FrontFeeds 𝕎 (𝐟 (𝔽 (Δ.term 𝕂))) (𝔽 (δ.term 𝕂)) (compressedBase (𝔽 (Δ.term 𝕂)) p 0)
      (frontVarsAt leaf (plusCapV Cat ws hd E.2.2) Δ p) := by
  have hpair := compressedRoot_frontFeedPair Cat ws hd hc tab T code act inp outp passes ρ y hact he hp
  refine frontVarsAt_frontFeeds Cat ws _ leaf _ h hv hfront hden ?_ hpair hm
  rintro ⟨δ',p'⟩ hm' d L Y R a he'
  change δ' = _ at he'
  subst δ'
  obtain ⟨hL, -, hshape⟩ := hp _ hm' d L Y R a rfl
  have hs := (Disc.family_sub 𝕂 Δ hv _ hm').1
  have hs' := compressedSub_flatten (Cat := Cat) (ws := ws) hs
  have hh := compressedCap_feeds Cat ws hd hc tab T code act inp outp passes ρ y hact
    (Z := d) (Lw := L) (Rw := R) (Y := Y) (a := a) (p := p') hs' he hL hshape
  exact hh.1.symm.trans (frontFeed_pair_src_length Cat ws h hv hden hm' _)


end SymPlGH.Paper.Section14Record
