module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapFeedRec

/-!
# The fronts of the pruned family at their positions in the root (Lemma 14.36)

The front of each disc of the pruned family satisfies a given relation at its own position in the compressed root
(`frontVarsAt_frontFeeds`, `frontVarsAt_frontFeeds_of_capKinds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

open SymPlGH.Even.Record

variable {D : PlusData} (Cat : PlusCatalogue D) (ws : WordProgram) (P : ℕ × ℕ → ℕ → Prop)

set_option quotPrecheck false
set_option hygiene false
local notation "𝔻" => Disc Letter (Section14Composite.Piece D)
local notation "𝔹" => Body Letter (Section14Composite.Piece D)
local notation "𝕂" => plusKinds Cat ws
local notation "𝕎" => Cat.plusProgram ws
local notation "𝔽" => flatten Cat ws

variable {dimE : ℕ → ℕ} (leaf : 𝔻 → Bool) (capV : List Step → 𝔻 → List ℕ)

/-- The front of each disc of the pruned family satisfies the specified relation at its own
position in the compressed root (proof of Lemma 14.36). -/
theorem frontVarsAt_frontFeeds (h : PieceHyps Cat ws dimE)
    {Δ : 𝔻} (hv : Δ.Valid 𝕂) (hfront : Δ.front 𝕂 = [])
    (hd : PartsDen Cat ws (Δ.term 𝕂)) (hc : FrontFeedCapLens 𝕂 capV Δ)
    (hp : FrontFeedPair Cat ws P (𝔽 (Δ.term 𝕂)) capV Δ)
    {δ : 𝔻} {p : List Step} (hm : (δ,p) ∈ discPrunedFamily leaf Δ) :
    FrontFeeds 𝕎 P (𝔽 (δ.term 𝕂)) (compressedBase (𝔽 (Δ.term 𝕂)) p 0) (frontVarsAt leaf capV Δ p) := by
  have hlen : dFrontLen List.length Δ = 0 := by rw [dFrontLen_length 𝕂, hfront]; rfl
  have hf : FrontFeeds 𝕎 P (𝔽 (Δ.term 𝕂)) (compressedBase (𝔽 (Δ.term 𝕂)) [] 0) [] := by
    intro i x hi
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    rw [List.length_map, frontFeed_disc_length Cat ws h Δ hv hd, hlen] at hlt
    exact False.elim (Nat.not_lt_zero _ hlt)
  have hrel := frontVarsOf_frontFeeds Cat ws P (𝔽 (Δ.term 𝕂)) leaf capV Δ h hc hp [] [] Δ
    (fun e he => he) (by simp only [compressedSub]) hv hd (by rw [hlen]; exact Nat.zero_le _) hf
  obtain ⟨fr, hlookup, hfeeds⟩ := lookup_of_forall₂ hrel
    (map_fst_frontVarsOf_nil List.length leaf capV [] Δ) (nodup_discPrunedFamily leaf Δ) hm
  unfold frontVarsAt
  rw [hlookup, Option.getD_some]
  exact hfeeds

theorem frontVarsAt_frontFeeds_of_capKinds (h : PieceHyps Cat ws dimE)
    {Δ : 𝔻} (hv : Δ.Valid 𝕂) (hfront : Δ.front 𝕂 = [])
    (hd : PartsDen Cat ws (Δ.term 𝕂))
    {L : PlanarCounting.Statement.ExactFieldPresentation} {RD : RecordDatum L}
    {n : ℕ} {H : Type} [Group H] {TL : LiftedLetters RD n H}
    {S : CouponSignature n} {u v : List (Fin n)} {E : Expr S u v} {r₀ : H}
    {lo : Letter → Fin n} {t : Term Letter (Section14Composite.Piece D)}
    (hc : CapKinds TL E r₀ 𝕂 lo t capV [] Δ)
    (hp : FrontFeedPair Cat ws P (𝔽 (Δ.term 𝕂)) capV Δ)
    {δ : 𝔻} {p : List Step} (hm : (δ,p) ∈ discPrunedFamily leaf Δ) :
    FrontFeeds 𝕎 P (𝔽 (δ.term 𝕂)) (compressedBase (𝔽 (Δ.term 𝕂)) p 0) (frontVarsAt leaf capV Δ p) :=
  frontVarsAt_frontFeeds Cat ws P leaf capV h hv hfront hd (frontFeedCapLens_of_capKinds 𝕂 capV hc) hp hm


end SymPlGH.Paper.Section14Record
