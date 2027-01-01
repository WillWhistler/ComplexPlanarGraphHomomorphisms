module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapFeedBase
public import SymPlGH.Paper.Section14PlusExpandAt
public import SymPlGH.Paper.Section14PlusDiscFrontVarsKeys

/-!
# The lengths in the propagation of the front relation (Lemma 14.36)

At the pairings of a family the cap coordinates have the length of the letters paired (`FrontFeedCapLens`), every
entry of a subfamily lies at its prefixed position in the root family (`FrontFeedSub`), and the front lengths of discs
and identities are those of the expansion (`frontFeed_disc_length`, `frontFeed_id_length`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

open SymPlGH.Even.Record

section Lengths

variable {W A : Type} (K : Kinds W A) (capV : List Step → Disc W A → List ℕ)

/-- At the pairings of a family the cap coordinates have the length of the letters paired. -/
def FrontFeedCapLens (Δ : Disc W A) : Prop :=
  ∀ e ∈ Δ.family, ∀ (d : Disc W A) (L Y R : List W) (a : A), e.1 = .pairing d L Y R a →
    (capV e.2 e.1).length = (Y ++ dualStr K Y).length

theorem frontFeedCapLens_of_capKinds {L : PlanarCounting.Statement.ExactFieldPresentation}
    {RD : RecordDatum L} {n : ℕ} {H : Type} [Group H] {TL : LiftedLetters RD n H}
    {S : CouponSignature n} {u v : List (Fin n)} {E : Expr S u v} {r₀ : H}
    {lo : W → Fin n} {t : Term W A} {δ : Disc W A}
    (hc : CapKinds TL E r₀ K lo t capV [] δ) : FrontFeedCapLens K capV δ :=
  fun e he d lw Y R a hx => (hc e he d lw Y R a hx).1

/-- Every entry of the subfamily lies at its prefixed position in the root family. -/
def FrontFeedSub (Δ : Disc W A) (p : List Step) (family : List (Disc W A × List Step)) : Prop :=
  ∀ e ∈ family, (e.1, p ++ e.2) ∈ Δ.family

theorem FrontFeedSub.sub {p : List Step} {Δ : Disc W A} {F G : List (Disc W A × List Step)}
    (h : FrontFeedSub Δ p F) (q : List Step) (hsub : ∀ e ∈ G, (e.1, q ++ e.2) ∈ F) :
    FrontFeedSub Δ (p ++ q) G := by
  intro e he
  rw [List.append_assoc]
  exact h _ (hsub e he)

theorem FrontFeedSub.head {p : List Step} {Δ δ : Disc W A} (h : FrontFeedSub Δ p δ.family) :
    (δ, p) ∈ Δ.family := by
  have h0 : (δ, []) ∈ δ.family := by
    cases δ with
    | «local» q l b => cases l <;> simp [Disc.family]
    | _ => simp [Disc.family]
  simpa only [List.append_nil] using h _ h0

theorem frontFeed_pairLength {Δ : Disc W A} (hc : FrontFeedCapLens K capV Δ)
    {p : List Step} {d : Disc W A} {L Y R : List W} {a : A} {fr : List ℕ}
    (hm : (.pairing d L Y R a, p) ∈ Δ.family) (hv : Disc.Valid K (.pairing d L Y R a))
    (hl : fr.length = (Disc.front K (.pairing d L Y R a)).length) :
    dFrontLen List.length d ≤ (pairFront L.length fr (capV p (.pairing d L Y R a))).length := by
  have h := hc _ hm d L Y R a rfl
  rw [dFrontLen_length K, hv.2.1]
  simp only [Disc.front, List.length_append] at hl
  simp only [pairFront, List.length_append, List.length_take, List.length_drop, h]
  omega

end Lengths

variable {D : PlusData} (Cat : PlusCatalogue D) (ws : WordProgram) (P : ℕ × ℕ → ℕ → Prop)

set_option quotPrecheck false
set_option hygiene false
local notation "𝔻" => Disc Letter (Section14Composite.Piece D)
local notation "𝔹" => Body Letter (Section14Composite.Piece D)
local notation "𝕂" => plusKinds Cat ws
local notation "𝕎" => Cat.plusProgram ws
local notation "𝔽" => flatten Cat ws

variable {dimE : ℕ → ℕ}

theorem frontFeed_disc_length (h : PieceHyps Cat ws dimE) (δ : 𝔻)
    (hv : δ.Valid 𝕂) (hd : PartsDen Cat ws (δ.term 𝕂)) (o : ℕ) :
    (runTgt 𝕎 (𝔽 (δ.term 𝕂)) o).length = dFrontLen List.length δ := by
  have ht : CExpr.Typed D.X 𝕎 (𝔽 (δ.term 𝕂)) (δ.port.map D.X.letterOf) ((δ.front 𝕂).map D.X.letterOf) :=
    expandVars_at_disc h hd hv
  rw [(typed_lengths _ o ht).2, List.length_map, dFrontLen_length 𝕂]

theorem frontFeed_id_length (h : PieceHyps Cat ws dimE) (w : Word)
    (hd : PartsDen Cat ws (.ident w)) (o : ℕ) :
    (runTgt 𝕎 (𝔽 (.ident w)) o).length = w.length := by
  have ht : CExpr.Typed D.X 𝕎 (𝔽 (.ident w)) (w.map D.X.letterOf) (w.map D.X.letterOf) :=
    expandVars_at_parts h hd (by trivial) rfl rfl
  rw [(typed_lengths _ o ht).2, List.length_map]


end SymPlGH.Paper.Section14Record
