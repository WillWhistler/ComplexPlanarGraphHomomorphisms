module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgeWalk
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeReads
public import SymPlGH.Paper.Section14RecordPlusWords
public import SymPlGH.Paper.Section14RecordPlusPorts

/-!
# The sites of the public and the private expressions, and the fixed tensors (Lemma 14.37)

The sites of the comparison of the public and the private expression (`siteFrom`) are the sites of the pair
(`pairSites`) with the special pairs the island cores (`IsSpecialT`) and the special sites `chainOrIsland`: at a pair
whose private expression is one reader layer, the sites of the chain of legs of the public expression (`chainSrc`: a
public variable at every reader or selection, an added position at every other leg); elsewhere the island sites.

A fixed tensor with its legs (`wrapOcc`) and its evaluation, its coupon read at all outputs by one reader layer, are
a good pair (`pairGood_fixed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-- A leg carrying a variable: a reader or a selection. -/
def isReadLeg : CExpr S → Bool
  | .read _ => true
  | .select _ => true
  | _ => false

/-- **The private sources of a chain of legs read by one reader layer.** -/
def chainSrc : CExpr S → List (Option ℕ)
  | .tensor l rest => if isReadLeg l then some 0 :: shiftSrc 1 (chainSrc rest) else none :: chainSrc rest
  | _ => []

/-- No forced value on a chain of legs. -/
def chainForced : CExpr S → List (Option (Fin d))
  | .tensor l rest => if isReadLeg l then none :: chainForced rest else chainForced rest
  | _ => []

/-- **The special sites**: the chain sites where the private expression is one reader layer, the island sites `isl`
elsewhere. -/
def chainOrIsland (isl : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d))) (c c' : CExpr S) :
    List (Option ℕ) × List (Option (Fin d)) :=
  match c' with
  | .select _ => (chainSrc c, chainForced c)
  | _ => isl c c'

/-- **The sites of the comparison of a public and a private expression**: the sites of the pair, the island cores
special, with the chain sites at reader layers and the island sites `isl` at the island cores. -/
def siteFrom (X : CompressedExpansion S) (ws : WordProgram) (L : ℕ → Prop)
    (isl : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d))) (c c' : CExpr S) :
    List (Option ℕ) × List (Option (Fin d)) :=
  pairSites X ws (fun a b => ∃ l s t e, b = .comp (.table l s t) e ∧ ¬ L l) (chainOrIsland isl) c c'

theorem chainSrc_legChain (lg : ℕ → Letter → CExpr S) (c₀ : CExpr S) (hc₀ : ∀ f g, c₀ ≠ .tensor f g) :
    ∀ (o : ℕ) (w : Word), chainSrc (legChain lg c₀ o w) = srcChain (fun o a => isReadLeg (lg o a)) o w
  | o, [] => by
      cases c₀ <;> first | rfl | exact absurd rfl (hc₀ _ _)
  | o, a :: rest => by
      simp only [legChain, chainSrc, srcChain, chainSrc_legChain lg c₀ hc₀ (o + 1) rest]

theorem chainForced_legChain (lg : ℕ → Letter → CExpr S) (c₀ : CExpr S) (hc₀ : ∀ f g, c₀ ≠ .tensor f g) :
    ∀ (o : ℕ) (w : Word), chainForced (d := d) (legChain lg c₀ o w) =
      forcedChain (fun o a => isReadLeg (lg o a)) o w
  | o, [] => by
      cases c₀ <;> first | rfl | exact absurd rfl (hc₀ _ _)
  | o, a :: rest => by
      simp only [legChain, chainForced, forcedChain, chainForced_legChain lg c₀ hc₀ (o + 1) rest]

section Fixed

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem readsAt_eq_legChain (lg : ℕ → Letter → CExpr P.R.signature) :
    ∀ (o : ℕ) (w : Word), Cat.readsAt ws lg o w = legChain lg (.identity (Cat.emptyAddr ws, false)) o w
  | _, [] => rfl
  | o, a :: rest => by
      simp only [PlusCatalogue.readsAt, legChain, readsAt_eq_legChain lg (o + 1) rest]

theorem tablesIn_stdLegS (L : ℕ → Prop) (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    (Cat.stdLegS ws sel starts i j o a).TablesIn L := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split_ifs <;> trivial

theorem tablesIn_readsAt (L : ℕ → Prop) (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, (lg o a).TablesIn L) :
    ∀ (o : ℕ) (w : Word), (Cat.readsAt ws lg o w).TablesIn L
  | _, [] => trivial
  | o, a :: rest => ⟨hlg o a, tablesIn_readsAt L lg hlg (o + 1) rest⟩

theorem expandVars_identity_of_word {X : CompressedExpansion P.R.signature} {W : WordProgram} {w : ℕ × Bool}
    {V : Word} (h : portWordAt W w = V) :
    CExpr.expandVars X W (.identity w) = some (⟨V.map X.letterOf, V.map X.letterOf, Expr.id (V.map X.letterOf)⟩, []) := by
  subst h
  rfl

theorem legExp_stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) (ha : a ∈ Cat.letters) :
    LegExp P.X (Cat.plusProgram ws) (Cat.stdLegS ws sel starts i j o a) (P.X.letterOf a)
      (isReadLeg (Cat.stdLegS ws sel starts i j o a)) := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split_ifs
  · exact Or.inl ⟨rfl, Or.inr rfl⟩
  · exact Or.inl ⟨rfl, Or.inl rfl⟩
  · refine Or.inr ⟨rfl, ?_⟩
    exact expandVars_identity_of_word (W := Cat.plusProgram ws) (w := (Cat.leafAddr ws a, false)) (V := [a])
      (by simp [portWordAt, Cat.word_leafAddr ws a ha])

variable (L : ℕ → Prop) (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin P.labels)))
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H]
  (A : RegAlgebra Λ P.L.K) (dim : Fin P.R.letters → ℕ) (σ : Fin P.R.letters → H)
  (Pp : H → ∀ a, RefPassage Λ (Fin (dim a)) P.L.K)
  (mat : ∀ k, Matrix (WordIdx dim (P.R.signature.output k)) (WordIdx dim (P.R.signature.input k)) P.L.K)
  (Pi : H → P.lists → Matrix (Λ × Λ) (Λ × Λ) P.L.K)
  (Θ : H → ∀ a, Fin (P.readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) P.L.K)
  (tbl : ℕ → (u v : Word) → Option (OExpr P.R.signature (u.map P.X.letterOf) (v.map P.X.letterOf)))
  (more : WordProgram)

/-- The good pairs of the comparison at the public program of a record program and an extension of it. -/
abbrev SiteGood (c c' : CExpr P.R.signature) : Prop :=
  PairGood A dim σ Pp mat Pi P.readers Θ P.code P.readers_le P.X { P.X with table := tbl } (Cat.plusProgram ws)
    (Cat.plusProgram ws ++ more) (fun a b => ∃ l s t e, b = .comp (.table l s t) e ∧ ¬ L l) (chainOrIsland isl) c c'

theorem siteGood_refl (ht : ∀ l, L l → tbl l = P.X.table l) {c : CExpr P.R.signature}
    (hpb : Cat.PB ws c) (hT : c.TablesIn L) :
    SiteGood Cat ws L isl A dim σ Pp mat Pi Θ tbl more c c := by
  refine PairGood.refl A dim σ Pp mat Pi P.readers Θ P.code P.readers_le P.X { P.X with table := tbl }
    (Cat.plusProgram ws) (Cat.plusProgram ws ++ more) _ _ ?_
  rw [expandVars_append _ _ more _ hpb]
  exact expandVars_withTable tbl L ht _ hT

/-- **A fixed tensor with its legs and its evaluation are a good pair.** -/
theorem siteGood_fixed (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (ht : ∀ l, L l → tbl l = P.X.table l) (sel starts : ℕ → ℕ → ℕ → Bool) (i : ℕ)
    (k : Fin P.R.signature.coupons) (U V : Word) (hV : ∀ a ∈ V, a ∈ Cat.letters) :
    SiteGood Cat ws L isl A dim σ Pp mat Pi Θ tbl more
      (Cat.wrapOcc ws (Cat.stdLegS ws sel starts i 0) k U V)
      (.comp (Cat.readsAt ws (Cat.stdLegS ws sel starts i 0) 0 U)
        (.comp (.occ k) (.select (V.map P.X.letterOf)))) := by
  have hlg := Cat.pb_stdLegS (ws := ws) sel starts i 0
  have hTl := tablesIn_stdLegS Cat ws L sel starts i 0
  have hns : ∀ {a b a' b' : CExpr P.R.signature}, (∀ l s t, a' ≠ .table l s t) →
      ¬ (fun a b => ∃ l s t e, b = CExpr.comp (.table l s t) e ∧ ¬ L l) (CExpr.comp a b) (CExpr.comp a' b') := by
    rintro a b a' b' h ⟨l, s, t, e, he, -⟩
    injection he with h₁ _
    exact h l s t h₁
  have hout : SiteGood Cat ws L isl A dim σ Pp mat Pi Θ tbl more (Cat.readsAt ws (Cat.stdLegS ws sel starts i 0) U.length V)
      (.select (V.map P.X.letterOf)) := ?_
  · refine PairGood.comp A dim σ Pp mat Pi P.readers Θ P.code P.readers_le P.X { P.X with table := tbl }
      (Cat.plusProgram ws) (Cat.plusProgram ws ++ more) _ _
      (siteGood_refl Cat ws L isl A dim σ Pp mat Pi Θ tbl more ht (Cat.pb_readsAt _ hlg 0 U)
        (tablesIn_readsAt Cat ws L _ (fun o a => hTl o a) 0 U)) ?_ ?_
    · refine PairGood.comp A dim σ Pp mat Pi P.readers Θ P.code P.readers_le P.X { P.X with table := tbl }
        (Cat.plusProgram ws) (Cat.plusProgram ws ++ more) _ _
        (siteGood_refl Cat ws L isl A dim σ Pp mat Pi Θ tbl more ht trivial trivial) hout ?_
      rintro ⟨l, s, t, e, he, -⟩
      cases he
    · rintro ⟨l, s, t, e, he, -⟩
      injection he with h₁ _
      cases U <;> simp [PlusCatalogue.readsAt] at h₁
  -- the outputs: the chain of legs against one reader layer
  have hchain : MatchAt A dim σ Pp mat Pi P.readers Θ P.code P.readers_le P.X { P.X with table := tbl }
      (Cat.plusProgram ws) (Cat.plusProgram ws ++ more) (Cat.readsAt ws (Cat.stdLegS ws sel starts i 0) U.length V)
      (.select (V.map P.X.letterOf)) (chainSrc (Cat.readsAt ws (Cat.stdLegS ws sel starts i 0) U.length V))
      (chainForced (Cat.readsAt ws (Cat.stdLegS ws sel starts i 0) U.length V)) := by
    rw [readsAt_eq_legChain, chainSrc_legChain _ _ (fun _ _ h => by cases h),
      chainForced_legChain _ _ (fun _ _ h => by cases h)]
    exact matchAt_legChain A dim σ Pp mat Pi P.readers Θ P.code P.readers_le P.X { P.X with table := tbl }
      (Cat.plusProgram ws) (Cat.plusProgram ws ++ more) complete readers_complete (Cat.stdLegS ws sel starts i 0)
      (fun o a => isReadLeg (Cat.stdLegS ws sel starts i 0 o a)) (.identity (Cat.emptyAddr ws, false))
      (expandVars_identity_of_word (W := Cat.plusProgram ws) (w := (Cat.emptyAddr ws, false)) (V := [])
        (by simp [portWordAt, Cat.word_emptyAddr ws])) U.length V
      (fun o a ha => legExp_stdLegS Cat ws sel starts i 0 o a (hV a ha))
  unfold PairGood
  rw [if_neg (by cases V <;> simp [PlusCatalogue.readsAt]), if_neg (by rintro ⟨l, s, t, e, he, -⟩; cases he)]
  cases V with
  | nil => exact hchain
  | cons a rest => exact hchain

end Fixed

end SymPlGH.Paper.Section14Record
