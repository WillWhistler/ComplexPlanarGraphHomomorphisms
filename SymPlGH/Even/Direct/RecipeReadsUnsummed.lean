module

public import SymPlGH.Even.Direct.RecipeRunFlow
public import SymPlGH.Even.Direct.RouteCore.RouteCoreSummed
public import SymPlGH.Even.Direct.OwnerStartReaders

/-!
# The legs and the caps of a compiled recipe

Lemmas 14.36 and 14.37 (the decoder read at its output beside the strand on its
leg).

The clause of the decoders of `CExpr.ReadsUnsummed` (`CExpr.LegsSummed`): the leg of every decoder, the identity beside
the selection of the outputs of its occurrence but the last, passes summed letters. In a compiled recipe the only
composite of an occurrence with a selection beside an identity is the expression of a decoder (`decoderExpr`): the
coupons of a recipe and its compiled caps are no bare occurrence (`couponExpr_ne_occ`, `cutCap_ne_occ`), the readers of
the fresh pieces of a table compose identities with readers, and an occurrence is read between two selections
(`legsSummed_couponExpr`). So a compiled recipe has summed legs when the leg of each of its decoders does
(`legsSummed_recipeC`).

The clause of the caps of `CExpr.ReadsUnsummed` (`CExpr.CapsUnsummed`): a cap whose expansion reads slots reads no
summed letter. The caps of a compiled recipe are the caps of the words of its cap addresses, after the read layers of
their cuts (`cutCap`), and its coupons hold no cap (`capsUnsummed_recipeC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (sm : Fin R.letters → Bool)

/-- **The legs of the decoders of a compressed expression pass summed letters** (Lemmas 14.36 and 14.37): at every
composite of an occurrence with a selection beside an identity, the word of the identity is of summed letters. -/
def CExpr.LegsSummed : CExpr R.signature → Prop
  | .comp f g => CExpr.LegsSummed f ∧ CExpr.LegsSummed g ∧
      ∀ k ls w, f = .occ k → g = .tensor (.select ls) (.identity w) →
        ∀ a ∈ (portWordAt ws w).map X.letterOf, sm a = true
  | .tensor f g => CExpr.LegsSummed f ∧ CExpr.LegsSummed g
  | _ => True

/-- **A reader of a fresh piece has summed legs**: it composes an identity with a reader. -/
theorem legsSummed_freshPiece (rl : Letter → Fin R.letters) (fresh : Bool) (c : ℕ) :
    CExpr.LegsSummed X ws sm (freshPiece rl ws fresh c) := by
  unfold freshPiece
  split
  · exact ⟨trivial, trivial, fun k _ _ h => by cases h⟩
  · trivial

/-- **Expressions side by side have summed legs** when each has. -/
theorem legsSummed_tensorList : ∀ (cs : List (CExpr R.signature)) {c : CExpr R.signature},
    (∀ d ∈ cs, CExpr.LegsSummed X ws sm d) → tensorList cs = some c → CExpr.LegsSummed X ws sm c
  | [], _, _, h => by simp [tensorList] at h
  | [d], _, hd, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hd d List.mem_cons_self
  | d :: d' :: ds, _, hd, h => by
      simp only [tensorList, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      exact ⟨hd d List.mem_cons_self,
        legsSummed_tensorList (d' :: ds) (fun e he => hd e (List.mem_cons_of_mem _ he)) hc'⟩

/-- **The readers of the fresh pieces of a table are no occurrence.** -/
theorem freshReads_ne_occ (rl : Letter → Fin R.letters) (flags : List Bool) (pieces : List ℕ)
    {c : CExpr R.signature} (h : tensorList (List.zipWith (freshPiece rl ws) flags pieces) = some c) :
    ∀ k, c ≠ .occ k := by
  refine tensorList_ne_occ _ (fun d hd k => ?_) c h
  obtain ⟨b, q, rfl⟩ := exists_of_mem_zipWith hd
  unfold freshPiece
  split <;> exact fun e => by cases e

/-- **A coupon of a recipe is no bare occurrence**: a table, possibly read, an occurrence between two selections, a
decoder, or an identity. -/
theorem couponExpr_ne_occ (NT : NodeTables R.signature) (l s t : ℕ) (k : Fin R.signature.coupons) :
    couponExpr NT ws l s t ≠ .occ k := by
  unfold couponExpr
  split
  · split
    · exact fun e => by cases e
    · unfold tableExpr
      split <;> exact fun e => by cases e
  · split
    · split
      · exact fun e => by cases e
      · exact fun e => by cases e
    · exact fun e => by cases e

/-- **A compiled cap is no occurrence.** -/
theorem cutCap_ne_occ (letter : ℕ × Bool → Fin R.letters) (A : ℕ) :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (k : Fin R.signature.coupons), cutCap (S := R.signature) letter A ts ≠ .occ k
  | [], _ => fun e => by cases e
  | _ :: _, _ => fun e => by cases e

/-- **A compiled cap has summed legs**: read layers of its cuts, then the cap. -/
theorem legsSummed_cutCap (letter : ℕ × Bool → Fin R.letters) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), CExpr.LegsSummed X ws sm (cutCap (S := R.signature) letter A ts)
  | [] => trivial
  | t :: ts => ⟨⟨trivial, ⟨trivial, ⟨trivial, trivial, fun k _ _ h => by cases h⟩, trivial⟩⟩,
      legsSummed_cutCap letter A ts, fun k _ _ h => by cases h⟩

/-- **A coupon of a recipe has summed legs** when the leg of its decoder does: a table of list `1` composes the readers
of its pieces and of its fresh outputs with the table, an occurrence is read between two selections, and a decoder
composes its occurrence with the selection beside the identity of its leg. -/
theorem legsSummed_couponExpr (NT : NodeTables R.signature) (l s t : ℕ)
    (hleg : NT.listOne l = false → ∀ k r, NT.occOf l (ws.word s) (ws.word t) = some k →
      decoderLeg NT ws l t k = some r → ∀ a ∈ (portWordAt ws (r, false)).map X.letterOf, sm a = true) :
    CExpr.LegsSummed X ws sm (couponExpr NT ws l s t) := by
  have htable : CExpr.LegsSummed X ws sm (tableExpr NT ws l s t) := by
    unfold tableExpr
    split
    · rename_i r hr
      unfold freshReadOf at hr
      split at hr
      · exact ⟨trivial, legsSummed_tensorList X ws sm _ (fun d hd => by
          obtain ⟨b, q, rfl⟩ := exists_of_mem_zipWith hd
          exact legsSummed_freshPiece X ws sm _ _ _) hr, fun k _ _ h => by cases h⟩
      · cases hr
    · trivial
  unfold couponExpr
  split
  · split
    · rename_i ri hri
      have hri' := hri
      unfold inReadOf at hri'
      split at hri'
      · cases hri'
      · split at hri'
        · exact ⟨legsSummed_tensorList X ws sm _ (fun d hd => by
              obtain ⟨b, q, rfl⟩ := exists_of_mem_zipWith hd
              exact legsSummed_freshPiece X ws sm _ _ _) hri', htable,
            fun k _ _ h => absurd h (freshReads_ne_occ ws _ _ _ hri' k)⟩
        · cases hri'
    · exact htable
  · rename_i h1
    split
    · rename_i k hk
      split
      · rename_i r hr
        refine ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩, fun k' ls w e1 e2 => ?_⟩, fun k' _ _ h => by cases h⟩
        cases e1
        cases e2
        exact hleg (Bool.eq_false_iff.mpr h1) k r hk hr
      · exact ⟨trivial, ⟨trivial, trivial, fun k' _ _ _ h => by cases h⟩, fun k' _ _ h => by cases h⟩
    · trivial

/-- **A translated recipe has summed legs** when its coupons and its compiled caps have: no coupon and no cap is a bare
occurrence, so the composites of the recipe hold the clause of the decoders trivially. -/
theorem legsSummed_translateRecipeCut (ra : ℕ → ℕ) (couponOf : ℕ → ℕ → ℕ → CExpr R.signature)
    (capOf : ℕ → CExpr R.signature) (hnot : ∀ l s t k, couponOf l s t ≠ .occ k) (hcapNot : ∀ w k, capOf w ≠ .occ k) :
    ∀ r : Recipe, (∀ c ∈ recipeTriples r, CExpr.LegsSummed X ws sm (couponOf c.1 (ra c.2.1) (ra c.2.2))) →
      (∀ w ∈ Expr.capAddrs r, CExpr.LegsSummed X ws sm (capOf w)) →
      CExpr.LegsSummed X ws sm (translateRecipeCut ra couponOf capOf r)
  | .coupon l s t, hc, _ => hc (l, s, t) List.mem_cons_self
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap w, _, hw => hw w List.mem_cons_self
  | .comp f g, hc, hw => by
      refine ⟨legsSummed_translateRecipeCut ra couponOf capOf hnot hcapNot f
          (fun c h => hc c (List.mem_append_left _ h)) (fun w h => hw w (List.mem_append_left _ h)),
        legsSummed_translateRecipeCut ra couponOf capOf hnot hcapNot g
          (fun c h => hc c (List.mem_append_right _ h)) (fun w h => hw w (List.mem_append_right _ h)),
        fun k _ _ hf _ => ?_⟩
      exfalso
      cases f with
      | coupon l s t => exact hnot l (ra s) (ra t) k hf
      | identity _ => cases hf
      | cup _ => cases hf
      | cap w => exact hcapNot w k hf
      | comp _ _ => cases hf
      | tensor _ _ => cases hf
  | .tensor f g, hc, hw =>
      ⟨legsSummed_translateRecipeCut ra couponOf capOf hnot hcapNot f (fun c h => hc c (List.mem_append_left _ h))
          (fun w h => hw w (List.mem_append_left _ h)),
        legsSummed_translateRecipeCut ra couponOf capOf hnot hcapNot g (fun c h => hc c (List.mem_append_right _ h))
          (fun w h => hw w (List.mem_append_right _ h))⟩

/-- **A compiled recipe has summed legs** (Lemmas 14.36 and 14.37) when the leg of each of its decoders passes summed
letters. -/
theorem legsSummed_recipeC (NT : NodeTables R.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (r : Recipe)
    (hleg : ∀ c ∈ recipeTriples r, NT.listOne c.1 = false → ∀ k b,
      NT.occOf c.1 (ws.word (ra c.2.1)) (ws.word (ra c.2.2)) = some k → decoderLeg NT ws c.1 (ra c.2.2) k = some b →
        ∀ a ∈ (portWordAt ws (b, false)).map X.letterOf, sm a = true) :
    CExpr.LegsSummed X ws sm (recipeC NT ws ra cutsAt r) :=
  legsSummed_translateRecipeCut X ws sm ra (couponExpr NT ws) _ (fun l s t k => couponExpr_ne_occ ws NT l s t k)
    (fun _ k => cutCap_ne_occ _ _ _ k) r
    (fun c hc => legsSummed_couponExpr X ws sm NT c.1 _ _ (hleg c hc))
    (fun _ _ => legsSummed_cutCap X ws sm _ _ _)

/-- **The caps reading slots of a compressed expression read no summed letter** (Lemmas 14.36 and 14.37): the clause of
the caps of `CExpr.ReadsUnsummed`. -/
def CExpr.CapsUnsummed : CExpr R.signature → Prop
  | .cap q => ∀ e, X.cap (portWordAt ws q) = some e → readSlots e ≠ [] →
      ∀ a ∈ (WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf, sm a = false
  | .comp f g => CExpr.CapsUnsummed f ∧ CExpr.CapsUnsummed g
  | .tensor f g => CExpr.CapsUnsummed f ∧ CExpr.CapsUnsummed g
  | _ => True

/-- **Expressions side by side read no summed letter at their caps** when each reads none. -/
theorem capsUnsummed_tensorList : ∀ (cs : List (CExpr R.signature)) {c : CExpr R.signature},
    (∀ d ∈ cs, CExpr.CapsUnsummed X ws sm d) → tensorList cs = some c → CExpr.CapsUnsummed X ws sm c
  | [], _, _, h => by simp [tensorList] at h
  | [d], _, hd, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hd d List.mem_cons_self
  | d :: d' :: ds, _, hd, h => by
      simp only [tensorList, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      exact ⟨hd d List.mem_cons_self,
        capsUnsummed_tensorList (d' :: ds) (fun e he => hd e (List.mem_cons_of_mem _ he)) hc'⟩

/-- A fresh piece has its caps unsummed. -/
theorem capsUnsummed_freshPiece (rl : Letter → Fin R.letters) (fresh : Bool) (c : ℕ) :
    CExpr.CapsUnsummed X ws sm (freshPiece rl ws fresh c) := by
  unfold freshPiece
  split
  · exact ⟨trivial, trivial⟩
  · trivial

/-- **A coupon of a recipe holds no cap.** -/
theorem capsUnsummed_couponExpr (NT : NodeTables R.signature) (l s t : ℕ) :
    CExpr.CapsUnsummed X ws sm (couponExpr NT ws l s t) := by
  have hfresh : ∀ {r : CExpr R.signature} (flags : List Bool) (pieces : List ℕ),
      tensorList (List.zipWith (freshPiece NT.readLetter ws) flags pieces) = some r → CExpr.CapsUnsummed X ws sm r :=
    fun flags pieces h => capsUnsummed_tensorList X ws sm _ (fun d hd => by
      obtain ⟨b, q, rfl⟩ := exists_of_mem_zipWith hd
      exact capsUnsummed_freshPiece X ws sm _ _ _) h
  have htable : CExpr.CapsUnsummed X ws sm (tableExpr NT ws l s t) := by
    unfold tableExpr
    split
    · rename_i r hr
      unfold freshReadOf at hr
      split at hr
      · exact ⟨trivial, hfresh _ _ hr⟩
      · cases hr
    · trivial
  unfold couponExpr
  split
  · split
    · rename_i ri hri
      unfold inReadOf at hri
      split at hri
      · cases hri
      · split at hri
        · exact ⟨hfresh _ _ hri, htable⟩
        · cases hri
    · exact htable
  · split
    · split
      · exact ⟨trivial, trivial, trivial, trivial⟩
      · exact ⟨trivial, trivial, trivial⟩
    · trivial

/-- **A compiled cap holds the cap of its word only**: its read layers hold none. -/
theorem capsUnsummed_cutCap (letter : ℕ × Bool → Fin R.letters) (A : ℕ)
    (hcap : CExpr.CapsUnsummed X ws sm (.cap (A, false))) :
    ∀ ts : List (ℕ × ℕ × ℕ), CExpr.CapsUnsummed X ws sm (cutCap (S := R.signature) letter A ts)
  | [] => hcap
  | _ :: ts => ⟨⟨trivial, ⟨trivial, ⟨trivial, trivial⟩, trivial⟩⟩, capsUnsummed_cutCap letter A hcap ts⟩

/-- **The caps of a compiled recipe read no summed letter** (Lemmas 14.36 and 14.37) when the caps reading slots at its
cap addresses read none. -/
theorem capsUnsummed_recipeC (NT : NodeTables R.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) :
    ∀ r : Recipe, (∀ w ∈ Expr.capAddrs r, CExpr.CapsUnsummed X ws sm (.cap (ra w, false))) →
      CExpr.CapsUnsummed X ws sm (recipeC NT ws ra cutsAt r)
  | .coupon l s t, _ => capsUnsummed_couponExpr X ws sm NT l (ra s) (ra t)
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap w, hw => capsUnsummed_cutCap X ws sm _ _ (hw w List.mem_cons_self) _
  | .comp f g, hw =>
      ⟨capsUnsummed_recipeC NT ra cutsAt f fun w h => hw w (List.mem_append_left _ h),
        capsUnsummed_recipeC NT ra cutsAt g fun w h => hw w (List.mem_append_right _ h)⟩
  | .tensor f g, hw =>
      ⟨capsUnsummed_recipeC NT ra cutsAt f fun w h => hw w (List.mem_append_left _ h),
        capsUnsummed_recipeC NT ra cutsAt g fun w h => hw w (List.mem_append_right _ h)⟩

/-! ## Examples -/

/-- A decoder whose leg reads the empty word has summed legs. -/
example (k : Fin R.signature.coupons) (w : ℕ × Bool) (hw : portWordAt ws w = []) :
    CExpr.LegsSummed X ws sm (.comp (.occ k) (.tensor (.select []) (.identity w))) := by
  refine ⟨trivial, ⟨trivial, trivial⟩, fun _ _ _ _ hg a ha => ?_⟩
  cases hg
  simp [hw] at ha

/-- An identity beside a cup reads no summed letter at its caps. -/
example (w : ℕ × Bool) : CExpr.CapsUnsummed X ws sm (.tensor (.identity w) (.cup w)) := ⟨trivial, trivial⟩

end SymPlGH.Record.Direct
