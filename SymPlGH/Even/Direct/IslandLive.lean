module

public import SymPlGH.Even.Direct.IslandNode
public import SymPlGH.Even.Direct.OwnerOccNode

/-!
# The live island owners

Lemmas 14.34 and 14.37. An island owner is
read at the outputs of its occurrences only (`OutputsRead`): its vacuum and its decoders read the empty word, and the
coupons of its island core are tables none of whose outputs starts a strand read by a variable of the text. So every
carried variable of the owner is a start variable (`passCarried_start_outputsRead`): the reader of an output of its
vacuum or of one of its decoders (but the leg); these are distinct (`passCarried_nodup_outputsRead`), read the letters
of their decorated letters (`passCarried_kinds_outputsRead`) and carry the members of their output segments
(`passCarried_members_outputsRead`), and every start variable is one of them (`recipeStart_carried_outputsRead`).

An owner read at the outputs of its occurrences whose output letters are anchored at their entering flags
(`OutsAnchored`) is live with its reads (`live_outputsNode`). The entering flags of the output letters of an island
owner are those of the words of its enlarged COPY (`entFlagsOf_enlargedComb`), so the anchors of `islandOwner_links`
give the live island owners (`live_islandNode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The recipes read at the outputs of their occurrences -/

section Outputs

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ)

variable {NT ws ra}

end Outputs

/-! ## The carried variables of a recipe read at its outputs -/

section Carried

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)

/-- A reader layer on the segments of the empty word carries nothing. -/
theorem carriedAt_empty (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) {a : ℕ} {l : List (ℕ × Bool × Bool × ℕ)}
    {ms : List AccTerm} (base : ℕ) (hs : segDecoWord P l = P.word a) (he : ws.word a = []) (hl : ms.length = l.length) :
    carriedAt P base l ms = [] := by
  rw [← List.length_eq_zero_iff, length_carriedAt, length_letterRefs_segDecoWord P l ms hl.symm,
    length_labelled ws P hws a l hs, he, List.length_nil]

/-- The decorated letters of a segment list read only as many members as its segments. -/
theorem letterRefs_take (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) :
    letterRefs P l ms = letterRefs P l (ms.take l.length) := by
  simp only [letterRefs]
  rw [← zipWith_take_length]

/-- A reader layer reads only as many members as its segments. -/
theorem carriedAt_take (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) :
    carriedAt P base l ms = carriedAt P base l (ms.take l.length) := by
  simp only [carriedAt]
  rw [← letterRefs_take]

/-- **The output layer of a decoder but the leg reads the output letters but the leg.** -/
theorem segDecoWord_dropLast {sz : List (ℕ × Bool × Bool × ℕ)} {sl : ℕ × Bool × Bool × ℕ} {a : ℕ}
    (ht : segDecoWord P (sz ++ [sl]) = P.word a) (hsl : (segDecoWord P [sl]).length = 1) :
    segDecoWord P sz = (P.word a).dropLast := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hsl
  rw [← ht, segDecoWord_append, hx, List.dropLast_concat]

variable (D : DecoReading R)

/-- **The reader variables of a decoder read the letters of their decorated letters** (Lemma 14.34): the input layer
reads the segments of the input word, the output layer those of the output word but the leg. -/
theorem decoder_carried_kinds (hlo : D.lo = X.letterOf) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (k : Fin R.signature.coupons) (r offV : ℕ) (ls sz : List (ℕ × Bool × Bool × ℕ)) (sl : ℕ × Bool × Bool × ℕ)
    (ms mt : List AccTerm) (a₁ a₂ : ℕ) (hs : segDecoWord P ls = P.word a₁)
    (ht : segDecoWord P (sz ++ [sl]) = P.word a₂) (hsl : (segDecoWord P [sl]).length = 1)
    (hin : R.signature.input k = (ws.word a₁).map X.letterOf)
    (hout : R.signature.output k = (ws.word a₂).map X.letterOf)
    (hms : ls.length = ms.length) (hmt : mt.length = sz.length + 1) :
    ∀ e ∈ carriedAt P offV ls ms ++ carriedAt P (offV + (R.signature.input k).length + 1) sz mt, ∃ t',
      (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧ offV ≤ e.2.2 ∧
        (CExpr.varKinds (decoderExpr (S := R.signature) k r))[e.2.2 - offV]? = some (some (D.lo t'.1)) := by
  have hK : CExpr.varKinds (decoderExpr (S := R.signature) k r) =
      (R.signature.input k).map some ++ ([none] ++ ((R.signature.output k).dropLast.map some ++ [])) := rfl
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨t', ht', hl⟩ := carriedAt_refs P D offV ls ms hms e he
    have hlet : (segDecoWord P ls).map (fun t => D.lo t.1) = R.signature.input k := by
      rw [hs, hin, ← hws, List.map_map, hlo]
      rfl
    rw [hlet] at hl
    have hb := (carriedAt_vars P offV ls ms e he).1
    have hi : e.2.2 - offV < (R.signature.input k).length := (List.getElem?_eq_some_iff.mp hl).1
    refine ⟨t', ht', hb, ?_⟩
    rw [hK, List.getElem?_append_left (by simpa using hi), List.getElem?_map, hl]
    rfl
  · rw [carriedAt_take] at he
    have hlen : sz.length = (mt.take sz.length).length := by rw [List.length_take]; omega
    obtain ⟨t', ht', hl⟩ := carriedAt_refs P D _ sz (mt.take sz.length) hlen e he
    have hlet : (segDecoWord P sz).map (fun t => D.lo t.1) = (R.signature.output k).dropLast := by
      rw [segDecoWord_dropLast P ht hsl, hout, List.map_dropLast, ← hws, List.map_map, hlo]
      rfl
    rw [hlet] at hl
    have hb := (carriedAt_vars P _ sz _ e he).1
    refine ⟨t', ht', by omega, ?_⟩
    have hj : e.2.2 - offV = (R.signature.input k).length +
        (1 + (e.2.2 - (offV + (R.signature.input k).length + 1))) := by
      omega
    rw [hK, hj, List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
      List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by
        have := (List.getElem?_eq_some_iff.mp hl).1
        simpa using this), List.getElem?_map, hl]
    rfl

end Carried

/-! ## The readers of a recipe read at the outputs of its occurrences -/

section Readers

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws

/-- **The carried variables of an occurrence of empty input are the readers of its outputs** (at a decoder, but the
leg), counted from one after its offset. -/
theorem passCarried_coupon_emptyIn {l s t offW offV : ℕ} {ms : List AccTerm} {k : Fin R.signature.coupons}
    (hL : NT.listOne l = false) (hk : NT.occOf l (ws.word (ra s)) (ws.word (ra t)) = some k)
    (hs : segDecoWord P (segs (ra s)) = P.word (ra s)) (he : ws.word (ra s) = [])
    (hin : R.signature.input k = (ws.word (ra s)).map X.letterOf) (hl : ms.length = (segs (ra s)).length) :
    passCarried NT ws ra (fun _ => []) segs cw cv P (.coupon l s t) offW offV ms =
      carriedAt P (offV + 1) (match decoderLeg NT ws l (ra t) k with
        | some _ => (segs (ra t)).dropLast
        | none => segs (ra t)) (cv offV) := by
  have hin0 : R.signature.input k = [] := by rw [hin, he]; rfl
  simp only [passCarried, hL, hk, Bool.false_eq_true, ↓reduceIte, carriedAt_empty ws P hws offV hs he hl,
    List.nil_append, hin0, List.length_nil, Nat.add_zero]
  cases decoderLeg NT ws l (ra t) k <;> rfl

omit hws in
/-- An occurrence has a variable. -/
theorem nVars_coupon_pos {l s t : ℕ} {k : Fin R.signature.coupons} (hL : NT.listOne l = false)
    (hk : NT.occOf l (ws.word (ra s)) (ws.word (ra t)) = some k) :
    0 < nVars (recipeC NT ws ra (fun _ => []) (.coupon l s t)) := by
  cases hd : decoderLeg NT ws l (ra t) k with
  | none =>
      rw [show recipeC NT ws ra (fun _ => []) (.coupon l s t) = occExpr k by
        simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]]
      simp [occExpr, nVars, CExpr.varKinds]
  | some r =>
      rw [show recipeC NT ws ra (fun _ => []) (.coupon l s t) = decoderExpr k r by
        simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd], nVars_decoderExpr]
      omega

variable (D : DecoReading R)

end Readers

section Letters

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram) (X : CompressedExpansion R.signature)
  (carries : Fin R.signature.coupons → Bool)

end Letters

/-! ## The entering flags of the output letters -/

section Flags

variable (P : DecoProgram)

variable (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (ra : ℕ → ℕ) (ta : TreeAddrs) (ea : EnlargedAddrs)
  (wsR : WordProgram) (lab : IslandShape → ℕ) (A : ℕ)

end Flags

/-! ## The live owners read at the outputs of their occurrences -/

section Node

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
  (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm)
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
  (rail : Letter → Bool) (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (rr : MacroState → ℕ × Bool → ℕ → ℕ) (rdOf : MacroState → ℕ × Bool → List Bool)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (D : DecoReading R)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

end Node

end SymPlGH.Record.Direct
