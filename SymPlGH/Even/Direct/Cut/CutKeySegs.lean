module

public import SymPlGH.Even.Direct.Cut.CutPortReads
public import SymPlGH.Even.Direct.Replay.ReplayOracleStripBase
public import SymPlGH.Even.Direct.Cut.CutGraphEnds

/-!
# The segments read at the keys and at the inputs

See Lemmas 14.34 and 14.37. The values on a whole ribbon, or on an interval on either side of a crossing, are read
by the same operations with the port prefixes applied there, and prefix counts and selection by retained index descend
one path. At an origin of a key of the tracking elimination the segments are those of the word node of an owner
(`passReadSegs`) or the runs of the ports (`portOriginSegs`); they read the letters of the origin off the summed letters
(`originSegs`, `originSegs_spec`). At an input of a transport the segment is the run of the source word (`inputSegOf`,
`inputSegOf_spec`). The keys of the segments of an owner lie in the range of its word nodes (`passReadSegs_keys`), and
at an island strip the segments are the run of the far word and the same run reversed and dualized
(`stripAt_passReadSegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-- A key past all keys of a list has no value. -/
theorem lookup_none_of_keys {β : Type} {ts : List (ℕ × β)} {n j : ℕ} (h : ∀ t ∈ ts, t.1 < n) (hj : n ≤ j) :
    ts.lookup j = none := by
  simp only [List.lookup_eq_none_iff, bne_iff_ne, ne_eq]
  intro t ht e
  have := h t ht
  omega

/-- **Lists related entry by entry with equal keys have the related values at every key.** -/
theorem lookup_forall₂ {β γ : Type} {Rel : ℕ × β → ℕ × γ → Prop} (hfst : ∀ a b, Rel a b → a.1 = b.1) :
    ∀ {l₁ : List (ℕ × β)} {l₂ : List (ℕ × γ)}, List.Forall₂ Rel l₁ l₂ → ∀ k,
      (l₁.lookup k = none ∧ l₂.lookup k = none) ∨
        ∃ x y, l₁.lookup k = some x ∧ l₂.lookup k = some y ∧ Rel (k, x) (k, y)
  | _, _, .nil, _ => Or.inl ⟨rfl, rfl⟩
  | a :: l₁, b :: l₂, .cons hab h, k => by
      have hk := hfst a b hab
      by_cases hka : k = a.1
      · subst hka
        have hb : (a.1 == b.1) = true := by rw [hk]; exact beq_self_eq_true _
        right
        refine ⟨a.2, b.2, by simp [List.lookup], by simp [List.lookup, hb], ?_⟩
        rw [show (a.1, b.2) = b by rw [hk]]
        exact hab
      · have ha : (k == a.1) = false := beq_false_of_ne hka
        have hb : (k == b.1) = false := beq_false_of_ne (by rw [← hk]; exact hka)
        simp only [List.lookup, ha, hb]
        exact lookup_forall₂ hfst h k

section Owner

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {NT : NodeTables R.signature} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState} {vi : ℕ} {r : Recipe}

/-- The entries of the segments of a coupon are at the key of its table, after the readers of its read inputs, at a
table of list `1`. -/
theorem passReadSegs_coupon {l s t offW : ℕ} {e : ℕ × List (ReadSeg R)}
    (he : e ∈ passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r (.coupon l s t) offW) :
    NT.listOne l = true ∧ e.1 = offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) := by
  unfold passReadSegs at he
  split_ifs at he with hL ht
  · simp only [List.mem_singleton] at he
    exact ⟨hL, by rw [he]⟩
  · refine ⟨hL, ?_⟩
    split at he
    · simp only [List.mem_singleton] at he
      rw [he]
    · simp only [List.mem_singleton] at he
      rw [he]
    · obtain ⟨x, -, rfl⟩ := Option.mem_map.mp (Option.mem_toList.mp he)
      rfl
  · simp at he

/-- **The keys of the segments of an owner recipe lie in the range of its word nodes.** -/
theorem passReadSegs_keys : ∀ (r' : Recipe) (offW : ℕ),
    ∀ e ∈ passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r r' offW,
      offW ≤ e.1 ∧ e.1 < offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r')
  | .coupon l s t, offW, e, he => by
      obtain ⟨hL, hk⟩ := passReadSegs_coupon he
      have hn := one_le_wordCount_tableExpr (NT := NT) (ws := Dd.words p) (l := l) (s := Dd.raOf p s)
        (t := Dd.raOf p t)
      have hw : wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (.coupon l s t)) =
          inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) +
            wordCount (tableExpr NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)) :=
        wordCount_couponExpr_listOne hL
      omega
  | .identity _, _, e, he => by simp [passReadSegs] at he
  | .cup _, offW, e, he => by
      simp only [passReadSegs, List.mem_singleton] at he
      subst he
      simp [recipeC, translateRecipeCut, wordCount]
  | .cap w, offW, e, he => by
      simp only [passReadSegs] at he
      split_ifs at he
      · simp at he
      · simp only [List.mem_singleton] at he
        subst he
        simp only [recipeC, translateRecipeCut, wordCount_cutCap, List.length_map]
        omega
  | .comp f g, offW, e, he => by
      simp only [passReadSegs, List.mem_append] at he
      have wc : wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (.comp f g)) =
          wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) +
            wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) g) := rfl
      rw [wc]
      rcases he with he | he
      · have := passReadSegs_keys f offW e he; omega
      · have := passReadSegs_keys g _ e he; omega
  | .tensor f g, offW, e, he => by
      simp only [passReadSegs, List.mem_append] at he
      have wc : wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (.tensor f g)) =
          wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) +
            wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) g) := rfl
      rw [wc]
      rcases he with he | he
      · have := passReadSegs_keys f offW e he; omega
      · have := passReadSegs_keys g _ e he; omega

/-- **At an island strip of a compiled owner recipe the segments are the run of its far word and the same run reversed
and dualized**, when the strip is a strip shape of list `1` other than the transport. -/
theorem stripAt_passReadSegs (isStrip : ℕ → Bool) {l : ℕ} (hL : NT.listOne l = true) (ht : l ≠ transportLabel)
    {b : Bool} (hc : coreOf l = some (.sl b)) :
    ∀ (r' : Recipe) (offW off : ℕ) (s t : ℕ × Bool),
      StripAt isStrip (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r') off l s t →
        ∃ st len, (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r r' offW).lookup (offW + off) =
          some [.run st len false false .one, .run st len true true .one]
  | .coupon l0 s0 t0, offW, off, s, t, hs => by
      cases hL0 : NT.listOne l0
      · exact absurd hs (not_stripAt_of_tableFree isStrip _ (tableFree_couponExpr_of_not NT (Dd.words p) hL0)
          off l s t)
      · -- the strip is the table, after the readers of the read inputs
        have htab : ∀ o, StripAt (R := R) isStrip (tableExpr NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0)) o l s t →
            StripAt (R := R) isStrip (.table l0 (Dd.raOf p s0, false) (Dd.raOf p t0, false)) o l s t := by
          intro o ho
          unfold tableExpr at ho
          split at ho
          · rcases ho with ho | ⟨-, ho⟩
            · exact ho
            · exact absurd ho (not_stripAt_of_tableFree isStrip _ (tableFree_freshReadOf ‹_›) _ l s t)
          · exact ho
        have hst : StripAt (R := R) isStrip (.table l0 (Dd.raOf p s0, false) (Dd.raOf p t0, false))
            (off - inWords NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0)) l s t ∧
            inWords NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0) ≤ off := by
          change StripAt isStrip (couponExpr NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0)) off l s t at hs
          unfold couponExpr at hs
          rw [ite_eq_left hL0] at hs
          cases hri : inReadOf NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0) with
          | none =>
              rw [hri] at hs
              rw [inWords_of_none hri, Nat.sub_zero]
              exact ⟨htab off hs, Nat.zero_le _⟩
          | some ri =>
              rw [hri] at hs
              rcases hs with hs | ⟨hle, hs⟩
              · exact absurd hs (not_stripAt_of_tableFree isStrip _ (tableFree_inReadOf hri) _ l s t)
              · have hw : inWords NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0) = wordCount ri := by
                  simp [inWords, hri]
                rw [hw]
                exact ⟨htab _ hs, hle⟩
        obtain ⟨⟨hoff, hll, -, -, -⟩, hle⟩ := hst
        have hoff' : off = inWords NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0) := by omega
        subst hoff' hll
        simp only [passReadSegs, hL0, ↓reduceIte, ht, hc, List.lookup, beq_self_eq_true, wordRun]
        exact ⟨_, _, rfl⟩
  | .identity _, _, _, _, _, hs => hs.elim
  | .cup _, _, _, _, _, hs => hs.elim
  | .cap _, _, off, s, t, hs =>
      absurd hs (not_stripAt_of_tableFree isStrip _ (tableFree_cutCap _ _ _) off l s t)
  | .comp f g, offW, off, s, t, hs => by
      rcases hs with hs | ⟨hle, hs⟩
      · obtain ⟨st, len, h⟩ := stripAt_passReadSegs isStrip hL ht hc f offW off s t hs
        exact ⟨st, len, by simp only [passReadSegs, List.lookup_append, h, Option.some_or]⟩
      · have hle' : wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) ≤ off := hle
        obtain ⟨st, len, h⟩ := stripAt_passReadSegs isStrip hL ht hc g
          (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))
          (off - wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) s t hs
        rw [show offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) +
            (off - wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) = offW + off by omega] at h
        have hnone : (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r f offW).lookup (offW + off) =
            none := lookup_none_of_keys (fun e he => (passReadSegs_keys f offW e he).2) (by omega)
        exact ⟨st, len, by simp only [passReadSegs, List.lookup_append, hnone, h, Option.none_or]⟩
  | .tensor f g, offW, off, s, t, hs => by
      rcases hs with hs | ⟨hle, hs⟩
      · obtain ⟨st, len, h⟩ := stripAt_passReadSegs isStrip hL ht hc f offW off s t hs
        exact ⟨st, len, by simp only [passReadSegs, List.lookup_append, h, Option.some_or]⟩
      · have hle' : wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) ≤ off := hle
        obtain ⟨st, len, h⟩ := stripAt_passReadSegs isStrip hL ht hc g
          (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))
          (off - wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) s t hs
        rw [show offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) +
            (off - wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) = offW + off by omega] at h
        have hnone : (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r f offW).lookup (offW + off) =
            none := lookup_none_of_keys (fun e he => (passReadSegs_keys f offW e he).2) (by omega)
        exact ⟨st, len, by simp only [passReadSegs, List.lookup_append, hnone, h, Option.none_or]⟩

end Owner

section State

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState)

/-- **The segments read at an origin of a key**: those of the word node of an owner; the runs of the ports at the cup
and the cap of a rotation and at the cap of a ribbon. -/
def originSegs : KeyOrigin → List (ReadSeg R)
  | .word v k =>
      match (vertexAt p v).1 with
      | .inr r => ((passReadSegs X NT Dd hpos transportLabel coreOf rail p v r r 0).lookup k).getD []
      | .inl _ => []
  | .rotCup q P => portOriginSegs rail p (.rotCup q P)
  | .rotCap q P => portOriginSegs rail p (.rotCap q P)
  | .ribCap q₀ P₀ q₁ P₁ => portOriginSegs rail p (.ribCap q₀ P₀ q₁ P₁)

/-- **The segment read at the input of an origin**: the run of the source word of the transport at a word node of an
owner. -/
def inputSegOf : KeyOrigin → Option (ReadSeg R)
  | .word v k =>
      match (vertexAt p v).1 with
      | .inr r => (passInputSegs NT Dd transportLabel rail p v r r 0).lookup k
      | .inl _ => none
  | _ => none

variable {X NT Dd hpos transportLabel coreOf rail p}

/-- **The segments at an origin have the slots of its letters off the rails**, at every leaf assignment in any group,
when the letters name ends of the state. -/
theorem originSegs_slots {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (hF : PortFacts listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
      ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    {G : Type} [Group G] {leaf : ℕ → G} {v : CEnd → CutValG G} {vals : List (CutValG G)}
    (hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true)
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e)) (o : KeyOrigin)
    (hends : ∀ e d g, ReadItem.letter e d g ∈ originRead X NT Dd hpos transportLabel coreOf rail p o →
      e ∈ endsOf (fun _ => false) p) :
    ((originRead X NT Dd hpos transportLabel coreOf rail p o).flatMap (readSlot leaf v)).filter (offRail rail) =
      ((originSegs X NT Dd hpos transportLabel coreOf rail p o).flatMap (segSlots leaf vals)).filter
        (offRail rail) := by
  cases o with
  | word vi k =>
      cases hvt : (vertexAt p vi).1 with
      | inl c => simp only [originRead, originSegs, hvt, List.flatMap_nil]
      | inr r =>
          have hvi := lt_of_vertexAt_inr hvt
          have h2 := passReadSegs_slots (X := X) (NT := NT) (hpos := hpos) (transportLabel := transportLabel)
            (coreOf := coreOf) (leaf := leaf) hRl.dual hrailv hvals hF.addrs hvi hvt (hseg vi hvi r hvt) r 0
            (fun a ha => ha)
          simp only [originRead, originSegs, hvt] at hends ⊢
          rcases lookup_forall₂ (fun a b h => h.1) h2 k with ⟨h1, h1'⟩ | ⟨x, y, h1, h1', hxy⟩
          · rw [h1, h1']
            rfl
          · rw [h1] at hends
            rw [h1, h1']
            exact hxy.2 hends
  | rotCup q P =>
      simp only [originSegs]
      rw [portOriginSegs_slots hF hRl hpr leaf hvals (fun _ _ h => KeyOrigin.noConfusion h)]
  | rotCap q P =>
      simp only [originSegs]
      rw [portOriginSegs_slots hF hRl hpr leaf hvals (fun _ _ h => KeyOrigin.noConfusion h)]
  | ribCap q₀ P₀ q₁ P₁ =>
      simp only [originSegs]
      rw [portOriginSegs_slots hF hRl hpr leaf hvals (fun _ _ h => KeyOrigin.noConfusion h)]

/-- **The segments at an origin read its letters off the summed letters**, at every reading reading the rails
as summed letters, when the letters name ends of the state. -/
theorem originSegs_spec {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (hF : PortFacts listOne tsrc p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
      ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    {sm : Fin R.letters → Bool} {D : DecoReading R} (hR : ∀ a, rail a = true → sm (D.lo a) = true)
    {leaf : ℕ → R.Perms} {v : CEnd → CutVal R} {vals : List (CutVal R)}
    (hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true)
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e)) (o : KeyOrigin)
    (hends : ∀ e d g, ReadItem.letter e d g ∈ originRead X NT Dd hpos transportLabel coreOf rail p o →
      e ∈ endsOf (fun _ => false) p) :
    eraseSummed sm ((originRead X NT Dd hpos transportLabel coreOf rail p o).flatMap (readItem D leaf v)) =
      eraseSummed sm ((originSegs X NT Dd hpos transportLabel coreOf rail p o).flatMap (segLetters D leaf vals)) :=
  eraseSummed_of_slotsOff hR (originSegs_slots hF hRl hpr hseg hrailv hvals o hends)

end State

end CutGraph

end SymPlGH.Record.Direct
