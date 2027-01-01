module

public import SymPlGH.Even.Direct.LetterFitKinds
public import SymPlGH.Even.Direct.RouteCore.RouteCoreProbe
public import SymPlGH.Even.Direct.Route.RouteTableLifts

/-!
# The letters at the tables of the route

Lemmas 14.34 and 14.37.

The tables of a recipe carry the letters read by their entries when each list-1 coupon does
(`tablesLetters_of_triples`). At a list-1 coupon of the route, the value of the table (`routeTabVOf`) has the letters
read by the entry (`lettersRead_routeTabVOf`): by its kind, from the transport reads of the transport table, the strip
and leaf entries of the island cores, the segments of the words of the recipe (letter nodes spelling the words) and the
segments of the strips (the far word, the source and the dual of the far word). The gates of the strips are forced, so
they read no slot (`forcedBy_stripGate`); the strip entries of the island cores read the far word and its dual
(`coreAt_sl_letters`), the leaf entries read `y yᵛ yᵛ y` at every letter `y` of their word (`coreAt_dl_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The tables of a recipe -/

section Triples

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (P : DecoProgram)
  (X : CompressedExpansion R.signature)

/-- **The tables of a recipe carry the letters read by their entries when each list-1 coupon of the recipe does.** -/
theorem tablesLetters_of_triples : ∀ r : Recipe, (∀ c ∈ recipeTriples r, NT.listOne c.1 = true →
    ∀ msIn : List AccTerm, LettersRead X ws P (.table c.1 (ra c.2.1, false) (ra c.2.2, false))
      ((tabV c.1 (ra c.2.1) (ra c.2.2) msIn ((segs (ra c.2.2)).map mem)).getD (.lit []))) →
    TablesLetters NT ws ra segs mem tabV P X r
  | .coupon l s t, h => h (l, s, t) (by simp [recipeTriples])
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .comp f g, h => ⟨tablesLetters_of_triples f fun c hc => h c (by simp [recipeTriples, hc]),
      tablesLetters_of_triples g fun c hc => h c (by simp [recipeTriples, hc])⟩
  | .tensor f g, h => ⟨tablesLetters_of_triples f fun c hc => h c (by simp [recipeTriples, hc]),
      tablesLetters_of_triples g fun c hc => h c (by simp [recipeTriples, hc])⟩

end Triples

/-! ## The values of the tables of the route -/

section Values

variable {L : ExactFieldPresentation} {R : RecordDatum L} (hpos : ∀ a, 0 < R.readerCount a)
  (X : CompressedExpansion R.signature) (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ)
  (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ)) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
  (p : MacroState) (v : MacroVertex)

/-- **The value of a list-1 coupon of the route carries the letters read by its entry** (Lemmas 14.34 and 14.37): at a
transport the new current, at a strip of an island core its far word and its dual, at a leaf of an island core the four
letters of the passage of every letter, and the first slots of the readers elsewhere, when the segments of the source
and target spell their words, those of the target are letter nodes, the target of a transport starts with a segment and
the target of a strip is the far word, the source and its dual. -/
theorem lettersRead_routeTabVOf
    (hws : ∀ a, ((compressDeco progOf addrOf p).word a).map Prod.fst = (compressWords progOf addrOf p).word a)
    {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ} {tp : Letter → ℕ → Fin R.signature.coupons}
    {tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M]}
    {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x]}
    (htab : TransportTableRead X cl tr tp tin tout transportLabel) (hcl : ∀ N, X.letterOf (N, false) = cl N)
    (hsl : ∀ l sh us vs e, coreOf l = some (.sl sh) → X.table l us vs = some e →
      ∃ F : Word, vs = F ++ (us ++ WordNode.dualWord F) ∧
        Expr.readLetters e = (F ++ WordNode.dualWord F).map X.letterOf)
    (hdl : ∀ l sh us vs e, coreOf l = some (.dl sh) → X.table l us vs = some e →
      Expr.readLetters e = vs.flatMap fun y =>
        [X.letterOf y, X.letterOf (dualLetter y), X.letterOf (dualLetter y), X.letterOf y])
    {l a b : ℕ} (hwa : segDecoWord (compressDeco progOf addrOf p) (segsAt p a) = (compressDeco progOf addrOf p).word a)
    (hwb : segDecoWord (compressDeco progOf addrOf p) (segsAt p b) = (compressDeco progOf addrOf p).word b)
    (hone : ∀ s ∈ segsAt p b, ∃ t, (compressDeco progOf addrOf p).node s.1 = .letter t)
    (htr : l = transportLabel → segsAt p b ≠ [])
    (hstr : ∀ sh, coreOf l = some (.sl sh) → ∃ σs, segsAt p b = σs ++ (segsAt p a ++ dualSegs σs))
    (msIn msOut : List AccTerm) (hms : msOut.length = (segsAt p b).length) :
    LettersRead X (compressWords progOf addrOf p) (compressDeco progOf addrOf p) (.table l (a, false) (b, false))
      ((routeTabVOf hpos X progOf addrOf segsAt transportLabel coreOf (stripLetterVal segsAt) p v l a b msIn
        msOut).getD (.lit [])) := by
  by_cases hl : l = transportLabel
  · rw [routeTabVOf_transport hpos X progOf addrOf segsAt transportLabel coreOf _ p v hl, Option.getD_some]
    subst hl
    obtain ⟨ν, Xs, hb⟩ := List.exists_cons_of_ne_nil (htr rfl)
    obtain ⟨t, ht⟩ := hone ν (by rw [hb]; exact List.mem_cons_self)
    exact lettersRead_transport hws htab hcl hb hwb ht _ _
  · cases hk : coreOf l with
    | none =>
        simp only [routeTabVOf, ite_eq_right hl, hk]
        exact lettersRead_zeroSel hpos l a b
    | some k =>
        cases k with
        | sl sh =>
            rw [routeTabVOf_sl hpos X progOf addrOf segsAt transportLabel coreOf _ p v hl hk]
            obtain ⟨σs, hσs⟩ := hstr sh hk
            exact lettersRead_strip hws segsAt p v (fun e he => hsl l sh _ _ e hk he) hσs hwa hwb msIn msOut hms
        | dl sh =>
            rw [routeTabVOf_dl hpos X progOf addrOf segsAt transportLabel coreOf _ p v hl hk, Option.getD_some]
            exact lettersRead_leaf hws (fun e he => hdl l sh _ _ e hk he) hwb hone msOut hms
        | cl sh ch =>
            simp only [routeTabVOf, ite_eq_right hl, hk]
            exact lettersRead_zeroSel hpos l a b
        | cu sh =>
            simp only [routeTabVOf, ite_eq_right hl, hk]
            exact lettersRead_zeroSel hpos l a b
        | dp sh =>
            simp only [routeTabVOf, ite_eq_right hl, hk]
            exact lettersRead_zeroSel hpos l a b

end Values

/-! ## The entries of the island cores -/

section Cores

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {nodup : κ.names.Nodup} {T : ReplayTable L.K} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)]}
  {rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters} (H : RouteCoupons κ (T := T) C)

/-- **A strip entry of the island cores reads its far word and its dual** (Lemma 14.37): its target is the far
word, the leg and the dual of the far word, and the read gate reads the far word, then its dual, its gates reading no
slot. -/
theorem coreAt_sl_letters
    {dlAt : ∀ (s : Bool) (Z : Word), Option (OExpr (C.datum f conj).signature
      (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo) (Z.map C.lo))}
    {clAt : Bool → ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    {sh : Bool} {us vs : Word} {e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)}
    (he : H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) dlAt clAt (.sl sh) us vs =
      some e) :
    ∃ F : Word, vs = F ++ (us ++ WordNode.dualWord F) ∧
      Expr.readLetters e = (F ++ WordNode.dualWord F).map C.lo := by
  simp only [RouteCoupons.coreAt] at he
  by_cases h : us = enlargedLegWord (T.L.strand sh) ∧ vs = RouteCoupons.farWordOf vs ++
      (enlargedLegWord (T.L.strand sh) ++ WordNode.dualWord (RouteCoupons.farWordOf vs))
  · rw [dite_eq_left h] at he
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨hv, rfl⟩ := slAtOf_readFold he'
    refine ⟨RouteCoupons.farWordOf vs, by rw [h.1]; exact h.2, ?_⟩
    refine (readLetters_castSource _ _).trans ((readLetters_castTarget _ _).trans
      ((readLetters_castTarget _ _).trans
        ((readLetters_readFold _ _ _ _ (fun a Q => readSlots_of_forcedBy _ (forcedBy_stripGate (good := fun _ => True)
          (fun _ => trivial) (fun _ => trivial) (fun _ _ => trivial) a Q)) _ _).trans ?_)))
    set F := RouteCoupons.farWordOf vs with hF
    rw [List.map_append, List.map_append] at hv
    have hl1 : ((F.map (loD C f conj)).map (farOf line ℓ₀)).length = (F.map (loD C f conj)).length := by simp
    obtain ⟨h1, h2⟩ := List.append_inj hv hl1
    have hl2 : ((F.map (loD C f conj)).map (dualOf (C.datum f conj) line ℓ₀)).reverse.length =
        ((WordNode.dualWord F).map (loD C f conj)).length := by simp [length_dualWord]
    obtain ⟨-, h3⟩ := List.append_inj' h2 hl2
    rw [h1, h3, List.map_append]
    rfl
  · rw [dite_eq_right h] at he
    cases he

/-- **A leaf entry of the island cores reads `y yᵛ yᵛ y` at every letter `y` of its word** (Lemma 14.37): the read cup
and the read cap of the passage of the rail through the letter. -/
theorem coreAt_dl_letters
    {slAt : ∀ (s : Bool) (Y : Word), Option (OExpr (C.datum f conj).signature
      ((enlargedLegWord (T.L.strand s)).map C.lo)
      ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map C.lo))}
    {clAt : Bool → ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    {sh : Bool} {us vs : Word} {e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)}
    (he : H.coreAt f conj nodup slAt (dlAtOf C f conj T rotIdx rotIn rotOut) clAt (.dl sh) us vs = some e) :
    Expr.readLetters e = vs.flatMap fun y => [C.lo y, C.lo (dualLetter y), C.lo (dualLetter y), C.lo y] := by
  simp only [RouteCoupons.coreAt] at he
  split_ifs at he with h
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
  unfold dlAtOf at he'
  split_ifs at he' with hn
  cases he'
  refine (readLetters_castSource _ _).trans ?_
  unfold dlEntry
  refine (readLetters_castSource _ _).trans ?_
  exact readLetters_leafFold f conj (loD C f conj) _ _ _ _ _ (readLetters_cupLR f conj) (readLetters_capLR f conj)
    (fun z => readLetters_eq_nil_of_readSlots (readSlots_rotC z))
    (readLetters_eq_nil_of_readSlots (readSlots_letterCapOf _ _ _)) vs

end Cores

end SymPlGH.Record.Direct
