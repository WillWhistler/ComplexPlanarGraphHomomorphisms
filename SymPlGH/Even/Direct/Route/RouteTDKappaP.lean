module

public import SymPlGH.Even.Direct.TD.TDKappaP
public import SymPlGH.Even.Direct.Route.RouteTDKappa
public import SymPlGH.Even.Direct.TurnValues
public import SymPlGH.Even.Direct.Replay.ReplayLiveStarts

/-!
# The values of the decorations and the turns of the oracle at the route

Lemma 14.37, read at the typed datum (Lemma 14.24). At the route the
environment of the typing table of a tuple has the start readers of the route (`envStart_tdTEnv`) and the twists of its
group words (`envTw_tdTEnv`), and the values at pairs are the values of the group words at the leaves at the lifts
(`getD_map_fst_tdPairs`). So the program of the values of the decorations computes the values read at the twists
`routeKappaL`, the first lifts typing the nodes (`tdDecoValsP_route`, `routeKappaL_types`), and the turn tuple of the
typed oracle of the route, at any table typed at the lifts of its turn coordinates, is at the values of the products of
the members and the decorations of its slots off the rails (`turnsAtValues_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB PB)

section Route

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (act : H → RT.Perms → RT.Perms) (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) {d : ℕ} (code : RT.Perms ↪ Fin d)

omit [Group H] [Fintype H] in
/-- The first components of a list of pairs, read with the unit off the list. -/
theorem getD_map_fst {A B : Type} [One A] [One B] (l : List (A × B)) (h : ℕ) :
    (l.map Prod.fst).getD h 1 = (l.getD h (1, 1)).1 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[h]? <;> rfl

omit [Fintype H] in
/-- **The start readers of the environment of the typing table are those of the route**, the letters of the labels of
the program at the labels without a start. -/
theorem envStart_tdTEnv (c : CExpr R₀.signature) (y : List (Fin d)) (words : List GroupWordNode) (P : DecoProgram)
    (mk : StartMarks) :
    envStart X (tdTEnv act T X code ws c y words P mk.1) = routeStart T X ws c mk (labelDefault X P) := by
  funext lab
  exact startReaders_lookup (labelDefault X P) (CExpr.liftOffsets T X ws c) lab mk.1

omit [Fintype H] in
/-- **The twists of the environment of the typing table are those of the group words of the route.** -/
theorem envTw_tdTEnv (c : CExpr R₀.signature) (y : List (Fin d)) (words : List GroupWordNode) (P : DecoProgram)
    (marks : List ((ℕ × ℕ) × ℕ)) :
    envTw (tdTEnv act T X code ws c y words P marks) = routeWordTw T X ws c words := by
  funext h
  have hl : (fun j => ((leafList T code (CExpr.occLifts (EvenProg.outPC T X ws) 1 c) y).getD j (1, 1)).2) =
      liftLeafTwist T (EvenProg.outPC T X ws) c := by
    funext j
    rw [leafList_getD, liftLeaf_snd]
  unfold envTw tdTEnv tdPairs routeWordTw groupWordValue
  dsimp only
  rw [map_snd_pairValuesFrom, List.map_nil, hl]

omit [Fintype H] in
/-- **The values at pairs at the leaves of a tuple are the values of the group words at the lifts.** -/
theorem getD_map_fst_tdPairs {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
    (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
    (c : CExpr R₀.signature) (y : List (Fin d)) (words : List GroupWordNode) (h : ℕ) :
    ((tdPairs act T X code ws c y words).map Prod.fst).getD h 1 =
      (pairValue hact hmul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).left := by
  have hl : (fun j => (leafList T code (CExpr.occLifts (EvenProg.outPC T X ws) 1 c) y).getD j (1, 1)) =
      liftLeaf T code (EvenProg.outPC T X ws) c y :=
    funext (leafList_getD T code (EvenProg.outPC T X ws) c y)
  rw [getD_map_fst]
  unfold tdPairs
  rw [hl, pairValuesFrom_getD hact hmul]

/-- **The twist of the decorations of a node at the route read off the typing table**: the first lift marked in its row,
`1` off the table, the labels without a start read at their letters in the program (`labelDefault`). -/
def routeKappaL (c : CExpr R₀.signature) (mk : StartMarks) (words : List GroupWordNode) (P : DecoProgram) (i : ℕ) :
    H :=
  (kappaList (typesTab T X (routeStart T X ws c mk (labelDefault X P)) (routeWordTw T X ws c words) P)).getD i 1

/-- **The twist of the decorations of a node at the route read off the typing table types the node** whenever a twist
does. -/
theorem routeKappaL_types (c : CExpr R₀.signature) (mk : StartMarks) (words : List GroupWordNode)
    (P : DecoProgram) (i : ℕ) (u : H)
    (h : TypesNode T X.letterOf (routeStart T X ws c mk (labelDefault X P)) (routeWordTw T X ws c words) P i u) :
    TypesNode T X.letterOf (routeStart T X ws c mk (labelDefault X P)) (routeWordTw T X ws c words) P i
      (routeKappaL T X ws c mk words P i) :=
  kappaList_types T X _ _ P i u h

variable (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

end Route

/-! ## The turns of the typed oracle at the route -/

section Turns

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act readers hreaders τ) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

variable (T tl) in
/-- **The data of the turn slots of the route**: at the values of the table `turns` over the decorated program `P`,
read at the lifts of the turn coordinates `wp` of the word nodes of `c` from the root lift `1`. -/
abbrev routeTurnData (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (c : CExpr R₀.signature)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram) (wp : CExpr R₀.signature → List ℕ) : List (SlotDatum RT) :=
  turnDataL T X.letterOf tl hreaders₀ turns (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) P c 0
/-- **The turn tuple of the typed oracle of the route is at the values of the group words**
(Lemmas 14.24 and 14.37): when
the values of the table `turns` over the decorated program `P` are typed at the lifts of
their turn coordinates (`TypedRefsL`), with the twists `routeKappaL` of the typing table, at the leaves of the tuple `y`
read through the group words `words`, the tuple read from the typed oracle is at the values of the products of the
members and the decorations of its slots, with one datum per turn coordinate (`hlen`), at start variables read by the
start readers of the route at the reference data `refOff` accepts (`hstart`). -/
theorem turnsAtValues_route [RT.PrincipalReaders] {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (hpos : ∀ a, 0 < readers a)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (code : RT.Perms ↪ Fin d) (c : CExpr R₀.signature) (mk : StartMarks) (words : List GroupWordNode)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram) (wp : CExpr R₀.signature → List ℕ)
    (hbase : words[0]? = some .one)
    (htyped : TypedRefsL T X.letterOf (routeStart T X ws c mk (labelDefault X P)) (routeWordTw T X ws c words) P turns
      (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c)
    (kind : ℕ → LabShape RT.letters) (wc ps : List ℕ) (y : List (Fin d))
    (hlen : (routeTurnData T tl X ws hreaders₀ c turns P wp).length = wc.length) (refOff : ℕ × DecoLetter → Bool)
    (hstart : ∀ m dl, (routeTurnData T tl X ws hreaders₀ c turns P wp)[m]? = some (.inl dl) → refOff dl = true →
      kind (ps.getD (turnStartVar mk.1 (routeTurnData T tl X ws hreaders₀ c turns P wp) m) 0) =
          .reader (T.lo (routeStart T X ws c mk (labelDefault X P) dl.2.2.1).1
            (routeStart T X ws c mk (labelDefault X P) dl.2.2.1).2) ∧
        (y[turnStartVar mk.1 (routeTurnData T tl X ws hreaders₀ c turns P wp) m]?).map Fin.val =
          some (D₀.start dl.2.2.1 (untyped (loT dl.2.1))).val) :
    TurnValuesAt (TurnRefOK refOff (routeTurnData T tl X ws hreaders₀ c turns P wp)) kind wc ps
      (turnStartVar mk.1 (routeTurnData T tl X ws hreaders₀ c turns P wp))
      (turnValue H τ words P (routeTurnData T tl X ws hreaders₀ c turns P wp)
        (liftLeaf T code (EvenProg.outPC T X ws) c y))
      (turnLit (routeTurnData T tl X ws hreaders₀ c turns P wp)) y
      (oracleTurns hr (decoAlg (typedDecoProgram T X.letterOf tl P)
          (tdReading D₀ loT untyped hcount
            (fun h => (pairValue hτ.act hτ.mul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).left)
            P act (routeKappaL T X ws c mk words P)))
        (fun off => tdOracleL T X.letterOf hreaders₀ P
          (tableOracle turns
            fun m => (pairValue hτ.act hτ.mul words (liftLeaf T code (EvenProg.outPC T X ws) c y) m).left)
          (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) off)
        c 0) := by
  have htw := pairValue_right_route T X ws hτ.act hτ.mul code c y words
  have hκ : ∀ i u, TypesNode T X.letterOf (routeStart T X ws c mk (labelDefault X P))
      (fun h => (pairValue hτ.act hτ.mul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).right) P i u →
      TypesNode T X.letterOf (routeStart T X ws c mk (labelDefault X P))
        (fun h => (pairValue hτ.act hτ.mul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).right) P i
        (routeKappaL T X ws c mk words P i) := by
    rw [htw]
    exact routeKappaL_types T X ws c mk words P
  have htyped' : TypedRefsL T X.letterOf (routeStart T X ws c mk (labelDefault X P))
      (fun h => (pairValue hτ.act hτ.mul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).right) P turns
      (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c := by
    rw [htw]
    exact htyped
  exact turnValuesAt_typed hτ (routeStart T X ws c mk (labelDefault X P)) hr hpos hreaders₀ hlo hdual hsd D₀ untyped
    hcount P words hbase (liftLeaf T code (EvenProg.outPC T X ws) c y) (routeKappaL T X ws c mk words P) hκ turns
    (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c htyped' kind wc ps _ y hlen refOff hstart


end Turns

/-! ## The word nodes of an expression at their right lifts -/

section Nodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A condition at every word node of an expression read at a right lift**, at the right lift and the offset of the
node, the word nodes in their order (as `slotLiftsC`): a composite passes its right lift to both arms, a tensor product
passes to its first arm the right lift after the output of the second. -/
def WordNodesFit (Q : H → CExpr R₀.signature → ℕ → Prop) : H → CExpr R₀.signature → ℕ → Prop
  | ρ, .comp f g, off => WordNodesFit Q ρ f off ∧ WordNodesFit Q ρ g (off + nWord f)
  | ρ, .tensor f g, off =>
      WordNodesFit Q ((EvenProg.outPC T X ws g)⁻¹ * ρ) f off ∧ WordNodesFit Q ρ g (off + nWord f)
  | ρ, .table l s t, off => Q ρ (.table l s t) off
  | ρ, .identity q, off => Q ρ (.identity q) off
  | ρ, .cup q, off => Q ρ (.cup q) off
  | ρ, .cap q, off => Q ρ (.cap q) off
  | _, .occ _, _ => True
  | _, .read _, _ => True
  | _, .select _, _ => True

variable {T X ws} in
/-- A condition at every word node gives every weaker condition at every word node. -/
theorem WordNodesFit.mono {Q Q' : H → CExpr R₀.signature → ℕ → Prop} (h : ∀ ρ J off, Q ρ J off → Q' ρ J off) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (off : ℕ), WordNodesFit T X ws Q ρ c off → WordNodesFit T X ws Q' ρ c off
  | ρ, .comp f g, off, hc => ⟨WordNodesFit.mono h ρ f off hc.1, WordNodesFit.mono h ρ g _ hc.2⟩
  | ρ, .tensor f g, off, hc => ⟨WordNodesFit.mono h _ f off hc.1, WordNodesFit.mono h ρ g _ hc.2⟩
  | ρ, .table _ _ _, off, hc => h ρ _ off hc
  | ρ, .identity _, off, hc => h ρ _ off hc
  | ρ, .cup _, off, hc => h ρ _ off hc
  | ρ, .cap _, off, hc => h ρ _ off hc
  | _, .occ _, _, _ => trivial
  | _, .read _, _, _ => trivial
  | _, .select _, _, _ => trivial

variable {T X ws} in
/-- Two conditions at every word node give their conjunction at every word node. -/
theorem WordNodesFit.and {Q Q' : H → CExpr R₀.signature → ℕ → Prop} :
    ∀ (ρ : H) (c : CExpr R₀.signature) (off : ℕ), WordNodesFit T X ws Q ρ c off → WordNodesFit T X ws Q' ρ c off →
      WordNodesFit T X ws (fun ρ J off => Q ρ J off ∧ Q' ρ J off) ρ c off
  | ρ, .comp f g, off, hc, hc' => ⟨WordNodesFit.and ρ f off hc.1 hc'.1, WordNodesFit.and ρ g _ hc.2 hc'.2⟩
  | ρ, .tensor f g, off, hc, hc' => ⟨WordNodesFit.and _ f off hc.1 hc'.1, WordNodesFit.and ρ g _ hc.2 hc'.2⟩
  | _, .table _ _ _, _, hc, hc' => ⟨hc, hc'⟩
  | _, .identity _, _, hc, hc' => ⟨hc, hc'⟩
  | _, .cup _, _, hc, hc' => ⟨hc, hc'⟩
  | _, .cap _, _, hc, hc' => ⟨hc, hc'⟩
  | _, .occ _, _, _, _ => trivial
  | _, .read _, _, _, _ => trivial
  | _, .select _, _, _, _ => trivial

end Nodes

/-! ## The kinds of the turn coordinates -/

section Kinds

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (turns : List (ℕ × DecoSel R₀ ℕ))
  (P : DecoProgram)

/-- **The kinds of the turn coordinates of a word node fit the typed letters of its data**, the node read at a right
lift: at every turn coordinate of the expansion of the node, the kind at the lifts is the reader of the typed letter of
the datum of its slot, the value of the node read at the lifts of the turn coordinates. -/
def NodeKindFit (ρ : H) (J : CExpr R₀.signature) (off : ℕ) : Prop :=
  ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ), CExpr.expandVars X ws J = some (E, ps) →
    List.Forall₂ (fun p sd => (T.liftKinds ρ E.2.2).getD p .unit = .reader (slotLetter loT sd)) (wp J)
      (selDataL T X.letterOf tl hreaders₀ P ((turns.lookup off).getD (.lit [])) (nodeSlotLifts T X ws wp ρ J))

/-- **The kinds fit at every word node of an expression** read at a right lift, the word nodes in their order (as
`slotLiftsC`). -/
abbrev KindsFitC (ρ : H) (c : CExpr R₀.signature) (off : ℕ) : Prop :=
  WordNodesFit T X ws (NodeKindFit T X ws wp tl loT hreaders₀ turns P) ρ c off

omit [Group H] [Fintype H] in
/-- A reader entry lies inside the list. -/
theorem lt_of_getD_reader {l : List (LabShape RT.letters)} {p : ℕ} {x : Fin RT.letters}
    (h : l.getD p .unit = .reader x) : p < l.length := by
  by_contra hp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hp)] at h
  cases h

/-- **The kinds of the turn coordinates of an expression fit the typed letters of its turn data**: when the kinds fit
at every word node, the lists `lifts` being the lifts of the turn coordinates of the word nodes. -/
theorem kinds_turnDataL (lifts : List (List H)) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (off : ℕ), KindsFitC T X ws wp tl loT hreaders₀ turns P ρ c off →
      (∀ k < nWord c, lifts.getD (off + k) [] = (slotLiftsC T X ws wp (EvenProg.outPC T X ws) ρ c).getD k []) →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
        List.Forall₂ (fun p sd => (T.liftKinds ρ E.2.2).getD p .unit = .reader (slotLetter loT sd))
          (wordCoords ws X wp c) (turnDataL T X.letterOf tl hreaders₀ turns lifts P c off)
  | .table l s t, ρ, off, hfit, hl, E, ps, hE => by
      have h0 := hl 0 (by simp [nWord])
      simp only [Nat.add_zero, slotLiftsC, List.getD_cons_zero] at h0
      simp only [wordCoords, turnDataL]
      rw [h0]
      exact hfit E ps hE
  | .identity q, ρ, off, hfit, hl, E, ps, hE => by
      have h0 := hl 0 (by simp [nWord])
      simp only [Nat.add_zero, slotLiftsC, List.getD_cons_zero] at h0
      simp only [wordCoords, turnDataL]
      rw [h0]
      exact hfit E ps hE
  | .cup q, ρ, off, hfit, hl, E, ps, hE => by
      have h0 := hl 0 (by simp [nWord])
      simp only [Nat.add_zero, slotLiftsC, List.getD_cons_zero] at h0
      simp only [wordCoords, turnDataL]
      rw [h0]
      exact hfit E ps hE
  | .cap q, ρ, off, hfit, hl, E, ps, hE => by
      have h0 := hl 0 (by simp [nWord])
      simp only [Nat.add_zero, slotLiftsC, List.getD_cons_zero] at h0
      simp only [wordCoords, turnDataL]
      rw [h0]
      exact hfit E ps hE
  | .occ _, _, _, _, _, _, _, _ => List.Forall₂.nil
  | .read _, _, _, _, _, _, _, _ => List.Forall₂.nil
  | .select _, _, _, _, _, _, _, _ => List.Forall₂.nil
  | .comp f g, ρ, off, hfit, hl, E, ps, hE => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf v' w e' pg hf hg
        split_ifs at hE with hv
        subst hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have hlf : ∀ k < nWord f, lifts.getD (off + k) [] =
            (slotLiftsC T X ws wp (EvenProg.outPC T X ws) ρ f).getD k [] := by
          intro k hk
          rw [hl k (by simp only [nWord]; omega), slotLiftsC,
            List.getD_append _ _ _ _ (by rw [length_slotLiftsC]; exact hk)]
        have hlg : ∀ k < nWord g, lifts.getD (off + nWord f + k) [] =
            (slotLiftsC T X ws wp (EvenProg.outPC T X ws) ρ g).getD k [] := by
          intro k hk
          rw [Nat.add_assoc, hl (nWord f + k) (by simp only [nWord]; omega), slotLiftsC,
            List.getD_append_right _ _ _ _ (by rw [length_slotLiftsC]; omega), length_slotLiftsC,
            Nat.add_sub_cancel_left]
        have ihf := kinds_turnDataL lifts f ρ off hfit.1 hlf hf
        have ihg := kinds_turnDataL lifts g ρ (off + nWord f) hfit.2 hlg hg
        simp only [wordCoords, turnDataL]
        refine List.rel_append ?_ ?_
        · rw [List.forall₂_map_left_iff]
          refine ihf.imp fun p sd h => ?_
          have hp : p < (T.liftKinds ρ e).length := lt_of_getD_reader h
          change (LabShape.perm :: (T.liftKinds ρ e ++ T.liftKinds ρ (castSource rfl e'))).getD (p + 1) .unit = _
          rw [List.getD_cons_succ, List.getD_append _ _ _ _ hp]
          exact h
        · rw [List.forall₂_map_left_iff]
          refine ihg.imp fun p sd h => ?_
          change (LabShape.perm :: (T.liftKinds ρ e ++ T.liftKinds ρ (castSource rfl e'))).getD
            (p + (1 + arityC ws X f)) .unit = _
          rw [arityC_eq ws hf, show p + (1 + Expr.arity e) = (Expr.arity e + p) + 1 by omega,
            List.getD_cons_succ, List.getD_append_right _ _ _ _ (by rw [T.length_liftKinds]; omega),
            T.length_liftKinds, Nat.add_sub_cancel_left, liftKinds_castSource T rfl e' ρ]
          exact h
      · exact absurd hE (by simp)
  | .tensor f g, ρ, off, hfit, hl, E, ps, hE => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have hv : outLettersC X ws g = v' := (outLettersC_spec X ws g hg).symm
        have hρ : (EvenProg.outPC T X ws g)⁻¹ * ρ = leftLift T.σ v' ρ := by
          unfold EvenProg.outPC leftLift
          rw [hv]
        have hlf : ∀ k < nWord f, lifts.getD (off + k) [] =
            (slotLiftsC T X ws wp (EvenProg.outPC T X ws) ((EvenProg.outPC T X ws g)⁻¹ * ρ) f).getD k [] := by
          intro k hk
          rw [hl k (by simp only [nWord]; omega), slotLiftsC,
            List.getD_append _ _ _ _ (by rw [length_slotLiftsC]; exact hk)]
        have hlg : ∀ k < nWord g, lifts.getD (off + nWord f + k) [] =
            (slotLiftsC T X ws wp (EvenProg.outPC T X ws) ρ g).getD k [] := by
          intro k hk
          rw [Nat.add_assoc, hl (nWord f + k) (by simp only [nWord]; omega), slotLiftsC,
            List.getD_append_right _ _ _ _ (by rw [length_slotLiftsC]; omega), length_slotLiftsC,
            Nat.add_sub_cancel_left]
        have ihf := kinds_turnDataL lifts f _ off hfit.1 hlf hf
        have ihg := kinds_turnDataL lifts g ρ (off + nWord f) hfit.2 hlg hg
        rw [hρ] at ihf
        simp only [wordCoords, turnDataL]
        refine List.rel_append ?_ ?_
        · rw [List.forall₂_map_left_iff]
          refine ihf.imp fun p sd h => ?_
          have hp : p < (T.liftKinds (leftLift T.σ v' ρ) e).length := lt_of_getD_reader h
          change (LabShape.perm :: (T.liftKinds (leftLift T.σ v' ρ) e ++ T.liftKinds ρ e')).getD (p + 1) .unit = _
          rw [List.getD_cons_succ, List.getD_append _ _ _ _ hp]
          exact h
        · rw [List.forall₂_map_left_iff]
          refine ihg.imp fun p sd h => ?_
          change (LabShape.perm :: (T.liftKinds (leftLift T.σ v' ρ) e ++ T.liftKinds ρ e')).getD
            (p + (1 + arityC ws X f)) .unit = _
          rw [arityC_eq ws hf, show p + (1 + Expr.arity e) = (Expr.arity e + p) + 1 by omega,
            List.getD_cons_succ, List.getD_append_right _ _ _ _ (by rw [T.length_liftKinds]; omega),
            T.length_liftKinds, Nat.add_sub_cancel_left]
          exact h
      · exact absurd hE (by simp)

/-- **The kind of every turn coordinate of the route is the reader of the typed letter of its datum** (the hypothesis
`hkind` of `turnValuesAtK_typed`), when the kinds fit at every word node of the closed expression. -/
theorem hkind_route {c : CExpr R₀.signature} {e : OExpr R₀.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    (hfit : KindsFitC T X ws wp tl loT hreaders₀ turns P 1 c 0) :
    ∀ m sd, (turnDataL T X.letterOf tl hreaders₀ turns (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) P c
        0)[m]? = some sd →
      ∀ hm : m < (wordCoords ws X wp c).length,
        (T.liftKinds 1 e).getD (wordCoords ws X wp c)[m] .unit = .reader (slotLetter loT sd) := by
  have key := kinds_turnDataL T X ws wp tl loT hreaders₀ turns P (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c)
    c 1 0 hfit (fun k _ => by rw [Nat.zero_add]) hE
  intro m sd hsd hm
  obtain ⟨p, hp, hrel⟩ := forall₂_getElem? key hsd
  rw [List.getElem?_eq_getElem hm, Option.some.injEq] at hp
  subst hp
  exact hrel

end Kinds

/-! ## The starts of the turn slots at the route -/

section Starts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (a₀ : ℕ × ℕ → Fin R₀.letters)

/-- **The kind at the lifts of the coordinate of a reader variable** read off its offset: from the root lift `1`, the
reader of the typed letter of its letter at its lift offset. -/
theorem liftKind_var_of_offset {c : CExpr R₀.signature} {e : OExpr R₀.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) {j : ℕ} {a : Fin R₀.letters} {π : H}
    (hj : (CExpr.liftOffsets T X ws c)[j]? = some (some a, π)) :
    (T.liftKinds 1 e).getD (ps.getD j 0) .unit = .reader (T.lo π a) := by
  have hk := liftKinds_vars T X ws c 1 hE
  rw [liftVarKinds_eq_offsets] at hk
  have hj' : ((CExpr.liftOffsets T X ws c).map (offsetKind T 1))[j]? = some (.reader (T.lo π a)) := by
    rw [List.getElem?_map, hj]
    simp [offsetKind]
  obtain ⟨p, hp, hkp⟩ := forall₂_getElem? hk.flip hj'
  have hps : ps.getD j 0 = p := by rw [List.getD_eq_getElem?_getD, hp, Option.getD_some]
  rw [hps, List.getD_eq_getElem?_getD,
    show (T.liftKinds 1 e)[p]? = some (.reader (T.lo π a)) from hkp, Option.getD_some]

/-- **The reading of the starts starts every label with a first start mark at the label of its variable.** -/
theorem startsReading_start {d : ℕ} (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a,
      X.letterOf (dualLetter a)]) (hpos : ∀ a, 0 < R₀.readerCount a) (mk : StartMarks) (c : CExpr R₀.signature)
    (y t : List (Fin d)) (decoVal : ℕ → R₀.Perms) (lab : ℕ × ℕ) (s : (ℕ × ℕ) × ℕ)
    (hs : mk.1.find? (fun s => s.1 == lab) = some s) (b : Fin R₀.letters) :
    ((startsReading X ws letterCup hpos mk c y t decoVal).start lab b : ℕ) = slotVal y s.2 % R₀.readerCount b := by
  simp [startsReading, startReading, marksSlot, hs]

end Starts

end SymPlGH.Record.Direct
