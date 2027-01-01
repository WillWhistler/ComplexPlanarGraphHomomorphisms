module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnValues
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesFlow
public import SymPlGH.Paper.Section14RecordPlusEntryTupleKindsLifts

/-!
# The typing of the turn slots of the oracle of the route by one sort equation per slot (Section 14.10,
Lemma 14.47; Lemma 14.37)

A reference datum of the turn slots is typed at its start (`SlotSort`) when the product of its member and its
decorations carries the sort of the start reader of its label to the sort of its letter. A term is typed at the lifts
of its letters as soon as every reference datum of its letters is typed at its start (`typedSelL_of_slotSort`), and the
data of the turn slots of an expression are those of its word nodes (`turnDataL_eq_flatMap`); so the oracle table is
typed at the lifts of the turn coordinates as soon as every reference datum of the turn slots is
(`typedRefsL_of_slotSort`). At the start readers of the route, read at the marks of the variables, a reference datum
labelled `(v, 0)` by a variable `v` and typed at its start has its start at a reader variable whose label in a tuple in
range is a slot of the letter of the datum (`slotStart_of_slotSort`). So the turn tuple of the oracle of the route is at
the values of the products of the members and the decorations of its slots, every reference slot accepted, as soon as
every reference datum is labelled by a variable and typed at its start (`turnValuesAt_routeOracleExt_slots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Range

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ}

/-- **A tuple in range at a variable**: the tuple has a label at `v`, and when `v` is a reader variable of `c` that
label is a slot of its reader. -/
def RangeAt (c : CExpr R.signature) (y : List (Fin d)) (v : ℕ) : Prop :=
  ∃ u : Fin d, y[v]? = some u ∧ ∀ a, (CExpr.varKinds c)[v]? = some (some a) → u.val < R.readerCount a

/-- A tuple in range is in range at every variable. -/
theorem rangeAt_of_readsRange {c : CExpr R.signature} {y : List (Fin d)} (h : ReadsRange c y) {v : ℕ}
    (hv : v < nVars c) : RangeAt c y v := by
  have hvy : v < y.length := by rw [h.1]; exact hv
  refine ⟨y[v], List.getElem?_eq_getElem hvy, fun a ha => ?_⟩
  have hb := h.2 v a ha
  rw [List.getElem?_eq_getElem hvy] at hb
  simpa using hb

end Range

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (P : DecoProgram)

/-- **A reference datum typed at its start**: the product of its member and its decorations
carries the sort of the start reader of its label to the sort of its letter. -/
def SlotSort (d : ℕ × DecoLetter) : Prop :=
  RT.letterSort (T.lo ((st d.2.2.1).1 * (pv d.1 * decoPair hτ pv P d.2).right⁻¹) (st d.2.2.1).2) =
    RT.letterSort (loT d.2.1)

variable {T loT hτ st pv P}

/-- **A term is typed at the lifts of its letters when every reference datum of its letters is typed at its start.** -/
theorem typedSelL_of_slotSort (hpos : ∀ a, 0 < R₀.readerCount a)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) :
    ∀ (σ : DecoSel R₀ ℕ) (ls : List H),
      (∀ d, Sum.inl d ∈ selDataL T lo tl hreaders₀ P σ ls → SlotSort T loT hτ st pv P d) →
      TypedSelL T lo st (fun i => (pv i).right) P σ ls
  | .lit _, _, _ => trivial
  | .dupRef _ _ _ _, _, _ => trivial
  | .cat x y, ls, h => by
      refine ⟨typedSelL_of_slotSort hpos hreaders₀ hlo hdual hsd hmate x ls fun d hd => h d ?_,
        typedSelL_of_slotSort hpos hreaders₀ hlo hdual hsd hmate y _ fun d hd => h d ?_⟩
      · simp only [selDataL]
        exact List.mem_append_left _ hd
      · simp only [selDataL]
        exact List.mem_append_right _ hd
  | .ref j m b, ls, h => by
      have hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H),
          RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
            RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b) :=
        fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
      change TypesPort T lo st (fun i => (pv i).right) P (j, b) (ls.headD 1 * (pv m).right)
      rw [CutGraph.typesPort_iff_typedLetters st (fun i => (pv i).right) hsortR hlo hdual hsd hmate P j b
        (ls.headD 1) (pv m).right]
      intro u hu
      have he := map_decoPair_typedDecoPortWord (T := T) (lo := lo) (tl := tl) hτ pv hmate hdual P j b (ls.headD 1)
      have hm : (DecoLetter.erase u, decoPairU hτ.act hτ.mul pv u) ∈
          (typedDecoPortWord T lo tl P j b (ls.headD 1)).map
            (fun t => (DecoLetter.erase t, decoPair hτ pv P t)) := by
        rw [he]
        exact List.mem_map_of_mem hu
      obtain ⟨t, ht, het⟩ := List.mem_map.mp hm
      have hpair : decoPair hτ pv P t = decoPairU hτ.act hτ.mul pv u := congrArg Prod.snd het
      have hletter : t.1 = u.1 := congrArg (fun z => z.1.1) het
      have hlabel : t.2.1 = u.2.1 := congrArg (fun z => z.1.2) het
      have Ht := h (m, t) (by
        change Sum.inl (m, t) ∈ (typedDecoPortWord T lo tl P j b (ls.headD 1)).map
          (fun t => (Sum.inl (m, t) : SlotDatum RT))
        exact List.mem_map_of_mem ht)
      change RT.letterSort (T.lo ((st t.2.1).1 * (pv m * decoPair hτ pv P t).right⁻¹) (st t.2.1).2) =
        RT.letterSort (loT t.1) at Ht
      rw [hlabel, hletter, hpair, SemidirectProduct.mul_right] at Ht
      have hr : (decoPairU hτ.act hτ.mul pv u).right = (u.2.2.map fun a => (pv a).right).prod :=
        decoPairU_right hτ pv _
      rw [hr] at Ht
      exact Ht

variable (T lo tl) in
/-- **The data of the turn slots of an expression are those of its word nodes**, in order. -/
theorem turnDataL_eq_flatMap (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H)) (P : DecoProgram) :
    ∀ (c : CExpr R₀.signature) (off o : ℕ),
      turnDataL T lo tl hreaders₀ turns lifts P c off =
        (wordNodesFrom c off o).flatMap fun e =>
          selDataL T lo tl hreaders₀ P ((turns.lookup e.1).getD (.lit [])) (lifts.getD e.1 [])
  | .comp f g, off, o => by
      simp only [turnDataL, wordNodesFrom, List.flatMap_append]
      rw [← turnDataL_eq_flatMap hreaders₀ turns lifts P f off o,
        ← turnDataL_eq_flatMap hreaders₀ turns lifts P g _ _]
  | .tensor f g, off, o => by
      simp only [turnDataL, wordNodesFrom, List.flatMap_append]
      rw [← turnDataL_eq_flatMap hreaders₀ turns lifts P f off o,
        ← turnDataL_eq_flatMap hreaders₀ turns lifts P g _ _]
  | .table _ _ _, off, o => by simp [turnDataL, wordNodesFrom]
  | .identity _, off, o => by simp [turnDataL, wordNodesFrom]
  | .cup _, off, o => by simp [turnDataL, wordNodesFrom]
  | .cap _, off, o => by simp [turnDataL, wordNodesFrom]
  | .occ _, _, _ => by simp [turnDataL, wordNodesFrom]
  | .read _, _, _ => by simp [turnDataL, wordNodesFrom]
  | .select _, _, _ => by simp [turnDataL, wordNodesFrom]

/-- **The oracle table is typed at the lifts of the turn coordinates when every reference datum of the turn slots is
typed at its start**. -/
theorem typedRefsL_of_slotSort (hpos : ∀ a, 0 < R₀.readerCount a)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H)) (c : CExpr R₀.signature)
    (h : ∀ (m : ℕ) (d : ℕ × DecoLetter), (turnDataL T lo tl hreaders₀ turns lifts P c 0)[m]? = some (.inl d) →
      SlotSort T loT hτ st pv P d) :
    TypedRefsL T lo st (fun i => (pv i).right) P turns lifts c := by
  intro off hoff σ hσ
  have hmem : off ∈ (wordNodesFrom c 0 0).map Prod.fst := by
    rw [offsets_wordNodesFrom]; simp; omega
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
  refine typedSelL_of_slotSort (hτ := hτ) hpos hreaders₀ hlo hdual hsd hmate σ _ fun d hd => ?_
  have hdm : Sum.inl d ∈ turnDataL T lo tl hreaders₀ turns lifts P c 0 := by
    rw [turnDataL_eq_flatMap T lo tl hreaders₀ turns lifts P c 0 0]
    refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
    rw [hσ, Option.getD_some]
    exact hd
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp hdm
  exact h m d hm

end Generic

section Route

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

local notation "𝒳" => C.routeExpansion f conj rail table

variable {RT : RecordDatum L} [RT.PrincipalReaders] {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT (C.datum f conj).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (C.datum f conj).readerCount a) (ws : WordProgram)
  (Pd : DecoProgram) (turns : List (ℕ × DecoSel (C.datum f conj) ℕ)) (isLeaf : ℕ → Bool)
  (c : CExpr (C.datum f conj).signature)
  {loT : Letter → Fin RT.letters} {A : G → Matrix RT.Reg RT.Reg L.K}
  {act : G → RT.Perms → RT.Perms} {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist TL A act (C.datum f conj).readerCount hreaders₀ τ)

/-- **The start of a reference datum labelled by a variable and typed at its start**: at the start
readers of the route read at the marks of the variables, a datum whose label is `(v, 0)` for a variable `v` of `c` has
its start at the reader variable `v`, and in a tuple in range at `v` the label at `v` is a slot of the letter of the
datum. -/
theorem slotStart_of_slotSort (untyped : Fin RT.letters → Fin (C.datum f conj).letters)
    (hcount : ∀ a, (C.datum f conj).readerCount (untyped a) = RT.readerCount a) (mk : StartMarks)
    (hmk : mk.1 = varMarks (nVars c)) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) {d₀ : ℕ} (y : List (Fin d₀))
    (dl : ℕ × DecoLetter) (hrange : RangeAt c y dl.2.2.1.1) (h0 : dl.2.2.1.2 = 0) {x₀ : ℕ × ℕ}
    (hv : (x₀, dl.2.2.1.1) ∈ varLetters c 0 0)
    (hsort : SlotSort TL loT hτ (routeStart TL (𝒳) ws c mk (labelDefault (𝒳) Pd)) pv Pd dl) :
    dl.2.2.1.1 < nVars c ∧
      (∃ (a : Fin (C.datum f conj).letters) (π : G), (CExpr.liftOffsets TL (𝒳) ws c)[dl.2.2.1.1]? = some (some a, π)) ∧
      ∃ v : Fin d₀, y[dl.2.2.1.1]? = some v ∧ v.val < (C.datum f conj).readerCount (untyped (loT dl.2.1)) := by
  obtain ⟨-, hvlt, a, ha⟩ := varKinds_of_varLetters c 0 0 hv
  simp only [Nat.zero_add, Nat.sub_zero] at hvlt ha
  have hkv := varKinds_eq_offsets TL (𝒳) ws c
  have hvl : dl.2.2.1.1 < (CExpr.liftOffsets TL (𝒳) ws c).length := by
    rw [← List.length_map (f := Prod.fst), ← hkv]
    exact (List.getElem?_eq_some_iff.mp ha).1
  obtain ⟨⟨o, π⟩, hx⟩ : ∃ x, (CExpr.liftOffsets TL (𝒳) ws c)[dl.2.2.1.1]? = some x :=
    ⟨_, List.getElem?_eq_getElem hvl⟩
  have ho : o = some a := by
    have := ha
    rw [hkv, List.getElem?_map, hx] at this
    simpa using this
  subst ho
  refine ⟨hvlt, ⟨a, π, hx⟩, ?_⟩
  have hl : dl.2.2.1 = (dl.2.2.1.1, 0) := by rw [← h0]
  have hst : routeStart TL (𝒳) ws c mk (labelDefault (𝒳) Pd) dl.2.2.1 = (π, a) := by
    rw [hl]
    simp [routeStart, hmk, find?_varMarks (nVars c) hvlt, hx]
  unfold SlotSort at hsort
  rw [hst] at hsort
  set r := (pv dl.1 * decoPair hτ pv Pd dl.2).right
  have hcnt : (C.datum f conj).readerCount (untyped (loT dl.2.1)) = (C.datum f conj).readerCount a := by
    calc
      _ = RT.readerCount (loT dl.2.1) := hcount _
      _ = RT.slots (RT.letterSort (loT dl.2.1)) := RT.readerCount_eq_slots _
      _ = RT.slots (RT.letterSort (TL.lo (π * r⁻¹) a)) := congrArg RT.slots hsort.symm
      _ = RT.readerCount (TL.lo (π * r⁻¹) a) := (RT.readerCount_eq_slots _).symm
      _ = (C.datum f conj).readerCount a := hreaders₀ _ _
  obtain ⟨u, hu, hub⟩ := hrange
  exact ⟨u, hu, by rw [hcnt]; exact hub a ha⟩

/-- **The turn tuple of the oracle of the base of the route at the marks of the variables, from one condition per slot**
(Lemma 14.47): `turnValuesAt_routeOracleExt_marks` at the marks of the
variables of `c`, when the tuple is in range at the variables of the labels of the reference data, there is one datum
per turn coordinate, and every reference datum of the turn slots is labelled `(v, 0)` by a variable `v` of `c` and typed
at its start (`SlotSort`) by the values of the group words. -/
theorem turnValuesAt_routeOracleExt_slots {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
    (hpos : ∀ a, 0 < (C.datum f conj).readerCount a) {tl : Letter → G → Letter}
    (hlo : ∀ x l, loT (tl x l) = TL.lo l ((𝒳).letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ ((𝒳).letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, TL.σ ((𝒳).letterOf (dualLetter x)) = (TL.σ ((𝒳).letterOf x))⁻¹)
    (slot0 : (a : Fin (C.datum f conj).letters) → Fin ((C.datum f conj).readerCount a))
    (vals : ℕ → (C.datum f conj).Perms) (untyped : Fin RT.letters → Fin (C.datum f conj).letters)
    (hcount : ∀ a, (C.datum f conj).readerCount (untyped a) = RT.readerCount a)
    (base : List GroupWordNode) (hbase : base[0]? = some .one) (leaf : ℕ → RT.Perms × G) (M : ℕ)
    (mk : StartMarks) (hmk : mk.1 = varMarks (nVars c))
    {E : OExpr (C.datum f conj).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (𝒳) ws c = some (⟨[], [], E⟩, ps)) (wc : List ℕ) (y : List (Fin d))
    (hrange : ∀ (m : ℕ) (dl : ℕ × DecoLetter), (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (routeSlotLifts C f conj rail table TL ws c) Pd c 0)[m]? = some (.inl dl) → RangeAt c y dl.2.2.1.1)
    (hlen : (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
      (routeSlotLifts C f conj rail table TL ws c) Pd c 0).length = wc.length)
    (hslot : ∀ (m : ℕ) (dl : ℕ × DecoLetter), (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (routeSlotLifts C f conj rail table TL ws c) Pd c 0)[m]? = some (.inl dl) →
      dl.2.2.1.2 = 0 ∧ (∃ x₀, (x₀, dl.2.2.1.1) ∈ varLetters c 0 0) ∧
        SlotSort TL loT hτ (routeStart TL (𝒳) ws c mk (labelDefault (𝒳) Pd))
          (pairValue hτ.act hτ.mul base leaf) Pd dl) :
    TurnValuesAt (TurnRefOK (fun _ => true) (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (routeSlotLifts C f conj rail table TL ws c) Pd c 0)) (fun j => (TL.liftKinds 1 E).getD j .unit) wc ps
      (svOf (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (routeSlotLifts C f conj rail table TL ws c) Pd c 0))
      (turnValue G τ base Pd (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (routeSlotLifts C f conj rail table TL ws c) Pd c 0) leaf)
      (turnLit (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (routeSlotLifts C f conj rail table TL ws c) Pd c 0)) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL (𝒳).letterOf tl Pd)
          (tdReading (marksReading C.lo slot0 mk.1 y vals) loT untyped hcount
            (fun h => (pairValue hτ.act hτ.mul base leaf h).left) Pd act
            (fun i => (kappaList (typesTab TL (𝒳) (routeStart TL (𝒳) ws c mk (labelDefault (𝒳) Pd))
              (fun h => (pairValue hτ.act hτ.mul base leaf h).right) Pd)).getD i 1)))
        (routeOracleExt C f conj rail table TL hreaders₀ ws Pd turns
          (fun k => (pairValue hτ.act hτ.mul base leaf (k + M)).left) isLeaf c) c 0) :=
  turnValuesAt_routeOracleExt_marks C f conj rail table TL hreaders₀ ws Pd turns isLeaf c hτ hr hpos hlo hdual hsd
    slot0 vals untyped hcount base hbase leaf M (nVars c) mk hmk
    (typedRefsL_of_slotSort hpos hreaders₀ hlo hdual hsd hmate _ _ c fun m dl hm => (hslot m dl hm).2.2)
    hE wc y hlen fun m dl hm => by
      obtain ⟨h0, ⟨x₀, hv⟩, hs⟩ := hslot m dl hm
      exact ⟨h0, slotStart_of_slotSort C f conj rail table TL hreaders₀ ws Pd c hτ untyped hcount mk hmk _ y
        dl (hrange m dl hm) h0 hv hs⟩

end Route

end SymPlGH.Paper.Section14Record
