module

public import SymPlGH.Evaluation.Odd.Record.ReaderPrincipal
public import SymPlGH.Even.Direct.TD.TDKappa
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalCompressed

/-!
# The turn tuples at the values of the group words

Lemmas 14.34 and 14.37 (the position of a letter is the slot image of its start variable under the product
of the decorations on its path from the root of the piece), read at the typed datum
(Lemmas 13.25, 13.27 and 14.37). A turn tuple is at the values of the group words (`TurnValuesAt`)
when it has one label per turn coordinate,
each a slot `i` of a reader `x`: at an explicit slot the selected letter `⟨x, i⟩` is the explicit one; at a reference
slot the global slot `⟨x, i⟩` is the image, under the value of the group word of the slot, of the global slot of the
start read at the start variable of the slot by its reader. The global slot fixes the number of the slot, so such a
tuple is determined by the values, the explicit slots, the start variables and the tuple of the variables
(`eq_of_turnValuesAt`).

The turn tuple of the typed oracle is at the values of the products of the members and the decorations of its slots
(`turnValuesAt_typed`). So when every live labelling reads a turn tuple at the same values (`LiveTurnValues`), every
live labelling reads the turn tuple of the oracle (`agrees_of_liveTurnValues`), the hypothesis `hlive` of the entry.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Turn tuples at the values of the group words -/

section Values

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {d : ℕ}

/-- **A turn tuple at the values of the group words** (Lemmas 13.27, 14.34 and 14.37): the tuple `t` has one
label per turn coordinate `wc`, every label a slot `i` of a reader `x`; at an explicit slot (`lit m = some e`) the
selected letter `⟨x, i⟩` is `e`; at a reference slot (`lit m = none`) accepted by `refOK` the global slot `⟨x, i⟩` is
the image under the value `V m` of the global slot of the start, read at the variable `sv m` of the tuple `y` by its
reader `xs`, the kind of the coordinate of the variable. At `refOK := fun _ => True` every reference slot is read so;
the rails, summed letters without starts (Lemma 14.37), are the reference slots left out at the route. -/
def TurnValuesAt (refOK : ℕ → Prop) (kind : ℕ → LabShape RT.letters) (wc ps : List ℕ) (sv : ℕ → ℕ)
    (V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))) (lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a)))
    (y t : List (Fin d)) : Prop :=
  t.length = wc.length ∧ ∀ m < wc.length, ∃ (u : Fin d) (x : Fin RT.letters) (i : Fin (RT.readerCount x)),
    t[m]? = some u ∧ u.val = i.val ∧
      (∀ e, lit m = some e → (⟨x, i⟩ : Σ a : Fin RT.letters, Fin (RT.readerCount a)) = e) ∧
      (lit m = none → refOK m → ∃ (xs : Fin RT.letters) (is : Fin (RT.readerCount xs)),
        kind (ps.getD (sv m) 0) = .reader xs ∧ (y[sv m]?).map Fin.val = some is.val ∧
        (⟨RT.letterSort x, RT.readerSlot x i⟩ : Σ s, Fin (RT.slots s)) = V m ⟨RT.letterSort xs, RT.readerSlot xs is⟩)

/-- **A turn tuple at the values of the group words at the kinds of its coordinates**: a turn tuple at the values of
the group words whose label at every coordinate `wc[m]` is a slot of the reader of the kind of the coordinate. -/
def TurnValuesAtK (refOK : ℕ → Prop) (kind : ℕ → LabShape RT.letters) (wc ps : List ℕ) (sv : ℕ → ℕ)
    (V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))) (lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a)))
    (y t : List (Fin d)) : Prop :=
  t.length = wc.length ∧ ∀ m (hm : m < wc.length), ∃ (u : Fin d) (x : Fin RT.letters) (i : Fin (RT.readerCount x)),
    t[m]? = some u ∧ kind wc[m] = .reader x ∧ u.val = i.val ∧
      (∀ e, lit m = some e → (⟨x, i⟩ : Σ a : Fin RT.letters, Fin (RT.readerCount a)) = e) ∧
      (lit m = none → refOK m → ∃ (xs : Fin RT.letters) (is : Fin (RT.readerCount xs)),
        kind (ps.getD (sv m) 0) = .reader xs ∧ (y[sv m]?).map Fin.val = some is.val ∧
        (⟨RT.letterSort x, RT.readerSlot x i⟩ : Σ s, Fin (RT.slots s)) = V m ⟨RT.letterSort xs, RT.readerSlot xs is⟩)

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} (code : G ↪ Fin d)
  (hr : ∀ a, readers a ≤ d)
/-- **A turn tuple at the values of the group words is determined** by the values, the explicit slots, the start
variables and the tuple of the variables: the global slot of a label fixes its number. -/
theorem eq_of_turnValuesAt [RT.PrincipalReaders] {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ} {sv : ℕ → ℕ}
    {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))} {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))}
    {y t t' : List (Fin d)} (h : TurnValuesAt (fun _ => True) kind wc ps sv V lit y t)
    (h' : TurnValuesAt (fun _ => True) kind wc ps sv V lit y t') : t = t' := by
  obtain ⟨hl, hv⟩ := h
  obtain ⟨hl', hv'⟩ := h'
  apply List.ext_getElem?
  intro m
  by_cases hm : m < wc.length
  · obtain ⟨u, x, i, hu, hui, hlit, href⟩ := hv m hm
    obtain ⟨u', x', i', hu', hui', hlit', href'⟩ := hv' m hm
    rw [hu, hu']
    have hii : (i : ℕ) = (i' : ℕ) := by
      cases hlm : lit m with
      | some e =>
          exact congrArg (fun q : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) => (q.2 : ℕ))
            ((hlit e hlm).trans (hlit' e hlm).symm)
      | none =>
          obtain ⟨xs, is, hks, hys, hval⟩ := href hlm trivial
          obtain ⟨xs', is', hks', hys', hval'⟩ := href' hlm trivial
          have hxs : xs = xs' := LabShape.reader.inj (hks.symm.trans hks')
          subst hxs
          have his : is = is' := Fin.ext (Option.some.inj (hys.symm.trans hys'))
          subst his
          have hv2 := congrArg (fun q : (Σ s, Fin (RT.slots s)) => (q.2 : ℕ)) (hval.trans hval'.symm)
          simpa only [RecordDatum.readerSlot_val] using hv2
    exact congrArg some (Fin.ext (hui.trans (hii.trans hui'.symm)))
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]


end Values

/-! ## The turn tuple of the typed oracle -/

section Oracle

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **The explicit slot of a turn slot**: its typed selected letter at an explicit datum, none at a reference. -/
def turnLit (data : List (SlotDatum RT)) (m : ℕ) : Option (Σ a : Fin RT.letters, Fin (RT.readerCount a)) :=
  match data[m]? with
  | some (.inr e) => some e
  | _ => none

variable (H τ) in
/-- **The value of the group word of a turn slot at the lifts**: the value of the product of its member and its
decorations, appended to the group words `base` (`productWords`, `turnEntries`), at the leaves `leaf`. -/
def turnValue (base : List GroupWordNode) (P : DecoProgram) (data : List (SlotDatum RT)) (leaf : ℕ → RT.Perms × H)
    (m : ℕ) : Equiv.Perm (Σ s, Fin (RT.slots s)) :=
  liftValue τ (productWords base (turnEntries H base P data)).1 leaf
    ((productWords base (turnEntries H base P data)).2.getD m 0)

/-- **The start variable of a turn slot**: at a reference datum, the variable of the first start mark of the label of
its typed letter; `0` elsewhere. -/
def turnStartVar (marks : List ((ℕ × ℕ) × ℕ)) (data : List (SlotDatum RT)) (m : ℕ) : ℕ :=
  match data[m]? with
  | some (.inl dl) => ((marks.find? fun s => s.1 == dl.2.2.1).map Prod.snd).getD 0
  | _ => 0

/-- **The reference slots read by their starts**: a turn slot whose reference datum, if any, is accepted by `refOff`.
-/
def TurnRefOK (refOff : ℕ × DecoLetter → Bool) (data : List (SlotDatum RT)) (m : ℕ) : Prop :=
  ∀ dl, data[m]? = some (.inl dl) → refOff dl = true

variable (loT) in
/-- **The typed letter of a slot datum**: the typed letter of a reference datum, the letter of an explicit one. -/
def slotLetter : SlotDatum RT → Fin RT.letters
  | .inl dl => loT dl.2.1
  | .inr x => x.1

/-- **Every turn of the typed oracle is a slot of the typed letter of its datum at the values of the group words**
(Lemmas 13.27, 14.34 and 14.37): when the oracle values are typed at the lifts `lifts` of their turn
coordinates (`TypedRefsL`), the turn `m` of the tuple read from the typed oracle is a slot `i` of the typed letter of
its datum; at an explicit slot the selected letter is the explicit one; at a reference slot whose datum `refOff`
accepts the global slot of `i` is the image of the global slot of the start under the value of the product of the
member and the decorations of the slot, at start variables read by the start readers of their labels (`hstart`). -/
theorem turnSlot_typed [RT.PrincipalReaders] {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (hpos : ∀ a, 0 < readers a)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (P : DecoProgram) (base : List GroupWordNode) (hbase : base[0]? = some .one) (leaf : ℕ → RT.Perms × H)
    (κ : ℕ → H)
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) P i u →
      TypesNode T lo st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) P i (κ i))
    (turns : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H)) (c : CExpr R₀.signature)
    (htyped : TypedRefsL T lo st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) P turns lifts c)
    (kind : ℕ → LabShape RT.letters) (ps : List ℕ) (sv : ℕ → ℕ) (y : List (Fin d)) (refOff : ℕ × DecoLetter → Bool)
    (hstart : ∀ m dl, (turnDataL T lo tl hreaders₀ turns lifts P c 0)[m]? = some (.inl dl) → refOff dl = true →
      kind (ps.getD (sv m) 0) = .reader (T.lo (st dl.2.2.1).1 (st dl.2.2.1).2) ∧
        (y[sv m]?).map Fin.val = some (D₀.start dl.2.2.1 (untyped (loT dl.2.1))).val) :
    ∀ m sd, (turnDataL T lo tl hreaders₀ turns lifts P c 0)[m]? = some sd →
      ∃ (u : Fin d) (i : Fin (RT.readerCount (slotLetter loT sd))),
        (oracleTurns hr (decoAlg (typedDecoProgram T lo tl P)
            (tdReading D₀ loT untyped hcount (fun h => (pairValue hτ.act hτ.mul base leaf h).left) P act κ))
          (fun off => tdOracleL T lo hreaders₀ P
            (tableOracle turns fun m => (pairValue hτ.act hτ.mul base leaf m).left) lifts off) c 0)[m]? = some u ∧
        u.val = i.val ∧
        (∀ e, turnLit (turnDataL T lo tl hreaders₀ turns lifts P c 0) m = some e →
          (⟨slotLetter loT sd, i⟩ : Σ a : Fin RT.letters, Fin (RT.readerCount a)) = e) ∧
        (turnLit (turnDataL T lo tl hreaders₀ turns lifts P c 0) m = none →
          TurnRefOK refOff (turnDataL T lo tl hreaders₀ turns lifts P c 0) m →
          ∃ (xs : Fin RT.letters) (is : Fin (RT.readerCount xs)),
            kind (ps.getD (sv m) 0) = .reader xs ∧ (y[sv m]?).map Fin.val = some is.val ∧
            (⟨RT.letterSort (slotLetter loT sd), RT.readerSlot (slotLetter loT sd) i⟩ : Σ s, Fin (RT.slots s)) =
              turnValue H τ base P (turnDataL T lo tl hreaders₀ turns lifts P c 0) leaf m ⟨RT.letterSort xs,
                  RT.readerSlot xs is⟩) := by
  set data := turnDataL T lo tl hreaders₀ turns lifts P c 0 with hdata
  have key := oracleTurnsL_typed hτ st hr hpos hreaders₀ hlo hdual hsd D₀ untyped hcount P
    (pairValue hτ.act hτ.mul base leaf) κ hκ turns lifts c htyped c 0 (by omega)
  intro m sd hdm
  obtain ⟨t, ht, e, htv, hrel⟩ := forall₂_getElem? key hdm
  cases sd with
  | inr x =>
      change e = x at hrel
      subst hrel
      refine ⟨t, e.2, ht, htv, fun e' he' => ?_, fun he' _ => ?_⟩
      · simp only [turnLit, hdm, Option.some.injEq] at he'
        exact he'
      · simp [turnLit, hdm] at he'
  | inl dl =>
      obtain ⟨x, i⟩ := e
      obtain ⟨he1, is, his, heq⟩ := hrel
      change x = loT dl.2.1 at he1
      subst he1
      refine ⟨t, i, ht, htv, fun e' he' => by simp [turnLit, hdm] at he', fun _ hok => ?_⟩
      -- the product node of the slot
      have hes : ∀ e ∈ turnEntries H base P data, e.1 < base.length ∧ ∀ h ∈ e.2, h < base.length := by
        intro e he
        obtain ⟨sd', -, rfl⟩ := List.mem_map.mp he
        cases sd' with
        | inl dl' =>
            refine ⟨guardAddr_lt hbase _, fun h hh => ?_⟩
            obtain ⟨h', -, rfl⟩ := List.mem_map.mp hh
            exact guardAddr_lt hbase _
        | inr _ => exact ⟨(List.getElem?_eq_some_iff.mp hbase).1, fun h hh => absurd hh List.not_mem_nil⟩
      obtain ⟨-, -, hval⟩ := productWords_spec
        (fun j => (⟨(leaf j).1, (leaf j).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H)) _ base hes
      have hent : (turnEntries H base P data)[m]? =
          some (guardAddr base dl.1, (dl.2.2.2.map (decoOfAddr H P)).map (guardAddr base)) := by
        simp [turnEntries, hdm]
      obtain ⟨w, hw, hwv⟩ := hval m _ hent
      obtain ⟨hks, hy⟩ := hstart m dl hdm (hok dl hdm)
      refine ⟨T.lo (st dl.2.2.1).1 (st dl.2.2.1).2, Fin.cast (RT.readerCount_eq_slots _).symm is, hks,
        by simp only [hy, Fin.val_cast, his], ?_⟩
      rw [show RT.readerSlot (T.lo (st dl.2.2.1).1 (st dl.2.2.1).2) (Fin.cast (RT.readerCount_eq_slots _).symm is) = is
        from Fin.ext (by rw [RT.readerSlot_val, Fin.val_cast])]
      change (⟨RT.letterSort (loT dl.2.1), RT.readerSlot (loT dl.2.1) i⟩ : Σ s, Fin (RT.slots s)) = _
      unfold turnValue
      rw [heq, show (productWords base (turnEntries H base P data)).2.getD m 0 = w by
        rw [List.getD_eq_getElem?_getD, hw, Option.getD_some]]
      rw [pairValue_list hτ.act hτ.mul, ← listHom_apply hτ.act hτ.mul]
      congr 2
      change _ = groupWordValue (productWords base (turnEntries H base P data)).1
        (fun j => (⟨(leaf j).1, (leaf j).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H)) w
      rw [hwv, groupWordValue_guardAddr hbase, List.map_map]
      unfold decoPair
      congr 1
      rw [List.map_map]
      apply congrArg List.prod
      refine List.map_congr_left fun k _ => ?_
      exact (groupWordValue_guardAddr hbase _ _).symm

/-- **The typed value of a term has one selected letter per datum of the term.** -/
theorem length_den_typedSelL_map (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
    (P : DecoProgram) (D : DecoReading RT) (val : ℕ → RT.Perms) :
    ∀ (σ : DecoSel R₀ ℕ) (ls : List H),
      (DecoSel.den (typedDecoProgram T lo tl P) D (typedSelL T lo hreaders₀ P (σ.map val) ls)).length =
        (selDataL T lo tl hreaders₀ P σ ls).length
  | .lit s, ls => by simp [DecoSel.map, typedSelL, selDataL, DecoSel.den]
  | .ref j m b, ls => by
      simp only [DecoSel.map, typedSelL, selDataL, DecoSel.den_ref, decoWordAt_typedDecoProgram, List.length_map,
        length_typedDecoPortWord_eq]
  | .cat x y, ls => by
      simp only [DecoSel.map, typedSelL, selDataL, DecoSel.den_cat, List.length_append, decoSelLetters_map,
        length_den_typedSelL_map hreaders₀ P D val x, length_den_typedSelL_map hreaders₀ P D val y]
  | .dupRef _ _ _ _, _ => rfl

/-- **The turn tuple of the typed oracle has one turn per datum of the turn slots.** -/
theorem length_oracleTurns_tdOracleL {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram) (D : DecoReading RT)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms) (lifts : List (List H)) :
    ∀ (c : CExpr R₀.signature) (off : ℕ),
      (oracleTurns hr (decoAlg (typedDecoProgram T lo tl P) D)
        (fun off => tdOracleL T lo hreaders₀ P (tableOracle turns val) lifts off) c off).length =
      (turnDataL T lo tl hreaders₀ turns lifts P c off).length := by
  have word : ∀ off, (selTurns hr ((decoAlg (typedDecoProgram T lo tl P) D).den
      (tdOracleL T lo hreaders₀ P (tableOracle turns val) lifts off))).length =
      (selDataL T lo tl hreaders₀ P ((turns.lookup off).getD (.lit [])) (lifts.getD off [])).length := by
    intro off
    rw [length_selTurns]
    exact length_den_typedSelL_map hreaders₀ P D val _ _
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro off
      simp only [oracleTurns, turnDataL, List.length_append, ihf, ihg]
  | tensor f g ihf ihg =>
      intro off
      simp only [oracleTurns, turnDataL, List.length_append, ihf, ihg]
  | table _ _ _ => intro off; exact word off
  | identity _ => intro off; exact word off
  | cup _ => intro off; exact word off
  | cap _ => intro off; exact word off
  | occ _ => intro _; rfl
  | read _ => intro _; rfl
  | select _ => intro _; rfl

/-- **The turn slots have one datum per turn coordinate when the typed oracle fits the expression** (`hlen` of
`turnValuesAt_typed`). -/
theorem length_turnDataL_of_fits {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram) (D : DecoReading RT)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms) (lifts : List (List H))
    (X : CompressedExpansion R₀.signature) (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ)
    (Q : CExpr R₀.signature → (decoAlg (typedDecoProgram T lo tl P) D).Sel → Prop) (c : CExpr R₀.signature)
    (hfit : OracleFits wp (decoAlg (typedDecoProgram T lo tl P) D)
      (fun off => tdOracleL T lo hreaders₀ P (tableOracle turns val) lifts off) Q c 0) :
    (turnDataL T lo tl hreaders₀ turns lifts P c 0).length = (wordCoords ws X wp c).length := by
  rw [← length_oracleTurns_tdOracleL hr hreaders₀ P D turns val lifts c 0, length_oracleTurns hr c 0 hfit,
    length_wordCoords]

/-- **The turn tuple of the typed oracle is at the values of the group words** (Lemmas 13.27, 14.34 and 14.37):
when the oracle values are typed at the lifts `lifts` of their turn coordinates (`TypedRefsL`), with one datum per
turn coordinate, the tuple read from the typed oracle is at the values of the products of the members and the
decorations of its slots, with the explicit slots of the explicit data, at start variables read by the start readers
of their labels at the reference data `refOff` accepts (`hstart`, `TurnRefOK`). -/
theorem turnValuesAt_typed [RT.PrincipalReaders] {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (hpos : ∀ a, 0 < readers a)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (P : DecoProgram) (base : List GroupWordNode) (hbase : base[0]? = some .one) (leaf : ℕ → RT.Perms × H)
    (κ : ℕ → H)
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) P i u →
      TypesNode T lo st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) P i (κ i))
    (turns : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H)) (c : CExpr R₀.signature)
    (htyped : TypedRefsL T lo st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) P turns lifts c)
    (kind : ℕ → LabShape RT.letters) (wc ps : List ℕ) (sv : ℕ → ℕ) (y : List (Fin d))
    (hlen : (turnDataL T lo tl hreaders₀ turns lifts P c 0).length = wc.length) (refOff : ℕ × DecoLetter → Bool)
    (hstart : ∀ m dl, (turnDataL T lo tl hreaders₀ turns lifts P c 0)[m]? = some (.inl dl) → refOff dl = true →
      kind (ps.getD (sv m) 0) = .reader (T.lo (st dl.2.2.1).1 (st dl.2.2.1).2) ∧
        (y[sv m]?).map Fin.val = some (D₀.start dl.2.2.1 (untyped (loT dl.2.1))).val) :
    TurnValuesAt (TurnRefOK refOff (turnDataL T lo tl hreaders₀ turns lifts P c 0)) kind wc ps sv
      (turnValue H τ base P (turnDataL T lo tl hreaders₀ turns lifts P c 0) leaf)
      (turnLit (turnDataL T lo tl hreaders₀ turns lifts P c 0)) y
      (oracleTurns hr (decoAlg (typedDecoProgram T lo tl P)
          (tdReading D₀ loT untyped hcount (fun h => (pairValue hτ.act hτ.mul base leaf h).left) P act κ))
        (fun off => tdOracleL T lo hreaders₀ P
          (tableOracle turns fun m => (pairValue hτ.act hτ.mul base leaf m).left) lifts off) c 0) := by
  refine ⟨(length_oracleTurns_tdOracleL hr hreaders₀ P _ turns _ lifts c 0).trans hlen, fun m hm => ?_⟩
  have hm' : m < (turnDataL T lo tl hreaders₀ turns lifts P c 0).length := by rw [hlen]; exact hm
  obtain ⟨sd, hdm⟩ : ∃ sd, (turnDataL T lo tl hreaders₀ turns lifts P c 0)[m]? = some sd :=
    ⟨_, List.getElem?_eq_getElem hm'⟩
  obtain ⟨u, i, hu, hui, hlit, href⟩ := turnSlot_typed hτ st hr hpos hreaders₀ hlo hdual hsd D₀ untyped hcount P base
    hbase leaf κ hκ turns lifts c htyped kind ps sv y refOff hstart m sd hdm
  exact ⟨u, slotLetter loT sd, i, hu, hui, hlit, href⟩

/-- **The turn tuple of the typed oracle is at the values of the group words, at the kinds of its coordinates**
(`TurnValuesAtK`): as `turnValuesAt_typed`, when the kind of every turn coordinate is the reader of the typed letter of
its datum (`hkind`). -/
theorem turnValuesAtK_typed [RT.PrincipalReaders] {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (hpos : ∀ a, 0 < readers a)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (P : DecoProgram) (base : List GroupWordNode) (hbase : base[0]? = some .one) (leaf : ℕ → RT.Perms × H)
    (κ : ℕ → H)
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) P i u →
      TypesNode T lo st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) P i (κ i))
    (turns : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H)) (c : CExpr R₀.signature)
    (htyped : TypedRefsL T lo st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) P turns lifts c)
    (kind : ℕ → LabShape RT.letters) (wc ps : List ℕ) (sv : ℕ → ℕ) (y : List (Fin d))
    (hlen : (turnDataL T lo tl hreaders₀ turns lifts P c 0).length = wc.length)
    (hkind : ∀ m sd, (turnDataL T lo tl hreaders₀ turns lifts P c 0)[m]? = some sd →
      ∀ hm : m < wc.length, kind wc[m] = .reader (slotLetter loT sd)) (refOff : ℕ × DecoLetter → Bool)
    (hstart : ∀ m dl, (turnDataL T lo tl hreaders₀ turns lifts P c 0)[m]? = some (.inl dl) → refOff dl = true →
      kind (ps.getD (sv m) 0) = .reader (T.lo (st dl.2.2.1).1 (st dl.2.2.1).2) ∧
        (y[sv m]?).map Fin.val = some (D₀.start dl.2.2.1 (untyped (loT dl.2.1))).val) :
    TurnValuesAtK (TurnRefOK refOff (turnDataL T lo tl hreaders₀ turns lifts P c 0)) kind wc ps sv
      (turnValue H τ base P (turnDataL T lo tl hreaders₀ turns lifts P c 0) leaf)
      (turnLit (turnDataL T lo tl hreaders₀ turns lifts P c 0)) y
      (oracleTurns hr (decoAlg (typedDecoProgram T lo tl P)
          (tdReading D₀ loT untyped hcount (fun h => (pairValue hτ.act hτ.mul base leaf h).left) P act κ))
        (fun off => tdOracleL T lo hreaders₀ P
          (tableOracle turns fun m => (pairValue hτ.act hτ.mul base leaf m).left) lifts off) c 0) := by
  refine ⟨(length_oracleTurns_tdOracleL hr hreaders₀ P _ turns _ lifts c 0).trans hlen, fun m hm => ?_⟩
  have hm' : m < (turnDataL T lo tl hreaders₀ turns lifts P c 0).length := by rw [hlen]; exact hm
  obtain ⟨sd, hdm⟩ : ∃ sd, (turnDataL T lo tl hreaders₀ turns lifts P c 0)[m]? = some sd :=
    ⟨_, List.getElem?_eq_getElem hm'⟩
  obtain ⟨u, i, hu, hui, hlit, href⟩ := turnSlot_typed hτ st hr hpos hreaders₀ hlo hdual hsd D₀ untyped hcount P base
    hbase leaf κ hκ turns lifts c htyped kind ps sv y refOff hstart m sd hdm
  exact ⟨u, slotLetter loT sd, i, hu, hkind m sd hdm hm, hui, hlit, href⟩

end Oracle

end SymPlGH.Record.Direct
