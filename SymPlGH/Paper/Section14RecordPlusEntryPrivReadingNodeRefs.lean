module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingNodeTurns
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksLifts

/-!
# The references of the two oracles at a word node and its image under the site map (Section 14.10; proof of
Lemma 14.37)

The two oracle tables at a word node of the evaluation expression and at its image under the site map have the same
shape (`privTurnAt_shape_record`). Their references read the same letters; they read the same starts and the same
values of the decorations as soon as the words of the public nodes they read carry labels with the same start readers
and starts in the two readings and decorations of equal values (`RefsSat`); and a public reference is typed at the
lift it is read from as soon as the public table is typed at the lifts of its letters (`TypedSelL`) and these lifts
run from one lift along its letters (`selPairAt_of_shape_typed`). Then the two typed oracle values have the same slots
(`selTurns_siteMap_typed`, the hypothesis `hnodeL` of `turnSlice_refl_lifts`), the twists of the nodes being twists
typing them wherever one does (`kappaOf`; `selTurns_siteMap_kappa`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Refs

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **Every reference of a term reads a node with the property `Q`.** -/
def RefsSat (Q : ℕ → Prop) : DecoSel R₀ ℕ → Prop
  | .lit _ => True
  | .ref j _ _ => Q j
  | .cat x y => RefsSat Q x ∧ RefsSat Q y
  | .dupRef _ _ _ _ => True

theorem refsSat_catAll (Q : ℕ → Prop) : ∀ xs : List (DecoSel R₀ ℕ), (∀ x ∈ xs, RefsSat Q x) →
    RefsSat Q (DecoSel.catAll xs)
  | [], _ => trivial
  | x :: xs, h => ⟨h x (by simp), refsSat_catAll Q xs fun y hy => h y (by simp [hy])⟩

theorem refsSat_mono {Q Q' : ℕ → Prop} (hQ : ∀ j, Q j → Q' j) : ∀ σ : DecoSel R₀ ℕ, RefsSat Q σ → RefsSat Q' σ
  | .lit _, _ => trivial
  | .ref j _ _, h => hQ j h
  | .cat x y, h => ⟨refsSat_mono hQ x h.1, refsSat_mono hQ y h.2⟩
  | .dupRef _ _ _ _, _ => trivial

theorem refsSat_of_forall {Q : ℕ → Prop} (hQ : ∀ j, Q j) : ∀ σ : DecoSel R₀ ℕ, RefsSat Q σ
  | .lit _ => trivial
  | .ref j _ _ => hQ j
  | .cat x y => ⟨refsSat_of_forall hQ x, refsSat_of_forall hQ y⟩
  | .dupRef _ _ _ _ => trivial

/-- **Terms of the same shape whose second term reads nodes with `Q` have the shape with `Q`.** -/
theorem selShape_refsSat {Rj : ℕ → ℕ → ℕ → ℕ → Prop} (Q : ℕ → Prop) :
    ∀ {σ' σ : DecoSel R₀ ℕ}, SelShape Rj σ' σ → RefsSat Q σ →
      SelShape (fun j' m' j m => Rj j' m' j m ∧ Q j) σ' σ
  | _, _, .lit s, _ => .lit s
  | _, _, .ref b hr, h => .ref b ⟨hr, h⟩
  | _, _, .cat hx hy, h => .cat (selShape_refsSat Q hx h.1) (selShape_refsSat Q hy h.2)

end Refs

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- **A port without letters is typed at every lift.** -/
theorem typesPort_of_length_zero (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H)
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (P : DecoProgram) (j : ℕ) (b : Bool)
    (h0 : (decoWordAt P j b).length = 0) (l m : H) :
    TypesPort T lo st tw P (j, b) (l * m) := by
  rw [CutGraph.typesPort_iff_typedLetters st tw hsortR hlo hdual hsd hmate P j b l m]
  intro u hu
  have hnil : typedDecoWordAt T lo tl (decoWordAt P j b) l = [] :=
    List.eq_nil_of_length_eq_zero (by rw [length_typedDecoWordAt]; exact h0)
  rw [hnil] at hu
  cases hu

/-- **Terms of the same shape are read alike with the public references typed**: when the public term is typed at
the lifts `ls` of its letters (`TypedSelL`) and these run from the lift `l` along its letters, every public reference
is typed at the lift it is read from, times the twist of its member. -/
theorem selPairAt_of_shape_typed (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H)
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (P : DecoProgram) {Rj : ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ {σ' σ : DecoSel R₀ ℕ}, SelShape Rj σ' σ → ∀ (ls : List H) (l : H),
      ls.take (decoSelLetters lo P σ).length = runLifts l ((decoSelLetters lo P σ).map T.σ) →
      TypedSelL T lo st tw P σ ls →
      SelPairAt T lo (fun j' m' j m b l => Rj j' m' j m ∧ TypesPort T lo st tw P (j, b) (l * tw m)) P σ' σ l
  | _, _, .lit s, _, _, _, _ => rfl
  | _, _, @SelShape.ref _ _ _ j' m' j m b hr, ls, l, hrun, hty => by
      refine ⟨rfl, hr, ?_⟩
      by_cases h0 : (decoWordAt P j b).length = 0
      · exact typesPort_of_length_zero (tl := tl) st tw hsortR hlo hdual hsd hmate P j b h0 l (tw m)
      · have hty' : TypesPort T lo st tw P (j, b) (ls.headD 1 * tw m) := hty
        have hl : ls.headD 1 = l := by
          simp only [decoSelLetters] at hrun
          rcases hw : decoWordAt P j b with _ | ⟨t, w⟩
          · exact (h0 (by rw [hw]; rfl)).elim
          · rw [hw] at hrun
            cases ls with
            | nil => simp [runLifts] at hrun
            | cons x ls' =>
                simp only [List.map_cons, List.length_cons, List.take_succ_cons, runLifts, List.cons.injEq] at hrun
                simp [hrun.1]
        rw [hl] at hty'
        exact hty'
  | _, _, @SelShape.cat _ _ _ x' x y' y hx hy, ls, l, hrun, hty => by
      rw [decoSelLetters, List.length_append, runLifts_map_append] at hrun
      have hx' : ls.take (decoSelLetters lo P x).length = runLifts l ((decoSelLetters lo P x).map T.σ) := by
        have h' := congrArg (List.take (decoSelLetters lo P x).length) hrun
        rwa [List.take_take, Nat.min_eq_left (by omega),
          List.take_left' (by rw [length_runLifts, List.length_map])] at h'
      have hy' : (ls.drop (decoSelLetters lo P x).length).take (decoSelLetters lo P y).length =
          runLifts (wordPerm T.σ (decoSelLetters lo P x) * l) ((decoSelLetters lo P y).map T.σ) := by
        have h' := congrArg (List.drop (decoSelLetters lo P x).length) hrun
        rwa [List.drop_take, Nat.add_sub_cancel_left,
          List.drop_left' (by rw [length_runLifts, List.length_map])] at h'
      exact ⟨selPairAt_of_shape_typed st tw hsortR hlo hdual hsd hmate P hx ls l hx' hty.1,
        selPairAt_of_shape_typed st tw hsortR hlo hdual hsd hmate P hy _ _ hy' hty.2⟩

end Typed

section Agree

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H G : Type}

/-- **The words of a node read alike in the two readings**: every letter of the word of the node `j` of the
decorated program `P₀` carries a label whose image under `varOf` has in the second reading the start reader and the
starts of the label in the first, and decorations of equal values. -/
def RefWordAgrees (P₀ : DecoProgram) (varOf : ℕ → ℕ) (st st' : ℕ × ℕ → H × Fin R₀.letters)
    (D₀ D₀' : DecoReading R₀) (pv pv' : ℕ → G) (j : ℕ) : Prop :=
  ∀ t ∈ P₀.word j, (st' (varOf t.2.1.1, t.2.1.2) = st t.2.1 ∧
      ∀ a, (D₀'.start (varOf t.2.1.1, t.2.1.2) a).val = (D₀.start t.2.1 a).val) ∧
    ∀ h ∈ t.2.2, pv' h = pv h

/-- A letter of the word of a port in either orientation has the label and the decorations of a letter of the word
of its node. -/
theorem exists_mem_word_of_mem_decoWordAt {P : DecoProgram} {j : ℕ} {b : Bool} {t : DecoLetter}
    (ht : t ∈ decoWordAt P j b) : ∃ t₀ ∈ P.word j, t₀.2 = t.2 := by
  cases b
  · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at ht
    obtain ⟨t₀, h₀, rfl⟩ := ht
    exact ⟨t₀, h₀, rfl⟩
  · exact ⟨t, ht, rfl⟩

/-- **The words of every node read alike** when every letter node of the program carries a label read alike and
every decoration of the program has equal values. -/
theorem refWordAgrees_of_nodes {P₀ : DecoProgram} {varOf : ℕ → ℕ} {st st' : ℕ × ℕ → H × Fin R₀.letters}
    {D₀ D₀' : DecoReading R₀} {pv pv' : ℕ → G}
    (hlab : ∀ p, DecoNode.letter p ∈ P₀ → st' (varOf p.2.1, p.2.2) = st p.2 ∧
      ∀ a, (D₀'.start (varOf p.2.1, p.2.2) a).val = (D₀.start p.2 a).val)
    (hdec : ∀ h ∈ P₀.decos, pv' h = pv h) (j : ℕ) :
    RefWordAgrees P₀ varOf st st' D₀ D₀' pv pv' j := by
  intro t ht
  obtain ⟨p, hp, -, hl⟩ := exists_letterNode_of_mem_word P₀ j t ht
  rw [hl]
  exact ⟨hlab p hp, fun h hh => hdec h (mem_decos_of_word P₀ j t ht h hh)⟩

end Agree

section Node

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)
variable {RT : RecordDatum P.L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT P.R.letters H} {A : H → Matrix RT.Reg RT.Reg P.L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = P.R.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act P.R.readerCount hreaders τ)
  (lo : Letter → Fin P.R.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  (st : ℕ × ℕ → H × Fin P.R.letters) (D₀ : DecoReading P.R) (un : Fin RT.letters → Fin P.R.letters)
  (hcount : ∀ a, P.R.readerCount (un a) = RT.readerCount a) (hun : ∀ x, RT.readerCount x = P.R.readerCount (un x))

/-- **The private turn slots at a word node are its public turn slots**, read from a lift along which the lifts of the
public table run, when the public table is typed at these lifts and the words of the public nodes it reads are read
alike in the two readings. -/
theorem untypeSel_den_siteMapT (hpos : ∀ a, 0 < P.R.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (st' : ℕ × ℕ → H × Fin P.R.letters) (D₀' : DecoReading P.R)
    (pv pv' : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ κ' : ℕ → H)
    (varOf : ℕ → ℕ) (r : Record) (hflat : Cat.flat r.program = flatD wl r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (rail : Letter → Bool) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ)
    {e e' : ℕ × ℕ × CExpr P.R.signature} (he' : e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (hmap : Record.privSiteMap Cat Ev K starts r e' = some e)
    (hT : ∀ l s t, e.2.2 = .table l s t → l = Cat.transLabel)
    (hrail : ∀ q, e.2.2 = .cap q → railWord rail (portWordAt (Record.evalProgram Cat Ev K r) q) = false)
    (Pp Pp' : DecoProgram)
    (hP : ∀ j < (Record.plusP0R Cat wl K r).length, Pp.word j = (Record.plusP0R Cat wl K r).word j)
    (hP' : ∀ j < (Record.privP0 Cat Ev wl K starts varOf r).length,
      Pp'.word j = (Record.privP0 Cat Ev wl K starts varOf r).word j)
    (hκ : ∀ i v, TypesNode T lo st (fun h => (pv h).right) Pp i v → TypesNode T lo st (fun h => (pv h).right) Pp i (κ i))
    (hκ' : ∀ i v, TypesNode T lo st' (fun h => (pv' h).right) Pp' i v →
      TypesNode T lo st' (fun h => (pv' h).right) Pp' i (κ' i))
    (hpv : pv' e'.1 = pv e.1)
    (hrefs : RefsSat (RefWordAgrees (Record.plusP0R Cat wl K r) varOf st st' D₀ D₀' pv pv')
      (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 :
        DecoSel P.R ℕ))
    (ls : List H) (l : H)
    (hrun : ls.take (decoSelLetters lo Pp (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel
        (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 : DecoSel P.R ℕ)).length =
      runLifts l ((decoSelLetters lo Pp (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel
        (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 : DecoSel P.R ℕ)).map T.σ))
    (hty : TypedSelL T lo st (fun h => (pv h).right) Pp (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel
      (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2) ls) :
    untypeSel P.R.readerCount un hun (DecoSel.den (typedDecoProgram T lo tl Pp')
        (tdReading D₀' loT un hcount (fun h => (pv' h).left) Pp' act κ')
        (typedSelZ T lo hreaders Pp'
          ((privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
            (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1
            e'.2.2).map fun m => (pv' m).left) l)) =
      untypeSel P.R.readerCount un hun (DecoSel.den (typedDecoProgram T lo tl Pp)
        (tdReading D₀ loT un hcount (fun h => (pv h).left) Pp act κ)
        (typedSelZ T lo hreaders Pp
          ((wordTurnAt (Cat.plusProgram r.program) Cat.transLabel (Record.plusDecoProgram Cat wl K r).length
            e.1 e.2.2).map fun m => (pv m).left) l)) := by
  have hS := privTurnAt_shape_record Cat Ev wl K starts varOf r hflat hwt hcov hst hsP hsQ rail slL dlL cb
    he' hmap hT hrail
  obtain ⟨he, hN⟩ := privSiteMap_spec Cat Ev K starts r hst hsP hsQ he' hmap
  have hlPd : (Record.plusDecoProgram Cat wl K r).length = (Cat.plusProgram r.program).length := by
    have h := congrArg List.length (eraseDecorated_recordPlusDeco Cat wl K r hflat)
    unfold eraseDecorated at h
    rw [List.length_mapIdx] at h
    exact h
  have hpb : (Record.plusD Cat K r).PortsBelow (Cat.plusProgram r.program).length :=
    Record.plusWith_portsBelow Cat (Record.runStarts Cat K r) K r hwt hcov
  have hpe := portsBelow_of_mem_wordNodes _ _ 0 0 hpb e he
  have hq : (∀ q, e.2.2 = .cup q → q.1 < (Record.plusDecoProgram Cat wl K r).length) ∧
      ∀ q, e.2.2 = .cap q → q.1 < (Record.plusDecoProgram Cat wl K r).length := by
    refine ⟨fun q hc => ?_, fun q hc => ?_⟩ <;> rw [hlPd] <;> rw [hc] at hpe <;> exact hpe
  have hlenP : (Record.plusP0R Cat wl K r).length =
      (Record.plusDecoProgram Cat wl K r).length + nWord (Record.plusD Cat K r) := by
    unfold Record.plusP0R wordExtras
    rw [List.length_append, List.length_map, ← List.length_map (f := Prod.fst), offsets_wordNodesFrom,
      List.length_range']
  have hlenP' : (Record.privP0 Cat Ev wl K starts varOf r).length =
      (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length +
        nWord (Record.evalWith Cat Ev K starts r).2 := by
    unfold Record.privP0 privDecoProgram wordExtras
    rw [List.length_append, List.length_map, ← List.length_map (f := Prod.fst), offsets_wordNodesFrom,
      List.length_range']
  have hbase : (Record.plusDecoProgram Cat wl K r).length ≤
      (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length := by
    rw [length_privDecoPrefix, length_privPlusDeco]; omega
  have hoff := (lt_of_mem_wordNodesFrom _ 0 0 he).2
  have hoff' := (lt_of_mem_wordNodesFrom _ 0 0 he').2
  have hR := refsLt_wordTurnAt (Cat.plusProgram r.program) Cat.transLabel (Record.plusDecoProgram Cat wl K r).length
    e.1 (Record.plusP0R Cat wl K r).length e.2.2 hq (by rw [hlenP]; omega) (by rw [hlenP]; omega)
  have hR' := refsLt_privTurnAt (R₀ := P.R) (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
    (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1
    (Record.privP0 Cat Ev wl K starts varOf r).length e'.2.2
    (by rw [← hN]; exact ⟨fun q hc => by have := hq.1 q hc; omega, fun q hc => by have := hq.2 q hc; omega⟩)
    (by rw [hlenP']; omega) (by rw [hlenP']; omega) (by rw [← hN]; exact hT)
  have hS2 := selShape_refsSat _ (selShape_bounds _ _ hS hR' hR) hrefs
  have hsortR : ∀ (l₁ l₂ : H) (a b : Fin P.R.letters) (v : H),
      RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
        RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b) :=
    fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
  have hPair := selPairAt_of_shape_typed (tl := tl) (loT := loT) st (fun h => (pv h).right) hsortR hlo hdual hsd
    hmate Pp hS2 ls l hrun hty
  refine untypeSel_den_pairAt hτ lo tl loT st D₀ un hcount hun hpos hlo hmate hdual hsd st' D₀'
    Pp Pp' pv pv' κ κ' hκ hκ' _ ?_ _ _ l hPair
  intro j' m' j m b l' hjm
  obtain ⟨⟨⟨⟨hw, hm', hm⟩, hj', hj⟩, hQ⟩, htyp⟩ := hjm
  subst hm' hm
  have hw' : Pp'.word j' = (Pp.word j).map (relabelLetterD fun p => (varOf p.1, p.2)) := by
    rw [hP' j' hj', hP j hj, hw]
  have hdw := decoWordAt_relabel (fun p : ℕ × ℕ => (varOf p.1, p.2)) hw' b
  have hQk : ∀ k (hk : k < (decoWordAt Pp j b).length),
      (st' (varOf (decoWordAt Pp j b)[k].2.1.1, (decoWordAt Pp j b)[k].2.1.2) = st (decoWordAt Pp j b)[k].2.1 ∧
        ∀ a, (D₀'.start (varOf (decoWordAt Pp j b)[k].2.1.1, (decoWordAt Pp j b)[k].2.1.2) a).val =
          (D₀.start (decoWordAt Pp j b)[k].2.1 a).val) ∧
      ∀ h ∈ (decoWordAt Pp j b)[k].2.2, pv' h = pv h := by
    intro k hk
    obtain ⟨t₀, ht₀, he₀⟩ := exists_mem_word_of_mem_decoWordAt (List.getElem_mem hk)
    rw [hP j hj] at ht₀
    have := hQ t₀ ht₀
    rw [he₀] at this
    exact this
  refine ⟨?_, ?_, ?_, htyp⟩
  · rw [hdw, List.map_map]; rfl
  · intro k hk hk'
    simp only [hdw, List.getElem_map]
    exact (hQk k hk).1
  · intro k hk hk'
    unfold decoPairU
    simp only [hdw, List.getElem_map]
    rw [hpv]
    congr 1
    exact congrArg List.prod (List.map_congr_left fun h hh => (hQk k hk).2 h hh)

include hun in
/-- **The two typed oracle values at a word node and its image under the site map have the same slots** (the
hypothesis `hnodeL` of `turnSlice_refl_lifts`), typed at the lifts `ls` of the public word node: when these run from a
lift along the letters of the public table, the public table is typed at them (`TypedSelL`), the member values at the
two word nodes agree and the words of the public nodes read by the public table are read alike in the two readings
(`RefWordAgrees`). -/
theorem selTurns_siteMap_typed {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (hpos : ∀ a, 0 < P.R.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (st' : ℕ × ℕ → H × Fin P.R.letters) (D₀' : DecoReading P.R)
    (pv pv' : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ κ' : ℕ → H)
    (varOf : ℕ → ℕ) (r : Record) (hflat : Cat.flat r.program = flatD wl r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (rail : Letter → Bool) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ)
    {e e' : ℕ × ℕ × CExpr P.R.signature} (he' : e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (hmap : Record.privSiteMap Cat Ev K starts r e' = some e)
    (hT : ∀ l s t, e.2.2 = .table l s t → l = Cat.transLabel)
    (hrail : ∀ q, e.2.2 = .cap q → railWord rail (portWordAt (Record.evalProgram Cat Ev K r) q) = false)
    (Pp Pp' : DecoProgram)
    (hP : ∀ j < (Record.plusP0R Cat wl K r).length, Pp.word j = (Record.plusP0R Cat wl K r).word j)
    (hP' : ∀ j < (Record.privP0 Cat Ev wl K starts varOf r).length,
      Pp'.word j = (Record.privP0 Cat Ev wl K starts varOf r).word j)
    (hκ : ∀ i v, TypesNode T lo st (fun h => (pv h).right) Pp i v → TypesNode T lo st (fun h => (pv h).right) Pp i (κ i))
    (hκ' : ∀ i v, TypesNode T lo st' (fun h => (pv' h).right) Pp' i v →
      TypesNode T lo st' (fun h => (pv' h).right) Pp' i (κ' i))
    (hpv : pv' e'.1 = pv e.1)
    (hrefs : RefsSat (RefWordAgrees (Record.plusP0R Cat wl K r) varOf st st' D₀ D₀' pv pv')
      (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 :
        DecoSel P.R ℕ))
    (ls : List H) (l : H)
    (hrun : ls.take (decoSelLetters lo Pp (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel
        (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 : DecoSel P.R ℕ)).length =
      runLifts l ((decoSelLetters lo Pp (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel
        (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 : DecoSel P.R ℕ)).map T.σ))
    (hty : TypedSelL T lo st (fun h => (pv h).right) Pp (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel
      (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2) ls) :
    selTurns hr (DecoSel.den (typedDecoProgram T lo tl Pp')
        (tdReading D₀' loT un hcount (fun h => (pv' h).left) Pp' act κ')
        (typedSelL T lo hreaders Pp' (tableOracle (privTurns (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL
          cb (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length
          (Record.evalWith Cat Ev K starts r).2) (fun m => (pv' m).left) e'.1) ls)) =
      selTurns hr (DecoSel.den (typedDecoProgram T lo tl Pp)
        (tdReading D₀ loT un hcount (fun h => (pv h).left) Pp act κ)
        (typedSelL T lo hreaders Pp (tableOracle (wordTurns (Cat.plusProgram r.program) Cat.transLabel
          (Record.plusDecoProgram Cat wl K r).length (Record.plusD Cat K r)) (fun m => (pv m).left) e.1) ls)) := by
  obtain ⟨he, -⟩ := privSiteMap_spec Cat Ev K starts r hst hsP hsQ he' hmap
  have hlet := decoSelLetters_siteMapP Cat Ev wl K starts lo varOf r hflat hwt hcov hst hsP hsQ rail slL dlL cb he' hmap
    hT hrail Pp Pp' hP hP'
  unfold tableOracle
  rw [lookup_privTurns _ rail _ slL dlL cb _ _ he', lookup_wordTurns _ _ _ _ he, Option.getD_some, Option.getD_some,
    typedSelL_eq_typedSelZ T lo hreaders Pp _ ls l (by rw [decoSelLetters_map]; exact hrun),
    typedSelL_eq_typedSelZ T lo hreaders Pp' _ ls l (by rw [decoSelLetters_map, hlet]; exact hrun)]
  exact selTurns_eq_of_untypeSel un hun hr (untypeSel_den_siteMapT Cat Ev wl K starts hτ lo tl loT st D₀ un hcount
    hun hpos hlo hmate hdual hsd st' D₀' pv pv' κ κ' varOf r hflat hwt hcov hst hsP hsQ rail slL dlL cb he' hmap hT
    hrail Pp Pp' hP hP' hκ hκ' hpv hrefs ls l hrun hty)

include hun in
/-- **The two typed oracle values at a word node and its image under the site map have the same slots**, the twists
of the nodes of the two decorated programs typing them wherever a twist does (`kappaOf`). -/
theorem selTurns_siteMap_kappa {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (hpos : ∀ a, 0 < P.R.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (st' : ℕ × ℕ → H × Fin P.R.letters) (D₀' : DecoReading P.R)
    (pv pv' : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (varOf : ℕ → ℕ) (r : Record) (hflat : Cat.flat r.program = flatD wl r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (rail : Letter → Bool) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ)
    {e e' : ℕ × ℕ × CExpr P.R.signature} (he' : e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (hmap : Record.privSiteMap Cat Ev K starts r e' = some e)
    (hT : ∀ l s t, e.2.2 = .table l s t → l = Cat.transLabel)
    (hrail : ∀ q, e.2.2 = .cap q → railWord rail (portWordAt (Record.evalProgram Cat Ev K r) q) = false)
    (Pp Pp' : DecoProgram)
    (hP : ∀ j < (Record.plusP0R Cat wl K r).length, Pp.word j = (Record.plusP0R Cat wl K r).word j)
    (hP' : ∀ j < (Record.privP0 Cat Ev wl K starts varOf r).length,
      Pp'.word j = (Record.privP0 Cat Ev wl K starts varOf r).word j)
    (hpv : pv' e'.1 = pv e.1)
    (hrefs : RefsSat (RefWordAgrees (Record.plusP0R Cat wl K r) varOf st st' D₀ D₀' pv pv')
      (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 :
        DecoSel P.R ℕ))
    (ls : List H) (l : H)
    (hrun : ls.take (decoSelLetters lo Pp (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel
        (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 : DecoSel P.R ℕ)).length =
      runLifts l ((decoSelLetters lo Pp (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel
        (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 : DecoSel P.R ℕ)).map T.σ))
    (hty : TypedSelL T lo st (fun h => (pv h).right) Pp (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel
      (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2) ls) :
    selTurns hr (DecoSel.den (typedDecoProgram T lo tl Pp')
        (tdReading D₀' loT un hcount (fun h => (pv' h).left) Pp' act
          (kappaOf T lo st' (fun h => (pv' h).right) Pp'))
        (typedSelL T lo hreaders Pp' (tableOracle (privTurns (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL
          cb (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length
          (Record.evalWith Cat Ev K starts r).2) (fun m => (pv' m).left) e'.1) ls)) =
      selTurns hr (DecoSel.den (typedDecoProgram T lo tl Pp)
        (tdReading D₀ loT un hcount (fun h => (pv h).left) Pp act (kappaOf T lo st (fun h => (pv h).right) Pp))
        (typedSelL T lo hreaders Pp (tableOracle (wordTurns (Cat.plusProgram r.program) Cat.transLabel
          (Record.plusDecoProgram Cat wl K r).length (Record.plusD Cat K r)) (fun m => (pv m).left) e.1) ls)) :=
  selTurns_siteMap_typed Cat Ev wl K starts hτ lo tl loT st D₀ un hcount hun hr hpos hlo hmate hdual hsd st' D₀' pv pv'
    _ _ varOf r hflat hwt hcov hst hsP hsQ rail slL dlL cb he' hmap hT hrail Pp Pp' hP hP'
    (typesNode_kappaOf T lo st _ Pp) (typesNode_kappaOf T lo st' _ Pp') hpv hrefs ls l hrun hty

end Node

end SymPlGH.Paper.Section14Record
