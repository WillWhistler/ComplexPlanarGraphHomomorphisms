module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivTypedTurnShape
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTurnsRecord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnData

/-!
# The data of the turn slots at the common subterms of the root context (Section 14.10, Lemma 14.47;
Lemma 14.37)

The word nodes of an expression sit at distinct leaves (`fst_eq_of_mem_wordNodesFrom`). So the common subterms of a
context have related data at their word nodes (`SiteCtx.NodesRel`) as soon as every word node of a common subterm of
the first filling and the word node at the mapped leaf of the second filling have related data
(`SiteCtx.nodesRel_of_pairs`). The lifts of the first filling read off those of the second at the mapped leaves
(`SiteCtx.liftsL`) agree with them there (`SiteCtx.liftsL_getD`).

At a closed record, at a context of `D⁺` and the evaluation expression whose word nodes of the common subterms of the
second filling are sent by the site map to the word nodes at the mapped leaves of `D⁺` (the site map of
`ctx_plus_eval`), the oracle table of the walk of `D⁺` over its decorated program and the oracle table of the
evaluation expression over the private decorated program, both followed by any nodes and under renamed members, have
related data at the common subterms (`nodesRel_ctx_record`), read at the lifts of the evaluation expression on both
sides, when every table of `D⁺` is a transport, no cap of `D⁺` is on a rail word, and the relation holds between every
reference datum of a public word node and its relabelled datum under the private member: the private node of a
reference and the nodes below it are the public ones relabelled, at the same addresses (`nodeData_rel_record`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The leaves of the word nodes -/

section Leaves

variable {n : ℕ} {S : CouponSignature n}

theorem range_of_mem_wordNodesFrom : ∀ (c : CExpr S) (off o : ℕ) (e : ℕ × ℕ × CExpr S),
    e ∈ wordNodesFrom c off o → o ≤ e.2.1 ∧ e.2.1 < o + leafCount c
  | .comp f g, off, o, e, he => by
      simp only [wordNodesFrom] at he
      rcases List.mem_append.mp he with he | he
      · have := range_of_mem_wordNodesFrom f _ _ e he; simp only [leafCount]; omega
      · have := range_of_mem_wordNodesFrom g _ _ e he; simp only [leafCount]; omega
  | .tensor f g, off, o, e, he => by
      simp only [wordNodesFrom] at he
      rcases List.mem_append.mp he with he | he
      · have := range_of_mem_wordNodesFrom f _ _ e he; simp only [leafCount]; omega
      · have := range_of_mem_wordNodesFrom g _ _ e he; simp only [leafCount]; omega
  | .table _ _ _, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he; subst he; simp [leafCount]
  | .identity _, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he; subst he; simp [leafCount]
  | .cup _, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he; subst he; simp [leafCount]
  | .cap _, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he; subst he; simp [leafCount]
  | .occ _, _, _, _, he | .read _, _, _, _, he | .select _, _, _, _, he => by simp [wordNodesFrom] at he

/-- **Two word nodes at the same leaf are the same word node.** -/
theorem fst_eq_of_mem_wordNodesFrom : ∀ (c : CExpr S) (off o : ℕ) {k₁ k₂ p : ℕ} {N₁ N₂ : CExpr S},
    (k₁, p, N₁) ∈ wordNodesFrom c off o → (k₂, p, N₂) ∈ wordNodesFrom c off o → k₁ = k₂ ∧ N₁ = N₂
  | .comp f g, off, o, k₁, k₂, p, N₁, N₂, h₁, h₂ => by
      simp only [wordNodesFrom] at h₁ h₂
      rcases List.mem_append.mp h₁ with h₁ | h₁ <;> rcases List.mem_append.mp h₂ with h₂ | h₂
      · exact fst_eq_of_mem_wordNodesFrom f _ _ h₁ h₂
      · have := range_of_mem_wordNodesFrom f _ _ _ h₁; have := range_of_mem_wordNodesFrom g _ _ _ h₂
        simp only at *; omega
      · have := range_of_mem_wordNodesFrom g _ _ _ h₁; have := range_of_mem_wordNodesFrom f _ _ _ h₂
        simp only at *; omega
      · exact fst_eq_of_mem_wordNodesFrom g _ _ h₁ h₂
  | .tensor f g, off, o, k₁, k₂, p, N₁, N₂, h₁, h₂ => by
      simp only [wordNodesFrom] at h₁ h₂
      rcases List.mem_append.mp h₁ with h₁ | h₁ <;> rcases List.mem_append.mp h₂ with h₂ | h₂
      · exact fst_eq_of_mem_wordNodesFrom f _ _ h₁ h₂
      · have := range_of_mem_wordNodesFrom f _ _ _ h₁; have := range_of_mem_wordNodesFrom g _ _ _ h₂
        simp only at *; omega
      · have := range_of_mem_wordNodesFrom g _ _ _ h₁; have := range_of_mem_wordNodesFrom f _ _ _ h₂
        simp only at *; omega
      · exact fst_eq_of_mem_wordNodesFrom g _ _ h₁ h₂
  | .table _ _ _, _, _, _, _, _, _, _, h₁, h₂ | .identity _, _, _, _, _, _, _, _, h₁, h₂
  | .cup _, _, _, _, _, _, _, _, h₁, h₂ | .cap _, _, _, _, _, _, _, _, h₁, h₂ => by
      simp only [wordNodesFrom, List.mem_singleton, Prod.mk.injEq] at h₁ h₂
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.2.trans h₂.2.2.symm⟩
  | .occ _, _, _, _, _, _, _, _, h₁, _ | .read _, _, _, _, _, _, _, _, h₁, _
  | .select _, _, _, _, _, _, _, _, h₁, _ => by simp [wordNodesFrom] at h₁

/-- **The lifts of the first filling read off those of the second** at the mapped leaves of the common subterms. -/
def SiteCtx.liftsL {H : Type} (K : SiteCtx S) (lifts' : List (List H)) : List (List H) :=
  (wordNodesFrom K.fillL 0 0).map fun e =>
    (((wordNodesFrom K.fillR 0 0).find? fun e' => decide (e'.2.1 = K.offMap 0 0 e.2.1)).map
      fun e' => lifts'.getD e'.1 []).getD []

/-- **The lifts read off the second filling agree with it at the mapped leaves.** -/
theorem SiteCtx.liftsL_getD {H : Type} (K : SiteCtx S) (lifts' : List (List H)) {kL pL kR pR : ℕ}
    {N N' : CExpr S} (hL : (kL, pL, N) ∈ wordNodesFrom K.fillL 0 0) (hR : (kR, pR, N') ∈ wordNodesFrom K.fillR 0 0)
    (hO : K.OffAtR 0 pR) (hM : pL = K.offMapR 0 0 pR) : (K.liftsL lifts').getD kL [] = lifts'.getD kR [] := by
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom _ hL
  have hoff : K.offMap 0 0 pL = pR := by rw [hM]; exact (K.offAt_offMapR 0 0 pR hO).2
  unfold SiteCtx.liftsL
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl, hg]
  simp only [Option.map_some, Option.getD_some, hoff]
  cases hf : (wordNodesFrom K.fillR 0 0).find? (fun e' => decide (e'.2.1 = pR)) with
  | none =>
      have := List.find?_eq_none.mp hf _ hR
      simp at this
  | some e'' =>
      have hp := List.find?_some hf
      have hm := List.mem_of_find?_eq_some hf
      simp only [decide_eq_true_eq] at hp
      obtain ⟨k'', p'', N''⟩ := e''
      simp only at hp
      subst hp
      simp only [Option.map_some, Option.getD_some]
      rw [(fst_eq_of_mem_wordNodesFrom _ 0 0 hm hR).1]

end Leaves

/-! ## Related data at the common subterms -/

section Ctx

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo lo' : Letter → Fin R₀.letters) (tl tl' : Letter → H → Letter)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (turns turns' : List (ℕ × DecoSel R₀ ℕ)) (lifts lifts' : List (List H)) (P P' : DecoProgram)
  (Rel : SlotDatum RT → SlotDatum RT → Prop)

/-- **Related data at the word nodes of the common subterms**, from related data at every word node of a common
subterm of the first filling and the word node at the mapped leaf of the second filling. -/
theorem SiteCtx.nodesRel_of_pairs : ∀ (K : SiteCtx R₀.signature) (offL offR oL oR : ℕ),
    (∀ (kL pL kR pR : ℕ) (N : CExpr R₀.signature), (kL, pL, N) ∈ wordNodesFrom K.fillL offL oL →
      (kR, pR, N) ∈ wordNodesFrom K.fillR offR oR → K.OffAtR oR pR → pL = K.offMapR oL oR pR →
      List.Forall₂ Rel (nodeData T lo tl hreaders₀ turns lifts P (kL, pL, N))
        (nodeData T lo' tl' hreaders₀ turns' lifts' P' (kR, pR, N))) →
    K.NodesRel T lo lo' tl tl' hreaders₀ turns turns' lifts lifts' P P' Rel offL offR oL oR
  | .leaf c, offL, offR, oL, oR, h => by
      intro j p N hj
      have hr := range_of_mem_wordNodesFrom c 0 0 _ hj
      simp only at hr
      refine h _ _ _ _ N ?_ ?_ ?_ ?_
      · simp only [SiteCtx.fillL]
        rw [wordNodesFrom_shift c offL oL]
        exact List.mem_map.mpr ⟨_, hj, by simp [Nat.add_comm]⟩
      · simp only [SiteCtx.fillR]
        rw [wordNodesFrom_shift c offR oR]
        exact List.mem_map.mpr ⟨_, hj, by simp [Nat.add_comm]⟩
      · simp only [SiteCtx.OffAtR]; omega
      · simp only [SiteCtx.offMapR]; omega
  | .hole _ _, _, _, _, _, _ => trivial
  | .comp f g, offL, offR, oL, oR, h => by
      refine ⟨SiteCtx.nodesRel_of_pairs f offL offR oL oR fun kL pL kR pR N hL hR hO hM => ?_,
        SiteCtx.nodesRel_of_pairs g _ _ _ _ fun kL pL kR pR N hL hR hO hM => ?_⟩
      · refine h kL pL kR pR N ?_ ?_ (Or.inl hO) ?_
        · simp only [SiteCtx.fillL, wordNodesFrom]; exact List.mem_append_left _ hL
        · simp only [SiteCtx.fillR, wordNodesFrom]; exact List.mem_append_left _ hR
        · simp only [SiteCtx.offMapR, if_pos hO.range.2]; exact hM
      · refine h kL pL kR pR N ?_ ?_ (Or.inr hO) ?_
        · simp only [SiteCtx.fillL, wordNodesFrom]; exact List.mem_append_right _ hL
        · simp only [SiteCtx.fillR, wordNodesFrom]; exact List.mem_append_right _ hR
        · have := hO.range
          simp only [SiteCtx.offMapR, if_neg (show ¬ pR < oR + leafCount f.fillR by omega)]; exact hM
  | .tensor f g, offL, offR, oL, oR, h => by
      refine ⟨SiteCtx.nodesRel_of_pairs f offL offR oL oR fun kL pL kR pR N hL hR hO hM => ?_,
        SiteCtx.nodesRel_of_pairs g _ _ _ _ fun kL pL kR pR N hL hR hO hM => ?_⟩
      · refine h kL pL kR pR N ?_ ?_ (Or.inl hO) ?_
        · simp only [SiteCtx.fillL, wordNodesFrom]; exact List.mem_append_left _ hL
        · simp only [SiteCtx.fillR, wordNodesFrom]; exact List.mem_append_left _ hR
        · simp only [SiteCtx.offMapR, if_pos hO.range.2]; exact hM
      · refine h kL pL kR pR N ?_ ?_ (Or.inr hO) ?_
        · simp only [SiteCtx.fillL, wordNodesFrom]; exact List.mem_append_right _ hL
        · simp only [SiteCtx.fillR, wordNodesFrom]; exact List.mem_append_right _ hR
        · have := hO.range
          simp only [SiteCtx.offMapR, if_neg (show ¬ pR < oR + leafCount f.fillR by omega)]; exact hM

end Ctx

/-! ## At a record -/

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)
  {RT : RecordDatum P.L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT P.R.letters H)
  (lo : Letter → Fin P.R.letters) (tl : Letter → H → Letter)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = P.R.readerCount a)

/-- **The first nodes of the private decorated program are those of `D⁺` relabelled.** -/
theorem node_privDecoPrefix (varOf : ℕ → ℕ) (r : Record) (hflat : Cat.flat r.program = flatD wl r.program) :
    ∀ j < (Cat.plusProgram r.program).length,
      (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).node j =
        relabelDeco (fun p => (varOf p.1, p.2)) ((Record.plusDecoProgram Cat wl K r).node j) := by
  intro j hj
  have hlPd : (Record.plusDecoProgram Cat wl K r).length = (Cat.plusProgram r.program).length := by
    have h := congrArg List.length (eraseDecorated_recordPlusDeco Cat wl K r hflat)
    unfold eraseDecorated at h
    rw [List.length_mapIdx] at h
    exact h
  unfold privDecoPrefix
  rw [DecoProgram.node_append _ _ (by rw [length_privPlusDeco, hlPd]; exact hj)]
  unfold Record.privPlusDeco DecoProgram.node
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (Record.plusDecoProgram Cat wl K r)[j]? <;> rfl

/-- **The data of the turn slots of a word node of the evaluation expression sent by the site map to a word node of
`D⁺` are related to those of the public word node**, datum by datum: the oracle table of the walk of `D⁺` over its
decorated program and the oracle table of the evaluation expression over the private decorated program, both followed
by any nodes and under renamed members, at lifts agreeing at the two offsets, when every table of the node is a
transport, no cap of the node is on a rail word, the relation holds between every reference datum of a reference of
the public node (to a node of the program of `D⁺` or to the leaf of its own of the node) under its member and the
relabelled datum under the private member, and between every explicit datum and itself. -/
theorem nodeData_rel_record (varOf : ℕ → ℕ) (r : Record) (hflat : Cat.flat r.program = flatD wl r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (rail : Letter → Bool) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ) (Q Q' : DecoProgram)
    {e e' : ℕ × ℕ × CExpr P.R.signature} (he' : e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (hmap : Record.privSiteMap Cat Ev K starts r e' = some e)
    (hT : ∀ l s t, e.2.2 = .table l s t → l = Cat.transLabel)
    (hrail : ∀ q, e.2.2 = .cap q → railWord rail (portWordAt (Record.evalProgram Cat Ev K r) q) = false)
    (f f' : ℕ → ℕ) (lifts lifts' : List (List H)) (hlifts : lifts'.getD e'.1 [] = lifts.getD e.1 [])
    (Rel : SlotDatum RT → SlotDatum RT → Prop)
    (hR : ∀ (j : ℕ) (b : Bool) (l : H) (t : DecoLetter),
      (j < (Cat.plusProgram r.program).length ∨ j = (Record.plusDecoProgram Cat wl K r).length + e.1) →
      t ∈ typedDecoPortWord T lo tl (Record.plusP0R Cat wl K r ++ Q) j b l →
      Rel (Sum.inl (f e.1, t)) (Sum.inl (f' e'.1, relabelLetterD (fun p => (varOf p.1, p.2)) t)))
    (hlit : ∀ x, Rel (Sum.inr x) (Sum.inr x)) :
    List.Forall₂ Rel
      (nodeData T lo tl hreaders₀ (renameMembers f (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusP0R Cat wl K r ++ Q) e)
      (nodeData T lo tl hreaders₀ (renameMembers f' (privTurns (Record.evalProgram Cat Ev K r) rail Cat.transLabel
          slL dlL cb (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length
          (Record.evalWith Cat Ev K starts r).2)) lifts'
        (Record.privP0 Cat Ev wl K starts varOf r ++ Q') e') := by
  obtain ⟨he, hN⟩ := privSiteMap_spec Cat Ev K starts r hst hsP hsQ he' hmap
  have hev := plusProgram_append_privIsl Cat Ev K r
  have hlPd : (Record.plusDecoProgram Cat wl K r).length = (Cat.plusProgram r.program).length := by
    have h := congrArg List.length (eraseDecorated_recordPlusDeco Cat wl K r hflat)
    unfold eraseDecorated at h
    rw [List.length_mapIdx] at h
    exact h
  have hlPd' : (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length =
      (Cat.plusProgram r.program ++ Record.privIsl Cat Ev K r).length := by
    rw [length_privDecoPrefix, length_privPlusDeco, hlPd, List.length_append]
  have hpb : (Record.plusD Cat K r).PortsBelow (Cat.plusProgram r.program).length :=
    Record.plusWith_portsBelow Cat (Record.runStarts Cat K r) K r hwt hcov
  have hpe := portsBelow_of_mem_wordNodes _ _ 0 0 hpb e he
  have hports : (∀ q, e.2.2 = .cup q → q.1 < (Cat.plusProgram r.program).length) ∧
      (∀ q, e.2.2 = .cap q → q.1 < (Cat.plusProgram r.program).length) ∧
      ∀ l s t, e.2.2 = .table l s t → t.1 < (Cat.plusProgram r.program).length := by
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun l s t hq => ?_⟩
    · rw [hq] at hpe; exact hpe
    · rw [hq] at hpe; exact hpe
    · rw [hq] at hpe; exact hpe.2
  have hlab : Record.privExtraLab Cat Ev K starts varOf r e' =
      (fun p : ℕ × ℕ => (varOf p.1, p.2)) (Record.wordExtraLab Cat K r e) := by
    unfold Record.privExtraLab
    rw [hmap]
  have hrail' : ∀ q, e.2.2 = .cap q →
      railWord rail (portWordAt (Cat.plusProgram r.program ++ Record.privIsl Cat Ev K r) q) = false := by
    intro q hq
    rw [hev]
    exact hrail q hq
  have H0 := nodeData_rel_shape T lo tl hreaders₀ (Cat.plusProgram r.program) (Record.privIsl Cat Ev K r) rail
    Cat.transLabel slL dlL cb (Record.plusDecoProgram Cat wl K r)
    (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)) hlPd hlPd'
    (fun p => (varOf p.1, p.2)) (node_privDecoPrefix Cat Ev wl K varOf r hflat)
    (Record.wordExtraLab Cat K r) (Record.privExtraLab Cat Ev K starts varOf r) (Record.plusD Cat K r)
    (Record.evalWith Cat Ev K starts r).2 Q Q' he he' hN.symm hlab hports hT hrail' f f' lifts lifts' hlifts Rel
    (fun j b l t hj ht => hR j b l t (by rw [hlPd] at hj ⊢; exact hj) ht) hlit
  rw [hev] at H0
  exact H0

/-- **The common subterms of the root context have related data of their turn slots** (the premise `hN` of
`turnDataL_ctx`): at a context whose first filling is `D⁺` and whose second filling is the evaluation expression, every
word node of a common subterm of the second filling sent by the site map to the word node of `D⁺` at the mapped leaf
(the site map of `ctx_plus_eval`), the oracle table of the walk of `D⁺` over its decorated program read at the lifts of
the evaluation expression at the mapped leaves (`SiteCtx.liftsL`) and the oracle table of the evaluation expression
over the private decorated program at its lifts, both programs followed by any nodes and both tables under renamed
members, when every table of `D⁺` is a transport, no cap of `D⁺` is on a rail word, the relation holds between every
reference datum of a reference of a public word node and its relabelled datum under the private member, and between
every explicit datum and itself. -/
theorem nodesRel_ctx_record (varOf : ℕ → ℕ) (r : Record) (hflat : Cat.flat r.program = flatD wl r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (rail : Letter → Bool) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ) (Q Q' : DecoProgram)
    (Kc : SiteCtx P.R.signature) (hKL : Kc.fillL = Record.plusD Cat K r)
    (hKR : Kc.fillR = (Record.evalWith Cat Ev K starts r).2)
    (hS : ∀ (k o : ℕ) (N : CExpr P.R.signature), (k, o, N) ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0 →
        Kc.OffAtR 0 o → ∃ k', (k', Kc.offMapR 0 0 o, N) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 ∧
          Record.privSiteMap Cat Ev K starts r (k, o, N) = some (k', Kc.offMapR 0 0 o, N))
    (hT : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0, ∀ l s t, e.2.2 = .table l s t → l = Cat.transLabel)
    (hrail : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0, ∀ q, e.2.2 = .cap q →
      railWord rail (portWordAt (Record.evalProgram Cat Ev K r) q) = false)
    (f f' : ℕ → ℕ) (lifts' : List (List H)) (Rel : SlotDatum RT → SlotDatum RT → Prop)
    (hR : ∀ e' e, e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0 →
      Record.privSiteMap Cat Ev K starts r e' = some e → ∀ (j : ℕ) (b : Bool) (l : H) (t : DecoLetter),
      (j < (Cat.plusProgram r.program).length ∨ j = (Record.plusDecoProgram Cat wl K r).length + e.1) →
      t ∈ typedDecoPortWord T lo tl (Record.plusP0R Cat wl K r ++ Q) j b l →
      Rel (Sum.inl (f e.1, t)) (Sum.inl (f' e'.1, relabelLetterD (fun p => (varOf p.1, p.2)) t)))
    (hlit : ∀ x, Rel (Sum.inr x) (Sum.inr x)) :
    Kc.NodesRel T lo lo tl tl hreaders₀ (renameMembers f (Record.plusTurnsR Cat wl K r))
      (renameMembers f' (privTurns (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
        (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length
        (Record.evalWith Cat Ev K starts r).2))
      (Kc.liftsL lifts') lifts' (Record.plusP0R Cat wl K r ++ Q) (Record.privP0 Cat Ev wl K starts varOf r ++ Q')
      Rel 0 0 0 0 := by
  refine SiteCtx.nodesRel_of_pairs _ _ _ _ _ _ _ _ _ _ _ _ _ Kc 0 0 0 0 fun kL pL kR pR N hL hR' hO hM => ?_
  have hR'' := hR'
  rw [hKR] at hR''
  obtain ⟨k', hk', hs⟩ := hS kR pR N hR'' hO
  rw [← hM] at hk' hs
  have hL' := hL
  rw [hKL] at hL'
  obtain ⟨rfl, -⟩ := fst_eq_of_mem_wordNodesFrom _ 0 0 hk' hL'
  have he := (privSiteMap_spec Cat Ev K starts r hst hsP hsQ hR'' hs).1
  exact nodeData_rel_record Cat Ev wl K starts T lo tl hreaders₀ varOf r hflat hwt hcov hst hsP hsQ rail slL dlL cb
    Q Q' hR'' hs (hT _ he) (hrail _ he) f f' (Kc.liftsL lifts') lifts'
    (Kc.liftsL_getD lifts' hL hR' hO hM).symm Rel (hR _ _ hR'' hs) hlit

end Record

end SymPlGH.Paper.Section14Record
