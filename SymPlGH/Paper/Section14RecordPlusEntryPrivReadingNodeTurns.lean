module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingNodeLifts
public import SymPlGH.Paper.Section14RecordPlusPorts
public import SymPlGH.Even.Direct.DenProducers
public import SymPlGH.Even.Direct.DenNodeRuns

/-!
# The slots of the two oracles at a word node and its image under the site map (Section 14.10; proof of Lemma 14.23)

The references of the oracle tables of `D⁺` and of the evaluation expression at an ordinary word node read nodes of
their decorated programs with the leaves of the word nodes (`refsLt_wordTurnAt`, `refsLt_privTurnAt`), so the shape of
the two tables (`privTurnAt_shape_record`) holds with these bounds (`selShape_bounds`), and it holds over any
decorated programs extending those (`untypeSel_den_siteMapP`). Read at the running lifts of the letters of the public
table from a lift, the two typed oracle values have the same slots (`hnodeL_siteMap`): the hypothesis `hnodeL` of
`turnSlice_refl_lifts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Bounds

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **Every reference of a term reads a node below `N`.** -/
def RefsLt (N : ℕ) : DecoSel R₀ ℕ → Prop
  | .lit _ => True
  | .ref j _ _ => j < N
  | .cat x y => RefsLt N x ∧ RefsLt N y
  | .dupRef _ _ _ _ => True

theorem refsLt_catAll (N : ℕ) : ∀ xs : List (DecoSel R₀ ℕ), (∀ x ∈ xs, RefsLt N x) → RefsLt N (DecoSel.catAll xs)
  | [], _ => trivial
  | x :: xs, h => ⟨h x (by simp), refsLt_catAll N xs fun y hy => h y (by simp [hy])⟩

theorem refsLt_cupSegs (N n : ℕ) (b : Bool) (m : ℕ) (hn : n < N) : RefsLt N (cupSegs [(n, b, m)] : DecoSel R₀ ℕ) := by
  unfold cupSegs
  exact refsLt_catAll N _ (by simp [RefsLt, hn])

/-- **Terms of the same shape whose references read nodes below two bounds have the shape with the bounds.** -/
theorem selShape_bounds {Rj : ℕ → ℕ → ℕ → ℕ → Prop} (N' N : ℕ) :
    ∀ {σ' σ : DecoSel R₀ ℕ}, SelShape Rj σ' σ → RefsLt N' σ' → RefsLt N σ →
      SelShape (fun j' m' j m => Rj j' m' j m ∧ j' < N' ∧ j < N) σ' σ
  | _, _, .lit s, _, _ => .lit s
  | _, _, .ref b hr, h1, h2 => .ref b ⟨hr, h1, h2⟩
  | _, _, .cat hx hy, h1, h2 => .cat (selShape_bounds N' N hx h1.1 h2.1) (selShape_bounds N' N hy h1.2 h2.2)

variable (ws : WordProgram)

theorem segNode_lt (base off N : ℕ) (q : ℕ × Bool) (hq : q.1 < base) (hoff : base + off < N) (hb : base ≤ N) :
    segNode ws base off q < N := by
  unfold segNode
  split_ifs <;> omega

/-- **The references of the oracle table of `D⁺` at a word node read nodes below the leaves of the word nodes.** -/
theorem refsLt_wordTurnAt (trL base off N : ℕ) (J : CExpr R₀.signature)
    (hq : (∀ q, J = .cup q → q.1 < base) ∧ ∀ q, J = .cap q → q.1 < base) (hoff : base + off < N) (hb : base ≤ N) :
    RefsLt N (wordTurnAt ws trL base off J) := by
  cases J with
  | cup q => exact refsLt_cupSegs N _ _ _ (segNode_lt ws base off N q (hq.1 q rfl) hoff hb)
  | cap q => exact refsLt_cupSegs N _ _ _ (segNode_lt ws base off N q (hq.2 q rfl) hoff hb)
  | table l s t =>
      simp only [wordTurnAt]
      split_ifs
      · exact hoff
      · trivial
  | _ => trivial

/-- **The references of the oracle table of the evaluation expression at a word node whose tables are transports read
nodes below the leaves of the word nodes.** -/
theorem refsLt_privTurnAt (rail : Letter → Bool) (trL : ℕ) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ) (base off N : ℕ)
    (J : CExpr R₀.signature)
    (hq : (∀ q, J = .cup q → q.1 < base) ∧ ∀ q, J = .cap q → q.1 < base) (hoff : base + off < N) (hb : base ≤ N)
    (hT : ∀ l s t, J = .table l s t → l = trL) :
    RefsLt N (privTurnAt ws rail trL slL dlL cb base off J) := by
  cases J with
  | cup q => exact refsLt_cupSegs N _ _ _ (segNode_lt ws base off N q (hq.1 q rfl) hoff hb)
  | cap q =>
      simp only [privTurnAt]
      split_ifs
      · trivial
      · exact refsLt_cupSegs N _ _ _ (segNode_lt ws base off N q (hq.2 q rfl) hoff hb)
  | table l s t =>
      have := hT l s t rfl
      subst this
      simp only [privTurnAt, ↓reduceIte]
      exact hoff
  | _ => trivial

end Bounds

section Runs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)

/-- **Lifts running along a word begin with the running lifts of the word from their first lift.** -/
theorem take_eq_runLifts_of_runsAlong {ls : List H} {u : List (Fin R₀.letters)} (h : RunsAlong T ls u)
    (hl : u.length ≤ ls.length) : ls.take u.length = runLifts (ls.headD 1) (u.map T.σ) := by
  apply List.ext_getElem
  · simp [length_runLifts]; omega
  · intro j h1 h2
    have hj : j < u.length := by simpa [length_runLifts] using h2
    have e1 := getD_runLifts T.σ u (ls.headD 1) hj
    rw [List.getD_eq_getElem _ _ (by simpa [length_runLifts] using h2)] at e1
    rw [List.getElem_take, e1, ← h j hj, List.getD_eq_getElem _ _ (by omega)]

theorem wordNodeAt_of_mem {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S) (off o : ℕ) {e : ℕ × ℕ × CExpr S}, e ∈ wordNodesFrom c off o →
      CutGraph.WordNodeAt c (e.1 - off) e.2.2
  | .comp f g, off, o, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact Or.inl (wordNodeAt_of_mem f off o he)
      · have hr := (lt_of_mem_wordNodesFrom g _ _ he).1
        refine Or.inr ⟨by rw [← nWord_eq_wordCount]; omega, ?_⟩
        have := wordNodeAt_of_mem g _ _ he
        rwa [← nWord_eq_wordCount, show e.1 - off - nWord f = e.1 - (off + nWord f) by omega]
  | .tensor f g, off, o, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact Or.inl (wordNodeAt_of_mem f off o he)
      · have hr := (lt_of_mem_wordNodesFrom g _ _ he).1
        refine Or.inr ⟨by rw [← nWord_eq_wordCount]; omega, ?_⟩
        have := wordNodeAt_of_mem g _ _ he
        rwa [← nWord_eq_wordCount, show e.1 - off - nWord f = e.1 - (off + nWord f) by omega]
  | .table _ _ _, off, o, e, he | .identity _, off, o, e, he | .cup _, off, o, e, he | .cap _, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he
      subst he
      simp [CutGraph.WordNodeAt]
  | .occ _, _, _, _, he | .read _, _, _, _, he | .select _, _, _, _, he => by simp [wordNodesFrom] at he

/-- **The public lifts at a word node other than an island leaf run from one lift along the letters of its value**
(the hypothesis `hrun` of `hnodeL_siteMap`), when the lifts of the turn coordinates follow the values at every word
node (`RouteNodeLifts`). -/
theorem hrun_of_routeNodeLifts (X : CompressedExpansion R₀.signature) (ws : WordProgram)
    (wp : CExpr R₀.signature → List ℕ) (P : DecoProgram) (turns : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms)
    (isLeaf : ℕ → Bool) (c : CExpr R₀.signature)
    (hnl : WordNodesFit T X ws (RouteNodeLifts T X ws wp P turns val isLeaf) 1 c 0)
    {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0) (hleaf : leafFlagOf isLeaf e.2.2 = false) :
    ∃ l : H, ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD e.1 []).take
        (decoSelLetters X.letterOf P ((turns.lookup e.1).getD (.lit []))).length =
      runLifts l ((decoSelLetters X.letterOf P ((turns.lookup e.1).getD (.lit []))).map T.σ) := by
  have hJ := wordNodeAt_of_mem c 0 0 he
  rw [Nat.sub_zero] at hJ
  obtain ⟨ρ', he', hq⟩ := wordNodesFit_slotLifts_at T X ws wp _ 1 c 0 hnl e.1 e.2.2 hJ
  rw [Nat.zero_add] at hq
  exact ⟨_, by rw [he']; exact hq.2 hleaf⟩

end Runs

section Node

theorem decoSelLetters_of_shape {L : ExactFieldPresentation} {R₀ : RecordDatum L} (lo : Letter → Fin R₀.letters) (Pp Pp' : DecoProgram)
    {Rj : ℕ → ℕ → ℕ → ℕ → Prop}
    (hw : ∀ j' m' j m b, Rj j' m' j m → (decoWordAt Pp' j' b).map Prod.fst = (decoWordAt Pp j b).map Prod.fst) :
    ∀ {σ' σ : DecoSel R₀ ℕ}, SelShape Rj σ' σ → decoSelLetters lo Pp' σ' = decoSelLetters lo Pp σ
  | _, _, .lit s => rfl
  | _, _, .ref b hr => by simp only [decoSelLetters_ref, ← fst_decoWordAt, hw _ _ _ _ b hr]
  | _, _, .cat hx hy => by
      simp only [decoSelLetters, decoSelLetters_of_shape lo Pp Pp' hw hx, decoSelLetters_of_shape lo Pp Pp' hw hy]

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)
variable {RT : RecordDatum P.L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT P.R.letters H} {A : H → Matrix RT.Reg RT.Reg P.L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = P.R.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act P.R.readerCount hreaders τ)
  (lo : Letter → Fin P.R.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  (st : ℕ × ℕ → H × Fin P.R.letters) (D₀ : DecoReading P.R) (un : Fin RT.letters → Fin P.R.letters)
  (hcount : ∀ a, P.R.readerCount (un a) = RT.readerCount a) (hun : ∀ x, RT.readerCount x = P.R.readerCount (un x))

/-- **The private turn slots at a word node are its public turn slots over decorated programs extending those of the
two expressions** (as `untypeSel_den_siteMap`): the decorated programs `Pp` and `Pp'` read the words of the decorated
programs of `D⁺` and of the evaluation expression at their nodes. -/
theorem untypeSel_den_siteMapP (hpos : ∀ a, 0 < P.R.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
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
    (hst' : ∀ p : ℕ × ℕ, st' (varOf p.1, p.2) = st p)
    (hD : ∀ (p : ℕ × ℕ) a, (D₀'.start (varOf p.1, p.2) a).val = (D₀.start p a).val)
    (hpv : pv' e'.1 = pv e.1)
    (hdec : ∀ j b, ∀ t ∈ decoWordAt Pp j b, ∀ h ∈ t.2.2, pv' h = pv h)
    (hty : ∀ j b (l : H), TypesPort T lo st (fun h => (pv h).right) Pp (j, b) (l * (pv e.1).right))
    (l : H) :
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
  have hS2 := selShape_bounds _ _ hS hR' hR
  refine untypeSel_den_pairAt hτ lo tl loT st D₀ un hcount hun hpos hlo hmate hdual hsd st' D₀'
    Pp Pp' pv pv' κ κ' hκ hκ'
    (fun j' m' j m _ _ => ((Record.privP0 Cat Ev wl K starts varOf r).word j' =
        ((Record.plusP0R Cat wl K r).word j).map (relabelLetterD fun p => (varOf p.1, p.2)) ∧ m' = e'.1 ∧ m = e.1) ∧
      j' < (Record.privP0 Cat Ev wl K starts varOf r).length ∧ j < (Record.plusP0R Cat wl K r).length)
    ?_ _ _ l (selPairAt_of_shape T lo _ _ (fun _ _ _ _ _ _ h => h) hS2 l)
  intro j' m' j m b l' hjm
  obtain ⟨⟨hw, hm', hm⟩, hj', hj⟩ := hjm
  subst hm' hm
  have hw' : Pp'.word j' = (Pp.word j).map (relabelLetterD fun p => (varOf p.1, p.2)) := by
    rw [hP' j' hj', hP j hj, hw]
  have hdw := decoWordAt_relabel (fun p : ℕ × ℕ => (varOf p.1, p.2)) hw' b
  refine ⟨?_, ?_, ?_, hty j b l'⟩
  · rw [hdw, List.map_map]; rfl
  · intro k hk hk'
    simp only [hdw, List.getElem_map]
    exact ⟨hst' _, hD _⟩
  · intro k hk hk'
    unfold decoPairU
    simp only [hdw, List.getElem_map]
    rw [hpv]
    congr 1
    exact congrArg List.prod (List.map_congr_left fun h hh => hdec j b _ (List.getElem_mem hk) h hh)

/-- **The private and the public oracle tables at a word node and its image under the site map read the same
letters** over decorated programs extending those of the two expressions. -/
theorem decoSelLetters_siteMapP (varOf : ℕ → ℕ) (r : Record) (hflat : Cat.flat r.program = flatD wl r.program)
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
      Pp'.word j = (Record.privP0 Cat Ev wl K starts varOf r).word j) :
    decoSelLetters lo Pp' (privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
        (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1 e'.2.2) =
      decoSelLetters lo Pp (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel
        (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 : DecoSel P.R ℕ) := by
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
  have hS2 := selShape_bounds _ _ hS hR' hR
  refine decoSelLetters_of_shape lo Pp Pp' ?_ hS2
  intro j' m' j m b hjm
  obtain ⟨⟨hw, -, -⟩, hj', hj⟩ := hjm
  have hw' : Pp'.word j' = (Pp.word j).map (relabelLetterD fun p => (varOf p.1, p.2)) := by
    rw [hP' j' hj', hP j hj, hw]
  rw [decoWordAt_relabel (fun p : ℕ × ℕ => (varOf p.1, p.2)) hw' b, List.map_map]
  rfl

include hun in
/-- **The two typed oracle values at a word node and its image under the site map have the same slots** (the
hypothesis `hnodeL` of `turnSlice_refl_lifts`): the oracle tables of the evaluation expression and of `D⁺` with their
members, typed at the lifts `ls` of the public word node, running from a lift along the letters of the public table. -/
theorem hnodeL_siteMap {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (hpos : ∀ a, 0 < P.R.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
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
    (hst' : ∀ p : ℕ × ℕ, st' (varOf p.1, p.2) = st p)
    (hD : ∀ (p : ℕ × ℕ) a, (D₀'.start (varOf p.1, p.2) a).val = (D₀.start p a).val)
    (hpv : pv' e'.1 = pv e.1)
    (hdec : ∀ j b, ∀ t ∈ decoWordAt Pp j b, ∀ h ∈ t.2.2, pv' h = pv h)
    (hty : ∀ j b (l : H), TypesPort T lo st (fun h => (pv h).right) Pp (j, b) (l * (pv e.1).right))
    (ls : List H) (l : H)
    (hrun : ls.take (decoSelLetters lo Pp (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel
        (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 : DecoSel P.R ℕ)).length =
      runLifts l ((decoSelLetters lo Pp (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel
        (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 : DecoSel P.R ℕ)).map T.σ)) :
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
  exact selTurns_eq_of_untypeSel un hun hr (untypeSel_den_siteMapP Cat Ev wl K starts hτ lo tl loT st D₀ un hcount
    hun hpos hlo hmate hdual hsd st' D₀' pv pv' κ κ' varOf r hflat hwt hcov hst hsP hsQ rail slL dlL cb he' hmap hT
    hrail Pp Pp' hP hP' hκ hκ' hst' hD hpv hdec hty l)

end Node

end SymPlGH.Paper.Section14Record
