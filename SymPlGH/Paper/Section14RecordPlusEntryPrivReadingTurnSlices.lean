module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagAlign
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTurnsRecord

/-!
# The turn slots of a reached equal subterm (Section 14.10; proof of Lemma 14.23)

The turn tuple read from an oracle is the concatenation, word node by word node, of the slots of the oracle values
(`oracleTurns_eq_flatMap`). At a reached equal subterm of `D⁺` and the evaluation expression related with their tags,
the site map sends every word node of the subterm in the evaluation expression to its word node in `D⁺`
(`privSiteMap_reach`); so when the two oracles have the same slots at every word node and its image under the site
map, the turn slots of the subterm are the same in both readings (`turnSlice_refl_siteMap`), the clause of the turn
slots of `hrefl` in `flowMatch_treach`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Flat

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {d : ℕ}
  {n : ℕ} {S : CouponSignature n}

/-- **The turn tuple read from an oracle is the concatenation of the slots of its values at the word nodes.** -/
theorem oracleTurns_eq_flatMap (hr : ∀ a, R.readerCount a ≤ d) (A : SelAlg R) (O : ℕ → A.Sel) :
    ∀ (c : CExpr S) (off o : ℕ),
      oracleTurns hr A O c off = (wordNodesFrom c off o).flatMap fun e => selTurns hr (A.den (O e.1))
  | .comp f g, off, o => by
      simp only [oracleTurns, wordNodesFrom, List.flatMap_append]
      rw [oracleTurns_eq_flatMap hr A O f off o, oracleTurns_eq_flatMap hr A O g _ (o + leafCount f)]
  | .tensor f g, off, o => by
      simp only [oracleTurns, wordNodesFrom, List.flatMap_append]
      rw [oracleTurns_eq_flatMap hr A O f off o, oracleTurns_eq_flatMap hr A O g _ (o + leafCount f)]
  | .table _ _ _, _, _ | .identity _, _, _ | .cup _, _, _ | .cap _, _, _ => by simp [oracleTurns, wordNodesFrom]
  | .occ _, _, _ | .read _, _, _ | .select _, _, _ => by simp [oracleTurns, wordNodesFrom]

end Flat

section Slices

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)
variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = P.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin P.R.signature.coupons → RT.Perms → TSel P.R.readerCount → TSel P.R.readerCount}
  {X X' : CompressedExpansion P.R.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr P.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel P.R.readerCount → TSel P.R.readerCount}
  {y t t' : List (Fin d)} {Site : CExpr P.R.signature → CExpr P.R.signature → Prop}

/-- **The turn slots of a reached equal subterm agree** (the turn clause of `hrefl` in `flowMatch_treach`): the turn
tuples read from two fitting oracles at the roots, the oracles having the same slots at every word node of the
evaluation expression and its image under the site map, the tags of `D⁺` distinct. -/
theorem turnSlice_refl_siteMap (r : Record) (hnd : (Record.pubTags Cat K r).Nodup)
    (h₀ : TSited (Record.specNode r) Site (Record.plusD Cat K r) (Record.pubTags Cat K r)
      (Record.evalWith Cat Ev K starts r).2 (Record.privTags Cat Ev K starts r))
    {RA RA' : RecordDatum P.L} {hr : ∀ a, RA.readerCount a ≤ d} {hr' : ∀ a, RA'.readerCount a ≤ d}
    {A : SelAlg RA} {A' : SelAlg RA'} {O : ℕ → A.Sel} {O' : ℕ → A'.Sel}
    {Q : CExpr P.R.signature → A.Sel → Prop} {Q' : CExpr P.R.signature → A'.Sel → Prop}
    (ht : t = oracleTurns hr A O (Record.plusD Cat K r) 0)
    (ht' : t' = oracleTurns hr' A' O' (Record.evalWith Cat Ev K starts r).2 0)
    (hfit : OracleFits (turnCoords X letterCup ws) A O Q (Record.plusD Cat K r) 0)
    (hfit' : OracleFits (turnCoords X' letterCup' ws') A' O' Q' (Record.evalWith Cat Ev K starts r).2 0)
    (hnode : ∀ e' e, e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0 →
      Record.privSiteMap Cat Ev K starts r e' = some e →
      selTurns hr' (A'.den (O' e'.1)) = selTurns hr (A.den (O e.1)))
    {ρ₀ : H} {σ₀ : TSel P.R.readerCount} {c : CExpr P.R.signature} {Ac : List CToken}
    {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel P.R.readerCount}
    (h : PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r) Site
      (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
      (Record.privTags Cat Ev K starts r) ρ₀ σ₀ c Ac c Ac vb vb' tb tb' ob ob' lo lo' ρ σ)
    (hA : ∀ τ ∈ Ac, Record.specNode r τ.1 = false) :
    (t.drop tb).take (nTurns X ws letterCup c) = (t'.drop tb').take (nTurns X' ws' letterCup' c) := by
  obtain ⟨⟨e1, -⟩, ⟨e2, -⟩⟩ := turnSlice_reach (t' := t') ht ht' hfit hfit' h.reach
  rw [e1, e2, oracleTurns_eq_flatMap hr A O c ob lo, oracleTurns_eq_flatMap hr' A' O' c ob' lo',
    wordNodesFrom_shift c ob lo, wordNodesFrom_shift c ob' lo', List.flatMap_map, List.flatMap_map]
  refine List.flatMap_congr fun e he => ?_
  obtain ⟨k, o, N⟩ := e
  obtain ⟨hm1, hm2, hmap⟩ := privSiteMap_reach Cat Ev K starts r hnd h₀ h hA he
  have := hnode _ _ hm2 hmap
  simp only [Nat.add_comm k ob, Nat.add_comm k ob'] at this ⊢
  exact this.symm

end Slices

section Node

open PlanarCounting.Statement (ExactFieldPresentation)

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)
variable {RT : RecordDatum P.L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT P.R.letters H} {A : H → Matrix RT.Reg RT.Reg P.L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = P.R.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act P.R.readerCount hreaders τ)
  (lo : Letter → Fin P.R.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  (st : ℕ × ℕ → H × Fin P.R.letters) (D₀ : DecoReading P.R) (un : Fin RT.letters → Fin P.R.letters)
  (hcount : ∀ a, P.R.readerCount (un a) = RT.readerCount a) (hun : ∀ x, RT.readerCount x = P.R.readerCount (un x))

/-- **The private turn slots at a word node are its public turn slots** (the hypothesis `hnode` of
`turnSlice_refl_siteMap`, untyped): at a word node of the evaluation expression sent by the site map to a word node of
`D⁺` whose tables are transports and whose caps are on no rail word, the oracle table of the evaluation expression read
over its decorated program and the oracle table of `D⁺` read over its decorated program select the same untyped word
from every lift, when the labels of the private copies of the variables have the starts of the public labels, the
members at the two offsets agree, the decorations of the public words have the same values, and the public ports are
typed. -/
theorem untypeSel_den_siteMap (hpos : ∀ a, 0 < P.R.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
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
    (hκ : ∀ i v, TypesNode T lo st (fun h => (pv h).right) (Record.plusP0R Cat wl K r) i v →
      TypesNode T lo st (fun h => (pv h).right) (Record.plusP0R Cat wl K r) i (κ i))
    (hκ' : ∀ i v, TypesNode T lo st' (fun h => (pv' h).right) (Record.privP0 Cat Ev wl K starts varOf r) i v →
      TypesNode T lo st' (fun h => (pv' h).right) (Record.privP0 Cat Ev wl K starts varOf r) i (κ' i))
    (hst' : ∀ p : ℕ × ℕ, st' (varOf p.1, p.2) = st p)
    (hD : ∀ (p : ℕ × ℕ) a, (D₀'.start (varOf p.1, p.2) a).val = (D₀.start p a).val)
    (hpv : pv' e'.1 = pv e.1)
    (hdec : ∀ j b, ∀ t ∈ decoWordAt (Record.plusP0R Cat wl K r) j b, ∀ h ∈ t.2.2, pv' h = pv h)
    (hty : ∀ j b (l : H), TypesPort T lo st (fun h => (pv h).right) (Record.plusP0R Cat wl K r) (j, b)
      (l * (pv e.1).right))
    (l : H) :
    untypeSel P.R.readerCount un hun (DecoSel.den (typedDecoProgram T lo tl (Record.privP0 Cat Ev wl K starts varOf r))
        (tdReading D₀' loT un hcount (fun h => (pv' h).left) (Record.privP0 Cat Ev wl K starts varOf r) act κ')
        (typedSelZ T lo hreaders (Record.privP0 Cat Ev wl K starts varOf r)
          ((privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
            (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1
            e'.2.2).map fun m => (pv' m).left) l)) =
      untypeSel P.R.readerCount un hun (DecoSel.den (typedDecoProgram T lo tl (Record.plusP0R Cat wl K r))
        (tdReading D₀ loT un hcount (fun h => (pv h).left) (Record.plusP0R Cat wl K r) act κ)
        (typedSelZ T lo hreaders (Record.plusP0R Cat wl K r)
          ((wordTurnAt (Cat.plusProgram r.program) Cat.transLabel (Record.plusDecoProgram Cat wl K r).length
            e.1 e.2.2).map fun m => (pv m).left) l)) := by
  have hS := privTurnAt_shape_record Cat Ev wl K starts varOf r hflat hwt hcov hst hsP hsQ rail slL dlL cb
    he' hmap hT hrail
  refine untypeSel_den_pairAt hτ lo tl loT st D₀ un hcount hun hpos hlo hmate hdual hsd st' D₀'
    (Record.plusP0R Cat wl K r) (Record.privP0 Cat Ev wl K starts varOf r) pv pv' κ κ' hκ hκ'
    (fun j' m' j m _ _ => (Record.privP0 Cat Ev wl K starts varOf r).word j' =
        ((Record.plusP0R Cat wl K r).word j).map (relabelLetterD fun p => (varOf p.1, p.2)) ∧ m' = e'.1 ∧ m = e.1)
    ?_ _ _ l (selPairAt_of_shape T lo _ _ (fun _ _ _ _ _ _ h => h) hS l)
  intro j' m' j m b l' hjm
  obtain ⟨hw, hm', hm⟩ := hjm
  subst hm' hm
  have hdw := decoWordAt_relabel (fun p : ℕ × ℕ => (varOf p.1, p.2)) hw b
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

end Node

section Same

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] {d : ℕ}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}

/-- **A subterm agrees off the sites when its word nodes do.** -/
theorem sameOK_of_wordNodes : ∀ (c : CExpr R₀.signature) (off o : ℕ),
    (∀ e ∈ wordNodesFrom c off o, SameOK X X' ws ws' letterCup letterCup' tabF tabF' e.2.2) →
    SameOK X X' ws ws' letterCup letterCup' tabF tabF' c
  | .comp f g, off, o, h => ⟨sameOK_of_wordNodes f off o fun e he => h e (List.mem_append_left _ he),
      sameOK_of_wordNodes g _ _ fun e he => h e (List.mem_append_right _ he)⟩
  | .tensor f g, off, o, h => ⟨sameOK_of_wordNodes f off o fun e he => h e (List.mem_append_left _ he),
      sameOK_of_wordNodes g _ _ fun e he => h e (List.mem_append_right _ he)⟩
  | .table l s t, off, o, h => h (off, o, .table l s t) (by simp [wordNodesFrom])
  | .identity q, off, o, h => h (off, o, .identity q) (by simp [wordNodesFrom])
  | .cup q, off, o, h => h (off, o, .cup q) (by simp [wordNodesFrom])
  | .cap q, off, o, h => h (off, o, .cap q) (by simp [wordNodesFrom])
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial

end Same

section SameReach

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y t : List (Fin d)} {spec : ℕ → Bool} {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}

/-- **A reached equal subterm agrees off the sites** when every word node of the public root does. -/
theorem sameOK_reachT {c₀ c₀' : CExpr R₀.signature} {G G' : List CToken} {ρ₀ : H} {σ₀ : TSel R₀.readerCount}
    (hroot : ∀ e ∈ wordNodesFrom c₀ 0 0, SameOK X X' ws ws' letterCup letterCup' tabF tabF' e.2.2)
    {c : CExpr R₀.signature} {Ac : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
    {σ : TSel R₀.readerCount}
    (h : PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
      c Ac c Ac vb vb' tb tb' ob ob' lo lo' ρ σ) :
    SameOK X X' ws ws' letterCup letterCup' tabF tabF' c :=
  sameOK_of_wordNodes c ob lo fun e he => hroot e ((wordNodes_reach h.reach).1 e he)

end SameReach

section SelTurns

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ RT : RecordDatum L} {d : ℕ}
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = R₀.readerCount (un x))

/-- **Selected words with the same untyped word have the same slots.** -/
theorem selTurns_eq_of_untypeSel (hr : ∀ a, RT.readerCount a ≤ d) {s s' : SelWord RT}
    (h : untypeSel R₀.readerCount un hun s' = untypeSel R₀.readerCount un hun s) :
    selTurns hr s' = selTurns hr s := by
  have hv : s'.map (fun x => x.2.val) = s.map (fun x => x.2.val) := by
    have := congrArg (List.map fun x : Σ a : Fin R₀.letters, Fin (R₀.readerCount a) => x.2.val) h
    simpa [untypeSel, List.map_map, Function.comp_def] using this
  unfold selTurns
  apply List.ext_getElem
  · have := congrArg List.length hv; simpa using this
  · intro k h1 h2
    have := congrArg (fun l => l[k]?) hv
    simp only [List.getElem?_map, List.getElem?_eq_getElem (by simpa using h1),
      List.getElem?_eq_getElem (by simpa using h2), Option.map_some, Option.some.injEq] at this
    simp only [List.getElem_map]
    exact Fin.ext this

end SelTurns

end SymPlGH.Paper.Section14Record
