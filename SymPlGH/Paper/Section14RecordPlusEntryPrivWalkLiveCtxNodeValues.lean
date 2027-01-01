module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxNodeData
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxCorr
public import SymPlGH.Paper.Section14RecordPlusEntryPrivValueLeaves

/-!
# The data of the turn slots at the common subterms of the root context, related at their values (Section 14.10,
Lemma 14.47; Lemma 14.37)

At a word node of the evaluation expression sent by the site map to a word node of `D⁺`, every reference datum of the
public word node and its relabelled datum are related at their values (`valRel_ref_record`): the private member is
read at the public leaf (`privLeaf_member`); a decoration of a typed letter of a reference to a node of the program of
`D⁺` is the typed address of a decoration node at or below that node, which is the same decoration node in the two
decorated programs, whose group word is a decoration of the public program, read at equal leaves
(`privLeaf_decoNode`); the leaf of its own of the node has no decoration. So at the root context the common subterms
have data related at their values (`nodesRel_valRel_record`), the public data read at the lifts of the evaluation
expression at the mapped leaves (`SiteCtx.liftsL`): the premise `hN` of `corr_of_nodesRel`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (X : CompressedExpansion P.R.signature) (slL dlL : ℕ → Bool)
  {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (varOf : ℕ → ℕ) (lo : Letter → Fin P.R.letters) (tl : Letter → G → Letter)

theorem privP0I_eq_privP0_append (r : Record) :
    ∃ rest, Record.privP0I Cat Ev wl K starts slL dlL varOf r = Record.privP0 Cat Ev wl K starts varOf r ++ rest := by
  unfold Record.privP0I Record.privP0C
  rw [List.append_assoc, List.append_assoc]
  exact ⟨_, rfl⟩

/-- **A decoration node of the decorated program of `D⁺` is the same decoration node in the private decorated
program**, and the leaves at its group word agree within the bounds of the two bases of leaves. -/
theorem privLeaf_decoNode (r : Record) (y : List (Fin d)) {i g j : ℕ}
    (hi : i < (Record.plusDecoProgram Cat wl K r).length) (hn : (Record.plusP0R Cat wl K r).node i = .deco g j)
    (l : G) :
    decoOfAddr G (Record.privP0I Cat Ev wl K starts slL dlL varOf r) (typedAddr i l) =
      decoOfAddr G (Record.plusP0R Cat wl K r) (typedAddr i l) ∧
    decoOfAddr G (Record.privP0I Cat Ev wl K starts slL dlL varOf r) (typedAddr i l) ≤
      (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y).length ∧
    decoOfAddr G (Record.plusP0R Cat wl K r) (typedAddr i l) ≤ Record.publicN Cat wl K r ∧
    leafOfList hτ.act hτ.mul (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y)
        (decoOfAddr G (Record.privP0I Cat Ev wl K starts slL dlL varOf r) (typedAddr i l)) =
      Record.publicLeaf Cat wl K TL hτ code r y (decoOfAddr G (Record.plusP0R Cat wl K r) (typedAddr i l)) := by
  have hlen := length_privPlusDeco Cat wl K varOf r
  obtain ⟨rq, hq⟩ := privP0I_eq_append Cat Ev wl K starts slL dlL varOf r
  have hnp : (Record.plusDecoProgram Cat wl K r).node i = .deco g j := by
    rw [← hn]; unfold Record.plusP0R; exact (node_append_left _ _ hi).symm
  have hnq : (Record.privP0I Cat Ev wl K starts slL dlL varOf r).node i = .deco g j := by
    rw [hq, node_append_left _ _ (by omega)]
    unfold Record.privPlusDeco DecoProgram.node
    unfold DecoProgram.node at hnp
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getD_eq_getElem?_getD] at hnp
    cases hc : (Record.plusDecoProgram Cat wl K r)[i]? with
    | none => rw [hc] at hnp; cases hnp
    | some nd => rw [hc] at hnp; simp only [Option.getD_some] at hnp; subst hnp; rfl
  rw [decoOfAddr_typedAddr hnq, decoOfAddr_typedAddr hn]
  have hgd : g ∈ (Record.plusP0R Cat wl K r).decos := mem_decos_of_node hn
  obtain ⟨g0, glt⟩ := Record.decos_plusP0R hgd
  have hlenQ : (Record.plusDecoProgram Cat wl K r).length ≤
      (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length := by
    rw [hq, List.length_append]; omega
  have hlenV : (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length ≤
      (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y).length := by
    simp [Record.privValues, valList]
  have hlenP : (Record.plusDecoProgram Cat wl K r).length ≤ Record.publicN Cat wl K r := by
    unfold Record.publicN Record.publicM Record.plusP0R; rw [List.length_append]; omega
  refine ⟨rfl, by omega, by omega, ?_⟩
  have hv := privValues_plusDeco Cat Ev wl K starts X slL dlL TL hτ code varOf r y (h := g) (by omega)
  have hdv : (Record.decoVals Cat wl K r TL hτ code y (Record.startValOf Cat K TL hτ code r y)).getD g 1 =
      Record.decoValD Cat K TL hτ code r y (Record.startValOf Cat K TL hτ code r y) g := by
    simp [Record.decoVals, List.getD_eq_getElem?_getD, glt]
  have hpub := Record.publicLeaf_deco TL hτ code y hgd
  unfold leafOfList
  rw [if_neg (by omega), hv, hdv]
  rw [show Record.startValOf Cat K TL hτ code r y = Record.startValR Cat K TL hτ code r y from rfl, ← hpub]

/-- **A reference datum of a public word node and its relabelled datum are related at their values**: at a word node
of the evaluation expression sent by the site map to a word node of `D⁺`, for every typed letter of a reference of the
public node, to a node of the program of `D⁺` or to the leaf of its own of the node. -/
theorem valRel_ref_record (r : Record) (y : List (Fin d)) {e e' : ℕ × ℕ × CExpr P.R.signature}
    (he' : e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (hs : Record.privSiteMap Cat Ev K starts r e' = some e) (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (j : ℕ) (b : Bool) (l : G) (t : DecoLetter)
    (hj : j < (Record.plusDecoProgram Cat wl K r).length ∨ j = (Record.plusDecoProgram Cat wl K r).length + e.1)
    (ht : t ∈ typedDecoPortWord TL lo tl (Record.plusP0R Cat wl K r) j b l) :
    ValRel G (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y).length (Record.publicN Cat wl K r)
      (leafOfList hτ.act hτ.mul (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y))
      (Record.publicLeaf Cat wl K TL hτ code r y) (Record.privP0I Cat Ev wl K starts slL dlL varOf r)
      (Record.plusP0R Cat wl K r) varOf
      (Sum.inl (e.1 + Record.publicM Cat wl K r, t))
      (Sum.inl (e'.1 + (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length,
        relabelLetterD (fun p => (varOf p.1, p.2)) t)) := by
  obtain ⟨m1, m2, m3⟩ := privLeaf_member Cat Ev wl K starts X slL dlL TL hτ code varOf r y he' hs
  refine ⟨m1, m2, m3, rfl, rfl, fun h hh => ?_⟩
  rcases hj with hj | hj
  · obtain ⟨i, hi, g, j0, l', hn, rfl⟩ := decos_typedDecoPortWord TL lo tl _ j b l t ht h hh
    exact privLeaf_decoNode Cat Ev wl K starts X slL dlL TL hτ code varOf r y (by omega) hn l'
  · have hn := node_extra_at (Record.plusDecoProgram Cat wl K r) (Cat.plusProgram r.program)
      (Record.wordExtraLab Cat K r) (Record.plusD Cat K r) [] he
    rw [List.append_nil] at hn
    rw [← hj] at hn
    rw [decos_typedDecoPortWord_letter TL lo tl hn b l t ht] at hh
    cases hh

/-- **At the root context the common subterms have data related at their values** (the premise `hN` of
`corr_of_nodesRel`, Lemma 14.47): at a context whose first filling is `D⁺` and whose second filling is the
evaluation expression, every word node of a common subterm of the second filling sent by the site map to the word node
of `D⁺` at the mapped leaf (the site map of `ctx_plus_eval`), the oracle table of the walk of `D⁺` under the members
`· + Record.publicM` over its decorated program, read at the lifts of the evaluation expression at the mapped leaves
(`SiteCtx.liftsL`), and the oracle table of the evaluation expression under the members `· + |privP0I|` over the
private decorated program at its lifts, have data related at their values (`ValRel`) at the private values and the
public leaves, when every table of `D⁺` is a transport and no cap of `D⁺` is on a rail word. -/
theorem nodesRel_valRel_record (r : Record) (y : List (Fin d)) (hflat : Cat.flat r.program = flatD wl r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (rail : Letter → Bool) (cb : ℕ → ℕ)
    (Kc : SiteCtx P.R.signature) (hKL : Kc.fillL = Record.plusD Cat K r)
    (hKR : Kc.fillR = (Record.evalWith Cat Ev K starts r).2)
    (hS : ∀ (k o : ℕ) (N : CExpr P.R.signature), (k, o, N) ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0 →
        Kc.OffAtR 0 o → ∃ k', (k', Kc.offMapR 0 0 o, N) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 ∧
          Record.privSiteMap Cat Ev K starts r (k, o, N) = some (k', Kc.offMapR 0 0 o, N))
    (hT : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0, ∀ l s t, e.2.2 = .table l s t → l = Cat.transLabel)
    (hrail : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0, ∀ q, e.2.2 = .cap q →
      railWord rail (portWordAt (Record.evalProgram Cat Ev K r) q) = false)
    (lifts' : List (List G)) :
    Kc.NodesRel TL lo lo tl tl hreaders
      (renameMembers (· + Record.publicM Cat wl K r) (Record.plusTurnsR Cat wl K r))
      (renameMembers (· + (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length)
        (privTurns (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
          (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length
          (Record.evalWith Cat Ev K starts r).2))
      (Kc.liftsL lifts') lifts' (Record.plusP0R Cat wl K r) (Record.privP0I Cat Ev wl K starts slL dlL varOf r)
      (ValRel G (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y).length (Record.publicN Cat wl K r)
        (leafOfList hτ.act hτ.mul (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y))
        (Record.publicLeaf Cat wl K TL hτ code r y) (Record.privP0I Cat Ev wl K starts slL dlL varOf r)
        (Record.plusP0R Cat wl K r) varOf) 0 0 0 0 := by
  have hlPd : (Record.plusDecoProgram Cat wl K r).length = (Cat.plusProgram r.program).length := by
    have h := congrArg List.length (eraseDecorated_recordPlusDeco Cat wl K r hflat)
    unfold eraseDecorated at h
    rw [List.length_mapIdx] at h
    exact h
  obtain ⟨rest, hrest⟩ := privP0I_eq_privP0_append Cat Ev wl K starts slL dlL varOf r
  have H0 := nodesRel_ctx_record Cat Ev wl K starts TL lo tl hreaders varOf r hflat hwt hcov hst hsP hsQ rail slL dlL
    cb [] rest Kc hKL hKR hS hT hrail (· + Record.publicM Cat wl K r)
    (· + (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length) lifts'
    (ValRel G (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y).length (Record.publicN Cat wl K r)
      (leafOfList hτ.act hτ.mul (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y))
      (Record.publicLeaf Cat wl K TL hτ code r y) (Record.privP0I Cat Ev wl K starts slL dlL varOf r)
      (Record.plusP0R Cat wl K r) varOf)
    (fun e' e he' hs j b l t hj ht => by
      have he := (privSiteMap_spec Cat Ev K starts r hst hsP hsQ he' hs).1
      rw [List.append_nil] at ht
      exact valRel_ref_record Cat Ev wl K starts X slL dlL TL hτ code varOf lo tl r y he' hs he j b l t
        (hj.imp_left fun h => by omega) ht)
    (fun x => rfl)
  rw [List.append_nil, ← hrest] at H0
  exact H0

end SymPlGH.Paper.Section14Record
