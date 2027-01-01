module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingNodeRefs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripSiteBlock
public import SymPlGH.Paper.Section14RecordPlusEntryValuesOracle
public import SymPlGH.Paper.Section14RecordPlusEntryPublicCoords

/-!
# The turn slots of the two oracles at a word node and its image under the site map, read from the private side
(Section 14.10, Lemma 14.47; Lemma 14.37)

The oracle tables of the evaluation expression and of `D⁺` have the same shape at a word node and its image under the
site map (`privTurnAt_shape_record`); so do the two tables with their members renamed past two decorated programs
(`selShape_swap`, `selShape_mapMembers`). When the private table is typed at the lifts it is read from
(`TypedSelL`), these run from one lift along its letters, the member values at the two word nodes agree and the
words of the public nodes read by the public table are read alike in the two readings (`RefWordAgrees`), the two
typed oracle values at these lifts have the same slots (`selTurns_siteMapR`): as `selTurns_siteMap_typed`, the
private reference typed in place of the public one.

The site map is injective on the word nodes of the evaluation expression, its tags being distinct
(`privSiteMap_injective`), so a word node of `D⁺` in its image has one word node of the evaluation expression over it
(`Record.privPreOf`, `privPreOf_eq`). Reading the lifts, the member values and the starts of `D⁺` off the private ones
at that word node (`Record.pullLifts`, `Record.pullVals`, `pullReading`), the two typed oracle values at a word node
and its image have the same slots (`selTurns_siteMap_pull`), with no hypothesis on the public reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Shapes -/

section Shapes

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **Two terms of the same shape have the same shape in the other order.** -/
theorem selShape_swap {Rj : ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ {σ' σ : DecoSel R₀ ℕ}, SelShape Rj σ' σ → SelShape (fun j m j' m' => Rj j' m' j m) σ σ'
  | _, _, .lit s => .lit s
  | _, _, .ref b h => .ref b h
  | _, _, .cat hx hy => .cat (selShape_swap hx) (selShape_swap hy)

/-- **Two terms of the same shape with their members renamed have the same shape.** -/
theorem selShape_mapMembers {Rj : ℕ → ℕ → ℕ → ℕ → Prop} (f g : ℕ → ℕ) :
    ∀ {σ' σ : DecoSel R₀ ℕ}, SelShape Rj σ' σ →
      SelShape (fun j' n' j n => ∃ m' m, n' = f m' ∧ n = g m ∧ Rj j' m' j m) (σ'.map f) (σ.map g)
  | _, _, .lit s => .lit s
  | _, _, .ref b h => .ref b ⟨_, _, rfl, rfl, h⟩
  | _, _, .cat hx hy => .cat (selShape_mapMembers f g hx) (selShape_mapMembers f g hy)

/-- A term read through two maps is read through their composite. -/
theorem decoSel_map_comp {G G' G'' : Type} (f : G → G') (g : G' → G'') :
    ∀ σ : DecoSel R₀ G, (σ.map f).map g = σ.map (g ∘ f)
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .cat x y => by simp only [DecoSel.map, decoSel_map_comp f g x, decoSel_map_comp f g y]
  | .dupRef _ _ _ _ => rfl

end Shapes

/-! ## The tags of the word nodes -/

section Tags

/-- **The tags of the word tokens are a sublist of the tags.** -/
theorem sublist_tags_wordTagsFrom : ∀ (T A : List CToken) (off o : ℕ),
    ((wordTagsFrom (T.zip A) off o).map fun x => x.2.2.2).Sublist A
  | [], A, _, _ => by simp [wordTagsFrom]
  | _ :: _, [], _, _ => by simp [wordTagsFrom]
  | t :: T, a :: A, off, o => by
      simp only [List.zip_cons_cons, wordTagsFrom, List.map_append]
      by_cases hw : isWordTok t = true
      · simp only [hw, if_true, List.map_cons, List.map_nil, List.singleton_append]
        exact (sublist_tags_wordTagsFrom T A _ _).cons_cons a
      · simp only [hw, if_false, Bool.false_eq_true, List.map_nil, List.nil_append]
        exact (sublist_tags_wordTagsFrom T A _ _).cons a

/-- **The word node at an index of the list of the word nodes sits at that offset.** -/
theorem fst_of_getElem?_wordNodesFrom {n : ℕ} {S : CouponSignature n} (c : CExpr S) {i : ℕ}
    {e : ℕ × ℕ × CExpr S} (h : (wordNodesFrom c 0 0)[i]? = some e) : e.1 = i := by
  have h1 := congrArg (fun l => l[i]?) (offsets_wordNodesFrom c 0 0)
  simp only [List.getElem?_map, h, Option.map_some] at h1
  have hi : i < nWord c := by
    have := (List.getElem?_eq_some_iff.mp h).1
    have hl := congrArg List.length (offsets_wordNodesFrom c 0 0)
    simp only [List.length_map, List.length_range'] at hl
    omega
  rw [List.getElem?_range' hi] at h1
  simpa using h1

end Tags

/-! ## The site map is injective -/

section Inj

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)

/-- **The site map is injective on the word nodes of the evaluation expression**, at a record whose nodes below the
root are listed once: the tags of its tokens are distinct, and a word node of `D⁺` carries one tag. -/
theorem privSiteMap_injective (r : Record) (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {e₁ e₂ e : ℕ × ℕ × CExpr P.R.signature}
    (h₁ : e₁ ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (h₂ : e₂ ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (hm₁ : Record.privSiteMap Cat Ev K starts r e₁ = some e) (hm₂ : Record.privSiteMap Cat Ev K starts r e₂ = some e) :
    e₁ = e₂ := by
  obtain ⟨hokP, -⟩ := privTags_tagOK Cat Ev K starts r hsP
  obtain ⟨hokQ, -⟩ := pubTags_tagOK Cat K r hsQ
  unfold Record.privSiteMap at hm₁ hm₂
  obtain ⟨τ₁, hτ₁, g₁⟩ := Option.bind_eq_some_iff.mp hm₁
  obtain ⟨τ₂, hτ₂, g₂⟩ := Option.bind_eq_some_iff.mp hm₂
  split_ifs at g₁ g₂
  obtain ⟨y₁, hy₁, k₁⟩ := Option.bind_eq_some_iff.mp g₁
  obtain ⟨y₂, hy₂, k₂⟩ := Option.bind_eq_some_iff.mp g₂
  have hyo : y₁.1 = y₂.1 := by
    rw [← fst_of_getElem?_wordNodesFrom _ k₁, ← fst_of_getElem?_wordNodesFrom _ k₂]
  have hym₁ : y₁ ∈ Record.pubWordTags Cat K r := List.mem_of_find?_eq_some hy₁
  have hym₂ : y₂ ∈ Record.pubWordTags Cat K r := List.mem_of_find?_eq_some hy₂
  have hndQ : ((Record.pubWordTags Cat K r).map Prod.fst).Nodup := by
    have hm := map_wordTagsFrom (Record.plusD Cat K r).tokens (Record.pubTags Cat K r) 0 0 (by rw [hokQ.1])
    have hm2 := congrArg (List.map Prod.fst) hm
    rw [List.map_map, wordToksFrom_tokens, List.map_map] at hm2
    have hf : (Prod.fst ∘ fun x : ℕ × ℕ × CToken × CToken => (x.1, x.2.1, x.2.2.1)) = Prod.fst := rfl
    rw [hf] at hm2
    unfold Record.pubWordTags
    rw [hm2]
    have hf' : (Prod.fst ∘ fun e : ℕ × ℕ × CExpr P.R.signature => (e.1, e.2.1, nodeTok e.2.2)) = Prod.fst := rfl
    rw [hf', offsets_wordNodesFrom]
    exact List.nodup_range'
  have hyy : y₁ = y₂ := List.inj_on_of_nodup_map hndQ hym₁ hym₂ hyo
  have ht₁ : y₁.2.2.2 = τ₁ := by simpa using List.find?_some hy₁
  have ht₂ : y₂.2.2.2 = τ₂ := by simpa using List.find?_some hy₂
  have hττ : τ₁ = τ₂ := by rw [← ht₁, ← ht₂, hyy]
  unfold Record.privTagOf at hτ₁ hτ₂
  obtain ⟨x₁, hx₁, rfl⟩ := Option.map_eq_some_iff.mp hτ₁
  obtain ⟨x₂, hx₂, hx₂τ⟩ := Option.map_eq_some_iff.mp hτ₂
  have hxm₁ : x₁ ∈ Record.privWordTags Cat Ev K starts r := List.mem_of_find?_eq_some hx₁
  have hxm₂ : x₂ ∈ Record.privWordTags Cat Ev K starts r := List.mem_of_find?_eq_some hx₂
  have hxo₁ : x₁.1 = e₁.1 := by simpa using List.find?_some hx₁
  have hxo₂ : x₂.1 = e₂.1 := by simpa using List.find?_some hx₂
  have hndP : ((Record.privWordTags Cat Ev K starts r).map fun x => x.2.2.2).Nodup :=
    (sublist_tags_wordTagsFrom _ _ 0 0).nodup (nodup_privTags Cat Ev K starts r hbelow)
  have hxx : x₁ = x₂ := List.inj_on_of_nodup_map hndP hxm₁ hxm₂ (by rw [hx₂τ, hττ])
  exact eq_of_offset_wordNodes _ h₁ h₂ (by rw [← hxo₁, ← hxo₂, hxx])

/-- **The word node of the evaluation expression over a word node of `D⁺`** under the site map, if any. -/
def Record.privPreOf (r : Record) (k : ℕ) : Option (ℕ × ℕ × CExpr P.R.signature) :=
  (wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0).find? fun e' =>
    decide (((Record.privSiteMap Cat Ev K starts r e').map Prod.fst) = some k)

/-- **The word node over the image of a word node under the site map is that word node.** -/
theorem privPreOf_eq (r : Record) (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {e e' : ℕ × ℕ × CExpr P.R.signature} (he' : e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (hmap : Record.privSiteMap Cat Ev K starts r e' = some e) :
    Record.privPreOf Cat Ev K starts r e.1 = some e' := by
  unfold Record.privPreOf
  cases hf : (wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0).find? fun e' =>
      decide (((Record.privSiteMap Cat Ev K starts r e').map Prod.fst) = some e.1) with
  | none =>
      have := List.find?_eq_none.mp hf e' he'
      simp [hmap] at this
  | some x =>
      have hxm := List.mem_of_find?_eq_some hf
      have hxp : (Record.privSiteMap Cat Ev K starts r x).map Prod.fst = some e.1 := by
        simpa using List.find?_some hf
      obtain ⟨e₂, hx2, he2⟩ := Option.map_eq_some_iff.mp hxp
      have hmem2 := (privSiteMap_spec Cat Ev K starts r hst hsP hsQ hxm hx2).1
      have hmem := (privSiteMap_spec Cat Ev K starts r hst hsP hsQ he' hmap).1
      have hee : e₂ = e := eq_of_offset_wordNodes _ hmem2 hmem he2
      rw [hee] at hx2
      rw [privSiteMap_injective Cat Ev K starts r hbelow hsP hsQ hxm he' hx2 hmap]

end Inj

/-! ## The slots at a word node and its image, read from the private side -/

section Node

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)
variable {RT : RecordDatum P.L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT P.R.letters H} {A : H → Matrix RT.Reg RT.Reg P.L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = P.R.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act P.R.readerCount hreaders τ)
  (lo : Letter → Fin P.R.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  (un : Fin RT.letters → Fin P.R.letters)
  (hcount : ∀ a, P.R.readerCount (un a) = RT.readerCount a) (hun : ∀ x, RT.readerCount x = P.R.readerCount (un x))

/-- **The public turn slots at the image of a word node under the site map are its private turn slots**, the two
tables with their members renamed past `M` and `M'`, read from a lift along which the lifts of the private table run,
when the private table is typed at these lifts, the member values at the two word nodes agree and the words of the
public nodes read by the public table are read alike in the two readings. -/
theorem untypeSel_den_siteMapR (hpos : ∀ a, 0 < P.R.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (st st' : ℕ × ℕ → H × Fin P.R.letters) (D₀ D₀' : DecoReading P.R)
    (pv pv' : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ κ' : ℕ → H) (M M' : ℕ)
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
    (hpv : pv (e.1 + M) = pv' (e'.1 + M'))
    (hrefs : RefsSat (RefWordAgrees (Record.plusP0R Cat wl K r) varOf st st' D₀ D₀' pv pv')
      (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 :
        DecoSel P.R ℕ))
    (ls : List H) (l : H)
    (hrun : ls.take (decoSelLetters lo Pp' (privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
        (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1
        e'.2.2)).length =
      runLifts l ((decoSelLetters lo Pp' (privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
        (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1
        e'.2.2)).map T.σ))
    (hty : TypedSelL T lo st' (fun h => (pv' h).right) Pp'
      ((privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
        (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1
        e'.2.2).map (· + M')) ls) :
    untypeSel P.R.readerCount un hun (DecoSel.den (typedDecoProgram T lo tl Pp)
        (tdReading D₀ loT un hcount (fun h => (pv h).left) Pp act κ)
        (typedSelZ T lo hreaders Pp
          (((wordTurnAt (Cat.plusProgram r.program) Cat.transLabel (Record.plusDecoProgram Cat wl K r).length
            e.1 e.2.2).map (· + M)).map fun m => (pv m).left) l)) =
      untypeSel P.R.readerCount un hun (DecoSel.den (typedDecoProgram T lo tl Pp')
        (tdReading D₀' loT un hcount (fun h => (pv' h).left) Pp' act κ')
        (typedSelZ T lo hreaders Pp'
          (((privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
            (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1
            e'.2.2).map (· + M')).map fun m => (pv' m).left) l)) := by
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
  have hS2 := selShape_mapMembers (· + M) (· + M')
    (selShape_swap (selShape_refsSat _ (selShape_bounds _ _ hS hR' hR) hrefs))
  have hsortR : ∀ (l₁ l₂ : H) (a b : Fin P.R.letters) (v : H),
      RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
        RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b) :=
    fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
  have hrun' : ls.take (decoSelLetters lo Pp' ((privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL
      dlL cb (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1
      e'.2.2).map (· + M'))).length =
      runLifts l ((decoSelLetters lo Pp' ((privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
        (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1
        e'.2.2).map (· + M'))).map T.σ) := by
    rw [decoSelLetters_map]; exact hrun
  have hPair := selPairAt_of_shape_typed (tl := tl) (loT := loT) st' (fun h => (pv' h).right) hsortR hlo hdual hsd
    hmate Pp' hS2 ls l hrun' hty
  refine untypeSel_den_pairAt hτ lo tl loT st' D₀' un hcount hun hpos hlo hmate hdual hsd st D₀
    Pp' Pp pv' pv κ' κ hκ' hκ _ ?_ _ _ l hPair
  intro j m j' m' b l' hjm
  obtain ⟨⟨n, n', rfl, rfl, ⟨⟨⟨hw, hm', hm⟩, hj', hj⟩, hQ⟩⟩, htyp⟩ := hjm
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
  · intro k hk' hk
    simp only [hdw, List.getElem_map]
    exact ⟨(hQk k hk).1.1.symm, fun a => ((hQk k hk).1.2 a).symm⟩
  · intro k hk' hk
    unfold decoPairU
    simp only [hdw, List.getElem_map]
    rw [hpv]
    congr 1
    exact congrArg List.prod (List.map_congr_left fun h hh => ((hQk k hk).2 h hh).symm)

include hun in
/-- **The two typed oracle values at a word node and its image under the site map have the same slots**, the two
tables with their members renamed past `M'` and `M`, typed at the lifts `ls` of the private word node: when these run
from a lift along the letters of the private table, the private table is typed at them (`TypedSelL`), the member
values at the two word nodes agree and the words of the public nodes read by the public table are read alike in the
two readings (`RefWordAgrees`). -/
theorem selTurns_siteMapR {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (hpos : ∀ a, 0 < P.R.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (st st' : ℕ × ℕ → H × Fin P.R.letters) (D₀ D₀' : DecoReading P.R)
    (pv pv' : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ κ' : ℕ → H) (M M' : ℕ)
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
    (hpv : pv (e.1 + M) = pv' (e'.1 + M'))
    (hrefs : RefsSat (RefWordAgrees (Record.plusP0R Cat wl K r) varOf st st' D₀ D₀' pv pv')
      (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel (Record.plusDecoProgram Cat wl K r).length e.1 e.2.2 :
        DecoSel P.R ℕ))
    (ls : List H) (l : H)
    (hrun : ls.take (decoSelLetters lo Pp' (privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
        (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1
        e'.2.2)).length =
      runLifts l ((decoSelLetters lo Pp' (privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
        (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1
        e'.2.2)).map T.σ))
    (hty : TypedSelL T lo st' (fun h => (pv' h).right) Pp'
      ((privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
        (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1
        e'.2.2).map (· + M')) ls) :
    selTurns hr (DecoSel.den (typedDecoProgram T lo tl Pp')
        (tdReading D₀' loT un hcount (fun h => (pv' h).left) Pp' act κ')
        (typedSelL T lo hreaders Pp' (tableOracle (renameMembers (· + M') (privTurns (Record.evalProgram Cat Ev K r)
          rail Cat.transLabel slL dlL cb (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r)
            (Record.privIsl Cat Ev K r)).length (Record.evalWith Cat Ev K starts r).2)) (fun m => (pv' m).left)
          e'.1) ls)) =
      selTurns hr (DecoSel.den (typedDecoProgram T lo tl Pp)
        (tdReading D₀ loT un hcount (fun h => (pv h).left) Pp act κ)
        (typedSelL T lo hreaders Pp (tableOracle (renameMembers (· + M) (wordTurns (Cat.plusProgram r.program)
          Cat.transLabel (Record.plusDecoProgram Cat wl K r).length (Record.plusD Cat K r))) (fun m => (pv m).left)
          e.1) ls)) := by
  obtain ⟨he, -⟩ := privSiteMap_spec Cat Ev K starts r hst hsP hsQ he' hmap
  have hlet := decoSelLetters_siteMapP Cat Ev wl K starts lo varOf r hflat hwt hcov hst hsP hsQ rail slL dlL cb he' hmap
    hT hrail Pp Pp' hP hP'
  rw [← tableOracle_renameMembers, ← tableOracle_renameMembers]
  unfold tableOracle
  rw [lookup_privTurns _ rail _ slL dlL cb _ _ he', lookup_wordTurns _ _ _ _ he, Option.getD_some, Option.getD_some]
  have e1 : (privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
      (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1 e'.2.2).map
        ((fun m => (pv' m).left) ∘ (· + M')) =
      (((privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
        (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1
          e'.2.2).map (· + M')).map fun m => (pv' m).left) := (decoSel_map_comp _ _ _).symm
  have e2 : (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel (Record.plusDecoProgram Cat wl K r).length
      e.1 e.2.2 : DecoSel P.R ℕ).map ((fun m => (pv m).left) ∘ (· + M)) =
      (((wordTurnAt (Cat.plusProgram r.program) Cat.transLabel (Record.plusDecoProgram Cat wl K r).length
        e.1 e.2.2 : DecoSel P.R ℕ).map (· + M)).map fun m => (pv m).left) := (decoSel_map_comp _ _ _).symm
  rw [e1, e2, typedSelL_eq_typedSelZ T lo hreaders Pp' _ ls l (by rw [decoSelLetters_map, decoSelLetters_map]; exact hrun),
    typedSelL_eq_typedSelZ T lo hreaders Pp _ ls l
      (by rw [decoSelLetters_map, decoSelLetters_map, ← hlet]; exact hrun)]
  exact (selTurns_eq_of_untypeSel un hun hr (untypeSel_den_siteMapR Cat Ev wl K starts hτ lo tl loT un hcount
    hun hpos hlo hmate hdual hsd st st' D₀ D₀' pv pv' κ κ' M M' varOf r hflat hwt hcov hst hsP hsQ rail slL dlL cb
    he' hmap hT hrail Pp Pp' hP hP' hκ hκ' hpv hrefs ls l hrun hty)).symm

end Node

/-! ## The public data read off the private data -/

section Pull

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)

/-- **The lifts of the word nodes of `D⁺` read off the lifts of the evaluation expression** at the word node over
each under the site map (none off the image). -/
def Record.pullLifts {H : Type} (lifts' : List (List H)) (r : Record) : List (List H) :=
  (List.range (nWord (Record.plusD Cat K r))).map fun k =>
    match Record.privPreOf Cat Ev K starts r k with
    | some e' => lifts'.getD e'.1 []
    | none => []

/-- **The values of `D⁺` read off the values of the evaluation expression**: below `M` the same values (the
decorations), the member of a word node of `D⁺` at `M` past its offset the member of the word node over it at `M'`
past its offset. -/
def Record.pullVals {V : Type} [One V] (pv' : ℕ → V) (M M' : ℕ) (r : Record) : ℕ → V := fun n =>
  if n < M then pv' n else
    match Record.privPreOf Cat Ev K starts r (n - M) with
    | some e' => pv' (e'.1 + M')
    | none => 1

/-- **A reading of the labels of `D⁺` read off a reading of the labels of the evaluation expression** at the private
copies `varOf` of their variables. -/
def pullReading {L : ExactFieldPresentation} {R : RecordDatum L} (D : DecoReading R) (varOf : ℕ → ℕ) : DecoReading R :=
  ⟨D.lo, fun p a => D.start (varOf p.1, p.2) a, D.decoVal⟩

variable {e e' : ℕ × ℕ × CExpr P.R.signature}

theorem pullLifts_getD {H : Type} (lifts' : List (List H)) (r : Record)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup) (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (he' : e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (hmap : Record.privSiteMap Cat Ev K starts r e' = some e) :
    (Record.pullLifts Cat Ev K starts lifts' r).getD e.1 [] = lifts'.getD e'.1 [] := by
  have he := (privSiteMap_spec Cat Ev K starts r hst hsP hsQ he' hmap).1
  have hk : e.1 < nWord (Record.plusD Cat K r) := by
    have := (lt_of_mem_wordNodesFrom _ 0 0 he).2
    omega
  unfold Record.pullLifts
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range,
    privPreOf_eq Cat Ev K starts r hbelow hst hsP hsQ he' hmap]

theorem pullVals_lt {V : Type} [One V] (pv' : ℕ → V) (M M' : ℕ) (r : Record) {n : ℕ} (hn : n < M) :
    Record.pullVals Cat Ev K starts pv' M M' r n = pv' n := by
  simp only [Record.pullVals, if_pos hn]

theorem pullVals_member {V : Type} [One V] (pv' : ℕ → V) (M M' : ℕ) (r : Record)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup) (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (he' : e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (hmap : Record.privSiteMap Cat Ev K starts r e' = some e) :
    Record.pullVals Cat Ev K starts pv' M M' r (e.1 + M) = pv' (e'.1 + M') := by
  simp only [Record.pullVals, if_neg (show ¬ e.1 + M < M by omega), Nat.add_sub_cancel,
    privPreOf_eq Cat Ev K starts r hbelow hst hsP hsQ he' hmap]

variable {RT : RecordDatum P.L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT P.R.letters H} {A : H → Matrix RT.Reg RT.Reg P.L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = P.R.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act P.R.readerCount hreaders τ)
  (lo : Letter → Fin P.R.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  (un : Fin RT.letters → Fin P.R.letters)
  (hcount : ∀ a, P.R.readerCount (un a) = RT.readerCount a) (hun : ∀ x, RT.readerCount x = P.R.readerCount (un x))

include hun in
/-- **The two typed oracle values at a word node and its image under the site map have the same slots, the public
data read off the private data** (the hypothesis `hnode` of `ctx_plus_eval_kitRail_oracles` at a record): the oracle
table of the evaluation expression with its members renamed past `M'` over a decorated program extending its
decorated program, read at a reading, values `pv'` and twists typing the nodes wherever one does, at lifts along which
its letters run from one lift and its references are typed; and the oracle table of `D⁺` with its members renamed past
its decorated program with the leaves of their own, read at the reading, the values and the lifts read off the private
ones (`pullReading`, `Record.pullVals`, `Record.pullLifts`), the start lifts of the private copies and the twists
`kappaOf`. -/
theorem selTurns_siteMap_pull {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (hpos : ∀ a, 0 < P.R.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (st' : ℕ × ℕ → H × Fin P.R.letters) (D₀' : DecoReading P.R)
    (pv' : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ' : ℕ → H) (M' : ℕ)
    (varOf : ℕ → ℕ) (r : Record) (hflat : Cat.flat r.program = flatD wl r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) (hst : starts = Record.runStarts Cat K r)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (rail : Letter → Bool) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ)
    (he' : e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (hmap : Record.privSiteMap Cat Ev K starts r e' = some e)
    (hT : ∀ l s t, e.2.2 = .table l s t → l = Cat.transLabel)
    (hrail : ∀ q, e.2.2 = .cap q → railWord rail (portWordAt (Record.evalProgram Cat Ev K r) q) = false)
    (Pp' : DecoProgram)
    (hP' : ∀ j < (Record.privP0 Cat Ev wl K starts varOf r).length,
      Pp'.word j = (Record.privP0 Cat Ev wl K starts varOf r).word j)
    (hκ' : ∀ i v, TypesNode T lo st' (fun h => (pv' h).right) Pp' i v →
      TypesNode T lo st' (fun h => (pv' h).right) Pp' i (κ' i))
    (lifts' : List (List H)) (l : H)
    (hrun : (lifts'.getD e'.1 []).take (decoSelLetters lo Pp' (privTurnAt (Record.evalProgram Cat Ev K r) rail
        Cat.transLabel slL dlL cb (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r)
          (Record.privIsl Cat Ev K r)).length e'.1 e'.2.2)).length =
      runLifts l ((decoSelLetters lo Pp' (privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
        (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1
        e'.2.2)).map T.σ))
    (hty : TypedSelL T lo st' (fun h => (pv' h).right) Pp'
      ((privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
        (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1
        e'.2.2).map (· + M')) (lifts'.getD e'.1 [])) :
    selTurns hr (DecoSel.den (typedDecoProgram T lo tl Pp')
        (tdReading D₀' loT un hcount (fun h => (pv' h).left) Pp' act κ')
        (typedSelL T lo hreaders Pp' (tableOracle (renameMembers (· + M') (privTurns (Record.evalProgram Cat Ev K r)
          rail Cat.transLabel slL dlL cb (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r)
            (Record.privIsl Cat Ev K r)).length (Record.evalWith Cat Ev K starts r).2)) (fun m => (pv' m).left)
          e'.1) (lifts'.getD e'.1 []))) =
      selTurns hr (DecoSel.den (typedDecoProgram T lo tl (Record.plusP0R Cat wl K r))
        (tdReading (pullReading D₀' varOf) loT un hcount
          (fun h => (Record.pullVals Cat Ev K starts pv' (Record.plusP0R Cat wl K r).length M' r h).left)
          (Record.plusP0R Cat wl K r) act
          (kappaOf T lo (fun p => st' (varOf p.1, p.2))
            (fun h => (Record.pullVals Cat Ev K starts pv' (Record.plusP0R Cat wl K r).length M' r h).right)
            (Record.plusP0R Cat wl K r)))
        (typedSelL T lo hreaders (Record.plusP0R Cat wl K r)
          (tableOracle (renameMembers (· + (Record.plusP0R Cat wl K r).length) (wordTurns (Cat.plusProgram r.program)
            Cat.transLabel (Record.plusDecoProgram Cat wl K r).length (Record.plusD Cat K r)))
            (fun m => (Record.pullVals Cat Ev K starts pv' (Record.plusP0R Cat wl K r).length M' r m).left) e.1)
          ((Record.pullLifts Cat Ev K starts lifts' r).getD e.1 []))) := by
  rw [pullLifts_getD Cat Ev K starts lifts' r hbelow hst hsP hsQ he' hmap]
  refine selTurns_siteMapR Cat Ev wl K starts hτ lo tl loT un hcount hun hr hpos hlo hmate hdual hsd
    (fun p => st' (varOf p.1, p.2)) st' (pullReading D₀' varOf) D₀'
    (Record.pullVals Cat Ev K starts pv' (Record.plusP0R Cat wl K r).length M' r) pv' _ κ'
    (Record.plusP0R Cat wl K r).length M' varOf r hflat hwt hcov hst hsP hsQ rail slL dlL cb he' hmap hT hrail
    (Record.plusP0R Cat wl K r) Pp' (fun _ _ => rfl) hP' (typesNode_kappaOf T lo _ _ _) hκ'
    (pullVals_member Cat Ev K starts pv' _ M' r hbelow hst hsP hsQ he' hmap) ?_ _ l hrun hty
  refine refsSat_of_forall (fun j t ht => ⟨⟨rfl, fun _ => rfl⟩, fun h hh => ?_⟩) _
  have hd := Record.decos_plusP0R (mem_decos_of_word _ j t ht h hh)
  have hlt : h < (Record.plusP0R Cat wl K r).length := by
    unfold Record.plusP0R; rw [List.length_append]; omega
  exact (pullVals_lt Cat Ev K starts pv' _ M' r hlt).symm

end Pull

end SymPlGH.Paper.Section14Record
