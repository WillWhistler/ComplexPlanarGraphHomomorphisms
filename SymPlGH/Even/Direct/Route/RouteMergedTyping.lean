module

public import SymPlGH.Even.Direct.Elim.ElimMergeTyping
public import SymPlGH.Even.Direct.TD.TDOracleMergeW
public import SymPlGH.Even.Direct.Route.RouteSlotKinds
public import SymPlGH.Even.Direct.LetterFitCompact
public import SymPlGH.Even.Direct.Cut.CutShared
public import SymPlGH.Even.Direct.Cut.CutRunTyping
public import SymPlGH.Even.Direct.TD.TDOracleTransfer

/-!
# The typed oracle of the route at its merged table

Lemmas 14.36 and 14.37 (the rails are summed letters, put back into the values of the keys),
read at the typed datum (Section 13 and Lemma 14.37).

The typing of a value with members at the lifts reads the values of the group words only at the decorations of the
program (`typedSelM_congr_pv`). The table of the keys with their rails put back, its members group words appended to
the shared ones (`mergeTurnsW`), starts with the unit word (`mergeTurnsW_words_zero`) and is typed at the lifts of the
turn coordinates when the merged values are (`typedRefsL_of_typedMergedL`, at the route `typedRefsL_route_merged`), so
the turn tuple of the typed oracle of the route is read at it (`turnsAtValuesK_route` at the merged table). A value
whose data are those of a value typed over another program is typed (`typedSelL_of_sameData`), so a table whose values
at a set of keys have the data of typed values is typed at those keys (`typedRefsOn_of_sameData`), and its values there
are typed with their members at the lifts (`typedSelM_of_typedRefsOn`). At a key none of whose pieces carries a rail
the merged value is the compact value, so it has its own data off the summed letters (`hdatT_of_railFree`, the keys
without rails of `routeTypedMerged_of_data`), and the compact value at such a key reads the letters of the value of the
elimination when its placed copy does (`keepsLetters_free`). The positions with sharing read off the values have
references of at most one letter at every key whose runs have at most one letter (`oneLetterRefs_build`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The typing reads the members at the decorations -/

section Congr

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (lo : Letter → Fin R₀.letters) (P : DecoProgram) (st : ℕ × ℕ → H × Fin R₀.letters)

/-- The typing of a port reads the twists only at the decorations of the program. -/
theorem typesPort_congr_tw {tw₁ tw₂ : ℕ → H} (h : ∀ g ∈ P.decos, tw₁ g = tw₂ g) (p : ℕ × Bool) (u : H) :
    TypesPort T lo st tw₁ P p u ↔ TypesPort T lo st tw₂ P p u := by
  unfold TypesPort
  split_ifs
  · exact typesNode_congr_tw T lo st P h _ _
  · exact typesNode_congr_tw T lo st P h _ _

/-- **The typing of a value with members at the lifts reads the values of the group words only at the decorations of
the program.** -/
theorem typedSelM_congr_pv {pv₁ pv₂ : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H}
    (h : ∀ g ∈ P.decos, (pv₁ g).right = (pv₂ g).right) :
    ∀ (σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls : List H),
      TypedSelM hτ pv₁ lo P st σ ls ↔ TypedSelM hτ pv₂ lo P st σ ls
  | .lit _, _ => Iff.rfl
  | .ref _ _ _, _ => imp_congr_right fun _ =>
      typesPort_congr_tw lo P st (tw₁ := fun g => (pv₁ g).right) (tw₂ := fun g => (pv₂ g).right) h _ _
  | .cat x y, ls => and_congr (typedSelM_congr_pv h x ls) (typedSelM_congr_pv h y _)
  | .dupRef _ _ _ _, _ => Iff.rfl

end Congr

/-! ## The merged table -/

section Merged

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (lo : Letter → Fin R₀.letters) (P : DecoProgram) (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **The merged table is typed at the lifts of its keys when the merged values are** (Lemmas 14.36 and 14.37): the
table of the keys with their rails put back, its members group words appended to the words `ws₀`, read at the values
of the extended words, is the merged oracle (`lookup_mergeTurnsW`), and the typing reads the values of the words only
at the decorations of the program, below the words `ws₀`. -/
theorem typedRefsL_of_typedMergedL (ws₀ : List GroupWordNode) (h0 : ws₀[0]? = some .one) (leaf : ℕ → RT.Perms × H)
    (rail : Letter → Bool) (turns : List (ℕ × DecoSel R₀ ℕ)) (origs : List (ℕ × List (KeyPiece R₀)))
    (hdec : ∀ g ∈ P.decos, g < ws₀.length) (lifts : List (List H)) (c : CExpr R₀.signature)
    (h : TypedMergedL hτ (pairValue hτ.act hτ.mul ws₀ leaf) lo st P rail turns (fun o => (origs.lookup o).getD [])
      lifts c) :
    TypedRefsL T lo st
      (fun g =>
        (pairValue hτ.act hτ.mul (mergeTurnsW P ws₀ rail turns origs (mergeKeys turns origs) ws₀).2 leaf g).right)
      P (mergeTurnsW P ws₀ rail turns origs (mergeKeys turns origs) ws₀).1 lifts c := by
  intro off hoff σ hσ
  have hext := mergeTurnsW_ext P ws₀ rail turns origs (mergeKeys turns origs) ws₀
  have hlk := lookup_mergeTurnsW P ws₀ (fun j => (⟨(leaf j).1, (leaf j).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H)) h0
    rail turns origs (extendsW_refl ws₀) (extendsW_refl _) off
  rw [lookup_map_snd, hσ, Option.map_some, Option.getD_some] at hlk
  have h1 := h off hoff
  rw [show mergedOracle P (pairValue hτ.act hτ.mul ws₀ leaf) rail turns (fun o => (origs.lookup o).getD []) off =
      σ.map (pairValue hτ.act hτ.mul (mergeTurnsW P ws₀ rail turns origs (mergeKeys turns origs) ws₀).2 leaf)
    from hlk.symm] at h1
  have hdv : ∀ g ∈ P.decos, (pairValue hτ.act hτ.mul ws₀ leaf g).right =
      (pairValue hτ.act hτ.mul (mergeTurnsW P ws₀ rail turns origs (mergeKeys turns origs) ws₀).2 leaf g).right := by
    intro g hg
    unfold pairValue
    rw [groupWordValue_of_extendsW _ hext (hdec g hg)]
  exact (typedSelL_iff_typedSelLM hτ st _ P σ _).mpr
    ((typedSelLM_iff_typedSelM hτ _ lo P st _ _).mpr ((typedSelM_congr_pv hτ lo P st hdv _ _).mp h1))

/-- **At the route the merged table is typed at the lifts of the turn coordinates with the twists of its group words**
(`routeWordTw`), when the merged values are typed at the leaves of a tuple (the hypothesis `htyped` of
`turnsAtValuesK_route` at the merged table). -/
theorem typedRefsL_route_merged (X : CompressedExpansion R₀.signature) (ws : WordProgram) {d : ℕ}
    (code : RT.Perms ↪ Fin d) (c : CExpr R₀.signature) (y : List (Fin d)) (S : SharedPositions R₀)
    (P₀ : DecoProgram) (wp : CExpr R₀.signature → List ℕ) (st' : ℕ × ℕ → H × Fin R₀.letters) (rail : Letter → Bool)
    (origs : List (ℕ × List (KeyPiece R₀))) (hbase : S.words[0]? = some .one)
    (hdec : ∀ g ∈ (compactProg S P₀).decos, g < S.words.length)
    (h : TypedMergedL hτ (pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y)) X.letterOf st'
      (compactProg S P₀) rail (compactTurns S P₀.length) (fun o => (origs.lookup o).getD [])
      (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c) :
    TypedRefsL T X.letterOf st'
      (routeWordTw T X ws c (mergeTurnsW (compactProg S P₀) S.words rail (compactTurns S P₀.length) origs
        (mergeKeys (compactTurns S P₀.length) origs) S.words).2) (compactProg S P₀)
      (mergeTurnsW (compactProg S P₀) S.words rail (compactTurns S P₀.length) origs
        (mergeKeys (compactTurns S P₀.length) origs) S.words).1
      (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c := by
  rw [← pairValue_right_route T X ws hτ.act hτ.mul code c y]
  exact typedRefsL_of_typedMergedL hτ X.letterOf (compactProg S P₀) st' S.words hbase _ rail _ origs hdec _ c h

end Merged

/-! ## Values with the data of typed values -/

section Data

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} (st : ℕ × ℕ → H × Fin R₀.letters)

end Data

/-! ## The keys without rails -/

section RailFree

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- **At the keys without rails the merged values have the data of typed values** (the keys without rails of the
hypothesis `hdatT` of `routeTypedMerged_of_data`, Lemmas 14.36 and 14.37): a key none of whose
pieces carries a rail keeps its
compact value, typed with its members at the lifts. -/
theorem hdatT_of_railFree (P : DecoProgram) (st : ℕ × ℕ → H × Fin R₀.letters) (q : Fin RT.letters → Bool)
    (rail : Letter → Bool) (turns : List (ℕ × DecoSel R₀ ℕ)) (origins : ℕ → List (KeyPiece R₀))
    (lifts : List (List H)) (c : CExpr R₀.signature)
    (h : ∀ off < nWord c, (origins off).any (pieceHasRail P rail) = false →
      TypedSelM hτ pv lo P st (((turns.lookup off).getD (.lit [])).map pv) (lifts.getD off [])) :
    ∀ off < nWord c, (origins off).any (pieceHasRail P rail) = false →
      ∃ (σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls' : List H),
        TypedSelM hτ pv lo P st σ' ls' ∧
          List.Forall₂ (SameDatum hτ (loT := loT))
            ((selDataM hτ pv lo tl P (mergedOracle P pv rail turns origins off) (lifts.getD off [])).filter
              fun d => !q (d.letter loT))
            ((selDataM hτ pv lo tl P σ' ls').filter fun d => !q (d.letter loT)) := by
  intro off hoff hfree
  have hm : mergedOracle P pv rail turns origins off = ((turns.lookup off).getD (.lit [])).map pv := by
    simp [mergedOracle, mergeKey, hfree]
  refine ⟨_, _, h off hoff hfree, ?_⟩
  rw [hm]
  exact List.forall₂_same.mpr fun d _ => sameDatum_refl hτ d

end RailFree

/-! ## The letters at the keys without rails -/

section Letters

variable {L : ExactFieldPresentation} {R : RecordDatum L}

end Letters

/-! ## The references of the positions with sharing read off the values -/

section Runs

open SymPlGH.Record.Direct.CutGraph

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A concatenation of values with references of at most one letter has references of at most one letter. -/
theorem oneLetterRefs_joinSels {G : Type} (P : DecoProgram) :
    ∀ l : List (DecoSel R G), (∀ x ∈ l, OneLetterRefs P x) → OneLetterRefs P (joinSels l)
  | [], _ => trivial
  | [x], h => h x List.mem_cons_self
  | x :: y :: rest, h =>
      ⟨h x List.mem_cons_self, oneLetterRefs_joinSels P (y :: rest) fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

/-- **The compact value at a key whose runs have at most one letter has references of at most one letter**
(Lemmas 14.34 and 14.37): every run is one reference to the node of its slice, whose word has the
letters of the slice. -/
theorem oneLetterRefs_build (c : CutReads R) (hroot : c.root < c.wp.length) (P₀ : DecoProgram) (off : ℕ)
    (hone : ∀ segs, c.keys.lookup off = some segs → ∀ sg ∈ segs, ∀ st len rev dual g,
      sg = ReadSeg.run st len rev dual g → len ≤ 1) :
    ∀ σc, (compactTurns c.build P₀.length).lookup off = some σc → OneLetterRefs (compactProg c.build P₀) σc := by
  intro σc hσc
  rw [lookup_compactTurns] at hσc
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hσc
  have hlk : c.build.turns.lookup off = (c.keys.lookup off).map fun segs => joinSels (segs.map c.segSel) :=
    lookup_map_snd (fun segs : List (ReadSeg R) => joinSels (segs.map c.segSel)) off c.keys
  rw [hlk] at hσ
  obtain ⟨segs, hsegs, rfl⟩ := Option.map_eq_some_iff.mp hσ
  refine (oneLetterRefs_shiftRefs P₀ c.build.extra _).mpr (oneLetterRefs_joinSels _ _ fun x hx => ?_)
  obtain ⟨sg, hsg, rfl⟩ := List.mem_map.mp hx
  cases sg with
  | lit s => trivial
  | run st len rev dual g =>
      have hm : ReadSeg.run st len rev dual g ∈ c.segs :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨(off, segs), CutGraph.mem_of_lookup c.keys off segs hsegs, hsg⟩)
      have hk : (st, len) ∈ c.runKeys := List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
      have hlen := hone segs hsegs _ hsg st len rev dual g rfl
      show (decoWordAt c.trans.1 _ _).length ≤ 1
      rw [c.decoWordAt_runNode hroot hk rev dual]
      unfold CutReads.runDecoWord
      split_ifs <;> simp only [List.length_map, List.length_reverse, List.length_take] <;> omega

end Runs

end SymPlGH.Record.Direct
