module

public import SymPlGH.Paper.Section14RecordPlusEntryPublicCoordsKit
/-!
# The turn coordinates of `D⁺` along chains ending at typed letters of their carriers (Section 14.10,
Lemma 14.47; Lemmas 14.37, 14.47)

The chains of letters reaching the turn coordinates of `D⁺` from the readers of the start variables of their labels
(`bendCoord_chain`, `plusExtraTurn_chain`, `Record.publicCoord`, `publicCoord_concrete`) follow the value of the
coordinate from a typed letter of the reader to a typed letter of the letter carrying the coordinate: the same
statements keep that typed letter (`bendCoord_chain_end`, `startTurn_follows_end`, `plusExtraTurn_chain_end`,
`Record.publicCoord_end`, `publicCoord_end_concrete`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Bends

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)
  (hflat : Cat.flat r.program = flatD wl r.program)

variable {RT : RecordDatum P.L} [RT.PrincipalReaders] {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tl : Letter → G → Letter)
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

include hflat in
/-- **A turn coordinate of a read bend of `D⁺` is reached along a chain following its value, ending at a typed letter
of the letter carrying the slot** (Lemma 14.47):
at the coordinate `m` of the data of the turn slots, which is the turn slot `i` of a read bend on a flattened node of
more than one letter, the value of the coordinate over the base of leaves (`turnValue`) is followed by the transport
of a chain of letters from the reader of the start of its label to the letter carrying the slot, when the leaves of
the base are the values of the members and of the decorations. -/
theorem bendCoord_chain_end (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧ passes l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
    (hmate : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) = (TL.σ (P.X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (P.X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a)
    (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) (M : ℕ) (Pe : DecoProgram)
    (lifts : List (List G)) (N : ℕ) (leaf : ℕ → RT.Perms × G) (hleaf0 : leaf 0 = (1, 1))
    {off o : ℕ} {e : CExpr P.R.signature} {q : ℕ × Bool} {bb : Bool}
    (he : (off, o, e) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (hb : (e = .cup q ∧ bb = q.2) ∨ (e = .cap q ∧ bb = !q.2)) (hX : q.1 < Cat.n0 r.program)
    (hfl : isLitNode (Cat.plusProgram r.program) q.1 = false) {C : Chain} (hC : Record.chainOfF Cat K r q.1 = some C)
    (hN : NamesAt Cat wl K r TL hτ code passes y startVal q.1) {i : ℕ} {x : ℕ × ℕ}
    (hx : LeafTurn (R₀ := P.R) (Record.tws Cat K r) tabTurns o e x i)
    (hmN : off + M ≤ N)
    (hleafM : (⟨(leaf (off + M)).1, (leaf (off + M)).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
      Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩)
    (hleafD : ∀ h ∈ (Record.plusDecoProgram Cat wl K r ++ Pe).decos,
      (⟨(leaf h).1, (leaf h).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) = Record.decoValD Cat K TL hτ code r y startVal h)
    (hdecoN : ∀ h ∈ (Record.plusDecoProgram Cat wl K r ++ Pe).decos, h ≤ N ∧ h ≠ 0)
    {m : ℕ} (data : List (SymPlGH.Record.Direct.SlotDatum RT))
    (hm : data[m]? = (nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r))
      lifts (Record.plusDecoProgram Cat wl K r ++ Pe) (off, o, e))[i]?) :
    ∃ (t : DecoLetter) (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (a a' : Fin RT.letters),
      data[m]? = some (.inl (off + M, t)) ∧ (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      LetterChainOK (Record.tws Cat K r) passes (Record.plusD Cat K r) x₀ s x ∧
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a ∧
      Follows (chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s)
        (turnValue G τ (leafBase N) (Record.plusDecoProgram Cat wl K r ++ Pe) data leaf m) a a' ∧
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x a' := by
  obtain ⟨t, ht, x₀, hv, hch⟩ := bendTurn_chain Cat wl K r hflat TL hτ code passes tl tabTurns htr hcov htyp hpass
    hσ hdualL hds hspec hmate hdual hreaders₀ y startVal M Pe lifts he hb hX hfl hC hN hx
  have hdm := hm.trans ht
  obtain ⟨s, hs, a, a', ha, ha', -, hf⟩ := hch
  refine ⟨t, x₀, s, a, a', hdm, hv, hs, ha, ?_, ha'⟩
  have hdecs : ∀ h ∈ t.2.2, decoOfAddr G (Record.plusDecoProgram Cat wl K r ++ Pe) h ∈
      (Record.plusDecoProgram Cat wl K r ++ Pe).decos := by
    intro h hh
    have hnode : nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusDecoProgram Cat wl K r ++ Pe) (off, o, e) =
        selDataL TL P.X.letterOf tl hreaders₀ (Record.plusDecoProgram Cat wl K r ++ Pe) (cupSegs [(q.1, bb, off + M)])
          (lifts.getD off []) := by
      unfold nodeData
      rw [lookup_plusTurnsR_bend Cat wl K r M he hb hfl]
    have hXl := lt_length_plusDeco Cat wl K r hflat hX
    have hlenP : (Record.plusDecoProgram Cat wl K r ++ Pe).len q.1 = Record.flen Cat K r q.1 := by
      show ((Record.plusDecoProgram Cat wl K r ++ Pe).word q.1).length = _
      rw [DecoProgram.word_append _ _ hXl, length_word_plusDeco Cat wl K r hflat]
    have hpw : (portWordAt (Record.tws Cat K r) q).length = Record.flen Cat K r q.1 := by
      unfold portWordAt
      split
      · exact length_dualWord _
      · rfl
    obtain ⟨hi, -⟩ := bend_places Cat K r tabTurns hb hpw hx
    obtain ⟨t', ht', -, hdec⟩ := selDataL_cupSegs TL P.X.letterOf tl hreaders₀ hmate hdual
      (Record.plusDecoProgram Cat wl K r ++ Pe) q.1 (off + M) bb (lifts.getD off []) (i := i) (by rw [hlenP]; exact hi)
    rw [← hnode] at ht'
    have htt : t' = t := by
      rw [ht] at ht'
      simp only [Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at ht'
      exact ht'.symm
    subst htt
    have hmem : decoOfAddr G (Record.plusDecoProgram Cat wl K r ++ Pe) h ∈
        ((decoWordAt (Record.plusDecoProgram Cat wl K r ++ Pe) q.1
          (if i < (Record.plusDecoProgram Cat wl K r ++ Pe).len q.1 then !bb else bb)).getD
          (if i < (Record.plusDecoProgram Cat wl K r ++ Pe).len q.1 then i
            else i - (Record.plusDecoProgram Cat wl K r ++ Pe).len q.1) portDflt).2.2 := by
      rw [← hdec]
      exact List.mem_map_of_mem hh
    refine mem_decos_of_decoWordAt _ q.1
      (if i < (Record.plusDecoProgram Cat wl K r ++ Pe).len q.1 then !bb else bb) _ ?_ _ hmem
    have hlt : (if i < (Record.plusDecoProgram Cat wl K r ++ Pe).len q.1 then i
        else i - (Record.plusDecoProgram Cat wl K r ++ Pe).len q.1) <
        (decoWordAt (Record.plusDecoProgram Cat wl K r ++ Pe) q.1
          (if i < (Record.plusDecoProgram Cat wl K r ++ Pe).len q.1 then !bb else bb)).length := by
      rw [length_decoWordAt, hlenP]
      split <;> omega
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem _
  rw [turnValue_inl hτ.act hτ.mul N leaf hleaf0 _ data hdm hmN (fun h hh => (hdecoN _ (hdecs h hh)).1), hleafM]
  have hmap : (List.map (fun j => (⟨(leaf j).1, (leaf j).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G))
      (List.map (decoOfAddr G (Record.plusDecoProgram Cat wl K r ++ Pe)) t.2.2)) =
      (List.map (decoOfAddr G (Record.plusDecoProgram Cat wl K r ++ Pe)) t.2.2).map
        (Record.decoValD Cat K TL hτ code r y startVal) := List.map_congr_left (fun h hh => by
    obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hh
    exact hleafD _ (hdecs h' hh'))
  rw [hmap]
  exact hf

end Bends

section Extras

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)

variable {RT : RecordDatum P.L} [RT.PrincipalReaders] {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (tl : Letter → G → Letter) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **A turn slot labelled by a start and valued by the chain from it** (Lemma 14.47): a turn datum without
decorations, labelled by the variable of the start `x₀` of a chain to `x` (`Record.StartChainOK`), under a member
whose value is the value of that chain (`Record.startVal`), is reached from `x₀` by a chain of letters whose transport
follows the value of the turn slot, ending at a typed letter of `x`. -/
theorem startTurn_follows_end (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧
          plusPasses (Record.tws Cat K r) l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
    (y : List (Fin d)) (N : ℕ) (leaf : ℕ → RT.Perms × G) (hleaf0 : leaf 0 = (1, 1)) (Pp : DecoProgram)
    (data : List (SymPlGH.Record.Direct.SlotDatum RT)) {m a : ℕ} {t : DecoLetter}
    (hdm : data[m]? = some (.inl (a, t))) (haN : a ≤ N) (hdec : t.2.2.map (decoOfAddr G Pp) = [])
    {x₀ x : ℕ × ℕ} {steps : List StartStep} (hv : (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0)
    (hch : Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀ steps x)
    (hleaf : (⟨(leaf a).1, (leaf a).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
      Record.startVal Cat K TL hτ code r y steps) :
    ∃ (s : List (FlowStep × Bool)) (a₀ a' : Fin RT.letters),
      LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x₀ s x ∧
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a₀ ∧
      Follows (chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s)
        (turnValue G τ (leafBase N) Pp data leaf m) a₀ a' ∧
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x a' := by
  have hnil : t.2.2 = [] := List.map_eq_nil_iff.mp hdec
  have hval : turnValue G τ (leafBase N) Pp data leaf m =
      listHom hτ.act hτ.mul (Record.startVal Cat K TL hτ code r y steps) := by
    rw [turnValue_inl hτ.act hτ.mul N leaf hleaf0 Pp data hdm haN (fun h hh => by rw [hnil] at hh; cases hh), hleaf,
      hnil]
    simp
  obtain ⟨s, hs, a₀, a', ha₀, ha', -, hf⟩ := pairChainOK_startChain Cat K r TL hτ code htr hcov hn0 htyp hpass hσ
    hdualL hds hspec y steps x₀ x hch (leafEntry_of_varLetters Cat K r TL hv)
  exact ⟨s, a₀, a', hs, ha₀, by rw [hval]; exact hf, ha'⟩


/-- **Lemma 14.47 at a turn slot of a leaf of its own of `D⁺`**: at the turn slot `i` of a read bend on a port
of a literal letter, or of a transport entry, when the search of the start of the leaf succeeds and the member of the
offset of the node has the value of the chain found (`Record.startVal` of `Record.extraSteps`), the oracle names the
member with a typed letter whose label is the variable of a reader `x₀`, joined to the letter carrying the turn slot by a
chain of letters whose transport follows the value of the turn slot, ending at a typed letter of that letter. -/
theorem plusExtraTurn_chain_end (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧
          plusPasses (Record.tws Cat K r) l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
    (hmate : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) = (TL.σ (P.X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (P.X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a)
    (y : List (Fin d)) (M : ℕ) (lifts : List (List G)) (N : ℕ) (leaf : ℕ → RT.Perms × G) (hleaf0 : leaf 0 = (1, 1))
    (htabT : ∀ l s t p, p ∈ tabTurns l s t → p = (0, 0))
    {off o : ℕ} {e : CExpr P.R.signature} (he : (off, o, e) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (htrL : ∀ l s t, e = .table l s t → l = Cat.transLabel)
    (hone : ∀ q, e = .cup q ∨ e = .cap q → isLitNode (Cat.plusProgram r.program) q.1 = true)
    (hwalk : (Record.extraWalk Cat K r (off, o, e)).isSome) (hmN : off + M ≤ N)
    (hleafE : (⟨(leaf (off + M)).1, (leaf (off + M)).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
      Record.startVal Cat K TL hτ code r y (Record.extraSteps Cat K r (off, o, e)))
    {i : ℕ} {x : ℕ × ℕ} (hx : LeafTurn (R₀ := P.R) (Record.tws Cat K r) tabTurns o e x i)
    (data : List (SymPlGH.Record.Direct.SlotDatum RT)) {m : ℕ}
    (hdi : data[m]? = (nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r))
      lifts (Record.plusP0R Cat wl K r) (off, o, e))[i]?) :
    ∃ (t : DecoLetter) (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (a a' : Fin RT.letters),
      data[m]? = some (.inl (off + M, t)) ∧ (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x₀ s x ∧
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a ∧
      Follows (chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s)
        (turnValue G τ (leafBase N) (Record.plusP0R Cat wl K r) data leaf m) a a' ∧
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x a' := by
  obtain ⟨hxe, t, ht, hlab, hdec⟩ := plusExtra_datum Cat wl K r TL tl tabTurns hmate hdual hreaders₀ M lifts htabT he
    htrL hone hx
  obtain ⟨⟨x₀, steps⟩, hw⟩ := Option.isSome_iff_exists.mp hwalk
  obtain ⟨hv, hch⟩ := Record.extraWalk_sound hw
  have hseed : Record.extraSeed Cat K r (off, o, e) = some x₀ := by simp [Record.extraSeed, hw]
  have hsteps : Record.extraSteps Cat K r (off, o, e) = steps := by simp [Record.extraSteps, hw]
  have hl1 : t.2.1.1 = Record.startLabel Cat K r x₀ := by rw [hlab]; simp [Record.wordExtraLab, hseed]
  have hdm : data[m]? = some (.inl (off + M, t)) := hdi.trans ht
  rw [← hl1] at hv
  rw [← hxe] at hch
  rw [hsteps] at hleafE
  obtain ⟨s, a₀, a', hs, ha, hf, ha'⟩ := startTurn_follows_end Cat K r TL hτ code htr hcov hn0 htyp hpass hσ hdualL hds hspec
    y N leaf hleaf0 (Record.plusP0R Cat wl K r) data hdm hmN hdec hv hch hleafE
  exact ⟨t, x₀, s, a₀, a', hdm, hv, hs, ha, hf, ha'⟩

end Extras

section Coords

variable {P : PlusData} {Cat : PlusCatalogue P} {wl : ℕ → Word} {K : RecordKit} {r : Record}

variable {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

variable [Fintype G] (tl : Letter → G → Letter)

/-- **A turn coordinate of `D⁺` off the colour runs is reached along a chain following its value** (Lemma
14.47, Lemmas 14.37 and 14.47): at a closed record of the run, a letter `x` carrying the turn coordinate `m` of
`D⁺` at a word node that is no leaf of its own on a colour run is reached, from the reader `x₀` of the start variable of
the label of the datum of `m`, by a chain of letters whose transport follows the value of the coordinate over the base
of leaves at the names (`Record.publicLeaf`), ending at a typed letter of `x`. -/
theorem Record.publicCoord_end [hPR : RT.PrincipalReaders] (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
    (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r) (hR : Record.Ribbons Cat K r) {root : ℕ}
    (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
    (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hlc : ∀ ℓ, ℓ < Cat.n0 r.program → ∀ c o, (Record.tws Cat K r).getD ℓ .empty = .letter c o →
      Cat.isColour (c, o) = false)
    (hmate : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) = (TL.σ (P.X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (P.X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a)
    (letterCup : ∀ a : Letter, OExpr P.R.signature [] [P.X.letterOf a, P.X.letterOf (dualLetter a)])
    (hcap : ∀ q, nTurns P.X (Record.tws Cat K r) letterCup (.cap q) =
      (portWordAt (Record.tws Cat K r) q).length + (portWordAt (Record.tws Cat K r) q).length)
    (htab : ∀ off o l s t, (off, o, CExpr.table l s t) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 →
      nTurns P.X (Record.tws Cat K r) letterCup (.table l s t) = 1 ∧ portWordAt (Record.tws Cat K r) t ≠ [] ∧
        l = Cat.transLabel)
    (lifts : List (List G))
    (hfit : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0,
      (nodeData TL P.X.letterOf tl hreaders₀
        (renameMembers (· + Record.publicM Cat wl K r) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusP0R Cat wl K r) e).length = nTurns P.X (Record.tws Cat K r) letterCup e.2.2)
    (y : List (Fin d)) {x : ℕ × ℕ} {m : ℕ}
    (hxm : (x, m) ∈ turnLetters P.X (Record.tws Cat K r) letterCup plusTabTurns (Record.plusD Cat K r) 0 0)
    (hnc : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0, ∀ i,
      LeafTurn (R₀ := P.R) (Record.tws Cat K r) plusTabTurns e.2.1 e.2.2 x i → ¬ Record.ColourHead Cat K r e) :
    ∃ (t : DecoLetter) (a'' : ℕ) (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (a a' : Fin RT.letters),
      (turnDataL TL P.X.letterOf tl hreaders₀
        (renameMembers (· + Record.publicM Cat wl K r) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusP0R Cat wl K r) (Record.plusD Cat K r) 0)[m]? = some (.inl (a'', t)) ∧
      (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x₀ s x ∧
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a ∧
      Follows (chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s)
        (turnValue G τ (leafBase (Record.publicN Cat wl K r)) (Record.plusP0R Cat wl K r)
          (turnDataL TL P.X.letterOf tl hreaders₀
            (renameMembers (· + Record.publicM Cat wl K r) (Record.plusTurnsR Cat wl K r)) lifts
            (Record.plusP0R Cat wl K r) (Record.plusD Cat K r) 0)
          (Record.publicLeaf Cat wl K TL hτ code r y) m) a a' ∧
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x a' := by
  set M := Record.publicM Cat wl K r with hMdef
  set N := Record.publicN Cat wl K r with hNdef
  have hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧
          plusPasses (Record.tws Cat K r) l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j) :=
    fun hX _ _ hB hB' _ h => crossStep_passes Cat K htr r hcov hX hB hB' h
  have hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C := fun X C hX hL => (Record.chainOfF_spec htr hcov hc hinv hflatT hX hL).1 C
  have hiff : ∀ X, X < Cat.n0 r.program → 0 < Record.flen Cat K r X →
      ((∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) ↔ (Record.chainOfF Cat K r X).isSome) :=
    fun X hX hL => (Record.chainOfF_spec htr hcov hc hinv hflatT hX hL).2
  have hbound : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0, ∀ x i,
      LeafTurn (R₀ := P.R) (Record.tws Cat K r) plusTabTurns e.2.1 e.2.2 x i →
        i < nTurns P.X (Record.tws Cat K r) letterCup e.2.2 := by
    intro e he x i h
    rcases h with ⟨q, h1, hi, -⟩ | ⟨q, h1, hi, -⟩ | ⟨l, s, t, p, h1, hp, -, rfl⟩
    · rw [h1, nTurns_cup]; rw [h1] at hi; simpa [runTgt, lettersAt] using hi
    · rw [h1, hcap]; rw [h1] at hi; simpa [runSrc, lettersAt] using hi
    · have hm : (e.1, e.2.1, CExpr.table l s t) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 := by
        rw [← h1]; exact he
      rw [h1, (htab _ _ _ _ _ hm).1]
      simp only [plusTabTurns, List.mem_singleton] at hp
      subst hp; exact Nat.zero_lt_one
  obtain ⟨-, -, e, he, i, hdi, hlt⟩ := turnDataL_at TL P.X.letterOf tl hreaders₀ P.X (Record.tws Cat K r) letterCup
    plusTabTurns (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts (Record.plusP0R Cat wl K r)
    (Record.plusD Cat K r) 0 0 0 hfit hbound x m hxm
  rw [Nat.sub_zero] at hdi
  have hnce := hnc e he i hlt
  obtain ⟨off, o, ℓ⟩ := e
  have hmN : off + M ≤ N := by
    have := Record.offset_lt_nWord he; simp only at this; rw [hNdef]; unfold Record.publicN; omega
  have hleafM := Record.publicLeaf_member (wl := wl) TL hτ code y he
  simp only at hleafM
  have hmem := mem_leaves_of_wordNodes _ 0 0 _ he
  simp only at hmem
  by_cases hb : ∃ q, (ℓ = .cup q ∨ ℓ = .cap q) ∧ isLitNode (Cat.plusProgram r.program) q.1 = false
  · -- a read bend on a node of the flattened program
    obtain ⟨q, hq, hfl⟩ := hb
    have hd : (o, CExpr.cup q) ∈ leavesFrom (Record.plusD Cat K r) 0 ∨
        (o, CExpr.cap q) ∈ leavesFrom (Record.plusD Cat K r) 0 := by
      rcases hq with rfl | rfl
      · exact Or.inl hmem
      · exact Or.inr hmem
    have hne : portWordAt (Record.tws Cat K r) q ≠ [] := by
      intro h0
      rcases hlt with ⟨q', h1, hi, -⟩ | ⟨q', h1, hi, -⟩ | ⟨l, s, t, p, h1, -, -, -⟩
      · rcases hq with rfl | rfl <;> cases h1
        simp [runTgt, lettersAt, h0] at hi
      · rcases hq with rfl | rfl <;> cases h1
        simp [runSrc, lettersAt, h0] at hi
      · rcases hq with rfl | rfl <;> cases h1
    have hX := Record.bend_lt_n0 htr hcov hflatT.1 hd hfl hne
    have hL : 0 < Record.flen Cat K r q.1 := by
      unfold Record.flen
      have := congrArg List.length (show portWordAt (Record.tws Cat K r) q = _ from rfl)
      rw [length_portWordAt] at this
      rcases Nat.eq_zero_or_pos ((Record.tws Cat K r).word q.1).length with h0 | h0
      · exfalso; apply hne; rw [← List.length_eq_zero_iff, length_portWordAt]; exact h0
      · exact h0
    have hocc : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 q.1 ⟨o, 0, 0, q.2⟩ := by
      have hT := Record.bend_tagged htr hcov hq hmem
      refine ⟨(o, ℓ), hT, rfl, (0, q), ?_, rfl, ?_⟩
      · rcases hq with rfl | rfl <;> simp [leafPorts]
      · unfold portOccs
        refine List.mem_map.mpr ⟨(0, false), ?_, ?_⟩
        · simp [subOcc]
        · cases q.2 <;> simp
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp ((hiff q.1 hX hL).mp ⟨_, hocc⟩)
    have hlet : Record.isLetterNode Cat K r q.1 = false := hfl
    have hN := Record.publicNamesAt TL hτ code hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha
      htyp hσ hdualL hds hlc y q.1 hX hlet C hC
    have hleafM' : (⟨(Record.publicLeaf Cat wl K TL hτ code r y (off + M)).1,
        (Record.publicLeaf Cat wl K TL hτ code r y (off + M)).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
        Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩ := by
      rw [hleafM]
      rcases hq with rfl | rfl <;> simp [Record.publicMember, hfl]
    have hleafD : ∀ h ∈ (Record.plusP0R Cat wl K r).decos,
        (⟨(Record.publicLeaf Cat wl K TL hτ code r y h).1, (Record.publicLeaf Cat wl K TL hτ code r y h).2⟩ :
          RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
          Record.decoValD Cat K TL hτ code r y (Record.startValR Cat K TL hτ code r y) h :=
      fun h hh => Record.publicLeaf_deco TL hτ code y hh
    have hdecoN : ∀ h ∈ (Record.plusP0R Cat wl K r).decos, h ≤ N ∧ h ≠ 0 := by
      intro h hh
      obtain ⟨h0, hl'⟩ := Record.decos_plusP0R hh
      refine ⟨?_, by omega⟩
      rw [hNdef]; unfold Record.publicN Record.publicM Record.plusP0R; rw [List.length_append]; omega
    have hb' : (ℓ = .cup q ∧ q.2 = q.2) ∨ (ℓ = .cap q ∧ (!q.2) = !q.2) := by
      rcases hq with h | h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
    rcases hb' with hb'' | hb''
    · obtain ⟨t, x₀, s, a, a', h1, h2, h3, h4, h5, h6⟩ := bendCoord_chain_end Cat wl K r (hf r.program) TL hτ code
        (plusPasses (Record.tws Cat K r)) tl plusTabTurns htr hcov htyp hpass hσ hdualL hds hspec hmate hdual hreaders₀
        y (Record.startValR Cat K TL hτ code r y) M
        (wordExtras (Cat.plusProgram r.program) (Record.wordExtraLab Cat K r) (Record.plusD Cat K r)) lifts N
        (Record.publicLeaf Cat wl K TL hτ code r y) (Record.publicLeaf_zero TL hτ code y) he (Or.inl hb'') hX hfl hC
        hN hlt hmN hleafM' hleafD hdecoN _ hdi
      exact ⟨t, _, x₀, s, a, a', h1, h2, h3, h4, h5, h6⟩
    · obtain ⟨t, x₀, s, a, a', h1, h2, h3, h4, h5, h6⟩ := bendCoord_chain_end Cat wl K r (hf r.program) TL hτ code
        (plusPasses (Record.tws Cat K r)) tl plusTabTurns htr hcov htyp hpass hσ hdualL hds hspec hmate hdual hreaders₀
        y (Record.startValR Cat K TL hτ code r y) M
        (wordExtras (Cat.plusProgram r.program) (Record.wordExtraLab Cat K r) (Record.plusD Cat K r)) lifts N
        (Record.publicLeaf Cat wl K TL hτ code r y) (Record.publicLeaf_zero TL hτ code y) he (Or.inr hb'') hX hfl hC
        hN hlt hmN hleafM' hleafD hdecoN _ hdi
      exact ⟨t, _, x₀, s, a, a', h1, h2, h3, h4, h5, h6⟩
  · -- a leaf of its own
    have hone : ∀ q, ℓ = .cup q ∨ ℓ = .cap q → isLitNode (Cat.plusProgram r.program) q.1 = true := by
      intro q hq
      by_contra hne
      exact hb ⟨q, hq, by simpa using hne⟩
    have hcolT : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0)
        (Record.extraTarget Cat K r (off, o, ℓ)) = false := by
      cases h : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0)
          (Record.extraTarget Cat K r (off, o, ℓ))
      · rfl
      · exact absurd ⟨hone, h⟩ hnce
    have hn0 : 0 < Cat.n0 r.program := by
      unfold PlusCatalogue.n0; rw [hf]
      unfold flatD; simp [eraseDecorated, decoFlat]
    -- the run of the letter of the leaf has an auxiliary end
    have hrl : RunLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2
        (Record.extraTarget Cat K r (off, o, ℓ)) := by
      rcases hlt with ⟨q, h1, -, -⟩ | ⟨q, h1, -, -⟩ | ⟨l, s, t, p, h1, -, -, -⟩
      · subst h1
        obtain ⟨c0, o0, hg⟩ : ∃ c0 o0, (Record.tws Cat K r).getD q.1 .empty = .letter c0 o0 := by
          have := hone q (Or.inl rfl)
          unfold isLitNode at this
          split at this
          · rename_i c0 o0 h; exact ⟨c0, o0, h⟩
          · cases this
        have hp1 : (portWordAt (Record.tws Cat K r) q).length = 1 := by
          rw [length_portWordAt]; exact word_letter_len _ hg
        refine ⟨(o, .cup q), Record.bend_tagged htr hcov (Or.inl rfl) hmem, rfl, Or.inr ?_⟩
        simp only [Record.extraTarget]
        have hp1' : (portWordAt (Record.plusTagged Cat K r).1 q).length = 1 := hp1
        simp [runTgt, lettersAt, hp1']
      · subst h1
        obtain ⟨c0, o0, hg⟩ : ∃ c0 o0, (Record.tws Cat K r).getD q.1 .empty = .letter c0 o0 := by
          have := hone q (Or.inr rfl)
          unfold isLitNode at this
          split at this
          · rename_i c0 o0 h; exact ⟨c0, o0, h⟩
          · cases this
        have hp1 : (portWordAt (Record.tws Cat K r) q).length = 1 := by
          rw [length_portWordAt]; exact word_letter_len _ hg
        refine ⟨(o, .cap q), Record.bend_tagged htr hcov (Or.inr rfl) hmem, rfl, Or.inl ?_⟩
        simp only [Record.extraTarget]
        have hp1' : (portWordAt (Record.plusTagged Cat K r).1 q).length = 1 := hp1
        simp [runSrc, lettersAt, hp1']
      · subst h1
        have hT := (table_plusD_tagged htr hcov hmem).1
        have ht := (htab _ _ _ _ _ he).2.1
        refine ⟨(o, .table l s t), hT, rfl, Or.inr ?_⟩
        simp only [Record.extraTarget]
        have ht' : portWordAt (Record.plusTagged Cat K r).1 t ≠ [] := ht
        have hpos : 0 < (portWordAt (Record.plusTagged Cat K r).1 t).length := List.length_pos_of_ne_nil ht'
        refine List.mem_map.mpr ⟨((o, (portWordAt (Record.plusTagged Cat K r).1 s).length + 0), false), ?_, rfl⟩
        exact List.mem_map.mpr ⟨0, List.mem_range.mpr hpos, rfl⟩
    obtain ⟨a₁, -, -, haE, -, hxa, -, -⟩ := (plusRunInvW_closed hc hinv).1.2.1 _ hrl
    have haux : ∃ a, Record.AuxEnd Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2
        (Record.extraTarget Cat K r (off, o, ℓ)) a := by
      refine ⟨a₁, auxEnd_of_colAt htr hcov hinj haE ?_, hxa⟩
      rw [← Record.colAt_runLinked hinj htr hl hold hwt hcov hroot hwords hxa]
      exact hcolT
    have hJ : (∃ q, ((off, o, ℓ).2.2 = .cup q ∨ (off, o, ℓ).2.2 = .cap q) ∧
        isLitNode (Cat.plusProgram r.program) q.1 = true ∧ Cat.n0 r.program ≤ q.1) ∨
        ∃ l s t, (off, o, ℓ).2.2 = .table l s t := by
      rcases hlt with ⟨q, h1, -, -⟩ | ⟨q, h1, -, -⟩ | ⟨l, s, t, p, h1, -, -, -⟩
      · refine Or.inl ⟨q, Or.inl h1, hone q (Or.inl h1), ?_⟩
        exact Record.bendPort_n0_le htr hcov (hf r.program) (fun i => by rw [ha]) (Or.inl (by have h1' : ℓ = CExpr.cup q := h1; rw [h1'] at hmem; exact hmem))
          (hone q (Or.inl h1))
      · refine Or.inl ⟨q, Or.inr h1, hone q (Or.inr h1), ?_⟩
        exact Record.bendPort_n0_le htr hcov (hf r.program) (fun i => by rw [ha]) (Or.inr (by have h1' : ℓ = CExpr.cap q := h1; rw [h1'] at hmem; exact hmem))
          (hone q (Or.inr h1))
      · exact Or.inr ⟨l, s, t, h1⟩
    obtain ⟨x₁, hseed, -, -⟩ := Record.extraSteps_spec hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv
      hflatT hf ha he hJ haux
    have hwalk : (Record.extraWalk Cat K r (off, o, ℓ)).isSome := by
      unfold Record.extraSeed at hseed
      cases hw : Record.extraWalk Cat K r (off, o, ℓ) with
      | none => rw [hw] at hseed; cases hseed
      | some _ => rfl
    have htrL : ∀ l s t, ℓ = .table l s t → l = Cat.transLabel := by
      intro l s t h1
      subst h1
      exact (htab _ _ _ _ _ he).2.2
    have hleafE : (⟨(Record.publicLeaf Cat wl K TL hτ code r y (off + M)).1,
        (Record.publicLeaf Cat wl K TL hτ code r y (off + M)).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
        Record.startVal Cat K TL hτ code r y (Record.extraSteps Cat K r (off, o, ℓ)) := by
      rw [hleafM]
      unfold Record.publicMember
      cases ℓ with
      | cup q => simp [hone q (Or.inl rfl)]
      | cap q => simp [hone q (Or.inr rfl)]
      | _ => rfl
    obtain ⟨t, x₀, s, a, a', h1, h2, h3, h4, h5, h6⟩ := plusExtraTurn_chain_end Cat wl K r TL hτ code tl plusTabTurns htr hcov
      hn0 htyp hpass hσ hdualL hds hspec hmate hdual hreaders₀ y M lifts N (Record.publicLeaf Cat wl K TL hτ code r y)
      (Record.publicLeaf_zero TL hτ code y) (fun l s t p hp => by simpa [plusTabTurns] using hp) he htrL hone hwalk
      hmN hleafE hlt _ hdi
    exact ⟨t, _, x₀, s, a, a', h1, h2, h3, h4, h5, h6⟩

end Coords

section Concrete

open SymPlGH.TwoSorted SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **The turn coordinates of `D⁺` off the colour runs along chains ending at typed letters of their
carriers at every closed record of the run of Lemma 14.23**
(Lemma 14.47, Lemmas 14.37 and 14.47), at the matrix of the datum: a letter `x` carrying the turn coordinate
`m` of `D⁺` at a word node that is no leaf of its own on a colour run is reached, from the reader `x₀` of the start
variable of the label of the datum of `m`, by a chain of letters whose transport follows the value of the coordinate
over the base of leaves at the names. -/
theorem publicCoord_end_concrete (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (lifts : List (List (Equiv.Perm (ClassVariant D DL DR C))))
    (y : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))) {xl : ℕ × ℕ} {m : ℕ}
    (hxm : (xl, m) ∈ turnLetters (plusDataKit X (routeBlocks X) (routeBanks X)).X
      (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) (concCup X) plusTabTurns
      (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 0)
    (hnc : ∀ e ∈ wordNodesFrom (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 0, ∀ i,
      LeafTurn (R₀ := (plusDataKit X (routeBlocks X) (routeBanks X)).R)
        (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) plusTabTurns e.2.1 e.2.2 xl i →
        ¬ Record.ColourHead (concreteCat X) (recordKit X Cp.tagPeriod) r e) :
    ∃ (t : DecoLetter) (a'' : ℕ) (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool))
      (a a' : Fin (plusTDatum X (routeTyping X) (concExtra X)).letters),
      (turnDataL (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (concTl X) (concReaders X)
        (renameMembers (· + Record.publicM (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
          (Record.plusTurnsR (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)) lifts
        (Record.plusP0R (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0)[m]? = some (.inl (a'', t)) ∧
      (x₀, t.2.1.1) ∈ varLetters (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 0 ∧
      LetterChainOK (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (plusPasses (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) x₀ s xl ∧
      LeafEntry (concTL X) (inPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
          (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
          (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) 1
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 x₀ a ∧
      Follows (chainTransport (concTL X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          (plusAct X (routeTyping X) (concExtra X))
          (inPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
            (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
          (outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
            (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
          (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) 1
          (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) y s)
        (turnValue (Equiv.Perm (ClassVariant D DL DR C)) (plusTau X (routeTyping X) (concExtra X))
          (leafBase (Record.publicN (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r))
          (Record.plusP0R (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
          (turnDataL (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (concTl X) (concReaders X)
            (renameMembers (· + Record.publicM (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
              (Record.plusTurnsR (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)) lifts
            (Record.plusP0R (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
            (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0)
          (Record.publicLeaf (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) (concTL X) (concHτ X)
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) r y) m) a a' ∧
      LeafEntry (concTL X) (inPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
          (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
          (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) 1
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 xl a' := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, hlt, hs, ht⟩ := S.pieces.outcome_spec h
  obtain ⟨-, hR, hLW⟩ := plusRunInvW_closed hcl hplus.runs
  have hl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hold := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program
  have hinj := plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hf : ∀ ws, (concreteCat X).flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have ha : ∀ ws, (concreteCat X).flatAddr ws = flatAddrD (routeBlocks X).wl ws := fun ws => rfl
  obtain ⟨E, ps, hE⟩ := Record.plusWith_closes (concreteCat X)
    (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) r hl hold hinv.typed
    hplus.covered hlt ⟨hs, ht⟩
  have htyp : LetTyped (plusDataKit X (routeBlocks X) (routeBanks X)).X
      (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) :=
    letTyped_of_expandVars _ _ _ hE
  have hEs : (CExpr.expandVars (plusDataKit X (routeBlocks X) (routeBanks X)).X
      (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r)).isSome := by
    exact Option.isSome_iff_exists.mpr ⟨_, hE⟩
  have hflatT := flatTops_flatD (concreteCat X) (routeBlocks X).wl hf ha r.program
  have hlc : ∀ ℓ, ℓ < (concreteCat X).n0 r.program → ∀ c o,
      (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r).getD ℓ .empty = .letter c o →
      (concreteCat X).isColour (c, o) = false := by
    intro ℓ hℓ c o hg
    rw [tws_getD_flatD hf hℓ] at hg
    have hℓ' : ℓ < (flatD (routeBlocks X).wl r.program).length := by rw [← n0_eq_flatD hf]; exact hℓ
    rw [List.getD_eq_getElem _ _ hℓ'] at hg
    have hm : WordNode.letter c o ∈ flatD (routeBlocks X).wl r.program := hg ▸ List.getElem_mem hℓ'
    obtain ⟨c', o', -, hmem⟩ := flatD_letters (routeBlocks X).wl r.program c o hm
    exact plusCatalogue_wl_isColour X (routeBlocks X) (routeBanks X) (c', o') (c, o) hmem
  have hcap : ∀ q, nTurns (plusDataKit X (routeBlocks X) (routeBanks X)).X
      (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) (concCup X) (.cap q) =
      (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) q).length +
        (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) q).length := by
    intro q
    simp only [nTurns, wordCoords, turnCoords]
    exact readSlots_wordCapAt_length _ _ _ _ (by
      cases (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) q) <;> simp [railWord])
  have htab : ∀ off o l s t, (off, o, CExpr.table l s t) ∈
      wordNodesFrom (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 0 →
      nTurns (plusDataKit X (routeBlocks X) (routeBanks X)).X
        (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) (concCup X) (.table l s t) = 1 ∧
      portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) t ≠ [] ∧
        l = (concreteCat X).transLabel := by
    intro off o l s t he
    have hEe := expands_of_mem_wordNodes _ _ _ 0 0 hEs _ he
    simp only [CExpr.expandVars, Option.isSome_map] at hEe
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hEe
    have he'' : plusTableT X (routeTyping X) (concExtra X) l
        (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) s)
        (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) t) = some e' := he'
    obtain ⟨hl', hc⟩ := plusTableT_cases X (routeTyping X) (concExtra X) he''
    refine ⟨plus_nTurns_table X (routeTyping X) (concExtra X) _ (concCup X) he', ?_, hl'⟩
    rcases hc with hc | ⟨-, ht'⟩
    · obtain ⟨s', Y, -, hv, -⟩ := crossTable_shape X (routeTyping X) (concExtra X) hc
      rw [hv]; exact List.cons_ne_nil _ _
    · obtain ⟨Y, N, -, hv, -⟩ := transportTableAt_shape _ _ _ _ _ _ _ ht'
      rw [hv]; exact List.cons_ne_nil _ _
  have hfit := plusTurns_fit_kit X (routeBlocks X) (routeBanks X) (recordKit X Cp.tagPeriod) r (concTL X) (concTl X)
    (fun y => plusWord_hmate X (routeTyping X) (concExtra X) y)
    (fun y l => plusWord_hdual X (routeTyping X) (concExtra X) y l) (concReaders X)
    (Record.publicM (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r) lifts (concCup X) hinv.typed
    hplus.covered hEs
  have hσ' : ∀ x, (concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter x)) *
      (concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x) = 1 :=
    plusLifts_mate X (routeTyping X) (concExtra X)
  have hdualL' : ∀ (l : Equiv.Perm (ClassVariant D DL DR C)) (x : Letter),
      (concTL X).lo ((concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x) * l)
        ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter x)) =
      (plusTDatum X (routeTyping X) (concExtra X)).dual
        ((concTL X).lo l ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x)) :=
    fun l x => plusLifts_dual X (routeTyping X) (concExtra X) l x
  have hds' : ∀ b, (plusTDatum X (routeTyping X) (concExtra X)).letterSort
      ((plusTDatum X (routeTyping X) (concExtra X)).dual b) = (plusTDatum X (routeTyping X) (concExtra X)).letterSort b :=
    plusTDatum_sort_dual X (routeTyping X) (concExtra X)
  have hmate' : ∀ x, (concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter x)) =
      ((concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x))⁻¹ :=
    fun y => plusWord_hmate X (routeTyping X) (concExtra X) y
  have hdual' : ∀ x l, concTl X (dualLetter x)
      ((concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x) * l) = dualLetter (concTl X x l) :=
    fun y l => plusWord_hdual X (routeTyping X) (concExtra X) y l
  have hwt : r.WellTyped (recordKit X Cp.tagPeriod) := hinv.typed
  have hcov : r.Covered (concreteCat X) (recordKit X Cp.tagPeriod) := hplus.covered
  have hinvR : PlusRunInvW (concreteCat X) (recordKit X Cp.tagPeriod) r := hplus.runs
  have hcl' : r.IsClosed root := hcl
  have hLC : Record.LegWiresC (concreteCat X) (recordKit X Cp.tagPeriod) r := legWiresC_closed hcl hplus.runs
  have hR' : Record.Ribbons (concreteCat X) (recordKit X Cp.tagPeriod) r := hR
  have hLW' : Record.LeafWires (concreteCat X) (recordKit X Cp.tagPeriod) r := hLW
  have hwords : (nodeValue (recordKit X Cp.tagPeriod) r r.rootNode).src = [] ∧
      (nodeValue (recordKit X Cp.tagPeriod) r r.rootNode).tgt = [] := ⟨hs, ht⟩
  exact Record.publicCoord_end (Cat := concreteCat X) (wl := (routeBlocks X).wl) (K := recordKit X Cp.tagPeriod)
    (hPR := concPrincipal X) (concTL X) (concHτ X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
    (concTl X) hinj htr hl hold hwt hcov hlt hwords hLW' hLC hR' hcl' hinvR hflatT hf ha htyp hσ' hdualL' hds' hlc
    hmate' hdual' (concReaders X) (concCup X) hcap htab lifts hfit y hxm hnc

end Concrete

end SymPlGH.Paper.Section14Record
