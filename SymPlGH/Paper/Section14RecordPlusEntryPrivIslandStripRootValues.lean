module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesAssembly
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripValues

/-!
# The value of a turn slot of a read cup of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.37)

At a read cup of `D⁺` on a flattened node (no literal letter), the turn slot `i` is carried by the letter `j` of the cup
in the orientation of `i`, and its datum is a reference of the member of the word node to the decorated letter of the
turn slot `j` of the cup (`Record.pubCupLetter`): over the base of leaves, at leaves of the members and of the
decorations, its value is the member of the occurrence of the node of the cup at the bend times the values of the
decorations of that letter (`cupSlot_value`), the value of the letter `j` of a strip standing for the cup.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)
  (hflat : Cat.flat r.program = flatD wl r.program)

variable {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (tl : Letter → G → Letter) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

include hflat in
/-- **The value of a turn slot of a read cup of `D⁺`** on a flattened node: the slot `i` of the cup is carried by its
letter `j`, its datum is a reference of the member of the word node to a decorated letter with the label of the
decorated letter of the turn slot `j` of the cup, and its value over the base of leaves is the member of the
occurrence of the node at the bend times the values of the decorations of that letter. -/
theorem cupSlot_value (hmate : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) = (TL.σ (P.X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (P.X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a)
    (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) (M : ℕ) (Pe : DecoProgram)
    (lifts : List (List G)) (N : ℕ) (leaf : ℕ → RT.Perms × G) (hleaf0 : leaf 0 = (1, 1))
    {off o : ℕ} {q : ℕ × Bool}
    (he : (off, o, CExpr.cup q) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) (hX : q.1 < Cat.n0 r.program)
    (hfl : isLitNode (Cat.plusProgram r.program) q.1 = false) {i : ℕ} {x : ℕ × ℕ}
    (hx : LeafTurn (R₀ := P.R) (Record.tws Cat K r) tabTurns o (.cup q) x i) (hmN : off + M ≤ N)
    (hleafM : (⟨(leaf (off + M)).1, (leaf (off + M)).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
      Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩)
    (hleafD : ∀ h ∈ (Record.plusDecoProgram Cat wl K r ++ Pe).decos,
      (⟨(leaf h).1, (leaf h).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) = Record.decoValD Cat K TL hτ code r y startVal h)
    (hdecoN : ∀ h ∈ (Record.plusDecoProgram Cat wl K r ++ Pe).decos, h ≤ N ∧ h ≠ 0)
    {m : ℕ} (data : List (SymPlGH.Record.Direct.SlotDatum RT))
    (hm : data[m]? = (nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r))
      lifts (Record.plusDecoProgram Cat wl K r ++ Pe) (off, o, .cup q))[i]?) :
    ∃ j, j < (portWordAt (Record.tws Cat K r) q).length ∧ x = (o, j) ∧ ∃ t : DecoLetter,
      data[m]? = some (.inl (off + M, t)) ∧ t.2.1 = (Record.pubCupLetter Cat wl K r q j).2.1 ∧
      turnValue G τ (leafBase N) (Record.plusDecoProgram Cat wl K r ++ Pe) data leaf m =
        listHom hτ.act hτ.mul (Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩ *
          Record.decoProd Cat K r TL hτ code y startVal (Record.pubCupLetter Cat wl K r q j).2.2) := by
  set Pd := Record.plusDecoProgram Cat wl K r with hPd
  set n := Record.flen Cat K r q.1 with hn
  have hXl := lt_length_plusDeco Cat wl K r hflat hX
  have hword : (Pd ++ Pe).word q.1 = Pd.word q.1 := DecoProgram.word_append Pd Pe hXl
  have hwl : (Pd.word q.1).length = n := length_word_plusDeco Cat wl K r hflat q.1
  have hlenP : (Pd ++ Pe).len q.1 = n := by
    show ((Pd ++ Pe).word q.1).length = n
    rw [hword, hwl]
  have hpw : (portWordAt (Record.tws Cat K r) q).length = n := by
    unfold portWordAt
    split
    · exact length_dualWord _
    · rfl
  have hb : (CExpr.cup (S := P.R.signature) q = .cup q ∧ q.2 = q.2) ∨
      (CExpr.cup (S := P.R.signature) q = .cap q ∧ q.2 = !q.2) := Or.inl ⟨rfl, rfl⟩
  obtain ⟨hi, j, hj, rfl, hpl⟩ := bend_places Cat K r tabTurns hb hpw hx
  have hnode : nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
      (Pd ++ Pe) (off, o, .cup q) = selDataL TL P.X.letterOf tl hreaders₀ (Pd ++ Pe) (cupSegs [(q.1, q.2, off + M)])
        (lifts.getD off []) := by
    unfold nodeData
    rw [lookup_plusTurnsR_bend Cat wl K r M he hb hfl]
  obtain ⟨t, ht, hlab, hdec⟩ := selDataL_cupSegs TL P.X.letterOf tl hreaders₀ hmate hdual (Pd ++ Pe) q.1 (off + M)
    q.2 (lifts.getD off []) (i := i) (by rw [hlenP]; exact hi)
  -- the decorations of the datum are decorations of the program
  have hdecs : ∀ h ∈ t.2.2, decoOfAddr G (Pd ++ Pe) h ∈ (Pd ++ Pe).decos := by
    intro h hh
    have hmem : decoOfAddr G (Pd ++ Pe) h ∈
        ((decoWordAt (Pd ++ Pe) q.1 (if i < (Pd ++ Pe).len q.1 then !q.2 else q.2)).getD
          (if i < (Pd ++ Pe).len q.1 then i else i - (Pd ++ Pe).len q.1) portDflt).2.2 := by
      rw [← hdec]
      exact List.mem_map_of_mem hh
    refine mem_decos_of_decoWordAt _ q.1 (if i < (Pd ++ Pe).len q.1 then !q.2 else q.2) _ ?_ _ hmem
    have hlt : (if i < (Pd ++ Pe).len q.1 then i else i - (Pd ++ Pe).len q.1) <
        (decoWordAt (Pd ++ Pe) q.1 (if i < (Pd ++ Pe).len q.1 then !q.2 else q.2)).length := by
      rw [length_decoWordAt, hlenP]
      split <;> omega
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem _
  rw [hlenP] at hlab hdec
  rw [decoWordAt_append_of_lt Pd Pe hXl] at hlab hdec
  have hi' : (if i < n then i else i - n) < (Pd.word q.1).length := by rw [hwl]; split <;> omega
  have hsnd := decoWordAt_getD_snd Pd q.1 (if i < n then !q.2 else q.2) hi'
  rw [hwl, hpl] at hsnd
  have hlet : Record.pubCupLetter Cat wl K r q j = (Pd.word q.1).getD (if q.2 then n - 1 - j else j) portDflt := by
    unfold Record.pubCupLetter
    rw [hwl]
  have hlab' : t.2.1 = (Record.pubCupLetter Cat wl K r q j).2.1 := by rw [hlet, hlab, hsnd]
  have hdec' : t.2.2.map (decoOfAddr G (Pd ++ Pe)) = (Record.pubCupLetter Cat wl K r q j).2.2 := by
    rw [hlet, hdec, hsnd]
  have hdm : data[m]? = some (.inl (off + M, t)) := by rw [hm, hnode]; exact ht
  refine ⟨j, by omega, rfl, t, hdm, hlab', ?_⟩
  rw [turnValue_inl hτ.act hτ.mul N leaf hleaf0 _ data hdm hmN (fun h hh => (hdecoN _ (hdecs h hh)).1), hleafM,
    ← hdec']
  unfold Record.decoProd
  congr 3
  apply List.map_congr_left
  intro h hh
  obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hh
  exact hleafD _ (hdecs h' hh')

end Plus

end SymPlGH.Paper.Section14Record
