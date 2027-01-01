module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesBendTurns
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurnValue
public import SymPlGH.Paper.Section14RecordPlusRunsChainBendPorts

/-!
# The flow of the turn slots at the values of the oracle (Section 14.10, Lemma 14.47; Lemma 14.37)

When every turn coordinate `m` is reached from the reader of its start variable by a chain of letters `(Ch m).2`
whose transport follows the value `V m` of the coordinate from the typed letter of that reader, which has the sort of
the start reader of the label, the turn tuple of the chains (`flowTurnsC`) is at the values `V`
(`turnValuesAt_flowTurnsC`): the tuple read by the oracle and the flow of the turn slots then agree
(`eq_of_turnValuesAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}

/-- **The turn tuple of chains following the values is at the values** (Lemma 14.47): when at every turn
coordinate `m` the chain `(Ch m).2` starts at the variable `sv m` of the start reader `xs` of the coordinate, whose slot
`is` the text tuple names, and its transport follows `V m` from a typed letter of the sort of `xs`, the turn tuple of the
chains is at the values `V`. -/
theorem turnValuesAt_flowTurnsC (hr : ∀ a, RT.readerCount a ≤ d) {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ}
    {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} (hlit : ∀ m, lit m = none) (ρ : H)
    (c : CExpr R₀.signature) (hwc : wc.length = nTurns X ws letterCup c) (Ch : ℕ → ℕ × List (FlowStep × Bool))
    (y : List (Fin d))
    (h : ∀ m < wc.length, ∃ (xs a a' : Fin RT.letters) (is : Fin (RT.readerCount xs)),
      kind (ps.getD (sv m) 0) = .reader xs ∧ (y[sv m]?).map Fin.val = some is.val ∧ (Ch m).1 = sv m ∧
        RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransport T code act inProgram outP X ws ρ c y (Ch m).2) (V m) a a') :
    TurnValuesAt (fun _ => True) kind wc ps sv V lit y (flowTurnsC T code act inProgram outP X ws letterCup ρ c Ch y) := by
  by_cases hw : wc.length = 0
  · have hlen : (flowTurnsC T code act inProgram outP X ws letterCup ρ c Ch y).length = wc.length := by
      unfold flowTurnsC
      split <;> simp [hwc]
      omega
    exact turnValuesAt_of_follows hlit hlen (fun m hm => absurd hm (by omega))
  obtain ⟨xs0, -, -, is0, -⟩ := h 0 (by omega)
  have hd : 0 < d := lt_of_lt_of_le (Fin.pos is0) (hr xs0)
  have hlen : (flowTurnsC T code act inProgram outP X ws letterCup ρ c Ch y).length = wc.length := by
    simp [flowTurnsC, hd, hwc]
  refine turnValuesAt_of_follows hlit hlen fun m hm => ?_
  obtain ⟨xs, a, a', is, hk, hy, hch, hsa, hf⟩ := h m hm
  have hf' : Follows (chainTransport T code act inProgram outP X ws ρ c y (Ch m).2) (V m) xs a' := hf.congr_sort hsa rfl
  have his : (is : ℕ) < RT.slots (RT.letterSort xs) := (RT.readerCount_eq_slots xs) ▸ is.isLt
  obtain ⟨hlt, -⟩ := hf' is his
  have hlt' : chainTransport T code act inProgram outP X ws ρ c y (Ch m).2 is < d := by
    have := RT.readerCount_eq_slots a'
    have := hr a'
    omega
  have hsv : slotVal y (sv m) = is := by simp [slotVal, hy]
  refine ⟨chainTransport T code act inProgram outP X ws ρ c y (Ch m).2, xs, a', is,
    ⟨chainTransport T code act inProgram outP X ws ρ c y (Ch m).2 is % d, Nat.mod_lt _ hd⟩, hk, hy, hf', ?_, ?_⟩
  · simp only [flowTurnsC, hd, ↓reduceDIte, List.getElem?_map, List.getElem?_range (show m < nTurns X ws letterCup c by
      omega), Option.map_some, hch, hsv]
  · exact Nat.mod_eq_of_lt hlt'

/-- **Chains at every turn coordinate give the chains of the flow and the values of the oracle** (Lemma 14.47):
when every turn coordinate `m` is carried by a letter `x` reached from a reader of the start variable `sv m` by a chain
of letters whose transport follows `V m` from a typed letter of the sort of the start reader `xs` of the coordinate,
there is a family of chains of the turn coordinates (`ChainsOK`) whose turn tuple is at the values `V`. -/
theorem chains_of_coords (hr : ∀ a, RT.readerCount a ≤ d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)
    (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ}
    {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} (hlit : ∀ m, lit m = none) (ρ : H)
    (c : CExpr R₀.signature) (hwc : wc.length = nTurns X ws letterCup c) (y : List (Fin d))
    (hcoord : ∀ m < wc.length, ∃ (x₀ x : ℕ × ℕ) (s : List (FlowStep × Bool)) (xs a a' : Fin RT.letters)
      (is : Fin (RT.readerCount xs)), (x₀, sv m) ∈ varLetters c 0 0 ∧ LetterChainOK ws passes c x₀ s x ∧
        (x, m) ∈ turnLetters X ws letterCup tabTurns c 0 0 ∧ kind (ps.getD (sv m) 0) = .reader xs ∧
        (y[sv m]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransport T code act inProgram outP X ws ρ c y s) (V m) a a') :
    ∃ Ch : ℕ → ℕ × List (FlowStep × Bool), ChainsOK X ws letterCup passes tabTurns c Ch ∧
      TurnValuesAt (fun _ => True) kind wc ps sv V lit y (flowTurnsC T code act inProgram outP X ws letterCup ρ c Ch y) := by
  choose x₀ x s xs a a' is hv hl ht hk hy hsa hf using hcoord
  let Ch : ℕ → ℕ × List (FlowStep × Bool) := fun m => if h : m < wc.length then (sv m, s m h) else (0, [])
  refine ⟨Ch, fun k hk => ?_, turnValuesAt_flowTurnsC hr hlit ρ c hwc Ch y fun m hm => ?_⟩
  · have hk' : k < wc.length := by omega
    refine ⟨x₀ k hk', x k hk', ?_, ?_, ht k hk'⟩
    · simp only [Ch, hk', ↓reduceDIte]
      exact hv k hk'
    · simp only [Ch, hk', ↓reduceDIte]
      exact hl k hk'
  · refine ⟨xs m hm, a m hm, a' m hm, is m hm, hk m hm, hy m hm, by simp [Ch, hm], hsa m hm, ?_⟩
    simp only [Ch, hm, ↓reduceDIte]
    exact hf m hm

/-- **A turn tuple at the values with every reference slot read is the flow of chains of the coordinates**
(Lemma 14.47): the oracle reads every reference slot (`TurnRefOK` of the accepting test), and chains at every
coordinate give a family of chains of the turn coordinates whose turn tuple is the tuple of the oracle. -/
theorem eq_flowTurnsC_of_coords (hr : ∀ a, RT.readerCount a ≤ d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)
    (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ}
    {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} (hlit : ∀ m, lit m = none) (ρ : H)
    (c : CExpr R₀.signature) (hwc : wc.length = nTurns X ws letterCup c) (y t : List (Fin d)) {refOK : ℕ → Prop}
    (href : ∀ m, refOK m) (ht : TurnValuesAt refOK kind wc ps sv V lit y t)
    (hcoord : ∀ m < wc.length, ∃ (x₀ x : ℕ × ℕ) (s : List (FlowStep × Bool)) (xs a a' : Fin RT.letters)
      (is : Fin (RT.readerCount xs)), (x₀, sv m) ∈ varLetters c 0 0 ∧ LetterChainOK ws passes c x₀ s x ∧
        (x, m) ∈ turnLetters X ws letterCup tabTurns c 0 0 ∧ kind (ps.getD (sv m) 0) = .reader xs ∧
        (y[sv m]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransport T code act inProgram outP X ws ρ c y s) (V m) a a') :
    ∃ Ch : ℕ → ℕ × List (FlowStep × Bool), ChainsOK X ws letterCup passes tabTurns c Ch ∧
      t = flowTurnsC T code act inProgram outP X ws letterCup ρ c Ch y := by
  obtain ⟨Ch, hCh, hflow⟩ := chains_of_coords hr passes tabTurns hlit ρ c hwc y hcoord
  refine ⟨Ch, hCh, eq_of_turnValuesAt ?_ hflow⟩
  exact ⟨ht.1, fun m hm => by
    obtain ⟨u, x, i, h1, h2, h3, h4⟩ := ht.2 m hm
    exact ⟨u, x, i, h1, h2, h3, fun hl _ => h4 hl (href m)⟩⟩

end Generic

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)
  (hflat : Cat.flat r.program = flatD wl r.program)

variable {RT : RecordDatum P.L} [RT.PrincipalReaders] {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tl : Letter → G → Letter)
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

include hflat in
/-- **A turn coordinate of a read bend of `D⁺` is reached along a chain following its value** (Lemma 14.47):
at the coordinate `m` of the data of the turn slots, which is the turn slot `i` of a read bend on a flattened node of
more than one letter, the value of the coordinate over the base of leaves (`turnValue`) is followed by the transport
of a chain of letters from the reader of the start of its label to the letter carrying the slot, when the leaves of
the base are the values of the members and of the decorations. -/
theorem bendCoord_chain (htr : Cat.TransColour) (hcov : r.Covered Cat K)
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
        (turnValue G τ (leafBase N) (Record.plusDecoProgram Cat wl K r ++ Pe) data leaf m) a a' := by
  obtain ⟨t, ht, x₀, hv, hch⟩ := bendTurn_chain Cat wl K r hflat TL hτ code passes tl tabTurns htr hcov htyp hpass
    hσ hdualL hds hspec hmate hdual hreaders₀ y startVal M Pe lifts he hb hX hfl hC hN hx
  have hdm := hm.trans ht
  obtain ⟨s, hs, a, a', ha, ha', -, hf⟩ := hch
  refine ⟨t, x₀, s, a, a', hdm, hv, hs, ha, ?_⟩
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

include hflat in
/-- **Every turn coordinate of `D⁺` is reached along a chain following its value** (Lemma 14.47): the
coordinates of the read bends on flattened nodes, which are no literal letters, by `bendCoord_chain`, the other coordinates
by `hextra` (the leaves of their own of the word nodes); with the start readers of the labels (`hkind`), the hypothesis
of `chains_of_coords`. -/
theorem plusCoords (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (hfa : ∀ i, Cat.flatAddr r.program i = flatAddrD wl r.program i)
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
    (letterCup : ∀ a : Letter, OExpr P.R.signature [] [P.X.letterOf a, P.X.letterOf (dualLetter a)])
    {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ} {sv : ℕ → ℕ}
    (hwc : wc.length = nTurns P.X (Record.tws Cat K r) letterCup (Record.plusD Cat K r))
    (hleafTurns : ∀ o' e, (o', e) ∈ leavesFrom (Record.plusD Cat K r) 0 → ∀ tb', ∀ i < nTurns P.X (Record.tws Cat K r) letterCup e,
        ∃ x, (x, tb' + i) ∈ turnLetters P.X (Record.tws Cat K r) letterCup tabTurns e tb' o')
    (hfit : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0,
      (nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusDecoProgram Cat wl K r ++ Pe) e).length = nTurns P.X (Record.tws Cat K r) letterCup e.2.2)
    (hbound : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0, ∀ x i, LeafTurn (Record.tws Cat K r) tabTurns e.2.1 e.2.2 x i →
      i < nTurns P.X (Record.tws Cat K r) letterCup e.2.2)
    (hbend : ∀ off o (e : CExpr P.R.signature) (q : ℕ × Bool), (off, o, e) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 →
      (e = .cup q ∨ e = .cap q) → isLitNode (Cat.plusProgram r.program) q.1 = false →
      q.1 < Cat.n0 r.program ∧ off + M ≤ N ∧ (∃ C, Record.chainOfF Cat K r q.1 = some C) ∧
        NamesAt Cat wl K r TL hτ code passes y startVal q.1 ∧
        (⟨(leaf (off + M)).1, (leaf (off + M)).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
          Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩)
    (hleafD : ∀ h ∈ (Record.plusDecoProgram Cat wl K r ++ Pe).decos,
      (⟨(leaf h).1, (leaf h).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) = Record.decoValD Cat K TL hτ code r y startVal h)
    (hdecoN : ∀ h ∈ (Record.plusDecoProgram Cat wl K r ++ Pe).decos, h ≤ N ∧ h ≠ 0)
    (hextra : ∀ off o (e : CExpr P.R.signature), (off, o, e) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 →
      (∀ q, e = .cup q ∨ e = .cap q → isLitNode (Cat.plusProgram r.program) q.1 = true ∧ Cat.n0 r.program ≤ q.1) →
      ∀ i x m,
      LeafTurn (Record.tws Cat K r) tabTurns o e x i →
      (turnDataL TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusDecoProgram Cat wl K r ++ Pe) (Record.plusD Cat K r) 0)[m]? =
        (nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
          (Record.plusDecoProgram Cat wl K r ++ Pe) (off, o, e))[i]? →
      ∃ (t : DecoLetter) (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (a a' : Fin RT.letters),
        (turnDataL TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
          (Record.plusDecoProgram Cat wl K r ++ Pe) (Record.plusD Cat K r) 0)[m]? = some (.inl (off + M, t)) ∧
        (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
        LetterChainOK (Record.tws Cat K r) passes (Record.plusD Cat K r) x₀ s x ∧
        LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a ∧
        Follows (chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
            (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s)
          (turnValue G τ (leafBase N) (Record.plusDecoProgram Cat wl K r ++ Pe)
            (turnDataL TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
              (Record.plusDecoProgram Cat wl K r ++ Pe) (Record.plusD Cat K r) 0) leaf m) a a')
    (hkind : ∀ m (t : DecoLetter) (a'' : ℕ) (x₀ : ℕ × ℕ) (a : Fin RT.letters),
      (turnDataL TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusDecoProgram Cat wl K r ++ Pe) (Record.plusD Cat K r) 0)[m]? = some (.inl (a'', t)) →
      (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a →
      sv m = t.2.1.1 ∧ ∃ (xs : Fin RT.letters) (is : Fin (RT.readerCount xs)),
        kind (ps.getD (sv m) 0) = .reader xs ∧ (y[sv m]?).map Fin.val = some is.val ∧
        RT.letterSort a = RT.letterSort xs) :
    ∀ m < wc.length, ∃ (x₀ x : ℕ × ℕ) (s : List (FlowStep × Bool)) (xs a a' : Fin RT.letters)
      (is : Fin (RT.readerCount xs)), (x₀, sv m) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
        LetterChainOK (Record.tws Cat K r) passes (Record.plusD Cat K r) x₀ s x ∧
        (x, m) ∈ turnLetters P.X (Record.tws Cat K r) letterCup tabTurns (Record.plusD Cat K r) 0 0 ∧
        kind (ps.getD (sv m) 0) = .reader xs ∧
        (y[sv m]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
            (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s)
          (turnValue G τ (leafBase N) (Record.plusDecoProgram Cat wl K r ++ Pe)
            (turnDataL TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
              (Record.plusDecoProgram Cat wl K r ++ Pe) (Record.plusD Cat K r) 0) leaf m) a a' := by
  intro m hm
  obtain ⟨x, hx⟩ := exists_turnLetter P.X (Record.tws Cat K r) letterCup tabTurns (Record.plusD Cat K r) 0 0
    hleafTurns m (by omega)
  rw [Nat.zero_add] at hx
  obtain ⟨-, -, e, he, i, hdi, hlt⟩ := turnDataL_at TL P.X.letterOf tl hreaders₀ P.X (Record.tws Cat K r) letterCup
    tabTurns (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts (Record.plusDecoProgram Cat wl K r ++ Pe)
    (Record.plusD Cat K r) 0 0 0 hfit hbound x m hx
  rw [Nat.sub_zero] at hdi
  obtain ⟨off, o, ℓ⟩ := e
  have key : ∃ (t : DecoLetter) (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (a a' : Fin RT.letters) (a'' : ℕ),
      (turnDataL TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusDecoProgram Cat wl K r ++ Pe) (Record.plusD Cat K r) 0)[m]? = some (.inl (a'', t)) ∧
      (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      LetterChainOK (Record.tws Cat K r) passes (Record.plusD Cat K r) x₀ s x ∧
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a ∧
      Follows (chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s)
        (turnValue G τ (leafBase N) (Record.plusDecoProgram Cat wl K r ++ Pe)
          (turnDataL TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
            (Record.plusDecoProgram Cat wl K r ++ Pe) (Record.plusD Cat K r) 0) leaf m) a a' := by
    by_cases hb : ∃ q, (ℓ = .cup q ∨ ℓ = .cap q) ∧ isLitNode (Cat.plusProgram r.program) q.1 = false
    · obtain ⟨q, hq, hfl⟩ := hb
      obtain ⟨hX, hmN, ⟨C, hC⟩, hN, hleafM⟩ := hbend off o ℓ q he hq hfl
      have hb' : (ℓ = .cup q ∧ q.2 = q.2) ∨ (ℓ = .cap q ∧ (!q.2) = !q.2) := by
        rcases hq with h | h
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨h, rfl⟩
      rcases hb' with hb'' | hb''
      · obtain ⟨t, x₀, s, a, a', h1, h2, h3, h4, h5⟩ := bendCoord_chain Cat wl K r hflat TL hτ code passes tl tabTurns
          htr hcov htyp hpass hσ hdualL hds hspec hmate hdual hreaders₀ y startVal M Pe lifts N leaf hleaf0 he
          (Or.inl hb'') hX hfl hC hN hlt hmN hleafM hleafD hdecoN _ hdi
        exact ⟨t, x₀, s, a, a', _, h1, h2, h3, h4, h5⟩
      · obtain ⟨t, x₀, s, a, a', h1, h2, h3, h4, h5⟩ := bendCoord_chain Cat wl K r hflat TL hτ code passes tl tabTurns
          htr hcov htyp hpass hσ hdualL hds hspec hmate hdual hreaders₀ y startVal M Pe lifts N leaf hleaf0 he
          (Or.inr hb'') hX hfl hC hN hlt hmN hleafM hleafD hdecoN _ hdi
        exact ⟨t, x₀, s, a, a', _, h1, h2, h3, h4, h5⟩
    · have hone : ∀ q, ℓ = .cup q ∨ ℓ = .cap q →
          isLitNode (Cat.plusProgram r.program) q.1 = true ∧ Cat.n0 r.program ≤ q.1 := by
        intro q hq
        have hlit : isLitNode (Cat.plusProgram r.program) q.1 = true := by
          by_contra hne
          exact hb ⟨q, hq, by simpa using hne⟩
        refine ⟨hlit, Record.bendPort_n0_le (o := o) htr hcov hflat hfa ?_ hlit⟩
        have hm := mem_leavesFrom_of_wordNodes _ he
        rcases hq with rfl | rfl
        · exact Or.inl hm
        · exact Or.inr hm
      obtain ⟨t, x₀, s, a, a', h1, h2, h3, h4, h5⟩ := hextra off o ℓ he hone i x m hlt hdi
      exact ⟨t, x₀, s, a, a', _, h1, h2, h3, h4, h5⟩
  obtain ⟨t, x₀, s, a, a', a'', h1, h2, h3, h4, h5⟩ := key
  obtain ⟨hsv, xs, is, hk, hy, hsa⟩ := hkind m t a'' x₀ a h1 h2 h4
  exact ⟨x₀, x, s, xs, a, a', is, by rw [hsv]; exact h2, h3, hx, hk, hy, hsa, h5⟩

theorem not_comp_of_mem_leavesFrom {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S) (o : ℕ) {o' : ℕ} {e : CExpr S}, (o', e) ∈ leavesFrom c o →
      (∀ f g, e ≠ .comp f g) ∧ (∀ f g, e ≠ .tensor f g)
  | .comp f g, o, _, _, h => by
      rcases List.mem_append.mp h with h | h
      · exact not_comp_of_mem_leavesFrom f o h
      · exact not_comp_of_mem_leavesFrom g _ h
  | .tensor f g, o, _, _, h => by
      rcases List.mem_append.mp h with h | h
      · exact not_comp_of_mem_leavesFrom f o h
      · exact not_comp_of_mem_leavesFrom g _ h
  | .occ _, _, _, _, h | .read _, _, _, _, h | .select _, _, _, _, h | .identity _, _, _, _, h | .cup _, _, _, _, h
  | .cap _, _, _, _, h | .table _ _ _, _, _, _, h => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h
      rw [h.2]
      exact ⟨fun _ _ hh => (nomatch hh), fun _ _ hh => (nomatch hh)⟩

include hflat in
/-- **The turn tuple of the oracle of `D⁺` is the flow of chains of its turn coordinates** (Lemma 14.47,
Lemma 14.37): when the oracle reads every reference slot at the values of the members and the decorations over the base
of leaves (`TurnValuesAt` at `turnValue (leafBase N)`), there is a family of chains of the turn coordinates of `D⁺`
(`ChainsOK`, the hypothesis of `plusFlowTurns`) whose turn tuple is the tuple of the oracle. -/
theorem plusOracle_eq_flow (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (hfa : ∀ i, Cat.flatAddr r.program i = flatAddrD wl r.program i)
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
    (letterCup : ∀ a : Letter, OExpr P.R.signature [] [P.X.letterOf a, P.X.letterOf (dualLetter a)])
    {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ} {sv : ℕ → ℕ}
    (hwc : wc.length = nTurns P.X (Record.tws Cat K r) letterCup (Record.plusD Cat K r))
    (hfit : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0,
      (nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusDecoProgram Cat wl K r ++ Pe) e).length = nTurns P.X (Record.tws Cat K r) letterCup e.2.2)
    (hbend : ∀ off o (e : CExpr P.R.signature) (q : ℕ × Bool), (off, o, e) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 →
      (e = .cup q ∨ e = .cap q) → isLitNode (Cat.plusProgram r.program) q.1 = false →
      q.1 < Cat.n0 r.program ∧ off + M ≤ N ∧ (∃ C, Record.chainOfF Cat K r q.1 = some C) ∧
        NamesAt Cat wl K r TL hτ code passes y startVal q.1 ∧
        (⟨(leaf (off + M)).1, (leaf (off + M)).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
          Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩)
    (hleafD : ∀ h ∈ (Record.plusDecoProgram Cat wl K r ++ Pe).decos,
      (⟨(leaf h).1, (leaf h).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) = Record.decoValD Cat K TL hτ code r y startVal h)
    (hdecoN : ∀ h ∈ (Record.plusDecoProgram Cat wl K r ++ Pe).decos, h ≤ N ∧ h ≠ 0)
    (hextra : ∀ off o (e : CExpr P.R.signature), (off, o, e) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 →
      (∀ q, e = .cup q ∨ e = .cap q → isLitNode (Cat.plusProgram r.program) q.1 = true ∧ Cat.n0 r.program ≤ q.1) →
      ∀ i x m,
      LeafTurn (Record.tws Cat K r) tabTurns o e x i →
      (turnDataL TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusDecoProgram Cat wl K r ++ Pe) (Record.plusD Cat K r) 0)[m]? =
        (nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
          (Record.plusDecoProgram Cat wl K r ++ Pe) (off, o, e))[i]? →
      ∃ (t : DecoLetter) (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (a a' : Fin RT.letters),
        (turnDataL TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
          (Record.plusDecoProgram Cat wl K r ++ Pe) (Record.plusD Cat K r) 0)[m]? = some (.inl (off + M, t)) ∧
        (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
        LetterChainOK (Record.tws Cat K r) passes (Record.plusD Cat K r) x₀ s x ∧
        LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a ∧
        Follows (chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
            (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s)
          (turnValue G τ (leafBase N) (Record.plusDecoProgram Cat wl K r ++ Pe)
            (turnDataL TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
              (Record.plusDecoProgram Cat wl K r ++ Pe) (Record.plusD Cat K r) 0) leaf m) a a')
    (hkind : ∀ m (t : DecoLetter) (a'' : ℕ) (x₀ : ℕ × ℕ) (a : Fin RT.letters),
      (turnDataL TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusDecoProgram Cat wl K r ++ Pe) (Record.plusD Cat K r) 0)[m]? = some (.inl (a'', t)) →
      (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a →
      sv m = t.2.1.1 ∧ ∃ (xs : Fin RT.letters) (is : Fin (RT.readerCount xs)),
        kind (ps.getD (sv m) 0) = .reader xs ∧ (y[sv m]?).map Fin.val = some is.val ∧
        RT.letterSort a = RT.letterSort xs)
    (hr : ∀ a, RT.readerCount a ≤ d)
    (hcap : ∀ q, nTurns P.X (Record.tws Cat K r) letterCup (.cap q) =
      (portWordAt (Record.tws Cat K r) q).length + (portWordAt (Record.tws Cat K r) q).length)
    (htab : ∀ l s t, ∀ i < nTurns P.X (Record.tws Cat K r) letterCup (.table l s t), ∃ p ∈ tabTurns l s t, p.2 = i)
    (htab' : ∀ l s t, ∀ p ∈ tabTurns l s t, p.2 < nTurns P.X (Record.tws Cat K r) letterCup (.table l s t))
    {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} (hlit : ∀ m, lit m = none)
    {refOK : ℕ → Prop} (href : ∀ m, refOK m) (t : List (Fin d))
    (ht : TurnValuesAt refOK kind wc ps sv
      (turnValue G τ (leafBase N) (Record.plusDecoProgram Cat wl K r ++ Pe)
        (turnDataL TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
          (Record.plusDecoProgram Cat wl K r ++ Pe) (Record.plusD Cat K r) 0) leaf) lit y t) :
    ∃ Ch : ℕ → ℕ × List (FlowStep × Bool),
      ChainsOK P.X (Record.tws Cat K r) letterCup passes tabTurns (Record.plusD Cat K r) Ch ∧
      t = flowTurnsC TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) letterCup 1 (Record.plusD Cat K r) Ch y := by
  obtain ⟨hlt, hbd⟩ := leafTurns_of_counts P.X (Record.tws Cat K r) letterCup tabTurns hcap htab htab'
  refine eq_flowTurnsC_of_coords hr passes tabTurns hlit 1 (Record.plusD Cat K r) hwc y t href ht ?_
  exact plusCoords Cat wl K r hflat TL hτ code passes tl tabTurns htr hcov hfa htyp hpass hσ hdualL hds hspec hmate hdual
    hreaders₀ y startVal M Pe lifts N leaf hleaf0 letterCup hwc
    (fun o' e he tb' i hi => hlt o' e (not_comp_of_mem_leavesFrom _ _ he).1 (not_comp_of_mem_leavesFrom _ _ he).2 tb' i hi)
    hfit (fun e _ x i h => hbd e.2.1 e.2.2 x i h) hbend hleafD hdecoN hextra hkind

/-- **The word of the leaf of its own of a word node** of `D⁺`: one letter, labelled by the start of its run, without
decorations. -/
theorem word_plusExtra {e : ℕ × ℕ × CExpr P.R.signature} (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) :
    (Record.plusP0R Cat wl K r).word ((Record.plusDecoProgram Cat wl K r).length + e.1) =
      [(wordExtraLetter (Cat.plusProgram r.program) e.2.2, Record.wordExtraLab Cat K r e, [])] := by
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom (Record.plusD Cat K r) he
  have h : (Record.plusP0R Cat wl K r)[(Record.plusDecoProgram Cat wl K r).length + e.1]? =
      some (.letter (wordExtraLetter (Cat.plusProgram r.program) e.2.2, Record.wordExtraLab Cat K r e)) := by
    unfold Record.plusP0R
    rw [List.getElem?_append_right (by omega), show (Record.plusDecoProgram Cat wl K r).length + e.1 -
      (Record.plusDecoProgram Cat wl K r).length = e.1 by omega]
    unfold wordExtras
    rw [List.getElem?_map, List.getElem?_eq_getElem hl, hg]
    rfl
  exact word_letter_at _ _ _ h

/-- **The data at the leaf of its own of a word node** of `D⁺` (one-letter bends, transport tables): every datum of
the oracle value at a reference to the leaf of its own of the word node `e`, under the member of its offset, is that
member with a typed letter labelled by the start of the run of the leaf, without decorations. -/
theorem selDataL_plusExtra (hmate : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) = (TL.σ (P.X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (P.X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a) (M : ℕ) (b : Bool) (ls : List G)
    {e : ℕ × ℕ × CExpr P.R.signature} (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) :
    ∀ dt ∈ selDataL TL P.X.letterOf tl hreaders₀ (Record.plusP0R Cat wl K r)
        (.ref ((Record.plusDecoProgram Cat wl K r).length + e.1) (e.1 + M) b) ls,
      ∃ t : DecoLetter, dt = .inl (e.1 + M, t) ∧ t.2.1 = Record.wordExtraLab Cat K r e ∧
        t.2.2.map (decoOfAddr G (Record.plusP0R Cat wl K r)) = [] := by
  intro dt hdt
  have hw := word_plusExtra Cat wl K r he
  have hlen : (Record.plusP0R Cat wl K r).len ((Record.plusDecoProgram Cat wl K r).length + e.1) = 1 := by
    show ((Record.plusP0R Cat wl K r).word _).length = 1
    rw [hw]; rfl
  have hl : (selDataL TL P.X.letterOf tl hreaders₀ (Record.plusP0R Cat wl K r)
      (.ref ((Record.plusDecoProgram Cat wl K r).length + e.1) (e.1 + M) b) ls).length = 1 := by
    rw [length_selDataL_ref TL P.X.letterOf tl hreaders₀ hmate hdual, hlen]
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hdt
  have hk0 : k = 0 := by omega
  subst hk0
  obtain ⟨t, ht, hlab, hdec⟩ := selDataL_ref_getElem TL P.X.letterOf tl hreaders₀ hmate hdual
    (Record.plusP0R Cat wl K r) _ (e.1 + M) b ls (i := 0) (by rw [hlen]; omega)
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at ht
  refine ⟨t, ht, ?_, ?_⟩
  · rw [hlab]
    cases b <;> simp [decoWordAt, hw, DecoLetter.dual]
  · rw [hdec]
    cases b <;> simp [decoWordAt, hw, DecoLetter.dual]

end Plus

end SymPlGH.Paper.Section14Record
