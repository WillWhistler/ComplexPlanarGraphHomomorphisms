module

public import SymPlGH.Paper.Section14RecordPlusEntryExtraTurnsLegs
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTyping
public import SymPlGH.Paper.Section14RecordPlusEntryLegPrinter
public import SymPlGH.Paper.Section14RecordPlusEntryLegReading

/-!
# The members of the legs read backwards are typed (Section 14.10, Lemma 14.47; Lemma 14.37)

The member of the leg `k` read backwards (`Record.bwdLegTurns`) refers to the leaf of the leg, labelled by the start of
its run. When the search of the start succeeds, the twist of the member is that of the value of the chain found
(`Record.startVal` of `Record.bwdLegSteps`), the start of every label has the sort of the reader of its variable, and
the lift of the member types the letter of the leg like the leaf entry of that letter, the member is typed at its lift
(`typedSelL_bwdLeg`): the hypothesis `hsel` of `memberSlot_typed` at the member of the leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)

variable {RT : RecordDatum P.L} [RT.PrincipalReaders] {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (tl : Letter → G → Letter)

/-- **The member of a leg read backwards is typed at its lift**: at the member `m` of the leaf
of the leg `k`, whose twist `tw m` is that of the value of the chain found by the search of the start, and a lift
`ls` whose first lift types the letter of the leg like its leaf entry, the reference is typed. -/
theorem typedSelL_bwdLeg (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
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
    (hpos : ∀ a, 0 < P.R.readerCount a)
    (y : List (Fin d)) (st : ℕ × ℕ → G × Fin P.R.letters) (tw : ℕ → G) (loT : Letter → Fin RT.letters)
    (hst : ∀ x₀ (lab : ℕ × ℕ) a, (x₀, lab.1) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a →
      RT.letterSort (TL.lo (st lab).1 (st lab).2) = RT.letterSort a)
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (P.X.letterOf x)) (Pe : DecoProgram)
    {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length) (hwalk : (Record.bwdLegWalk Cat K r k).isSome) (m : ℕ)
    (htw : tw m = (Record.startVal Cat K TL hτ code r y (Record.bwdLegSteps Cat K r k)).right) (ls : List G)
    (hu : ∀ a', LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 (Record.bwdLegLetter Cat K r k) a' →
      RT.letterSort a' = RT.letterSort (loT (tl (Record.bwdLegWire Cat K r k) (ls.headD 1)))) :
    TypedSelL TL P.X.letterOf st tw (Record.plusP0L Cat wl K r ++ Pe)
      (.ref ((Record.plusP0R Cat wl K r).length + k) m true) ls := by
  have hsortR : ∀ (l₁ l₂ : G) (a b : Fin P.R.letters) (v : G),
      RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
        RT.letterSort (TL.lo (l₁ * v) a) = RT.letterSort (TL.lo (l₂ * v) b) :=
    fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
  -- the search of the start
  obtain ⟨⟨x₀, steps⟩, hW⟩ := Option.isSome_iff_exists.mp hwalk
  have hW' := hW
  unfold Record.bwdLegWalk at hW'
  obtain ⟨w, hL, hN⟩ := Option.bind_eq_some_iff.mp hW'
  have h1 := (Record.letterWalk_sound hL).2
  obtain ⟨hv, hch⟩ := Record.normStart_sound (w := w) h1 hN
  have hseed : Record.bwdLegSeed Cat K r k = some x₀ := by simp [Record.bwdLegSeed, hW]
  have hsteps : Record.bwdLegSteps Cat K r k = steps := by simp [Record.bwdLegSteps, hW]
  have hlab : (Record.bwdLegLab Cat K r k).1 = Record.startLabel Cat K r x₀ := by
    simp [Record.bwdLegLab, hseed]
  rw [hsteps] at htw
  obtain ⟨s, -, a, a', ha, ha', -, hf⟩ := pairChainOK_startChain Cat K r TL hτ code htr hcov hn0 htyp hpass hσ
    hdualL hds hspec y steps x₀ _ hch (leafEntry_of_varLetters Cat K r TL hv)
  obtain ⟨la, aa, rfl⟩ := leafEntry_lo ha
  have hF := follows_listHom_sort hτ hpos hf
  have hsa := hst x₀ (Record.bwdLegLab Cat K r k) _ (by rw [hlab]; exact hv) ha
  have hS := letterSort_mul_right_congr hτ hpos
    (Record.startVal Cat K TL hτ code r y steps).right⁻¹ hsa
  show TypesPort TL P.X.letterOf st tw (Record.plusP0L Cat wl K r ++ Pe)
    ((Record.plusP0R Cat wl K r).length + k, true) (ls.headD 1 * tw m)
  rw [CutGraph.typesPort_iff_typedLetters st tw hsortR hlo hdual hsd hmate _ _ true (ls.headD 1) (tw m)]
  intro u hu'
  have hword := word_bwdLegExtra Cat wl K r Pe hk
  simp only [decoWordAt, ↓reduceIte, hword, typedDecoWordAt_cons, typedDecoWordAt_nil, List.mem_singleton] at hu'
  subst hu'
  show RT.letterSort (TL.lo ((st (Record.bwdLegLab Cat K r k)).1 * (tw m * (([] : List ℕ).map tw).prod)⁻¹)
    (st (Record.bwdLegLab Cat K r k)).2) = RT.letterSort (loT (tl (Record.bwdLegWire Cat K r k) (ls.headD 1)))
  rw [List.map_nil, List.prod_nil, mul_one, htw, hS, ← hF]
  exact hu a' ha'

omit [Fintype G] in
theorem pairValue_leafBase_right (N : ℕ) (leaf : ℕ → RT.Perms × G) (hleaf0 : leaf 0 = (1, 1)) {a : ℕ} (ha : a ≤ N) :
    (pairValue hτ.act hτ.mul (leafBase N) leaf a).right = (leaf a).2 := by
  unfold pairValue
  rw [groupWordValue_leafBase _ (by simp only [hleaf0]; rfl) N ha]

/-- **The name printed by the member of a leg read backwards** (Lemma 14.47; Lemma 14.37): the first slot
printed by the typed oracle at the member of the leg `k`, whose leaf has the value of the chain found by the search of
the start of its run, is the slot of a text variable of `D⁺` moved along a chain of letters of `D⁺` from its reader to
the letter of the leg; the member is typed (`typedSelL_bwdLeg`), its first datum reads the start of its label
(`hstart`), and the start readers of the labels are those of the variables (`hkind`). -/
theorem memberLeg_chain (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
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
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a) (hpos : ∀ a, 0 < P.R.readerCount a)
    (hr : ∀ a, RT.readerCount a ≤ d) (st : ℕ × ℕ → G × Fin P.R.letters) (loT : Letter → Fin RT.letters)
    (hst : ∀ x₀ (lab : ℕ × ℕ) a, (x₀, lab.1) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a →
      RT.letterSort (TL.lo (st lab).1 (st lab).2) = RT.letterSort a)
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (P.X.letterOf x))
    (D₀ : DecoReading P.R) (untyped : Fin RT.letters → Fin P.R.letters)
    (hcount : ∀ a, P.R.readerCount (untyped a) = RT.readerCount a)
    (y : List (Fin d)) (N : ℕ) (leaf : ℕ → RT.Perms × G) (hleaf0 : leaf 0 = (1, 1)) (κ : ℕ → G) (Pe : DecoProgram)
    (hκ : ∀ i u, TypesNode TL P.X.letterOf st (fun h => (pairValue hτ.act hτ.mul (leafBase N) leaf h).right)
        (Record.plusP0L Cat wl K r ++ Pe) i u →
      TypesNode TL P.X.letterOf st (fun h => (pairValue hτ.act hτ.mul (leafBase N) leaf h).right)
        (Record.plusP0L Cat wl K r ++ Pe) i (κ i))
    {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length) (hwalk : (Record.bwdLegWalk Cat K r k).isSome)
    {A' : ℕ} (hAN : A' ≤ N)
    (hleaf : (⟨(leaf A').1, (leaf A').2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
      Record.startVal Cat K TL hτ code r y (Record.bwdLegSteps Cat K r k))
    (turns : List (ℕ × DecoSel P.R ℕ)) (lifts : List (List G)) (off : ℕ)
    (hσt : turns.lookup off = some (.ref ((Record.plusP0R Cat wl K r).length + k) A' true))
    (hu : ∀ a', LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 (Record.bwdLegLetter Cat K r k) a' →
      RT.letterSort a' = RT.letterSort (loT (tl (Record.bwdLegWire Cat K r k) ((lifts.getD off []).headD 1))))
    (dl : ℕ × DecoLetter)
    (hdl : (selDataL TL P.X.letterOf tl hreaders₀ (Record.plusP0L Cat wl K r ++ Pe)
      (.ref ((Record.plusP0R Cat wl K r).length + k) A' true) (lifts.getD off []))[0]? = some (.inl dl))
    (kind : ℕ → LabShape RT.letters) (ps : List ℕ) (sv : ℕ)
    (hstart : kind (ps.getD sv 0) = .reader (TL.lo (st dl.2.2.1).1 (st dl.2.2.1).2) ∧
      (y[sv]?).map Fin.val = some (D₀.start dl.2.2.1 (untyped (loT dl.2.1))).val)
    (hkind : ∀ (t : DecoLetter) (a'' : ℕ) (x₀ : ℕ × ℕ) (a : Fin RT.letters), dl = (a'', t) →
      (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a →
      sv = t.2.1.1 ∧ ∃ (xs : Fin RT.letters) (is : Fin (RT.readerCount xs)),
        kind (ps.getD sv 0) = .reader xs ∧ (y[sv]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs) :
    ∃ u : Fin d, (selTurns hr (DecoSel.den (typedDecoProgram TL P.X.letterOf tl (Record.plusP0L Cat wl K r ++ Pe))
        (tdReading D₀ loT untyped hcount (fun h => (pairValue hτ.act hτ.mul (leafBase N) leaf h).left)
          (Record.plusP0L Cat wl K r ++ Pe) act κ)
        (tdOracleL TL P.X.letterOf hreaders₀ (Record.plusP0L Cat wl K r ++ Pe)
          (tableOracle turns fun m => (pairValue hτ.act hτ.mul (leafBase N) leaf m).left) lifts off)))[0]? = some u ∧
      ∃ (s : List (FlowStep × Bool)) (x₀ : ℕ × ℕ),
        (x₀, (Record.bwdLegLab Cat K r k).1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
        LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x₀ s
          (Record.bwdLegLetter Cat K r k) ∧
        u.val = chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s (slotVal y (Record.bwdLegLab Cat K r k).1) := by
  have htw : (fun h => (pairValue hτ.act hτ.mul (leafBase N) leaf h).right) A' =
      (Record.startVal Cat K TL hτ code r y (Record.bwdLegSteps Cat K r k)).right := by
    simp only
    rw [pairValue_leafBase_right TL hτ N leaf hleaf0 hAN, ← hleaf]
  have hsel := typedSelL_bwdLeg Cat wl K r TL hτ code tl htr hcov hn0 htyp hpass hσ hdualL hds hspec hmate hdual hpos y
    st (fun h => (pairValue hτ.act hτ.mul (leafBase N) leaf h).right) loT hst hsd hlo Pe hk hwalk A' htw (lifts.getD off []) hu
  obtain ⟨u, hu1, hu2⟩ := memberSlot_typed hτ st hr hpos hreaders₀ hlo hdual hsd D₀ untyped hcount
    (Record.plusP0L Cat wl K r ++ Pe) (leafBase N) (leafBase_zero N) leaf κ hκ turns lifts off _ hσt hsel dl hdl kind ps
    sv y hstart [.inl dl] 0 rfl
  refine ⟨u, hu1, ?_⟩
  exact bwdLeg_printed Cat wl K r TL hτ code tl htr hcov hn0 htyp hpass hσ hdualL hds hspec hmate hdual hreaders₀ y N
    leaf hleaf0 Pe hk hwalk hAN hleaf true (lifts.getD off []) [.inl dl] (m := 0) (by rw [hdl]; rfl)
    (fun t a'' x₀ a hdt => hkind t a'' x₀ a (by simpa using hdt)) u hu2

end SymPlGH.Paper.Section14Record
