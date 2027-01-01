module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksTyping
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksValues
public import SymPlGH.Paper.Section14RecordPlusEntryTupleKindsFit
public import SymPlGH.Even.Direct.Route.RouteEnvParts

/-!
# The values printed by the typed oracle at the legs read backwards (Section 14.10, Lemma 14.47;
Lemma 14.37)

At a public tuple `z` of `D⁺`, the typed oracle reads the decorations by the reading of the start marks at `z`
(`marksReading`, the marks naming the variable of the start of every label of a leg) and its members at the values
`leaf z`. The value printed at the leg `k` read backwards (`pvOracle`) is the first slot of the member of the leg. When
the member of the leg has the value of the chain found by the search of the start of its run, its lift types the
letter of the leg like the leaf entry of that letter, and the twists `κ` type the nodes they twist, these values are
printed at the legs (`printsLegs_pvOracle`): at every tuple in range, the value at the leg `k` is the slot of the start
variable moved along a chain of letters of `D⁺` to the letter of the leg.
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
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ)
  (code : RT.Perms ↪ Fin P.labels) (tl : Letter → G → Letter)

omit [RT.PrincipalReaders] [Fintype G] in
/-- **The node of the leaf of the leg `k` read backwards**, after any further nodes. -/
theorem node_bwdLegExtra (Pe : DecoProgram) {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length) :
    (Record.plusP0L Cat wl K r ++ Pe).node ((Record.plusP0R Cat wl K r).length + k) =
      .letter (Record.bwdLegWire Cat K r k, Record.bwdLegLab Cat K r k) := by
  have hl : (Record.plusP0R Cat wl K r).length + k < (Record.plusP0L Cat wl K r).length := by
    have : (Record.plusP0L Cat wl K r).length =
        (Record.plusP0R Cat wl K r).length + (Record.bwdLegExtras Cat K r).length := by
      simp [Record.plusP0L]
    rw [this, length_bwdLegExtras]; omega
  unfold DecoProgram.node
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hl, plusP0L_getElem_bwdLeg Cat wl K r hk]
  rfl

/-- **The data of the member of a leg read backwards**: the typed letter of the leg at the lift of the member,
labelled by the start of its run, without decorations. -/
theorem selDataL_bwdLeg (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a) (Pe : DecoProgram)
    {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length) (m : ℕ) (ls : List G) :
    selDataL TL P.X.letterOf tl hreaders₀ (Record.plusP0L Cat wl K r ++ Pe)
      (.ref ((Record.plusP0R Cat wl K r).length + k) m true) ls =
      [.inl (m, (tl (Record.bwdLegWire Cat K r k) (ls.headD 1), Record.bwdLegLab Cat K r k, []))] := by
  simp only [selDataL, typedDecoPortWord, ↓reduceIte]
  rw [typedDecoWord, node_bwdLegExtra Cat wl K r Pe hk]
  rfl

variable (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a)
  (hr : ∀ a, RT.readerCount a ≤ P.labels) (loT : Letter → Fin RT.letters) (untyped : Fin RT.letters → Fin P.R.letters)
  (hcount : ∀ a, P.R.readerCount (untyped a) = RT.readerCount a)
  (slot0 : (a : Fin P.R.letters) → Fin (P.R.readerCount a))
  (marks : List (Fin P.labels) → List ((ℕ × ℕ) × ℕ)) (vals : List (Fin P.labels) → ℕ → P.R.Perms)
  (N : ℕ) (leaf : List (Fin P.labels) → ℕ → RT.Perms × G) (κ : List (Fin P.labels) → ℕ → G) (Pe : DecoProgram)
  (turns : List (ℕ × DecoSel P.R ℕ)) (lifts : List (List G)) (offL : ℕ → ℕ) (dflt : Fin P.labels)

/-- **The value printed by the typed oracle at the leg `k` read backwards** at the tuple `z`: the first slot of the
member of the leg, the decorations read by the reading of the start marks at `z`, the members at the values
`leaf z`. -/
def pvOracle (z : List (Fin P.labels)) (k : ℕ) : Fin P.labels :=
  ((selTurns hr (DecoSel.den (typedDecoProgram TL P.X.letterOf tl (Record.plusP0L Cat wl K r ++ Pe))
    (tdReading (marksReading P.X.letterOf slot0 (marks z) z (vals z)) loT untyped hcount
      (fun h => (pairValue hτ.act hτ.mul (leafBase N) (leaf z) h).left) (Record.plusP0L Cat wl K r ++ Pe) act (κ z))
    (tdOracleL TL P.X.letterOf hreaders₀ (Record.plusP0L Cat wl K r ++ Pe)
      (tableOracle turns fun m => (pairValue hτ.act hτ.mul (leafBase N) (leaf z) m).left) lifts (offL k))))[0]?).getD
    dflt

/-- **The typed oracle prints at the legs read backwards** (Lemma 14.47; Lemma 14.37): when the start marks
name the variable of the start of the label of every leg, the member of the leg `k` (at the offset `offL k`, of
number `mem k`) has the value of the chain found by the search of the start of its run, its lift types the letter of
the leg like the leaf entry of that letter, and the twists `κ` type the nodes they twist, the values of the oracle at
the legs are printed at the legs (`PrintsLegs`). -/
theorem printsLegs_pvOracle (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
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
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (P.X.letterOf x))
    (a₀ : Fin P.R.letters) (ps : List ℕ) (hps : ps.Pairwise (· < ·))
    (hpsl : ps.length = (CExpr.varKinds (Record.plusD Cat K r)).length)
    (hmarks : ∀ z k, k < (Record.bwdLegs Cat K r).length →
      (marks z).lookup (Record.bwdLegLab Cat K r k) = some (Record.bwdLegLab Cat K r k).1)
    (hleaf0 : ∀ z, leaf z 0 = (1, 1)) (mem : ℕ → ℕ) (hAN : ∀ k < (Record.bwdLegs Cat K r).length, mem k ≤ N)
    (hleafV : ∀ z k, k < (Record.bwdLegs Cat K r).length →
      (⟨(leaf z (mem k)).1, (leaf z (mem k)).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
        Record.startVal Cat K TL hτ code r z (Record.bwdLegSteps Cat K r k))
    (hκ : ∀ z i u, TypesNode TL P.X.letterOf (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r))
        (fun h => (pairValue hτ.act hτ.mul (leafBase N) (leaf z) h).right) (Record.plusP0L Cat wl K r ++ Pe) i u →
      TypesNode TL P.X.letterOf (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r))
        (fun h => (pairValue hτ.act hτ.mul (leafBase N) (leaf z) h).right) (Record.plusP0L Cat wl K r ++ Pe) i (κ z i))
    (hσt : ∀ k < (Record.bwdLegs Cat K r).length,
      turns.lookup (offL k) = some (.ref ((Record.plusP0R Cat wl K r).length + k) (mem k) true))
    (hlifts : ∀ k < (Record.bwdLegs Cat K r).length, ∀ a',
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 (Record.bwdLegLetter Cat K r k) a' →
      RT.letterSort a' = RT.letterSort (loT (tl (Record.bwdLegWire Cat K r k) ((lifts.getD (offL k) []).headD 1))))
    (hwalk : ∀ k < (Record.bwdLegs Cat K r).length, (Record.bwdLegWalk Cat K r k).isSome) :
    PrintsLegs Cat K r TL (act := act) code
      (pvOracle Cat wl K r TL hτ tl hreaders₀ hr loT untyped hcount slot0 marks vals N leaf κ Pe turns lifts offL
        dflt) := by
  intro z hz k hk
  set st := varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) with hst_def
  set ls := lifts.getD (offL k) [] with hls
  set dl : ℕ × DecoLetter := (mem k, (tl (Record.bwdLegWire Cat K r k) (ls.headD 1), Record.bwdLegLab Cat K r k, []))
    with hdl_def
  have hdl : (selDataL TL P.X.letterOf tl hreaders₀ (Record.plusP0L Cat wl K r ++ Pe)
      (.ref ((Record.plusP0R Cat wl K r).length + k) (mem k) true) ls)[0]? = some (.inl dl) := by
    rw [selDataL_bwdLeg Cat wl K r TL tl hreaders₀ Pe hk]; rfl
  -- the start variable and the chain to the leg
  obtain ⟨⟨x₀, steps⟩, hW⟩ := Option.isSome_iff_exists.mp (hwalk k hk)
  have hW' := hW
  unfold Record.bwdLegWalk at hW'
  obtain ⟨w, hL, hN⟩ := Option.bind_eq_some_iff.mp hW'
  have h1 := (Record.letterWalk_sound hL).2
  obtain ⟨hv, hch⟩ := Record.normStart_sound (w := w) h1 hN
  have hseed : Record.bwdLegSeed Cat K r k = some x₀ := by simp [Record.bwdLegSeed, hW]
  have hlab : (Record.bwdLegLab Cat K r k).1 = Record.startLabel Cat K r x₀ := by
    simp [Record.bwdLegLab, hseed]
  rw [← hlab] at hv
  obtain ⟨s₀, -, as, ae, has, hae, hslots, -⟩ := pairChainOK_startChain Cat K r TL hτ code htr hcov hn0 htyp hpass hσ
    hdualL hds hspec z steps x₀ _ hch (leafEntry_of_varLetters Cat K r TL hv)
  -- the tuple in range at the readers
  have hy : ∀ (v : ℕ) (a' : Fin P.R.letters), (CExpr.varKinds (Record.plusD Cat K r))[v]? = some (some a') →
      ∃ yv : Fin P.labels, z[v]? = some yv ∧ yv.val < P.R.readerCount a' := by
    intro v a' hva
    have hvl : v < z.length := by rw [hz.1]; exact (List.getElem?_eq_some_iff.mp hva).1
    refine ⟨z[v], List.getElem?_eq_getElem hvl, ?_⟩
    have := hz.2 v a' hva
    rwa [List.getElem?_eq_getElem hvl] at this
  have hkinds := startKinds_of TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
    (Record.tws Cat K r) hreaders₀ a₀ (Record.plusD Cat K r) ps hps hpsl [.inl dl] z hy
  obtain ⟨-, xs, is, hkx, hyx, hsx⟩ := hkinds 0 dl.2 dl.1 x₀ as rfl hv has
  -- the start of the label of the leg
  obtain ⟨a', l', hva, -, -⟩ := leafEntry_varLifts TL (inPC TL P.X (Record.tws Cat K r))
    (outPC TL P.X (Record.tws Cat K r)) P.X (Record.tws Cat K r) (Record.plusD Cat K r) 1 0 0 x₀ _ as hv has
  simp only [Nat.sub_zero] at hva
  have hvps : (Record.bwdLegLab Cat K r k).1 < ps.length := by
    rw [hpsl]; exact (List.getElem?_eq_some_iff.mp hva).1
  have hk1 := coordKind_getD TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) ps hps
    (Record.bwdLegLab Cat K r k) hvps hva
  have hstart : coordKind TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) ps
        (ps.getD dl.2.2.1.1 0) = .reader (TL.lo (st dl.2.2.1).1 (st dl.2.2.1).2) ∧
      (z[dl.2.2.1.1]?).map Fin.val =
        some ((marksReading P.X.letterOf slot0 (marks z) z (vals z)).start dl.2.2.1 (untyped (loT dl.2.1))).val := by
    refine ⟨hk1, ?_⟩
    obtain ⟨yv, hyv, -⟩ := hy _ _ hva
    have hlt : yv.val < P.R.readerCount (untyped (loT dl.2.1)) := by
      have e1 : (z[(Record.bwdLegLab Cat K r k).1]?).map Fin.val = some is.val := hyx
      rw [hyv] at e1
      simp only [Option.map_some, Option.some.injEq] at e1
      rw [e1, hcount]
      have hs1 := RT.readerCount_eq_slots xs
      have hs2 := RT.readerCount_eq_slots (loT dl.2.1)
      have hse := hlifts k hk ae hae
      rw [hs2, ← hse, ← hslots, hsx, ← hs1]
      exact is.isLt
    have hd1 : dl.2.2.1 = Record.bwdLegLab Cat K r k := rfl
    rw [hd1]
    simp only [marksReading, hmarks z k hk, Option.bind_some, hyv, Option.map_some]
    simp [SymPlGH.Evaluation.Odd.Record.EvenProg.startSlot, hlt]
  have hkind : ∀ (t : DecoLetter) (a'' : ℕ) (x₁ : ℕ × ℕ) (a : Fin RT.letters), dl = (a'', t) →
      (x₁, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₁ a →
      dl.2.2.1.1 = t.2.1.1 ∧ ∃ (xs : Fin RT.letters) (is : Fin (RT.readerCount xs)),
        coordKind TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) ps (ps.getD dl.2.2.1.1 0) =
          .reader xs ∧ (z[dl.2.2.1.1]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs := by
    intro t a'' x₁ a hdt hx ha
    have hsv : svOf ([Sum.inl dl] : List (SlotDatum RT)) 0 = dl.2.2.1.1 := rfl
    have h' := hkinds 0 t a'' x₁ a (by simp [hdt]) hx ha
    rw [hsv] at h'
    exact h'
  have hst : ∀ x₁ (lab : ℕ × ℕ) a, (x₁, lab.1) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₁ a →
      RT.letterSort (TL.lo (st lab).1 (st lab).2) = RT.letterSort a := by
    intro x₁ lab a hx ha
    rw [leafEntry_varStart TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) a₀ (Record.plusD Cat K r) lab x₁ a hx ha]
  obtain ⟨u, hu1, s, x₁, h0, hc, hu⟩ := memberLeg_chain Cat wl K r TL hτ code tl htr hcov hn0 htyp hpass hσ hdualL hds
    hspec hmate hdual hreaders₀ hpos hr st loT hst hsd hlo
    (marksReading P.X.letterOf slot0 (marks z) z (vals z)) untyped hcount z N (leaf z) (hleaf0 z) (κ z) Pe (hκ z) hk
    (hwalk k hk) (hAN k hk) (hleafV z k hk) turns lifts (offL k) (hσt k hk) (hlifts k hk) dl hdl
    (coordKind TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) ps) ps dl.2.2.1.1 hstart hkind
  refine ⟨s, x₁, (Record.bwdLegLab Cat K r k).1, h0, hc, ?_⟩
  unfold pvOracle
  rw [hu1, Option.getD_some]
  exact hu

/-- **The slot printed by the typed oracle at a leg read backwards** is the slot of the start variable moved by the
value of the chain found by the search of the start (`Record.startVal`), at the start reader of its label. -/
theorem pvOracle_slot (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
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
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (P.X.letterOf x))
    (a₀ : Fin P.R.letters) (ps : List ℕ) (hps : ps.Pairwise (· < ·))
    (hpsl : ps.length = (CExpr.varKinds (Record.plusD Cat K r)).length)
    (hmarks : ∀ z k, k < (Record.bwdLegs Cat K r).length →
      (marks z).lookup (Record.bwdLegLab Cat K r k) = some (Record.bwdLegLab Cat K r k).1)
    (hleaf0 : ∀ z, leaf z 0 = (1, 1)) (mem : ℕ → ℕ) (hAN : ∀ k < (Record.bwdLegs Cat K r).length, mem k ≤ N)
    (hleafV : ∀ z k, k < (Record.bwdLegs Cat K r).length →
      (⟨(leaf z (mem k)).1, (leaf z (mem k)).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
        Record.startVal Cat K TL hτ code r z (Record.bwdLegSteps Cat K r k))
    (hκ : ∀ z i u, TypesNode TL P.X.letterOf (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r))
        (fun h => (pairValue hτ.act hτ.mul (leafBase N) (leaf z) h).right) (Record.plusP0L Cat wl K r ++ Pe) i u →
      TypesNode TL P.X.letterOf (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r))
        (fun h => (pairValue hτ.act hτ.mul (leafBase N) (leaf z) h).right) (Record.plusP0L Cat wl K r ++ Pe) i (κ z i))
    (hσt : ∀ k < (Record.bwdLegs Cat K r).length,
      turns.lookup (offL k) = some (.ref ((Record.plusP0R Cat wl K r).length + k) (mem k) true))
    (hlifts : ∀ k < (Record.bwdLegs Cat K r).length, ∀ a',
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 (Record.bwdLegLetter Cat K r k) a' →
      RT.letterSort a' = RT.letterSort (loT (tl (Record.bwdLegWire Cat K r k) ((lifts.getD (offL k) []).headD 1))))
    (hwalk : ∀ k < (Record.bwdLegs Cat K r).length, (Record.bwdLegWalk Cat K r k).isSome) :
    ∀ (z : List (Fin P.labels)), ReadsRange (Record.plusD Cat K r) z → ∀ k < (Record.bwdLegs Cat K r).length,
      ∃ (yv : Fin P.labels) (h : yv.val < RT.readerCount (TL.lo
          (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) (Record.bwdLegLab Cat K r k)).1
          (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) (Record.bwdLegLab Cat K r k)).2)),
        z[(Record.bwdLegLab Cat K r k).1]? = some yv ∧
        (pvOracle Cat wl K r TL hτ tl hreaders₀ hr loT untyped hcount slot0 marks vals N leaf κ Pe turns lifts offL dflt
          z k).val =
          (((RT.slotSigma (Record.startVal Cat K TL hτ code r z (Record.bwdLegSteps Cat K r k)).left *
            τ (Record.startVal Cat K TL hτ code r z (Record.bwdLegSteps Cat K r k)).right)
              ⟨RT.letterSort (TL.lo (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r)
                (Record.bwdLegLab Cat K r k)).1 (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀
                (Record.plusD Cat K r) (Record.bwdLegLab Cat K r k)).2),
                RT.readerSlot _ ⟨yv.val, h⟩⟩).2 : ℕ) := by
  intro z hz k hk
  set st := varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) with hst_def
  set ls := lifts.getD (offL k) [] with hls
  set dl : ℕ × DecoLetter := (mem k, (tl (Record.bwdLegWire Cat K r k) (ls.headD 1), Record.bwdLegLab Cat K r k, []))
    with hdl_def
  have hdl : (selDataL TL P.X.letterOf tl hreaders₀ (Record.plusP0L Cat wl K r ++ Pe)
      (.ref ((Record.plusP0R Cat wl K r).length + k) (mem k) true) ls)[0]? = some (.inl dl) := by
    rw [selDataL_bwdLeg Cat wl K r TL tl hreaders₀ Pe hk]; rfl
  -- the start variable and the chain to the leg
  obtain ⟨⟨x₀, steps⟩, hW⟩ := Option.isSome_iff_exists.mp (hwalk k hk)
  have hW' := hW
  unfold Record.bwdLegWalk at hW'
  obtain ⟨w, hL, hN⟩ := Option.bind_eq_some_iff.mp hW'
  have h1 := (Record.letterWalk_sound hL).2
  obtain ⟨hv, hch⟩ := Record.normStart_sound (w := w) h1 hN
  have hseed : Record.bwdLegSeed Cat K r k = some x₀ := by simp [Record.bwdLegSeed, hW]
  have hlab : (Record.bwdLegLab Cat K r k).1 = Record.startLabel Cat K r x₀ := by
    simp [Record.bwdLegLab, hseed]
  rw [← hlab] at hv
  obtain ⟨s₀, -, as, ae, has, hae, hslots, -⟩ := pairChainOK_startChain Cat K r TL hτ code htr hcov hn0 htyp hpass hσ
    hdualL hds hspec z steps x₀ _ hch (leafEntry_of_varLetters Cat K r TL hv)
  -- the tuple in range at the readers
  have hy : ∀ (v : ℕ) (a' : Fin P.R.letters), (CExpr.varKinds (Record.plusD Cat K r))[v]? = some (some a') →
      ∃ yv : Fin P.labels, z[v]? = some yv ∧ yv.val < P.R.readerCount a' := by
    intro v a' hva
    have hvl : v < z.length := by rw [hz.1]; exact (List.getElem?_eq_some_iff.mp hva).1
    refine ⟨z[v], List.getElem?_eq_getElem hvl, ?_⟩
    have := hz.2 v a' hva
    rwa [List.getElem?_eq_getElem hvl] at this
  have hkinds := startKinds_of TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
    (Record.tws Cat K r) hreaders₀ a₀ (Record.plusD Cat K r) ps hps hpsl [.inl dl] z hy
  obtain ⟨-, xs, is, hkx, hyx, hsx⟩ := hkinds 0 dl.2 dl.1 x₀ as rfl hv has
  -- the start of the label of the leg
  obtain ⟨a', l', hva, -, -⟩ := leafEntry_varLifts TL (inPC TL P.X (Record.tws Cat K r))
    (outPC TL P.X (Record.tws Cat K r)) P.X (Record.tws Cat K r) (Record.plusD Cat K r) 1 0 0 x₀ _ as hv has
  simp only [Nat.sub_zero] at hva
  have hvps : (Record.bwdLegLab Cat K r k).1 < ps.length := by
    rw [hpsl]; exact (List.getElem?_eq_some_iff.mp hva).1
  have hk1 := coordKind_getD TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) ps hps
    (Record.bwdLegLab Cat K r k) hvps hva
  have hstart : coordKind TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) ps
        (ps.getD dl.2.2.1.1 0) = .reader (TL.lo (st dl.2.2.1).1 (st dl.2.2.1).2) ∧
      (z[dl.2.2.1.1]?).map Fin.val =
        some ((marksReading P.X.letterOf slot0 (marks z) z (vals z)).start dl.2.2.1 (untyped (loT dl.2.1))).val := by
    refine ⟨hk1, ?_⟩
    obtain ⟨yv, hyv, -⟩ := hy _ _ hva
    have hlt : yv.val < P.R.readerCount (untyped (loT dl.2.1)) := by
      have e1 : (z[(Record.bwdLegLab Cat K r k).1]?).map Fin.val = some is.val := hyx
      rw [hyv] at e1
      simp only [Option.map_some, Option.some.injEq] at e1
      rw [e1, hcount]
      have hs1 := RT.readerCount_eq_slots xs
      have hs2 := RT.readerCount_eq_slots (loT dl.2.1)
      have hse := hlifts k hk ae hae
      rw [hs2, ← hse, ← hslots, hsx, ← hs1]
      exact is.isLt
    have hd1 : dl.2.2.1 = Record.bwdLegLab Cat K r k := rfl
    rw [hd1]
    simp only [marksReading, hmarks z k hk, Option.bind_some, hyv, Option.map_some]
    simp [SymPlGH.Evaluation.Odd.Record.EvenProg.startSlot, hlt]
  have hkind : ∀ (t : DecoLetter) (a'' : ℕ) (x₁ : ℕ × ℕ) (a : Fin RT.letters), dl = (a'', t) →
      (x₁, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₁ a →
      dl.2.2.1.1 = t.2.1.1 ∧ ∃ (xs : Fin RT.letters) (is : Fin (RT.readerCount xs)),
        coordKind TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) ps (ps.getD dl.2.2.1.1 0) =
          .reader xs ∧ (z[dl.2.2.1.1]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs := by
    intro t a'' x₁ a hdt hx ha
    have hsv : svOf ([Sum.inl dl] : List (SlotDatum RT)) 0 = dl.2.2.1.1 := rfl
    have h' := hkinds 0 t a'' x₁ a (by simp [hdt]) hx ha
    rw [hsv] at h'
    exact h'
  have hst : ∀ x₁ (lab : ℕ × ℕ) a, (x₁, lab.1) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₁ a →
      RT.letterSort (TL.lo (st lab).1 (st lab).2) = RT.letterSort a := by
    intro x₁ lab a hx ha
    rw [leafEntry_varStart TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) a₀ (Record.plusD Cat K r) lab x₁ a hx ha]
  have htw : (fun h => (pairValue hτ.act hτ.mul (leafBase N) (leaf z) h).right) (mem k) =
      (Record.startVal Cat K TL hτ code r z (Record.bwdLegSteps Cat K r k)).right := by
    simp only
    rw [pairValue_leafBase_right TL hτ N (leaf z) (hleaf0 z) (hAN k hk)]
    have := congrArg (fun v => v.right) (hleafV z k hk)
    exact this
  have hsel := typedSelL_bwdLeg Cat wl K r TL hτ code tl htr hcov hn0 htyp hpass hσ hdualL hds hspec hmate hdual hpos z
    st (fun h => (pairValue hτ.act hτ.mul (leafBase N) (leaf z) h).right) loT hst hsd hlo Pe hk (hwalk k hk) (mem k)
    htw ls (hlifts k hk)
  obtain ⟨u, hu1, x, i, hui, hu2⟩ := memberSlot_typed hτ st hr hpos hreaders₀ hlo hdual hsd
    (marksReading P.X.letterOf slot0 (marks z) z (vals z)) untyped hcount (Record.plusP0L Cat wl K r ++ Pe)
    (leafBase N) (leafBase_zero N) (leaf z) (κ z) (hκ z) turns lifts (offL k) _ (hσt k hk) hsel dl hdl
    (coordKind TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) ps) ps dl.2.2.1.1 z hstart [.inl dl] 0
    rfl
  obtain ⟨yv, hyv, -⟩ := hy _ _ hva
  have hkx' : xs = TL.lo (st dl.2.2.1).1 (st dl.2.2.1).2 := by
    have := hkx.symm.trans hk1
    exact LabShape.reader.inj this
  have hlt : yv.val < RT.readerCount (TL.lo (st dl.2.2.1).1 (st dl.2.2.1).2) := by
    rw [← hkx']
    have e1 : (z[(Record.bwdLegLab Cat K r k).1]?).map Fin.val = some is.val := hyx
    rw [hyv] at e1
    simp only [Option.map_some, Option.some.injEq] at e1
    rw [e1]; exact is.isLt
  refine ⟨yv, hlt, hyv, ?_⟩
  have heq := hu2 _ ⟨yv.val, hlt⟩ hk1 (by rw [show dl.2.2.1.1 = (Record.bwdLegLab Cat K r k).1 from rfl, hyv]; rfl)
  have htv := turnValue_inl hτ.act hτ.mul N (leaf z) (hleaf0 z) (Record.plusP0L Cat wl K r ++ Pe) [.inl dl] (m := 0)
    rfl (hAN k hk) (fun h hh => by simp [hdl_def] at hh)
  rw [htv] at heq
  simp only [hdl_def, List.map_nil, List.prod_nil, mul_one, hleafV z k hk, listHom_apply] at heq
  unfold pvOracle
  rw [hu1, Option.getD_some, hui, ← RT.readerSlot_val x i]
  exact congrArg (fun p => (p.2 : ℕ)) heq

end SymPlGH.Paper.Section14Record
