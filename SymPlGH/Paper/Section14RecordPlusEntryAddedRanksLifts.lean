module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksOracle
public import SymPlGH.Paper.Section14RecordPlusEntryDecoTurns
public import SymPlGH.Paper.Section14RecordPlusDecoRunTurns

/-!
# The lifts of the members of the legs read backwards (Section 14.10, Lemma 14.47; Lemma 14.37)

A typed letter of the first letter of an identity leaf is the first letter of its port typed at the left lift of the
port at the lift of the leaf (`identityLetter_sort`). The leaf of a leg read backwards in `D⁺` is the identity on the
port of its marker (`bwdLeg_identity`). So the lift of the member of the leg `k` (`legLift`) types the letter of the leg
like its leaf entry (`legLift_types`): the hypothesis `hlifts` of `printsLegs_pvOracle`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram}

theorem letter_fst_of_leaf {c : CExpr R₀.signature} (hc : ∀ f g, c ≠ .comp f g ∧ c ≠ .tensor f g) (o k : ℕ)
    {x : ℕ × ℕ} (h : ((runSrc ws c o)[k]?).map Prod.fst = some x ∨ ((runTgt ws c o)[k]?).map Prod.fst = some x) :
    x.1 = o := by
  have hm : ∃ m, (m ∈ runSrc ws c o ∨ m ∈ runTgt ws c o) ∧ m.1 = x := by
    rcases h with h | h
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨m, Or.inl (List.mem_of_getElem? hm), rfl⟩
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨m, Or.inr (List.mem_of_getElem? hm), rfl⟩
  obtain ⟨m, hm, rfl⟩ := hm
  cases c with
  | comp f g => exact absurd rfl (hc f g).1
  | tensor f g => exact absurd rfl (hc f g).2
  | _ => simp [runSrc, runTgt, lettersAt] at hm <;> aesop

/-- **A typed letter of the first letter of an identity leaf** is the first letter of its port typed at the left
lift of the port at the lift of the leaf. -/
theorem identityLetter_sort (hin : ∀ s, inProgram s = wordPerm T.σ (inLettersC X ws s))
    (hout : ∀ s, outP s = wordPerm T.σ (outLettersC X ws s))
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) (ρ : H) (c : CExpr R₀.signature) {o : ℕ} {ρo : H}
    {q : ℕ × Bool} (he : (o, .identity q, ρo) ∈ leafInfo (outP := outP) ρ c 0) {a' : Fin RT.letters}
    (ha' : LeafEntry T inProgram outP X ws ρ c 0 (o, 0) a') :
    RT.letterSort a' = RT.letterSort (T.lo (leftLift T.σ ((portWordAt ws q).map X.letterOf) ρo)
      (X.letterOf ((portWordAt ws q).headD (0, false)))) := by
  -- the port is not empty
  obtain ⟨e, he', k, hk⟩ := ha'
  have hx := letter_fst_of_leaf (leafInfo_leaf outP ρ c 0 e he') e.1 k (Or.imp (fun h => h.1) (fun h => h.1) hk)
  have hee : e = (o, .identity q, ρo) := leafInfo_unique (outP := outP) ρ c 0 e _ he' he hx.symm
  subst hee
  obtain ⟨b, W', hw⟩ : ∃ b W', portWordAt ws q = b :: W' := by
    cases hq : portWordAt ws q with
    | nil =>
        rcases hk with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [runSrc, runTgt, lettersAt, hq] at h
    | cons b W' => exact ⟨b, W', rfl⟩
  have hcan : LeafEntry T inProgram outP X ws ρ c 0 (o, 0)
      (T.lo (wordPerm T.σ (((portWordAt ws q).map X.letterOf).take 0) * permLift (outP (.identity q)) ρo)
        (X.letterOf b)) := by
    refine ⟨_, he, 0, Or.inr ⟨?_, ?_⟩⟩
    · simp [runTgt, lettersAt, hw]
    · rw [getElem?_word]
      simp [outLettersC, hw]
  rw [leafEntry_sort hin hout hσ hdualL hds ρ c 0 ⟨_, he', k, hk⟩ hcan, hout, hw]
  simp [outLettersC, permLift, leftLift, hw]

end Generic

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

theorem stdLegS_runStarts_bwd {i j o : ℕ} (h : Record.bwdOut Cat K r i j o = true) (a : Letter) :
    Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a =
      .identity (Cat.leafAddr r.program a, false) := by
  simp only [PlusCatalogue.stdLegS, PlusCatalogue.stdLeg, fwdOut_eq_false_of_bwdOut Cat K r h,
    runStarts_bwdOut Cat K r h, Bool.false_eq_true, ↓reduceIte]

/-- **The leaf of a leg read backwards in `D⁺`** is the identity on the port of its marker. -/
theorem bwdLeg_identity {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length) :
    ((Record.bwdLegs Cat K r)[k].1, CExpr.identity ((Record.bwdLegs Cat K r)[k].2.2.1, false)) ∈
      leavesFrom (Record.plusD Cat K r) 0 := by
  have he : (Record.bwdLegs Cat K r)[k] ∈ Record.bwdLegs Cat K r := List.getElem_mem hk
  generalize (Record.bwdLegs Cat K r)[k] = e at he ⊢
  have hrel := plusWithG_legRel Cat (leg₁ := Cat.legTag r.program)
    (leg₂ := Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K r
  have hl := (LegRel.leaves (fun c d h => by
    obtain ⟨i, j, o, a, rfl, rfl⟩ := h
    exact ⟨isLeaf_legTag Cat r i j o a, isLeaf_stdLegS Cat r _ _ i j o a⟩) hrel 0).2
  simp only [Record.bwdLegs, List.mem_filter] at he
  obtain ⟨hm, hb⟩ := he
  simp only [markers, List.mem_filterMap] at hm
  obtain ⟨x, hx, hxe⟩ := hm
  obtain ⟨y, hy, hxy1, hxy2⟩ := forall₂_mem_exists_leaf hl hx
  rcases hx2 : x.2 with _ | _ | _ | _ | _ | _ | ⟨l, sp, tp⟩ | _ | _ <;> rw [hx2] at hxe <;> simp at hxe
  obtain ⟨⟨hs, ht, hst⟩, rfl⟩ := hxe
  rw [hx2] at hxy2
  rcases hxy2 with ⟨-, hpl⟩ | ⟨i, j, o, a, hlt, hst'⟩
  · simp [PlainLeaf, hs] at hpl
  · simp only [PlusCatalogue.legTag, CExpr.table.injEq] at hlt
    obtain ⟨rfl, rfl, -⟩ := hlt
    simp only [legOfCode_legCode] at hb
    have hy2 : y.2 = .identity (Cat.leafAddr r.program a, false) := by
      rw [hst']; exact stdLegS_runStarts_bwd Cat K r hb a
    show (x.1, CExpr.identity (Cat.leafAddr r.program a, false)) ∈ leavesFrom (Record.plusD Cat K r) 0
    rw [hxy1, ← hy2]
    exact hy

variable {RT : RecordDatum P.L} {G : Type} [Group G] (TL : LiftedLetters RT P.R.letters G)

open Classical in
/-- **The lift of the leaf of a leg read backwards** in `D⁺` at the root lift. -/
def legLeafLift (k : ℕ) : G :=
  if h : ∃ ρo : G, (((Record.bwdLegs Cat K r)[k]?.map Prod.fst).getD 0,
      CExpr.identity (((Record.bwdLegs Cat K r)[k]?.map fun e => e.2.2.1).getD 0, false), ρo) ∈
      leafInfo (outP := outPC TL P.X (Record.tws Cat K r)) 1 (Record.plusD Cat K r) 0 then h.choose else 1

/-- **The lift of the member of the leg `k` read backwards**: the left lift of the port of its leaf at the lift of
the leaf. -/
def legLift (k : ℕ) : G :=
  leftLift TL.σ ((portWordAt (Record.tws Cat K r) (((Record.bwdLegs Cat K r)[k]?.map fun e => e.2.2.1).getD 0,
    false)).map P.X.letterOf) (legLeafLift Cat K r TL k)

theorem mem_leafInfo_legLeafLift {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length) :
    ((Record.bwdLegs Cat K r)[k].1, CExpr.identity ((Record.bwdLegs Cat K r)[k].2.2.1, false),
      legLeafLift Cat K r TL k) ∈ leafInfo (outP := outPC TL P.X (Record.tws Cat K r)) 1 (Record.plusD Cat K r) 0 := by
  have hm := bwdLeg_identity Cat K r hk
  rw [leavesFrom_eq_leafInfo (outP := outPC TL P.X (Record.tws Cat K r)) 1] at hm
  obtain ⟨e, he, hee⟩ := List.mem_map.mp hm
  have hex : ∃ ρo : G, (((Record.bwdLegs Cat K r)[k]?.map Prod.fst).getD 0,
      CExpr.identity (((Record.bwdLegs Cat K r)[k]?.map fun e => e.2.2.1).getD 0, false), ρo) ∈
      leafInfo (outP := outPC TL P.X (Record.tws Cat K r)) 1 (Record.plusD Cat K r) 0 := by
    refine ⟨e.2.2, ?_⟩
    simp only [List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
    simp only [Prod.mk.injEq] at hee
    obtain ⟨h1, h2⟩ := hee
    rw [← h1, ← h2]
    exact he
  unfold legLeafLift
  rw [dif_pos hex]
  convert hex.choose_spec using 2 <;> simp [List.getElem?_eq_getElem hk]

/-- **The lift of the member of a leg read backwards types the letter of the leg** like its leaf entry. -/
theorem legLift_types (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) (loT : Letter → Fin RT.letters) (tl : Letter → G → Letter)
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (P.X.letterOf x)) {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length)
    (a' : Fin RT.letters)
    (ha' : LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 (Record.bwdLegLetter Cat K r k) a') :
    RT.letterSort a' = RT.letterSort (loT (tl (Record.bwdLegWire Cat K r k) (legLift Cat K r TL k))) := by
  have hlet : Record.bwdLegLetter Cat K r k = ((Record.bwdLegs Cat K r)[k].1, 0) := by
    simp [Record.bwdLegLetter, List.getElem?_eq_getElem hk]
  rw [hlet] at ha'
  rw [identityLetter_sort (fun _ => rfl) (fun _ => rfl) hσ hdualL hds 1 (Record.plusD Cat K r)
    (mem_leafInfo_legLeafLift Cat K r TL hk) ha', hlo]
  simp [legLift, Record.bwdLegWire, List.getElem?_eq_getElem hk]

omit [Group G] in
/-- **The member of the leg `k` read backwards in the oracle table with the members of the legs.** -/
theorem lookup_plusTurnsL_bwdLeg (wl : ℕ → Word) {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length) :
    (Record.plusTurnsL Cat wl K r).lookup (nWord (Record.plusD Cat K r) + k) =
      some (.ref ((Record.plusP0R Cat wl K r).length + k) (nWord (Record.plusD Cat K r) + k) true) := by
  unfold Record.plusTurnsL
  have hnone : (Record.plusTurnsR Cat wl K r).lookup (nWord (Record.plusD Cat K r) + k) = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    unfold Record.plusTurnsR wordTurns at hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have := (lt_of_mem_wordNodesFrom (Record.plusD Cat K r) 0 0 he).2
    have h2 : nWord (Record.plusD Cat K r) + k ≠ e.1 := by omega
    exact bne_iff_ne.mpr h2
  rw [List.lookup_append, hnone, Option.none_or]
  exact lookup_bwdLegTurns Cat wl K r hk

end Record

section Marks

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The marks of the variables of `D⁺` name the start variable of every leg read backwards** whose search
succeeds: the label of the leg is `(v, 0)` for a variable `v` of `D⁺`. -/
theorem varMarks_bwdLegLab {k : ℕ} (hwalk : (Record.bwdLegWalk Cat K r k).isSome) :
    (varMarks (CExpr.varKinds (Record.plusD Cat K r)).length).lookup (Record.bwdLegLab Cat K r k) =
      some (Record.bwdLegLab Cat K r k).1 := by
  obtain ⟨⟨x₀, steps⟩, hW⟩ := Option.isSome_iff_exists.mp hwalk
  have hW' := hW
  unfold Record.bwdLegWalk at hW'
  obtain ⟨w, hL, hN⟩ := Option.bind_eq_some_iff.mp hW'
  have h1 := (Record.letterWalk_sound hL).2
  obtain ⟨hv, -⟩ := Record.normStart_sound (w := w) h1 hN
  have hseed : Record.bwdLegSeed Cat K r k = some x₀ := by simp [Record.bwdLegSeed, hW]
  have hlab : Record.bwdLegLab Cat K r k = (Record.startLabel Cat K r x₀, 0) := by
    simp [Record.bwdLegLab, hseed]
  have hb := (varLetters_bounds (Record.plusD Cat K r) 0 0 _ _ hv).2.2.2
  rw [hlab]
  exact lookup_varMarks _ _ (by simpa [nVars] using hb)

end Marks

section Kappa

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H)
  (P : DecoProgram)

open Classical in
/-- **A twist typing a node**, wherever one does. -/
def kappaOf (i : ℕ) : H := if h : ∃ u, TypesNode T lo st tw P i u then h.choose else 1

/-- **The twists `kappaOf` type the nodes they twist.** -/
theorem typesNode_kappaOf (i : ℕ) (u : H) (h : TypesNode T lo st tw P i u) :
    TypesNode T lo st tw P i (kappaOf T lo st tw P i) := by
  have hex : ∃ u, TypesNode T lo st tw P i u := ⟨u, h⟩
  unfold kappaOf
  rw [dif_pos hex]
  exact hex.choose_spec

end Kappa

section Kit

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)

variable {RT : RecordDatum P.L} [RT.PrincipalReaders] {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ)
  (code : RT.Perms ↪ Fin P.labels) (tl : Letter → G → Letter)

variable (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a)
  (hr : ∀ a, RT.readerCount a ≤ P.labels) (loT : Letter → Fin RT.letters) (untyped : Fin RT.letters → Fin P.R.letters)
  (hcount : ∀ a, P.R.readerCount (untyped a) = RT.readerCount a)
  (slot0 : (a : Fin P.R.letters) → Fin (P.R.readerCount a))
  (marks : List (Fin P.labels) → List ((ℕ × ℕ) × ℕ)) (vals : List (Fin P.labels) → ℕ → P.R.Perms)
  (N : ℕ) (leaf : List (Fin P.labels) → ℕ → RT.Perms × G) (κ : List (Fin P.labels) → ℕ → G) (Pe : DecoProgram)
  (turns : List (ℕ × DecoSel P.R ℕ)) (lifts : List (List G)) (offL : ℕ → ℕ) (dflt : Fin P.labels)

/-- **The typed oracle with the members of the legs prints at the legs read backwards** (Lemma 14.47; Lemma
14.37): with the oracle table of the members of the legs after the word nodes (`Record.plusTurnsL`), the member of the
leg `k` at the offset `nWord D⁺ + k` having the value of the chain found by the search of the start of its run, and
the lift of that member the lift of the leaf of the leg (`legLift`), the values of the oracle at the legs are printed at
the legs (`PrintsLegs`). -/
theorem printsLegs_plusTurnsL (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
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
    (hleaf0 : ∀ z, leaf z 0 = (1, 1))
    (hAN : ∀ k < (Record.bwdLegs Cat K r).length, nWord (Record.plusD Cat K r) + k ≤ N)
    (hleafV : ∀ z k, k < (Record.bwdLegs Cat K r).length →
      (⟨(leaf z (nWord (Record.plusD Cat K r) + k)).1, (leaf z (nWord (Record.plusD Cat K r) + k)).2⟩ :
        RT.Perms ⋊[actHom hτ.act hτ.mul] G) = Record.startVal Cat K TL hτ code r z (Record.bwdLegSteps Cat K r k))
    (hκ : ∀ z i u, TypesNode TL P.X.letterOf (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r))
        (fun h => (pairValue hτ.act hτ.mul (leafBase N) (leaf z) h).right) (Record.plusP0L Cat wl K r ++ Pe) i u →
      TypesNode TL P.X.letterOf (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r))
        (fun h => (pairValue hτ.act hτ.mul (leafBase N) (leaf z) h).right) (Record.plusP0L Cat wl K r ++ Pe) i (κ z i))
    (hls : ∀ k < (Record.bwdLegs Cat K r).length,
      (lifts.getD (nWord (Record.plusD Cat K r) + k) []).headD 1 = legLift Cat K r TL k)
    (hwalk : ∀ k < (Record.bwdLegs Cat K r).length, (Record.bwdLegWalk Cat K r k).isSome) :
    PrintsLegs Cat K r TL (act := act) code
      (pvOracle Cat wl K r TL hτ tl hreaders₀ hr loT untyped hcount slot0 marks vals N leaf κ Pe (Record.plusTurnsL Cat wl K r) lifts
        (fun k => nWord (Record.plusD Cat K r) + k) dflt) := by
  refine printsLegs_pvOracle Cat wl K r TL hτ code tl hreaders₀ hr loT untyped hcount slot0 marks vals N leaf κ Pe
    (Record.plusTurnsL Cat wl K r) lifts (fun k => nWord (Record.plusD Cat K r) + k) dflt htr hcov hn0 htyp hpass hσ
    hdualL hds hspec hmate hdual hpos hsd hlo a₀ ps hps hpsl hmarks hleaf0 (fun k => nWord (Record.plusD Cat K r) + k)
    hAN hleafV hκ (fun k hk => lookup_plusTurnsL_bwdLeg Cat K r wl hk) ?_ hwalk
  intro k hk a' ha'
  rw [hls k hk]
  exact legLift_types Cat K r TL hσ hdualL hds loT tl hlo hk a' ha'

theorem lookup_renameSnd_legs {β γ : Type} (f : β → γ) :
    ∀ (l : List (ℕ × β)) (k : ℕ), (l.map fun t => (t.1, f t.2)).lookup k = (l.lookup k).map f
  | [], _ => rfl
  | (a, b) :: l, k => by
      by_cases h : k = a
      · subst h; simp [List.lookup_cons]
      · have hb : (k == a) = false := by simp [h]
        simp only [List.map_cons, List.lookup_cons, hb, lookup_renameSnd_legs f l k]

/-- **The oracle table of the members of the legs**, the members renamed past the unit leaf `0`. -/
def legTurns : List (ℕ × DecoSel P.R ℕ) := renameMembers (· + 1) (Record.plusTurnsL Cat wl K r)

/-- **The values of the members of the legs** at the tuple `z`: the value of the chain found by the search of the
start of the run of the leg at the member `nWord D⁺ + k + 1`, the unit elsewhere. -/
def legLeaf (z : List (Fin P.labels)) (h : ℕ) : RT.Perms × G :=
  if nWord (Record.plusD Cat K r) + 1 ≤ h ∧ h - (nWord (Record.plusD Cat K r) + 1) < (Record.bwdLegs Cat K r).length then
    ((Record.startVal Cat K TL hτ code r z (Record.bwdLegSteps Cat K r (h - (nWord (Record.plusD Cat K r) + 1)))).left,
      (Record.startVal Cat K TL hτ code r z (Record.bwdLegSteps Cat K r (h - (nWord (Record.plusD Cat K r) + 1)))).right)
  else (1, 1)

/-- **The lifts of the members of the legs**: the lift of the leaf of the leg at the offset `nWord D⁺ + k`. -/
def legLifts : List (List G) :=
  (List.range (nWord (Record.plusD Cat K r) + (Record.bwdLegs Cat K r).length)).map fun o =>
    if nWord (Record.plusD Cat K r) ≤ o then [legLift Cat K r TL (o - nWord (Record.plusD Cat K r))] else []

/-- **The value printed at the legs read backwards by the oracle of the members of the legs.** -/
def pvLegs (a₀ : Fin P.R.letters) (z : List (Fin P.labels)) (k : ℕ) : Fin P.labels :=
  pvOracle Cat wl K r TL hτ tl hreaders₀ hr loT untyped hcount slot0
    (fun _ => varMarks (CExpr.varKinds (Record.plusD Cat K r)).length) vals
    (nWord (Record.plusD Cat K r) + (Record.bwdLegs Cat K r).length + 1) (legLeaf Cat K r TL hτ code)
    (fun z => kappaOf TL P.X.letterOf
      (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r))
      (fun h => (pairValue hτ.act hτ.mul (leafBase (nWord (Record.plusD Cat K r) + (Record.bwdLegs Cat K r).length + 1))
        (legLeaf Cat K r TL hτ code z) h).right) (Record.plusP0L Cat wl K r ++ Pe))
    Pe (legTurns Cat wl K r) (legLifts Cat K r TL) (fun k => nWord (Record.plusD Cat K r) + k) dflt z k

theorem printsLegs_pvLegs (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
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
    (hwalk : ∀ k < (Record.bwdLegs Cat K r).length, (Record.bwdLegWalk Cat K r k).isSome) :
    PrintsLegs Cat K r TL (act := act) code
      (pvLegs Cat wl K r TL hτ code tl hreaders₀ hr loT untyped hcount slot0 vals Pe dflt a₀) := by
  refine printsLegs_pvOracle Cat wl K r TL hτ code tl hreaders₀ hr loT untyped hcount slot0 _ vals _ _ _ Pe _ _ _ dflt
    htr hcov hn0 htyp hpass hσ hdualL hds hspec hmate hdual hpos hsd hlo a₀ ps hps hpsl
    (fun z k hk => varMarks_bwdLegLab Cat K r (hwalk k hk)) (fun z => by simp [legLeaf])
    (fun k => nWord (Record.plusD Cat K r) + k + 1) (fun k hk => by omega) ?_
    (fun z => typesNode_kappaOf TL P.X.letterOf _ _ _) ?_ ?_ hwalk
  · intro z k hk
    unfold legLeaf
    rw [if_pos ⟨by omega, by omega⟩, show nWord (Record.plusD Cat K r) + k + 1 - (nWord (Record.plusD Cat K r) + 1) = k
      by omega]
  · intro k hk
    unfold legTurns renameMembers
    rw [lookup_renameSnd_legs, lookup_plusTurnsL_bwdLeg Cat K r wl hk]
    rfl
  · intro k hk a' ha'
    have hl : (legLifts Cat K r TL).getD (nWord (Record.plusD Cat K r) + k) [] = [legLift Cat K r TL k] := by
      unfold legLifts
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      simp
    rw [hl]
    exact legLift_types Cat K r TL hσ hdualL hds loT tl hlo hk a' ha'

omit [RT.PrincipalReaders] [Fintype G] in
theorem legLeaf_mem (z : List (Fin P.labels)) {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length) :
    (⟨(legLeaf Cat K r TL hτ code z (nWord (Record.plusD Cat K r) + k + 1)).1,
      (legLeaf Cat K r TL hτ code z (nWord (Record.plusD Cat K r) + k + 1)).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
      Record.startVal Cat K TL hτ code r z (Record.bwdLegSteps Cat K r k) := by
  unfold legLeaf
  rw [if_pos ⟨by omega, by omega⟩, show nWord (Record.plusD Cat K r) + k + 1 - (nWord (Record.plusD Cat K r) + 1) = k
    by omega]

omit [RT.PrincipalReaders] [Fintype G] in
theorem legTurns_lookup {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length) :
    (legTurns Cat wl K r).lookup (nWord (Record.plusD Cat K r) + k) =
      some (.ref ((Record.plusP0R Cat wl K r).length + k) (nWord (Record.plusD Cat K r) + k + 1) true) := by
  unfold legTurns renameMembers
  rw [lookup_renameSnd_legs, lookup_plusTurnsL_bwdLeg Cat K r wl hk]
  rfl

omit [RT.PrincipalReaders] [Fintype G] in
theorem legLifts_getD {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length) :
    (legLifts Cat K r TL).getD (nWord (Record.plusD Cat K r) + k) [] = [legLift Cat K r TL k] := by
  unfold legLifts
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp

/-- **The start reader of the label of the leg `k` read backwards**: the typed letter of its start datum. -/
def legStartLetter (a₀ : Fin P.R.letters) (k : ℕ) : Fin RT.letters :=
  TL.lo (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) (Record.bwdLegLab Cat K r k)).1
    (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) (Record.bwdLegLab Cat K r k)).2

/-- **The value proposed at the leg `k` read backwards** at the tuple `z`: the slot that `z` names at the start
variable of the leg, at the start reader of its label, moved by the value of the chain found by the search of the
start of its run (`Record.startVal` of `Record.bwdLegSteps`); the default `dflt` where the slot is out of range. -/
def pvClosed (a₀ : Fin P.R.letters) (dflt : Fin P.labels) (z : List (Fin P.labels)) (k : ℕ) : Fin P.labels :=
  match z[(Record.bwdLegLab Cat K r k).1]? with
  | some yv =>
      if h : yv.val < RT.readerCount (legStartLetter Cat K r TL a₀ k) then
        if h' : (((RT.slotSigma (Record.startVal Cat K TL hτ code r z (Record.bwdLegSteps Cat K r k)).left *
            τ (Record.startVal Cat K TL hτ code r z (Record.bwdLegSteps Cat K r k)).right)
              ⟨RT.letterSort (legStartLetter Cat K r TL a₀ k),
                RT.readerSlot (legStartLetter Cat K r TL a₀ k) ⟨yv.val, h⟩⟩).2 : ℕ) < P.labels then
          ⟨_, h'⟩
        else dflt
      else dflt
  | none => dflt

include wl hreaders₀ hr untyped hcount slot0 vals Pe in
/-- **The proposed values are printed at the legs read backwards** (Lemma 14.47; Lemma 14.37): at every tuple
in range, the value proposed at the leg `k` is the slot of the start variable moved along a chain of letters of `D⁺`
to the letter of the leg. -/
theorem printsLegs_pvClosed (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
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
    (hwalk : ∀ k < (Record.bwdLegs Cat K r).length, (Record.bwdLegWalk Cat K r k).isSome) :
    PrintsLegs Cat K r TL (act := act) code (pvClosed Cat K r TL hτ code a₀ dflt) := by
  intro z hz k hk
  obtain ⟨s, x₀, i, h0, hc, hval⟩ := printsLegs_pvLegs Cat wl K r TL hτ code tl hreaders₀ hr loT untyped hcount slot0
    vals Pe dflt htr hcov hn0 htyp hpass hσ hdualL hds hspec hmate hdual hpos hsd hlo a₀ ps hps hpsl hwalk z hz k hk
  obtain ⟨yv, h, hyv, hslot⟩ := pvOracle_slot Cat wl K r TL hτ code tl hreaders₀ hr loT untyped hcount slot0
    (fun _ => varMarks (CExpr.varKinds (Record.plusD Cat K r)).length) vals
    (nWord (Record.plusD Cat K r) + (Record.bwdLegs Cat K r).length + 1) (legLeaf Cat K r TL hτ code)
    (fun z => kappaOf TL P.X.letterOf
      (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r))
      (fun h => (pairValue hτ.act hτ.mul (leafBase (nWord (Record.plusD Cat K r) + (Record.bwdLegs Cat K r).length + 1))
        (legLeaf Cat K r TL hτ code z) h).right) (Record.plusP0L Cat wl K r ++ Pe))
    Pe (legTurns Cat wl K r) (legLifts Cat K r TL) (fun k => nWord (Record.plusD Cat K r) + k) dflt htr hcov hn0 htyp hpass hσ hdualL hds hspec hmate hdual hpos hsd hlo a₀ ps hps hpsl
    (fun z k hk => varMarks_bwdLegLab Cat K r (hwalk k hk)) (fun z => by simp [legLeaf])
    (fun k => nWord (Record.plusD Cat K r) + k + 1) (fun k hk => by omega) (fun z k hk => legLeaf_mem Cat K r TL hτ code z hk)
    (fun z => typesNode_kappaOf TL P.X.letterOf _ _ _) (fun k hk => legTurns_lookup Cat wl K r hk)
    (fun k hk a' ha' => by
      rw [legLifts_getD Cat K r TL hk]
      exact legLift_types Cat K r TL hσ hdualL hds loT tl hlo hk a' ha') hwalk z hz k hk
  refine ⟨s, x₀, i, h0, hc, ?_⟩
  rw [← hval]
  unfold pvLegs pvClosed legStartLetter
  rw [hyv]
  simp only [dif_pos h]
  rw [dif_pos (by rw [← hslot]; exact Fin.isLt _)]
  exact hslot.symm

end Kit

end SymPlGH.Paper.Section14Record
