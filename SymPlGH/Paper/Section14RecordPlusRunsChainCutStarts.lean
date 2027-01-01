module

public import SymPlGH.Paper.Section14RecordPlusRunsChainColourBit
public import SymPlGH.Paper.Section14RecordPlusRunsChainSeedFacts

/-!
# Every auxiliary run meets a start in its cut component (Lemma 14.40; Section 14.10, Lemma 14.47)

A run of the expansion stops where a map takes up or delivers its displacement wire: the continuation of the last
letter of the source of a crossing or a transport of the expansion into the first letter of its target is cut
(`CutPair`). The **good joins** are the joins that are not cut (`Record.GoodAdj`, in either orientation). The first
letter of the target of a cut table is a **cut start** (`CutStartAt`).

For the weight `auxOrientW = orientW - colourOrientW` (`0` at the colour letters, `±1` at the auxiliary ones), the
balance of the runs cut at the through currents (`flow_balance_cut`) over the good component of a letter of an
auxiliary run sums to `0`, and some value there is not `0`: the colour bit is constant along the run
(`Record.colAt_runLinked`), so either a cut endpoint of the component carries an auxiliary letter, or no join out of
the component is cut and the component holds an auxiliary end of the run. So some value is positive (`endSum_pos`): a
marker of a leg at which the wire leaves its local tensor, which starts the run, or the first letter of the target of a
transport of an auxiliary current (`Record.goodStart_exists`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-! ## The weight of the auxiliary letters -/

section Weight

variable (Cat) in
/-- **The orientation of the auxiliary letters**: `0` at a colour letter, the orientation otherwise. -/
def auxOrientW (ℓ : Fin P.R.letters) : ℤ := orientW Cat ℓ - colourOrientW Cat ℓ

theorem auxOrientW_eq (ℓ : Fin P.R.letters) : auxOrientW Cat ℓ = orientW Cat ℓ * (1 - colourW Cat ℓ) := by
  unfold auxOrientW colourOrientW; ring

theorem orientW_cases (ℓ : Fin P.R.letters) : orientW Cat ℓ = -1 ∨ orientW Cat ℓ = 1 := by
  unfold orientW; split_ifs <;> simp

theorem colourW_cases (ℓ : Fin P.R.letters) : colourW Cat ℓ = 0 ∨ colourW Cat ℓ = 1 := by
  unfold colourW; split_ifs <;> simp

/-- **An auxiliary letter weighs `±1`.** -/
theorem auxOrientW_ne_zero {ℓ : Fin P.R.letters} (h : colF Cat ℓ = false) : auxOrientW Cat ℓ ≠ 0 := by
  have h0 : colourW Cat ℓ = 0 := by
    unfold colF at h
    rcases colourW_cases (Cat := Cat) ℓ with h' | h'
    · exact h'
    · simp [h'] at h
  rw [auxOrientW_eq, h0]
  rcases orientW_cases (Cat := Cat) ℓ with h' | h' <;> rw [h'] <;> norm_num

theorem auxOrientW_nonneg (hinj : Cat.LettersApart) {a : Letter} (ha : a ∈ Cat.letters) (h2 : a.2 = false) :
    0 ≤ auxOrientW Cat (P.X.letterOf a) := by
  rw [auxOrientW_eq, orientW_letter hinj ha, h2]
  rcases colourW_cases (Cat := Cat) (P.X.letterOf a) with h' | h' <;> rw [h'] <;> norm_num

theorem auxOrientW_colour (hinj : Cat.LettersApart) {a : Letter} (ha : a ∈ Cat.letters)
    (hc : Cat.isColour a = true) : auxOrientW Cat (P.X.letterOf a) = 0 := by
  rw [auxOrientW_eq, colourW_letter hinj ha, if_pos hc]; ring

theorem weightOK_auxOrient (hinj : Cat.LettersApart) : WeightOK Cat (auxOrientW Cat) :=
  weightOK_sub (weightOK_orient hinj) (weightOK_colourOrient hinj)

theorem markerVal_sub (w₁ w₂ : Fin P.R.letters → ℤ) (l : ℕ) :
    markerVal Cat K r (fun ℓ => w₁ ℓ - w₂ ℓ) l = markerVal Cat K r w₁ l - markerVal Cat K r w₂ l := by
  unfold markerVal
  split
  · split_ifs <;> ring
  · ring

/-- **The value of a marker for the weight of the auxiliary letters**: its orientation at an auxiliary leg, `0` at a
colour leg. -/
theorem markerVal_auxOrient (hinj : Cat.LettersApart) {i j off : ℕ} {a : Letter} {u v : Word}
    (hQ : Record.legWords Cat K r i j = some (u, v)) (hl : ∀ b ∈ u ++ v, b ∈ Cat.letters)
    (ha : (u ++ v)[off]? = some a) :
    markerVal Cat K r (auxOrientW Cat) (legCode i j off) =
      if Record.legAux Cat K r i j off then (if Record.legLeaving Cat K r i j off then 1 else -1) else 0 := by
  have e := markerVal_sub (Cat := Cat) (K := K) (r := r) (orientW Cat) (colourOrientW Cat) (legCode i j off)
  have e' : markerVal Cat K r (auxOrientW Cat) (legCode i j off) =
      markerVal Cat K r (fun ℓ => orientW Cat ℓ - colourOrientW Cat ℓ) (legCode i j off) := rfl
  rw [e', e, markerVal_orient hinj hQ hl ha, markerVal_colourOrient hinj hQ hl ha]
  split_ifs <;> norm_num

end Weight

/-! ## The colour bits at the legs and at the crossings -/

section Colours

theorem colF_letter (hinj : Cat.LettersApart) {a : Letter} (ha : a ∈ Cat.letters) :
    colF Cat (P.X.letterOf a) = Cat.isColour a := by
  unfold colF
  rw [colourW_letter hinj ha]
  cases Cat.isColour a <;> simp

theorem colAt_of_leaf {L : List (ℕ × CExpr P.R.signature)} (hnd : (L.map Prod.fst).Nodup) {o : ℕ}
    {c : CExpr P.R.signature} (he : (o, c) ∈ L) (j : ℕ) :
    colAt Cat r.program L (o, j) = ((leafLetterF Cat r.program c j).map (colF Cat)).getD false := by
  have hf : L.find? (fun e => e.1 == o) = some (o, c) := by
    cases hf : L.find? (fun e => e.1 == o) with
    | none =>
        have := List.find?_eq_none.mp hf (o, c) he
        simp at this
    | some e' =>
        have h1 := List.mem_of_find?_eq_some hf
        have h2 : e'.1 = o := by simpa using List.find?_some hf
        have := List.inj_on_of_nodup_map hnd h1 he h2
        rw [this]
  unfold colAt
  simp only
  rw [hf]

variable (htr : Cat.TransColour) (hcov : r.Covered Cat K)
include htr hcov

/-- **An auxiliary end carries no colour.** -/
theorem colAt_auxEnd (hinj : Cat.LettersApart) {y : ℕ × ℕ} (hy : Record.AuxEnd Cat K r y) :
    colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) y = false := by
  have hyE : Record.RunEnd Cat K r y := by obtain ⟨e, he, h, -⟩ := hy; exact ⟨e, he, h⟩
  obtain ⟨i, j, off, a, u, v, hQ, hl, ha, hle, h2⟩ := (runEnd_iff htr hcov).mp hyE
  have hA := auxEnd_leg htr hcov hle hy
  have hal : a ∈ Cat.letters := hl a (List.mem_of_getElem? ha)
  have hy' : y = (y.1, 0) := by ext <;> simp [h2]
  rw [hy', colAt_of_leaf (leavesFrom_nodup _ 0) hle 0]
  have hw : portWordAt (Cat.plusProgram r.program) (Cat.leafAddr r.program a, true) = [(a.1, !a.2)] := by
    simp [portWordAt, Cat.word_leafAddr r.program a hal, WordNode.dualWord]
  simp only [leafLetterF, PlusCatalogue.legTag, hw, List.length_singleton, Nat.lt_one_iff, ↓reduceIte,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some]
  rw [colF_flip hinj hal, colF_letter hinj hal]
  unfold Record.legAux Record.legLetter at hA
  rw [hQ] at hA
  simp only [Option.bind_some, ha] at hA
  simpa using hA

omit htr hcov in
/-- **The good tables**: a crossing of a colour letter or a transport of a bank current past a string, `Y A → B Y`. -/
theorem goodTable_cutShape {s t : ℕ × Bool} (hg : Cat.GoodTable r.program s t) :
    ∃ Y A B, portWordAt (Cat.plusProgram r.program) s = Y ++ [A] ∧
      portWordAt (Cat.plusProgram r.program) t = B :: Y ∧
      (∀ j, tableCont (Cat.plusProgram r.program) s (Y.length + 1) j = (j + Y.length) % (Y.length + 1)) ∧
      A ∈ Cat.letters ∧ B ∈ Cat.letters ∧
      ((Cat.isColour A = true ∧ Cat.isColour B = true) ∨ (A.2 = false ∧ B.2 = false)) := by
  obtain ⟨hs2, ht2, q, hq, b, hst⟩ := hg
  obtain ⟨s1, s2⟩ := s
  obtain ⟨t1, t2⟩ := t
  simp only at hs2 ht2
  subst hs2 ht2
  set Y := (Cat.plusProgram r.program).word (Cat.portNode r.program q b) with hY
  rcases hst with ⟨sc, cc, hs1, ht1⟩ | ⟨M, N, hM, hN, hM2, hN2, -, hs1, ht1⟩
  · simp only at hs1 ht1
    subst hs1 ht1
    refine ⟨Y, Cat.colourLetter sc cc, Cat.colourLetter sc cc, ?_, ?_, ?_, Cat.colourLetter_mem sc cc,
      Cat.colourLetter_mem sc cc, Or.inl ⟨?_, ?_⟩⟩
    · simp [portWordAt, Cat.word_catAddr r.program q hq, hY]
    · simp [portWordAt, Cat.word_catAddr r.program q hq, hY]
    · intro j
      simp only [tableCont, Bool.false_eq_true, ite_false]
      rw [PlusCatalogue.node_catAddr r.program q hq b sc cc]
      simp only [Cat.word_leafAddr r.program _ (Cat.colourLetter_mem sc cc), List.length_singleton, ite_true]
      congr 1
    all_goals cases sc <;> cases cc <;> simp [PlusCatalogue.isColour, PlusCatalogue.colourLetter]
  · simp only at hs1 ht1
    subst hs1 ht1
    refine ⟨Y, M, N, ?_, ?_, ?_, hM, hN, Or.inr ⟨hM2, hN2⟩⟩
    · simp [portWordAt, Cat.word_transAddr r.program q hq b M hM, hY]
    · simp [portWordAt, Cat.word_transAddr r.program q hq b N hN, hY]
    · intro j
      simp only [tableCont, Bool.false_eq_true, ite_false]
      rw [PlusCatalogue.node_transAddr r.program q hq b M hM]
      simp only [Cat.word_leafAddr r.program _ hM, List.length_singleton, ite_true]
      congr 1

/-- **A table of the expansion with markers whose source is not dualized is a good table.** -/
theorem tagged_table_good {o l : ℕ} {s t : ℕ × Bool}
    (he : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0) (hs : s.2 = false) :
    Cat.GoodTable r.program s t := by
  rcases tagged_leaf htr hcov he with h | ⟨k, h⟩ | ⟨i, j, off, a, u, v, -, -, -, h⟩
  · exact h
  · cases h
  · simp only [PlusCatalogue.legTag, CExpr.table.injEq] at h
    rw [h.2.1] at hs
    cases hs

end Colours

/-! ## The good joins and the cut starts -/

section Good

variable (Cat K r) in
/-- **A good join** of the expansion with markers: a join that is not cut. -/
def Record.GoodJoin (x y : ℕ × ℕ) : Prop :=
  (∃ φ, RunJoins (Cat.plusProgram r.program) (Record.plusTagged Cat K r).2 0 x y φ) ∧
    ¬ CutPair Cat r (leavesFrom (Record.plusTagged Cat K r).2 0) x y

variable (Cat K r) in
/-- **Two letters next to each other on a cut run**: a good join in either orientation. -/
def Record.GoodAdj (x y : ℕ × ℕ) : Prop := Record.GoodJoin Cat K r x y ∨ Record.GoodJoin Cat K r y x

variable (Cat r) in
/-- **A cut start** of an expression: the first letter of the target of a table whose source is not dualized. -/
def CutStartAt (c : CExpr P.R.signature) (x : ℕ × ℕ) : Prop :=
  ∃ o l s t, (o, CExpr.table l s t) ∈ leavesFrom c 0 ∧ s.2 = false ∧
    x = (o, (portWordAt (Cat.plusProgram r.program) s).length)

theorem cutEntries_mem {wt : Fin P.R.letters → ℤ} {e : ℕ × CExpr P.R.signature} {p : (ℕ × ℕ) × ℤ}
    (hp : p ∈ cutEntries Cat r wt e) :
    ∃ l s t, e.2 = CExpr.table l s t ∧ s.2 = false ∧
      ((p.1 = (e.1, (portWordAt (Cat.plusProgram r.program) s).length - 1) ∧
          p.2 = -wt (P.X.letterOf ((portWordAt (Cat.plusProgram r.program) s).getLastD (0, false)))) ∨
        (p.1 = (e.1, (portWordAt (Cat.plusProgram r.program) s).length) ∧
          p.2 = wt (P.X.letterOf ((portWordAt (Cat.plusProgram r.program) t).headD (0, false))))) := by
  obtain ⟨o, c⟩ := e
  cases c with
  | table l s t =>
      unfold cutEntries at hp
      simp only at hp
      split_ifs at hp with hs
      · refine ⟨l, s, t, rfl, hs, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · simp at hp
  | _ => simp [cutEntries] at hp

variable (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
  (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
  (hroot : r.rootNode < r.exprs.length)
  (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
include hinj htr hl hold hwt hcov hroot hwords

/-- **Every auxiliary run meets a start in its cut component**: from a letter of a run with an auxiliary end, good
joins lead to a marker that starts its run, or to a cut start. -/
theorem Record.goodStart_exists {x : ℕ × ℕ}
    (haux : ∃ a, Record.AuxEnd Cat K r a ∧
      RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x a) :
    ∃ p, (Record.RunStart Cat K r p ∨ CutStartAt Cat r (Record.plusTagged Cat K r).2 p) ∧
      Relation.ReflTransGen (Record.GoodAdj Cat K r) x p := by
  obtain ⟨a, ha, hxa⟩ := haux
  have hB := Record.plusTagged_blk htr r hcov
  have hLeg : LegRel (LegPair (Cat.legTag r.program) (Cat.idLeg r.program)) (Record.plusTagged Cat K r).2
      (Record.plusWithG Cat (Cat.idLeg r.program) K r).2 := plusWithG_legRel Cat K r
  have hleg : ∀ i j o a, a ∈ Cat.letters → CExpr.Typed P.X (Cat.plusProgram r.program) (Cat.idLeg r.program i j o a)
      [P.X.letterOf a] [P.X.letterOf a] := fun i j o a ha =>
    typed_congr (typed_identity _) (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
      (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
  obtain ⟨E, ps, hE⟩ := Record.plusWithG_closes Cat K r (Cat.idLeg r.program) hleg hl hold hwt hcov hroot hwords
  have hTy : CExpr.Typed P.X (Cat.plusProgram r.program) (Record.plusWithG Cat (Cat.idLeg r.program) K r).2 [] [] :=
    ⟨E, ps, hE⟩
  set T := (Record.plusTagged Cat K r).2 with hT
  set L := leavesFrom T 0 with hLdef
  have hnd : (L.map Prod.fst).Nodup := leavesFrom_nodup T 0
  set C : ℕ × ℕ → Prop := fun y => Relation.ReflTransGen (Record.GoodAdj Cat K r) x y with hCdef
  have hC : ∀ x' y' φ, RunJoins (Cat.plusProgram r.program) T 0 x' y' φ → ¬ CutPair Cat r L x' y' →
      (C x' ↔ C y') := fun x' y' φ h hn =>
    ⟨fun h1 => Relation.ReflTransGen.tail h1 (Or.inl ⟨⟨φ, h⟩, hn⟩),
      fun h2 => Relation.ReflTransGen.tail h2 (Or.inr ⟨⟨φ, h⟩, hn⟩)⟩
  obtain ⟨-, -, hbal⟩ := flow_balance_cut (C := C) (wt := auxOrientW Cat) (K := K) (weightOK_auxOrient hinj) hl hnd
    hB hLeg hTy (fun e he => he) hC
  simp only [slotSum_nil_right, sub_self] at hbal
  have hsum : endSum C (tagEnds Cat K r (auxOrientW Cat) T 0 ++ cutEnds Cat r (auxOrientW Cat) T 0) = 0 := by
    rw [endSum_append]; exact hbal.symm
  -- the colour bit on the component
  have hcolA : colAt Cat r.program L a = false := colAt_auxEnd htr hcov hinj ha
  have hcol : ∀ y, C y → colAt Cat r.program L y = false := by
    intro y hy
    have hlink : RunLinked (Record.plusTagged Cat K r).1 T x y := by
      induction hy with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hbc ih =>
          rcases hbc with ⟨⟨φ, hj⟩, -⟩ | ⟨⟨φ, hj⟩, -⟩
          · exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ⟨φ, hj⟩)
          · exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, hj⟩))
    have h1 := Record.colAt_runLinked hinj htr hl hold hwt hcov hroot hwords hlink
    have h2 := Record.colAt_runLinked hinj htr hl hold hwt hcov hroot hwords hxa
    rw [← h1, h2]; exact hcolA
  -- a nonzero value on the component
  have hne : ∃ e ∈ tagEnds Cat K r (auxOrientW Cat) T 0 ++ cutEnds Cat r (auxOrientW Cat) T 0,
      C e.1 ∧ e.2 ≠ 0 := by
    by_cases hcut : ∃ z w, C z ∧ (CutPair Cat r L z w ∨ CutPair Cat r L w z)
    · obtain ⟨z, w, hz, hzw⟩ := hcut
      have hzc := hcol z hz
      have key : ∀ o l s t, (o, CExpr.table l s t) ∈ L → s.2 = false →
          (z = (o, (portWordAt (Cat.plusProgram r.program) s).length) ∨
            z = (o, tableCont (Cat.plusProgram r.program) s (portWordAt (Cat.plusProgram r.program) s).length 0)) →
          ∃ e ∈ cutEnds Cat r (auxOrientW Cat) T 0, C e.1 ∧ e.2 ≠ 0 := by
        intro o l s t hmem hs hz'
        obtain ⟨Y, A, B, hsY, htY, hcont, -, -, -⟩ := goodTable_cutShape (tagged_table_good htr hcov hmem hs)
        have hmemE : ∀ p ∈ cutEntries Cat r (auxOrientW Cat) (o, CExpr.table l s t),
            p ∈ cutEnds Cat r (auxOrientW Cat) T 0 := fun p hp => List.mem_flatMap.mpr ⟨_, hmem, hp⟩
        rcases hz' with rfl | rfl
        · rw [colAt_of_leaf hnd hmem] at hzc
          refine ⟨((o, (portWordAt (Cat.plusProgram r.program) s).length),
            auxOrientW Cat (P.X.letterOf ((portWordAt (Cat.plusProgram r.program) t).headD (0, false)))),
            hmemE _ (by simp [cutEntries, hs]), hz, ?_⟩
          simp only [htY, List.headD_cons]
          apply auxOrientW_ne_zero
          simpa [leafLetterF, htY] using hzc
        · have e0 : tableCont (Cat.plusProgram r.program) s (portWordAt (Cat.plusProgram r.program) s).length 0 =
              (portWordAt (Cat.plusProgram r.program) s).length - 1 := by
            rw [hsY, List.length_append, List.length_singleton, hcont]
            simp [Nat.mod_eq_of_lt]
          rw [e0] at hz hzc
          rw [colAt_of_leaf hnd hmem] at hzc
          refine ⟨((o, (portWordAt (Cat.plusProgram r.program) s).length - 1),
            -auxOrientW Cat (P.X.letterOf ((portWordAt (Cat.plusProgram r.program) s).getLastD (0, false)))),
            hmemE _ (by simp [cutEntries, hs]), hz, ?_⟩
          simp only [hsY, List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_singleton,
            Option.some_or, Option.getD_some, neg_ne_zero]
          apply auxOrientW_ne_zero
          simp only [leafLetterF, hsY, List.length_append, List.length_singleton, Nat.add_sub_cancel,
            Nat.lt_succ_self, ↓reduceIte] at hzc
          simpa using hzc
      rcases hzw with ⟨e, he, l, s, t, he2, hs, hx, -⟩ | ⟨e, he, l, s, t, he2, hs, -, hy⟩
      · obtain ⟨o, c⟩ := e
        simp only at he2 hx; subst he2
        obtain ⟨e', h1, h2⟩ := key o l s t he hs (Or.inl hx)
        exact ⟨e', List.mem_append_right _ h1, h2⟩
      · obtain ⟨o, c⟩ := e
        simp only at he2 hy; subst he2
        obtain ⟨e', h1, h2⟩ := key o l s t he hs (Or.inr hy)
        exact ⟨e', List.mem_append_right _ h1, h2⟩
    · push Not at hcut
      -- the component is closed under every join, so it holds the auxiliary end
      have hclosed : ∀ y z φ, C y → (RunJoins (Cat.plusProgram r.program) T 0 y z φ ∨
          RunJoins (Cat.plusProgram r.program) T 0 z y φ) → C z := by
        intro y z φ hy hj
        rcases hj with hj | hj
        · exact Relation.ReflTransGen.tail hy (Or.inl ⟨⟨φ, hj⟩, (hcut y z hy).1⟩)
        · exact Relation.ReflTransGen.tail hy (Or.inr ⟨⟨φ, hj⟩, (hcut y z hy).2⟩)
      have hCa : C a := by
        have key : ∀ u w, Relation.EqvGen (fun x y => ∃ φ, RunJoins (Cat.plusProgram r.program) T 0 x y φ) u w →
            (C u ↔ C w) := by
          intro u w h
          induction h with
          | rel u w h =>
              obtain ⟨φ, h⟩ := h
              exact ⟨fun hu => hclosed u w φ hu (Or.inl h), fun hw => hclosed w u φ hw (Or.inr h)⟩
          | refl => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
        exact (key x a hxa).mp Relation.ReflTransGen.refl
      have haE : Record.RunEnd Cat K r a := by obtain ⟨e, he, h, -⟩ := ha; exact ⟨e, he, h⟩
      obtain ⟨i, j, off, a', u, v, hQ, hl', ha', hle, h2⟩ := (runEnd_iff htr hcov).mp haE
      have hA := auxEnd_leg htr hcov hle ha
      refine ⟨_, List.mem_append_left _ (ends_of_leaf (auxOrientW Cat) hle h2), hCa, ?_⟩
      rw [markerVal_auxOrient hinj hQ hl' ha', hA]; simp only [↓reduceIte]
      split_ifs <;> norm_num
  obtain ⟨e, he, hCe, hpos⟩ := endSum_pos hsum hne
  refine ⟨e.1, ?_, hCe⟩
  rcases List.mem_append.mp he with he | he
  · -- a marker with a positive value starts its run
    left
    simp only [tagEnds, List.mem_flatMap] at he
    obtain ⟨g, hg, hpg⟩ := he
    rcases endEntries_blk (auxOrientW Cat) (tagged_leaf htr hcov hg) with h | ⟨i, j, off, a', u, v, hQ, hl', ha', h2, h⟩
    · rw [h] at hpg; simp at hpg
    · rw [h, List.mem_singleton] at hpg
      subst hpg
      simp only at hpos
      rw [markerVal_auxOrient hinj hQ hl' ha'] at hpos
      have hgle : (g.1, Cat.legTag r.program i j off a') ∈ leavesFrom T 0 := by
        obtain ⟨g1, g2⟩ := g; simp only at h2; rw [← h2]; exact hg
      refine (runStart_iff htr hcov hgle rfl).mpr ?_
      unfold Record.runStarts
      cases hA : Record.legAux Cat K r i j off <;> cases hLv : Record.legLeaving Cat K r i j off <;>
        simp only [hA, hLv] at hpos <;> norm_num at hpos <;> rfl
  · -- a cut entry with a positive value is a cut start
    right
    simp only [cutEnds, List.mem_flatMap] at he
    obtain ⟨g, hg, hpg⟩ := he
    obtain ⟨l, s, t, hg2, hs, h⟩ := cutEntries_mem hpg
    have hgm : (g.1, CExpr.table l s t) ∈ leavesFrom T 0 := by
      obtain ⟨g1, g2⟩ := g; simp only at hg2; rw [← hg2]; exact hg
    rcases h with ⟨-, hv⟩ | ⟨h1, -⟩
    · exfalso
      obtain ⟨Y, A, B, hsY, -, -, hA, -, hcolr⟩ := goodTable_cutShape (tagged_table_good htr hcov hgm hs)
      rw [hv, hsY] at hpos
      simp only [List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.getD_some] at hpos
      rcases hcolr with ⟨hc, -⟩ | ⟨h2, -⟩
      · rw [auxOrientW_colour hinj hA hc] at hpos; norm_num at hpos
      · have := auxOrientW_nonneg hinj hA h2; omega
    · exact ⟨g.1, l, s, t, hgm, hs, h1⟩

end Good

end SymPlGH.Paper.Section14Record
