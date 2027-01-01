module

public import SymPlGH.Paper.Section14RecordPlusEntryPublicPlusChains
public import SymPlGH.Paper.Section14RecordPlusRunsFlowStarts
public import SymPlGH.Paper.Section14RecordPlusEntryLegAux
public import SymPlGH.Paper.Section14RecordPlusRunsChainSearch

/-!
# `D⁺` with readers on the added legs against `D⁺` (Section 14.10, Lemma 14.46; Lemma 14.37)

The expansion with markers is built from identities, bends, crossings and the local tensors with their legs, each
with the words that `Record.legWords` names (`Record.plusTagged_blk`). The expansions with other leaves at the legs
agree with it except at the legs (`plusWithG_legRel`), so they are built alike, the leaves of their legs in place of
the markers (`legRel_wrapOcc`). Hence `D⁺` with readers on the added legs agrees with `D⁺` except that some identities
on a leg are readers of its letter (`readSub_plusD_addStarts`), and at every leg read backwards `D⁺` with readers on
the added legs has the reader of the letter of the leg, a letter of the target of a fixed tensor or of a listed
readout (`bwdLeg_read_addStarts`), old when these targets are.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **A marker names its leg and its letter.** -/
theorem legTag_inj {ws : WordProgram} {i j o i' j' o' : ℕ} {a a' : Letter} (ha : a ∈ Cat.letters)
    (h : Cat.legTag ws i j o a = Cat.legTag ws i' j' o' a') : i = i' ∧ j = j' ∧ o = o' ∧ a = a' := by
  unfold PlusCatalogue.legTag at h
  injection h with hc hs _
  injection hs with hl _
  have e := congrArg legOfCode hc
  rw [legOfCode_legCode, legOfCode_legCode] at e
  simp only [Prod.mk.injEq] at e
  have hi : Cat.letters.idxOf a = Cat.letters.idxOf a' := by
    simp only [PlusCatalogue.leafAddr] at hl
    omega
  have hlt : Cat.letters.idxOf a < Cat.letters.length := List.idxOf_lt_length_iff.mpr ha
  have ha' : a' ∈ Cat.letters := List.idxOf_lt_length_iff.mp (hi ▸ hlt)
  exact ⟨e.1, e.2.1, e.2.2, (List.idxOf_inj ha).mp hi⟩

theorem legTag_ne_leaf_plain {ws : WordProgram} {i j o : ℕ} {a : Letter} : ¬ PlainLeaf (Cat.legTag ws i j o a) := by
  simp [PlusCatalogue.legTag, PlainLeaf]

variable {Cat}

theorem legRel_occ {ws : WordProgram} {legX : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    {k : Fin P.R.signature.coupons} {c : CExpr P.R.signature}
    (h : LegRel (LegPair (Cat.legTag ws) legX) (.occ k) c) : c = .occ k := by
  cases h with
  | plain _ => rfl
  | leg hp =>
      obtain ⟨_, _, _, _, e, -⟩ := hp
      simp [PlusCatalogue.legTag] at e

/-- **The legs of a local tensor, other leaves in place of the markers.** -/
theorem legRel_readsAt {ws : WordProgram} {legX : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} (i j : ℕ) :
    ∀ (off : ℕ) (w : Word), (∀ a ∈ w, a ∈ Cat.letters) → ∀ {c : CExpr P.R.signature},
      LegRel (LegPair (Cat.legTag ws) legX) (Cat.readsAt ws (Cat.legTag ws i j) off w) c →
        c = Cat.readsAt ws (legX i j) off w
  | off, [], _, c, h => by
      change LegRel _ (CExpr.identity (Cat.emptyAddr ws, false)) c at h
      cases h with
      | plain _ => rfl
      | leg hp =>
          obtain ⟨_, _, _, _, e, -⟩ := hp
          simp [PlusCatalogue.legTag] at e
  | off, a :: w, hw, c, h => by
      change LegRel _ (CExpr.tensor (Cat.legTag ws i j off a) (Cat.readsAt ws (Cat.legTag ws i j) (off + 1) w)) c at h
      cases h with
      | plain hp => simp [PlainLeaf] at hp
      | leg hp =>
          obtain ⟨_, _, _, _, e, -⟩ := hp
          simp [PlusCatalogue.legTag] at e
      | tensor h1 h2 =>
          rename_i f' g'
          have e2 := legRel_readsAt i j (off + 1) w (fun b hb => hw b (List.mem_cons_of_mem _ hb)) h2
          have e1 : f' = legX i j off a := by
            cases h1 with
            | plain hp => exact absurd hp (legTag_ne_leaf_plain Cat)
            | leg hp =>
                obtain ⟨i', j', o', a', e, rfl⟩ := hp
                obtain ⟨rfl, rfl, rfl, rfl⟩ := legTag_inj Cat (hw a List.mem_cons_self) e
                rfl
          rw [e1, e2]
          rfl

/-- **A local tensor with its legs, other leaves in place of the markers.** -/
theorem legRel_wrapOcc {ws : WordProgram} {legX : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i j : ℕ}
    {k : Fin P.R.signature.coupons} {u v : Word} (hu : ∀ a ∈ u, a ∈ Cat.letters) (hv : ∀ a ∈ v, a ∈ Cat.letters)
    {c : CExpr P.R.signature} (h : LegRel (LegPair (Cat.legTag ws) legX) (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) c) :
    c = Cat.wrapOcc ws (legX i j) k u v := by
  change LegRel _ (CExpr.comp (Cat.readsAt ws (Cat.legTag ws i j) 0 u)
    (CExpr.comp (CExpr.occ k) (Cat.readsAt ws (Cat.legTag ws i j) u.length v))) c at h
  cases h with
  | plain hp => simp [PlainLeaf] at hp
  | leg hp =>
      obtain ⟨_, _, _, _, e, -⟩ := hp
      simp [PlusCatalogue.legTag] at e
  | comp h1 h2 =>
      cases h2 with
      | plain hp => simp [PlainLeaf] at hp
      | leg hp =>
          obtain ⟨_, _, _, _, e, -⟩ := hp
          simp [PlusCatalogue.legTag] at e
      | comp h3 h4 =>
          rw [legRel_readsAt i j 0 u hu h1, legRel_occ h3, legRel_readsAt i j u.length v hv h4]
          rfl

theorem legRel_flowLeaf {ws : WordProgram} {legX : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    {t c : CExpr P.R.signature} (hf : Cat.FlowLeaf ws t) (h : LegRel (LegPair (Cat.legTag ws) legX) t c) : c = t := by
  cases h with
  | plain _ => rfl
  | leg hp =>
      obtain ⟨_, _, _, _, rfl, -⟩ := hp
      simp [PlusCatalogue.legTag, PlusCatalogue.FlowLeaf, PlusCatalogue.GoodTable] at hf
  | comp _ _ => simp [PlusCatalogue.FlowLeaf] at hf
  | tensor _ _ => simp [PlusCatalogue.FlowLeaf] at hf

theorem isLeafC_of_flowLeaf {ws : WordProgram} {t : CExpr P.R.signature} (hf : Cat.FlowLeaf ws t) : IsLeafC t := by
  cases t with
  | comp _ _ => simp [PlusCatalogue.FlowLeaf] at hf
  | tensor _ _ => simp [PlusCatalogue.FlowLeaf] at hf
  | _ => exact ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩

/-- **Two expansions built from the pieces agree except at added readers** when their leaves at every leg of listed
letter do. -/
theorem readSub_of_blk {ws : WordProgram} {Q : ℕ → ℕ → Word → Word → Prop}
    {leg₁ leg₂ : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    (h₁₂ : ∀ i j o a, a ∈ Cat.letters → ReadSub P.X (Cat.plusProgram ws) (leg₁ i j o a) (leg₂ i j o a)) :
    ∀ {t : CExpr P.R.signature}, Blk Cat ws Q t → ∀ {c₁ c₂ : CExpr P.R.signature},
      LegRel (LegPair (Cat.legTag ws) leg₁) t c₁ → LegRel (LegPair (Cat.legTag ws) leg₂) t c₂ →
        ReadSub P.X (Cat.plusProgram ws) c₁ c₂
  | _, .plain hf, _, _, h1, h2 => by
      rw [legRel_flowLeaf hf h1, legRel_flowLeaf hf h2]
      exact .same (isLeafC_of_flowLeaf hf)
  | _, .occ (i := i) (j := j) (k := k) (u := u) (v := v) _ hu hv, _, _, h1, h2 => by
      rw [legRel_wrapOcc hu hv h1, legRel_wrapOcc hu hv h2]
      have hr : ∀ (off : ℕ) (w : Word), (∀ a ∈ w, a ∈ Cat.letters) →
          ReadSub P.X (Cat.plusProgram ws) (Cat.readsAt ws (leg₁ i j) off w) (Cat.readsAt ws (leg₂ i j) off w) := by
        intro off w
        induction w generalizing off with
        | nil => intro _; exact .same ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        | cons a w ih =>
            intro hw
            exact .tensor (h₁₂ i j off a (hw a List.mem_cons_self))
              (ih (off + 1) fun b hb => hw b (List.mem_cons_of_mem _ hb))
      exact .comp (hr 0 u hu) (.comp (.same ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩)
        (hr u.length v hv))
  | _, .comp hf hg, _, _, h1, h2 => by
      cases h1 with
      | plain hp => simp [PlainLeaf] at hp
      | leg hp =>
          obtain ⟨_, _, _, _, e, -⟩ := hp
          simp [PlusCatalogue.legTag] at e
      | comp a1 b1 =>
          cases h2 with
          | plain hp => simp [PlainLeaf] at hp
          | leg hp =>
              obtain ⟨_, _, _, _, e, -⟩ := hp
              simp [PlusCatalogue.legTag] at e
          | comp a2 b2 => exact .comp (readSub_of_blk h₁₂ hf a1 a2) (readSub_of_blk h₁₂ hg b1 b2)
  | _, .tensor hf hg, _, _, h1, h2 => by
      cases h1 with
      | plain hp => simp [PlainLeaf] at hp
      | leg hp =>
          obtain ⟨_, _, _, _, e, -⟩ := hp
          simp [PlusCatalogue.legTag] at e
      | tensor a1 b1 =>
          cases h2 with
          | plain hp => simp [PlainLeaf] at hp
          | leg hp =>
              obtain ⟨_, _, _, _, e, -⟩ := hp
              simp [PlusCatalogue.legTag] at e
          | tensor a2 b2 => exact .tensor (readSub_of_blk h₁₂ hf a1 a2) (readSub_of_blk h₁₂ hg b1 b2)

variable (Cat)

/-- **More readers on the legs**: at a leg of a listed letter, the standard legs with fewer starts agree with those
with more except that an identity may be the reader of the letter of the leg. -/
theorem readSub_stdLegS (ws : WordProgram) (sel s₁ s₂ : ℕ → ℕ → ℕ → Bool)
    (hs : ∀ i j o, s₁ i j o = true → s₂ i j o = true) (i j o : ℕ) (a : Letter) (ha : a ∈ Cat.letters) :
    ReadSub P.X (Cat.plusProgram ws) (Cat.stdLegS ws sel s₁ i j o a) (Cat.stdLegS ws sel s₂ i j o a) := by
  have hleaf : ∀ c : CExpr P.R.signature, (∀ f g, c ≠ .comp f g) → (∀ f g, c ≠ .tensor f g) →
      ReadSub P.X (Cat.plusProgram ws) c c := fun c h1 h2 => .same ⟨h1, h2⟩
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  by_cases h0 : sel i j o = true
  · rw [if_pos h0, if_pos h0]
    exact hleaf _ (fun _ _ e => by cases e) (fun _ _ e => by cases e)
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : s₁ i j o = true
    · rw [if_pos h1, if_pos (hs i j o h1)]
      exact hleaf _ (fun _ _ e => by cases e) (fun _ _ e => by cases e)
    · rw [if_neg h1]
      by_cases h2 : s₂ i j o = true
      · rw [if_pos h2]
        refine .added ?_
        simp [portWordAt, Cat.word_leafAddr ws a ha]
      · rw [if_neg h2]
        exact hleaf _ (fun _ _ e => by cases e) (fun _ _ e => by cases e)

variable (K : RecordKit) (r : Record)

/-- **`D⁺` with readers on the added legs agrees with `D⁺` except at added readers** (Section 14.10,
Lemma 14.46): an identity on a leg read backwards of `D⁺` is the reader of the letter of the leg. -/
theorem readSub_plusD_addStarts (htr : Cat.TransColour) (hcov : r.Covered Cat K) :
    ReadSub P.X (Cat.plusProgram r.program) (Record.plusD Cat K r)
      (Record.plusWith Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2 :=
  readSub_of_blk (fun i j o a ha => readSub_stdLegS Cat r.program _ _ _
      (fun i j o h => by simp [Record.addStarts, h]) i j o a ha)
    (Record.plusTagged_blk htr r hcov)
    (plusWithG_legRel Cat (leg₁ := Cat.legTag r.program)
      (leg₂ := Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K r)
    (plusWithG_legRel Cat (leg₁ := Cat.legTag r.program)
      (leg₂ := Cat.stdLegS r.program (Record.fwdOut Cat K r)
        (Record.addStarts Cat K r (Record.runStarts Cat K r))) K r)

/-- **The reader at a leg read backwards** (Section 14.10, Lemma 14.46): at the leaf of the
marker of the leg `k` read backwards, `D⁺` with readers on the added legs has the reader of a letter of the target of
a fixed tensor or of a listed readout, an old letter when the strings of the nodes and of the wires of the readouts
are words of old letters. -/
theorem bwdLeg_read_addStarts (starts : ℕ → ℕ → ℕ → Bool) (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (hold : Cat.OldWords r.program) (hwire : ∀ s k, ∀ a ∈ Cat.wl (Cat.readoutWire s k), a.1 ∈ Cat.oldNames)
    {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length) :
    ∃ a : Letter, a.1 ∈ Cat.oldNames ∧
      ((Record.bwdLegs Cat K r)[k].1, CExpr.read (P.X.letterOf a)) ∈
        leavesFrom (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 0 := by
  have hmem := List.mem_filter.mp (List.getElem_mem hk : (Record.bwdLegs Cat K r)[k] ∈ Record.bwdLegs Cat K r)
  set e := (Record.bwdLegs Cat K r)[k]
  obtain ⟨i, j, off, a, u, v, hQ, hl, ha, hle, hcode⟩ := tagged_marker htr hcov hmem.1
  have hb : Record.bwdOut Cat K r i j off = true := by
    have := hmem.2
    rw [hcode, legOfCode_legCode] at this
    exact this
  obtain ⟨u', v', hQ', hu, hov, hv⟩ := Record.bwdOut_target hold hwire hb
  rw [hQ] at hQ'
  simp only [Option.some.injEq, Prod.mk.injEq] at hQ'
  obtain ⟨rfl, rfl⟩ := hQ'
  have hav : a ∈ v := by
    rw [List.getElem?_append_right hu] at ha
    exact List.mem_of_getElem? ha
  have hal : a ∈ Cat.letters := hl a (List.mem_append_right u hav)
  refine ⟨a, hv a hav, ?_⟩
  have hrel := plusWithG_legRel Cat (leg₁ := Cat.legTag r.program)
    (leg₂ := Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K r
  have hR : ∀ c d, LegPair (Cat.legTag r.program)
      (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) c d → IsLeaf c ∧ IsLeaf d := by
    rintro c d ⟨i, j, o, a, rfl, rfl⟩
    refine ⟨trivial, ?_⟩
    unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
    split_ifs <;> trivial
  obtain ⟨e', he', h1, h2⟩ := rs_forall₂_mem ((LegRel.leaves hR hrel 0).2) _ hle
  rcases h2 with ⟨-, hp⟩ | ⟨i', j', o', a', e1, e2⟩
  · exact absurd hp (legTag_ne_leaf_plain Cat)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := legTag_inj Cat hal e1
    have hf := fwdOut_false_of_bwdOut hb
    have hs : Record.addStarts Cat K r starts i j off = true := by simp [Record.addStarts, hb]
    have hread : e'.2 = CExpr.read (P.X.letterOf a) := by
      rw [e2]
      unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
      rw [hf, hs]
      rfl
    have : e' = (e.1, CExpr.read (P.X.letterOf a)) := Prod.ext h1.symm hread
    rw [← this]
    exact he'

/-- A reader leaf carries a text variable at the letter of its output. -/
theorem exists_varLetters_read {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S) (vb o : ℕ) {p : ℕ} {b : Fin n}, (p, CExpr.read b) ∈ leavesFrom c o →
      ∃ j, ((p, 1), j) ∈ varLetters c vb o
  | .comp f g, vb, o, p, b, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨j, hj⟩ := exists_varLetters_read f vb o h
        exact ⟨j, by simp only [varLetters, List.mem_append]; exact Or.inl hj⟩
      · obtain ⟨j, hj⟩ := exists_varLetters_read g (vb + nVars f) (o + leafCount f) h
        exact ⟨j, by simp only [varLetters, List.mem_append]; exact Or.inr hj⟩
  | .tensor f g, vb, o, p, b, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨j, hj⟩ := exists_varLetters_read f vb o h
        exact ⟨j, by simp only [varLetters, List.mem_append]; exact Or.inl hj⟩
      · obtain ⟨j, hj⟩ := exists_varLetters_read g (vb + nVars f) (o + leafCount f) h
        exact ⟨j, by simp only [varLetters, List.mem_append]; exact Or.inr hj⟩
  | .read a, vb, o, p, b, h => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨vb, by simp [varLetters]⟩
  | .occ _, _, _, _, _, h => by simp [leavesFrom] at h
  | .select _, _, _, _, _, h => by simp [leavesFrom] at h
  | .identity _, _, _, _, _, h => by simp [leavesFrom] at h
  | .cup _, _, _, _, _, h => by simp [leavesFrom] at h
  | .cap _, _, _, _, _, h => by simp [leavesFrom] at h
  | .table _ _ _, _, _, _, _, h => by simp [leavesFrom] at h

end SymPlGH.Paper.Section14Record
