module

public import SymPlGH.Paper.Section14RecordPlusEntryLegNames
public import SymPlGH.Paper.Section14RecordPlusRunsChainNormStarts

/-!
# The start of the run of a leg read backwards is found (Section 14.10, Lemma 14.46; Lemma 14.37)

A leg read backwards carries the identity in `D⁺`: it is neither an output read forwards (whose leg selects its label)
nor a start (a target leg read backwards does not leave its local tensor). So its letter is a letter of `D⁺`, no
letter of a selection and no occurrence letter of a letter node (its leaf in the expansion with markers is a marker,
which is no plain leaf). When its run has an auxiliary end, the search for its letter succeeds, and so does the
normalisation of the start found (`Record.bwdLegWalk_isSome`), as for the leaves of their own of the bends on literal
ports (`Record.extraSteps_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **A marker is a crossing of a dualized port with itself** at its leaf. -/
theorem mem_markers_crossing {n : ℕ} {S : CouponSignature n} {c : CExpr S} {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers c) :
    (e.1, CExpr.table e.2.1 e.2.2 e.2.2) ∈ leavesFrom c 0 ∧ e.2.2.2 = true := by
  unfold markers at he
  obtain ⟨x, hx, hf⟩ := List.mem_filterMap.mp he
  obtain ⟨o, d⟩ := x
  cases d with
  | table l s t =>
      simp only at hf
      split_ifs at hf with h
      cases hf
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hs, -⟩, rfl⟩ := h
      exact ⟨hx, hs⟩
  | _ => simp at hf

/-- **A target leg read backwards is no output read forwards.** -/
theorem fwdOut_false_of_bwdOut {i j o : ℕ} (h : Record.bwdOut Cat K r i j o = true) :
    Record.fwdOut Cat K r i j o = false := by
  revert h
  unfold Record.bwdOut Record.fwdOut fwdOutLeg
  cases Record.fwdNode r i j <;> cases Record.legWords Cat K r i j <;> simp_all

variable {wl : ℕ → Word}
  (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
  (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
  (hroot : r.rootNode < r.exprs.length)
  (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
  (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r) (hR : Record.Ribbons Cat K r)
  {root : ℕ} (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
  (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)

include hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha in
/-- **The start of the run of a leg read backwards is found** (Lemma 14.37, Lemma 14.46): when
the run of the letter of the leg `k` read backwards has an auxiliary end, the search for its letter and the
normalisation of the start found succeed. -/
theorem Record.bwdLegWalk_isSome {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length)
    (haux : ∃ a, Record.AuxEnd Cat K r a ∧
      RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Record.bwdLegLetter Cat K r k) a) :
    (Record.bwdLegWalk Cat K r k).isSome := by
  set e := (Record.bwdLegs Cat K r)[k] with he_def
  have hem := List.mem_filter.mp (List.getElem_mem hk : e ∈ Record.bwdLegs Cat K r)
  obtain ⟨hlt, hs2⟩ := mem_markers_crossing hem.1
  have hxe : Record.bwdLegLetter Cat K r k = (e.1, 0) := by
    simp [Record.bwdLegLetter, List.getElem?_eq_getElem hk, he_def]
  obtain ⟨e', he', h1, h2⟩ := forall₂_mem_left_r1 (leaves_plusD Cat K r htr hcov) hlt
  rcases h2 with ⟨-, hp⟩ | hpair
  · simp [PlainLeaf, hs2] at hp
  obtain ⟨⟨i, j, o', a, haL, hcT, hdD⟩, -, -, -, hlen⟩ := hpair
  simp only [PlusCatalogue.legTag, CExpr.table.injEq] at hcT
  obtain ⟨hcode, hport, -⟩ := hcT
  have hbo : Record.bwdOut Cat K r i j o' = true := by
    have := hem.2
    rw [hcode, legOfCode_legCode] at this
    exact this
  have hfw := fwdOut_false_of_bwdOut hbo
  have hd : e'.2 = .read (P.X.letterOf a) ∨ e'.2 = .identity (Cat.leafAddr r.program a, false) := by
    rw [hdD]
    unfold Record.legD PlusCatalogue.stdLegS PlusCatalogue.stdLeg
    rw [hfw]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have he'm : (e.1, e'.2) ∈ leavesFrom (Record.plusD Cat K r) 0 := by
    have h1' : e.1 = e'.1 := by simpa using h1
    rw [show ((e.1, e'.2) : ℕ × CExpr P.R.signature) = e' from Prod.ext h1' rfl]
    exact he'
  have hw1 : (portWordAt (Record.tws Cat K r) (Cat.leafAddr r.program a, false)).length = 1 := by
    rw [length_portWordAt]
    show ((Cat.plusProgram r.program).word (Cat.leafAddr r.program a)).length = 1
    rw [Cat.word_leafAddr r.program a haL]; rfl
  have hx : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) (e.1, 0) := by
    refine ⟨(e.1, e'.2), he'm, rfl, Or.inl ?_⟩
    rcases hd with hd | hd <;> rw [hd] <;> simp [runSrc, lettersAt, hw1]
  have hnports : ∀ d, (e.1, d) ∈ leavesFrom (Record.plusD Cat K r) 0 → d = e'.2 := fun d hd' => by
    have := leaf_unique_of hd' he'm rfl; simp only [Prod.mk.injEq, true_and] at this; exact this
  have hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom (Record.plusD Cat K r) 0 →
      ((e.1, 0) : ℕ × ℕ) ≠ (o, 0) ∧ ((¬ ∃ k, (((e.1, 0) : ℕ × ℕ).1, CExpr.occ k) ∈
        leavesFrom (Record.plusD Cat K r) 0) ∨
        ∀ φ, ¬ RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 (e.1, 0) (o, 0) φ) := by
    intro o ls hs
    refine ⟨fun h => ?_, Or.inl fun ⟨k', hk'⟩ => ?_⟩
    · simp only [Prod.mk.injEq] at h
      rw [← h.1] at hs
      have := hnports _ hs
      rcases hd with hd | hd <;> rw [hd] at this <;> cases this
    · have := hnports _ hk'
      rcases hd with hd | hd <;> rw [hd] at this <;> cases this
  have hxres : ∀ L B, L < Cat.n0 r.program → Record.isLetterNode Cat K r L = true →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 L B →
      ((e.1, 0) : ℕ × ℕ) ≠ blockLetter (Record.tws Cat K r) L B 0 := by
    intro L B hL _ hB hEq
    have hleaf : B.leaf = e.1 := (congrArg Prod.fst hEq).symm
    have hpl := plain_of_occAt Cat K r htr hcov hL hB _ hlt hleaf.symm
    simp [PlainLeaf, hs2] at hpl
  obtain ⟨a₁, hA, hlink⟩ := haux
  rw [hxe] at hlink
  obtain ⟨⟨x₁, steps⟩, hw⟩ := Option.isSome_iff_exists.mp
    (Record.letterWalk_isSome hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha hx
      ⟨a₁, hA, hlink⟩ hsel hxres)
  obtain ⟨hseed, hchain⟩ := Record.letterWalk_sound hw
  have hlk := Record.startChain_linked htr hcov hLC hR hc hinv hflatT hf ha
    (Record.letterWalk_letterRibbons hw) hchain
  have hcol : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) x₁ = false := by
    rw [Record.colAt_runLinked hinj htr hl hold hwt hcov hroot hwords (Relation.EqvGen.trans _ _ _ hlk hlink)]
    exact colAt_auxEnd htr hcov hinj hA
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (Record.normStart_isSome htr hcov hinj (w := (x₁, steps)) hseed hcol)
  unfold Record.bwdLegWalk
  rw [hxe, hw, Option.bind_some, hb]
  rfl

include hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha in
/-- **The start of the run of an auxiliary leg read backwards is found**: its own marker is an auxiliary end of its
run. -/
theorem Record.bwdLegWalk_isSome_of_aux {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length)
    (haux : Record.markerAux Cat K r (Record.bwdLegs Cat K r)[k] = true) :
    (Record.bwdLegWalk Cat K r k).isSome := by
  refine Record.bwdLegWalk_isSome hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha hk
    ⟨Record.bwdLegLetter Cat K r k, ⟨(Record.bwdLegs Cat K r)[k],
      (List.mem_filter.mp (List.getElem_mem hk : (Record.bwdLegs Cat K r)[k] ∈ Record.bwdLegs Cat K r)).1,
      by simp [Record.bwdLegLetter, List.getElem?_eq_getElem hk], haux⟩, Relation.EqvGen.refl _⟩

end SymPlGH.Paper.Section14Record
