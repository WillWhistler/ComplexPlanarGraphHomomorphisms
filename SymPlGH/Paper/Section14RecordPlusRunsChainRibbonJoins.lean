module

public import SymPlGH.Paper.Section14RecordPlusRunsChainTransferBack
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansPasses

@[expose] public section

attribute [local simp] Function.swap

/-!
# The ribbon of a letter node in `D⁺` (Section 14.10, Lemmas 14.40 and 14.47; Lemma 14.23)

The ribbon of a flattened letter node `ℓ` is the path of its occurrences (`chainPath` of its chain); consecutive
occurrences are joined in `D⁺` (`ribbonJoinD`): at a composite at the same place of the target of its first arm and
of the source of its second, or through a crossing. A composite joins letters of two different leaves
(`compPairs_fst_lt`); a crossing on a ribbon passes its letter (`crossStep_passes`). So a cut start is no inner
letter of a ribbon (`cutStart_not_inner`): of its two neighbours one is the letter of the source that the cut
continues, inside its own leaf and not passed. A port of a leaf letter of the catalogue holds no occurrence of a node
of the flattened prefix (`portOccs_leafAddr`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

theorem subOcc_letter {Q P c : ℕ} {o : Bool} (h : ws.getD P .empty = .letter c o) (f : ℕ) :
    subOcc ws Q (f + 1) P = if P = Q then [(0, false)] else [] := by
  simp only [subOcc, h, List.append_nil]

/-- **A composite joins letters of two different leaves**, the first before the second. -/
theorem compPairs_fst_lt : ∀ (c : CExpr S) (o : ℕ) {T Sr : List (ℕ × ℕ)}, (T, Sr) ∈ compPairs ws c o →
    ∀ {k : ℕ} {x y : ℕ × ℕ}, T[k]? = some x → Sr[k]? = some y → x.1 < y.1
  | .comp f g, o, T, Sr, h, k, x, y, hx, hy => by
      simp only [compPairs, List.mem_cons, List.mem_append, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h | h
      · have h1 := tgt_range ws f o x (List.mem_of_getElem? hx)
        have h2 := src_range ws g _ y (List.mem_of_getElem? hy)
        omega
      · exact compPairs_fst_lt f o h hx hy
      · exact compPairs_fst_lt g _ h hx hy
  | .tensor f g, o, T, Sr, h, k, x, y, hx, hy => by
      simp only [compPairs, List.mem_append] at h
      rcases h with h | h
      · exact compPairs_fst_lt f o h hx hy
      · exact compPairs_fst_lt g _ h hx hy
  | .occ _, _, _, _, h, _, _, _, _, _ | .read _, _, _, _, h, _, _, _, _, _ | .table _ _ _, _, _, _, h, _, _, _, _, _
  | .identity _, _, _, _, h, _, _, _, _, _ | .cup _, _, _, _, h, _, _, _, _, _ | .cap _, _, _, _, h, _, _, _, _, _
  | .select _, _, _, _, h, _, _, _, _, _ => by simp [compPairs] at h

end Generic

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **A port of a leaf letter of the catalogue holds no occurrence of a node of the flattened prefix.** -/
theorem portOccs_leafAddr {L : ℕ} (hL : L < Cat.n0 r.program) {a : Letter} (ha : a ∈ Cat.letters) (b : Bool) :
    portOccs (Record.tws Cat K r) L (Cat.leafAddr r.program a, b) = [] := by
  have hg : (Record.tws Cat K r).getD (Cat.leafAddr r.program a) .empty = .letter a.1 a.2 := by
    show (Cat.plusProgram r.program).getD (Cat.leafAddr r.program a) .empty = .letter a.1 a.2
    rw [List.getD_eq_getElem?_getD, Cat.getElem?_leafAddr r.program a ha]; rfl
  unfold portOccs
  simp only
  rw [subOcc_letter _ hg, if_neg (by unfold PlusCatalogue.leafAddr; omega)]
  rfl

/-- **A step of a chain of letters of `D⁺` joins its letters.** -/
theorem stepJoins_adjD {st : FlowStep} {a b : ℕ × ℕ}
    (hs : StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) st a b) :
    JoinAdjD Cat K r a b := by
  cases st with
  | band i k =>
      obtain ⟨T, Sr, hi, ha, hb⟩ := hs
      obtain ⟨φ, h⟩ := runJoins_of_compPairs _ _ 0 (List.mem_of_getElem? hi) ha hb
      exact ⟨φ, Or.inl h⟩
  | cross o j =>
      obtain ⟨l, s, t, he, hj, -, rfl, rfl⟩ := hs
      exact ⟨false, Or.inr (runJoins_of_leaf _ _ 0 he ⟨j, hj, rfl, rfl, rfl⟩)⟩
  | read o =>
      obtain ⟨⟨a, ha | ha⟩, rfl, rfl⟩ := hs
      · exact ⟨false, Or.inl (runJoins_of_mem_leaf _ _ 0 ha ⟨rfl, rfl, rfl⟩)⟩
      · exact ⟨false, Or.inl (runJoins_of_mem_leaf _ _ 0 (freeSelects_sub _ 0 _ ha) ⟨0, by simp, rfl, rfl, rfl⟩)⟩

variable (htr : Cat.TransColour) (hcov : r.Covered Cat K)
include htr hcov

/-- **Consecutive occurrences of a ribbon are joined in `D⁺`.** -/
theorem ribbonJoinD {X : ℕ} (hX : X < Cat.n0 r.program) (hL : 0 < Record.flen Cat K r X) {B B' : OccBlock}
    (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B)
    (hB' : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B')
    (h : ChainStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B B') :
    JoinAdjD Cat K r (blockLetter (Record.tws Cat K r) X B 0) (blockLetter (Record.tws Cat K r) X B' 0) := by
  rcases h with ⟨l, s, t, hl, -, -, -, hj⟩ | ⟨T, Sr, hT, hk⟩
  · have hD := table_plusD Cat K r htr hcov hX hB hl
    exact ⟨false, Or.inr (runJoins_of_leaf _ _ 0 hD (hj 0 hL))⟩
  · obtain ⟨i, hi, hTi⟩ := List.getElem_of_mem hT
    obtain ⟨k, hx, hy⟩ := hk 0 hL
    have hband : BandStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X i k B B' :=
      ⟨T, Sr, by rw [List.getElem?_eq_getElem hi, hTi], hx, hy, hk⟩
    obtain ⟨T', Sr', hi', hx', hy', -⟩ := bandStep_plusD Cat K r htr hcov hX hB hB' hband
    obtain ⟨φ, h⟩ := runJoins_of_compPairs _ _ 0 (List.mem_of_getElem? hi') hx' hy'
    exact ⟨φ, Or.inl h⟩

/-- **A cut start is no inner letter of a ribbon**: a cut start that is an occurrence letter of a flattened node of
length one, joined to two distinct letters of the ribbon of the node, is impossible. -/
theorem cutStart_not_inner {X : ℕ} (hX : X < Cat.n0 r.program) (hL : Record.flen Cat K r X = 1)
    {B B₁ B₂ : OccBlock} (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B)
    (hB₁ : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B₁)
    (hB₂ : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B₂)
    (h₁ : ChainStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B B₁ ∨
      ChainStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B₁ B)
    (h₂ : ChainStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B B₂ ∨
      ChainStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B₂ B)
    (hne : B₁ ≠ B₂) (hcut : CutStartAt Cat r (Record.plusD Cat K r) (blockLetter (Record.tws Cat K r) X B 0)) :
    False := by
  have hL' : 0 < Record.flen Cat K r X := by omega
  obtain ⟨o, l, s, t, hct, hs2, hz⟩ := hcut
  obtain ⟨Y, A, B0, hsY, htY, hcont, -⟩ := goodTable_cutShape (table_plusD_good htr hcov hct)
  have hm : (portWordAt (Record.tws Cat K r) s).length = Y.length + 1 := by
    show (portWordAt (Cat.plusProgram r.program) s).length = Y.length + 1
    rw [hsY]; simp
  have ht : (portWordAt (Record.tws Cat K r) t).length = Y.length + 1 := by
    show (portWordAt (Cat.plusProgram r.program) t).length = Y.length + 1
    rw [htY]; simp
  have hc : ∀ j, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j =
      (j + Y.length) % (Y.length + 1) := fun j => by rw [hm]; exact hcont j
  set z := blockLetter (Record.tws Cat K r) X B 0 with hzdef
  set u := (o, (portWordAt (Record.tws Cat K r) s).length - 1) with hudef
  -- the neighbours of `z` in `D⁺`: the continued source letter `u` and at most one more
  have hzu : JoinAdjD Cat K r z u := by
    refine ⟨false, Or.inl ?_⟩
    rw [hz]
    refine runJoins_of_mem_leaf _ _ 0 hct ⟨0, by rw [ht]; omega, by simp; rfl, ?_, rfl⟩
    rw [hudef, hc, hm]; simp
  have hj₁ := ribbonJoinD htr hcov hX hL' (B := B) (B' := B₁) hB hB₁
  have hj₂ := ribbonJoinD htr hcov hX hL' (B := B) (B' := B₂) hB hB₂
  have adj : ∀ B', OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' →
      (ChainStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B B' ∨
        ChainStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' B) →
      JoinAdjD Cat K r z (blockLetter (Record.tws Cat K r) X B' 0) := by
    intro B' hB' h
    rcases h with h | h
    · exact ribbonJoinD htr hcov hX hL' hB hB' h
    · obtain ⟨φ, h'⟩ := ribbonJoinD htr hcov hX hL' hB' hB h
      exact ⟨φ, h'.symm⟩
  have a₁ := adj B₁ hB₁ h₁
  have a₂ := adj B₂ hB₂ h₂
  have hne' : blockLetter (Record.tws Cat K r) X B₁ 0 ≠ blockLetter (Record.tws Cat K r) X B₂ 0 := fun h =>
    hne (blockLetter_zero_inj hL' hB₁ hB₂ h)
  -- one of the two ribbon neighbours is `u`
  have hu : blockLetter (Record.tws Cat K r) X B₁ 0 = u ∨ blockLetter (Record.tws Cat K r) X B₂ 0 = u := by
    rcases joinAdjD_deg htr hcov z _ _ u a₁ a₂ hzu with h | h | h
    · exact absurd h hne'
    · exact Or.inl h
    · exact Or.inr h
  -- the step between `B` and that neighbour is no step of a ribbon
  have key : ∀ B', OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' →
      (ChainStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B B' ∨
        ChainStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' B) →
      blockLetter (Record.tws Cat K r) X B' 0 = u → False := by
    intro B' hB' hst hb'
    have hzo : z.1 = o := by rw [hz]
    have huo : (blockLetter (Record.tws Cat K r) X B' 0).1 = o := by rw [hb']
    -- the table at the leaf `o`, in the expansion with markers
    have htab : ∀ {l' : ℕ} {s' t' : ℕ × Bool}, (o, CExpr.table l' s' t') ∈ leavesFrom (Record.plusTagged Cat K r).2 0 →
        l = l' ∧ s = s' ∧ t = t' := by
      intro l' s' t' hl'
      have := leaf_unique_of hl' (table_plusD_tagged htr hcov hct).1 rfl
      simp only [Prod.mk.injEq, CExpr.table.injEq, true_and] at this
      exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
    have hzl : z = (o, (portWordAt (Record.tws Cat K r) s).length) := hz
    have hlt : ∀ j, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j <
        (portWordAt (Record.tws Cat K r) s).length := fun j => by rw [hc, hm]; exact Nat.mod_lt _ (by omega)
    rcases hst with (⟨l', s', t', hl', h1, h2, h3, hj⟩ | ⟨T, Sr, hT, hk⟩) | (⟨l', s', t', hl', h1, h2, h3, hj⟩ |
      ⟨T, Sr, hT, hk⟩)
    · -- a crossing from `B` at the source port: `z` would be a letter of the source
      have hBo : B.leaf = o := by
        have : z.1 = B.leaf := rfl
        rw [← this, hzo]
      rw [hBo] at hl'
      obtain ⟨rfl, rfl, rfl⟩ := htab hl'
      obtain ⟨j, -, -, h2', -⟩ := hj 0 hL'
      have e : z = (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j) := by
        rw [hzdef, h2', hBo]
      rw [hzl] at e
      simp only [Prod.mk.injEq, true_and] at e
      have := hlt j
      omega
    · obtain ⟨k, hx, hy⟩ := hk 0 hL'
      have := compPairs_fst_lt (Record.tws Cat K r) _ 0 hT hx hy
      have e1 : (blockLetter (Record.tws Cat K r) X B 0).1 = o := hzo
      omega
    · -- a crossing into `B` at the target port: it does not pass the first letter of the target
      have hBo : B'.leaf = o := huo
      rw [hBo] at hl'
      obtain ⟨rfl, rfl, rfl⟩ := htab hl'
      have hcs : CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B' B := by
        refine ⟨l, s, t, hl', hBo, by rw [h1, hBo], h2, h3, fun p hp => ?_⟩
        obtain ⟨j, hj', h1', h2', -⟩ := hj p hp
        exact ⟨j, hj', by rw [h1', hBo], by rw [h2', hBo]⟩
      obtain ⟨l'', s'', t'', hl'', hall⟩ := crossStep_passes Cat K htr r hcov hX hB' hB hcs
      obtain ⟨rfl, rfl, rfl⟩ := htab hl''
      obtain ⟨j, -, hpass, hzj, -⟩ := hall 0 hL'
      have e : z = (o, (portWordAt (Record.tws Cat K r) s).length + j) := hzj
      rw [hzl] at e
      simp only [Prod.mk.injEq, true_and] at e
      exact absurd hpass.1 (by omega)
    · obtain ⟨k, hx, hy⟩ := hk 0 hL'
      have := compPairs_fst_lt (Record.tws Cat K r) _ 0 hT hx hy
      have e1 : (blockLetter (Record.tws Cat K r) X B 0).1 = o := hzo
      omega
  rcases hu with h | h
  · exact key B₁ hB₁ h₁ h
  · exact key B₂ hB₂ h₂ h

end SymPlGH.Paper.Section14Record
