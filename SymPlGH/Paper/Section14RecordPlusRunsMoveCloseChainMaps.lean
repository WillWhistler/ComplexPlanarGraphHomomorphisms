module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseOcc

/-!
# The occurrences of the diagram after the closing against the crossing `K₀` (proof of Lemma 14.8)

The occurrences of an old node in the diagram after the closing go to occurrences of the old diagram (`closeBB`): in
an identity of the closing to the occurrence of the old content at the same places, in the pairing to the far side of
`K₀`, every other one to itself. The occurrences of the old diagram go to occurrences of the new one (`closeFB`): the
near and the far side of `K₀` to the occurrences of the pairing at the letters joined to them, every other one to
itself. An occurrence of the new diagram is joined by a step to the image of its image (`chain_fb_bb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## Occurrences and steps in a composite -/

section CompLeft

variable {n : ℕ} {S : CouponSignature n} (W : WordProgram)

theorem occAt_comp_left {f : CExpr S} (g : CExpr S) {Q : ℕ} {B : OccBlock} (h : OccAt W f Q B) :
    OccAt W (.comp f g) Q B := by
  obtain ⟨e, he, h1, h2⟩ := h
  have := (leavesFrom_bound f 0 e he).2
  exact (occAt_comp0 W f g Q B).mpr (Or.inl ⟨by omega, e, he, h1, h2⟩)

theorem chainStep_comp_left {f : CExpr S} (g : CExpr S) {Q : ℕ} {B B' : OccBlock} (h : ChainStep W f Q B B') :
    ChainStep W (.comp f g) Q B B' := by
  rcases h with ⟨l, s, t, hm, h1, h2, h3, hj⟩ | ⟨T, Sr, hm, hk⟩
  · have := (leavesFrom_bound f 0 _ hm).2
    exact Or.inl ⟨l, s, t, (mem_leavesFrom_comp0 f g _).mpr (Or.inl ⟨hm, by simpa using this⟩), h1, h2, h3, hj⟩
  · refine Or.inr ⟨T, Sr, ?_, hk⟩
    simp only [compPairs, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl hm)

/-- **A band at the composite**: an occurrence in the first arm whose letters stand at the places of the target where
the letters of an occurrence in the second arm stand in its source. -/
theorem chainStep_band {f g : CExpr S} {Q : ℕ} {D B : OccBlock}
    (h : ∀ p < (W.word Q).length, ∃ k : ℕ, (tgtL W f 0)[k]? = some (blockLetter W Q D p) ∧
      (srcLs W g (leafCount f))[k]? = some (blockLetter W Q B p)) :
    ChainStep W (.comp f g) Q D B := by
  refine Or.inr ⟨tgtL W f 0, srcLs W g (leafCount f), ?_, h⟩
  simp only [compPairs, List.mem_cons, Nat.zero_add]
  exact Or.inl rfl

end CompLeft

/-! ## The occurrences of the identities of the closing, with their leaves -/

section Regions

variable (Cat) (ws : WordProgram) (x' : CExpr P.R.signature) (A' M : List (ℕ × Bool)) (pk : ℕ) (y : ℕ × Bool)
  {B' : List (ℕ × Bool)}

/-- The leaf of the old content reading the port `A[i]` of the closing. -/
def phiA (i : ℕ) : ℕ :=
  if i < A'.length then leafCount x' + i else leafCount x' + leafCount (Cat.idPorts ws A')

/-- The leaf of the old content reading the port `B[i]` of the closing. -/
def phiB (i : ℕ) : ℕ := leafCount x' + leafCount (Cat.idPorts ws A') + 1 + (M.length + i)

/-- **An occurrence in an identity before the closed letters** is the occurrence of the old content at the leaf
reading the same port, at the same places. -/
theorem block_QA_at {Qn : ℕ} {B : OccBlock}
    (hB : OccAt (Cat.plusProgram ws) (.comp (shX Cat ws x' A' M B' pk) (shQ Cat ws A' B' pk y)) Qn B)
    (hl₁ : leafCount (shX Cat ws x' A' M B' pk) ≤ B.leaf)
    (hl₂ : B.leaf < leafCount (shX Cat ws x' A' M B' pk) + (A' ++ [(pk, false)]).length) :
    OccAt (Cat.plusProgram ws) (shX Cat ws x' A' M B' pk) Qn
        { B with leaf := phiA Cat ws x' A' (B.leaf - leafCount (shX Cat ws x' A' M B' pk)) } ∧
      ∀ p < ((Cat.plusProgram ws).word Qn).length,
      ∃ k, k < Cat.pLen ws (A' ++ [(pk, false)]) ∧
        (tgtL (Cat.plusProgram ws) (shX Cat ws x' A' M B' pk) 0)[k]? = some (blockLetter (Cat.plusProgram ws) Qn
          { B with leaf := phiA Cat ws x' A' (B.leaf - leafCount (shX Cat ws x' A' M B' pk)) } p) ∧
        (srcLs (Cat.plusProgram ws) (shQ Cat ws A' B' pk y) (leafCount (shX Cat ws x' A' M B' pk)))[k]? =
          some (blockLetter (Cat.plusProgram ws) Qn B p) := by
  set lX := leafCount (shX Cat ws x' A' M B' pk)
  set i := B.leaf - lX with hi_def
  have hi : i < (A' ++ [(pk, false)]).length := by omega
  obtain ⟨e, he, h1, bp, hbp, h2, hkd⟩ := hB
  have hmem : (lX + i, (CExpr.identity (A' ++ [(pk, false)])[i] : CExpr P.R.signature)) ∈
      leavesFrom (.comp (shX Cat ws x' A' M B' pk) (shQ Cat ws A' B' pk y)) 0 := by
    rw [leaves_close Cat ws y _ _ _ (by simp)]
    exact List.mem_append_left _ (List.mem_append_right _ (mem_mapIdx_leaf _ _ i hi (CExpr.identity (S := P.R.signature))))
  have he' := leavesFrom_eq_of_fst he hmem (by rw [h1]; omega)
  rw [he'] at hbp
  simp only [leafPorts, List.mem_singleton] at hbp
  subst hbp
  obtain ⟨hD, hk⟩ := occ_transfer (E₁ := shX Cat ws x' A' M B' pk) (Cat.plusProgram ws)
    (leafX_A Cat ws x' A' M B' pk hi |>.imp fun c hc => ⟨hc.1, by rw [hc.2]; simp⟩)
    (s := Cat.pLen ws ((A' ++ [(pk, false)]).take i))
    (fun t ht => (region_A Cat ws x' A' M B' pk y hi ht).2)
    (fun t ht => (region_A Cat ws x' A' M B' pk y hi ht).1)
    (B := B) (by omega) h2.symm hkd
  refine ⟨hD, fun p hp => ?_⟩
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := hk p hp
  exact ⟨k, by have := pLen_take_le Cat ws (A' ++ [(pk, false)]) hi; unfold PlusCatalogue.plen at this; omega, hk3, hk4⟩

/-- **An occurrence in an identity after the closed letters** is the occurrence of the old content at the leaf
reading the same port, at the same places. -/
theorem block_QB_at (hM : Cat.pLen ws M + Cat.plen ws (pk, false) = 2 * Cat.plen ws y) {Qn : ℕ}
    (hQ : 0 < ((Cat.plusProgram ws).word Qn).length) {B : OccBlock}
    (hB : OccAt (Cat.plusProgram ws) (.comp (shX Cat ws x' A' M B' pk) (shQ Cat ws A' B' pk y)) Qn B)
    (hl₁ : leafCount (shX Cat ws x' A' M B' pk) + (A' ++ [(pk, false)]).length + 1 ≤ B.leaf) :
    OccAt (Cat.plusProgram ws) (shX Cat ws x' A' M B' pk) Qn
        { B with leaf := phiB Cat ws x' A' M (B.leaf - (leafCount (shX Cat ws x' A' M B' pk) +
          (A' ++ [(pk, false)]).length + 1)) } ∧
      ∀ p < ((Cat.plusProgram ws).word Qn).length,
      ∃ k, Cat.pLen ws (A' ++ [(pk, false)]) + 2 * Cat.plen ws y ≤ k ∧
        (tgtL (Cat.plusProgram ws) (shX Cat ws x' A' M B' pk) 0)[k]? = some (blockLetter (Cat.plusProgram ws) Qn
          { B with leaf := phiB Cat ws x' A' M (B.leaf - (leafCount (shX Cat ws x' A' M B' pk) +
            (A' ++ [(pk, false)]).length + 1)) } p) ∧
        (srcLs (Cat.plusProgram ws) (shQ Cat ws A' B' pk y) (leafCount (shX Cat ws x' A' M B' pk)))[k]? =
          some (blockLetter (Cat.plusProgram ws) Qn B p) := by
  have hlcA : leafCount (Cat.idPorts ws (A' ++ [(pk, false)])) = (A' ++ [(pk, false)]).length :=
    leafCount_idPorts Cat ws _ (by simp)
  obtain ⟨e, he, h1, bp, hbp, h2, hkd⟩ := hB
  rw [leaves_close Cat ws y _ _ _ (by simp)] at he
  have heB : e ∈ leavesFrom (Cat.idPorts ws B')
      (leafCount (shX Cat ws x' A' M B' pk) + (A' ++ [(pk, false)]).length + 1) := by
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · have := (leavesFrom_bound _ 0 e he).2; omega
      · obtain ⟨j, hj, hje⟩ := List.mem_mapIdx.mp he
        rw [← hje] at h1; simp only at h1; omega
    · rcases List.mem_cons.mp he with he | he
      · rw [he] at h1; simp only at h1; omega
      · exact he
  by_cases hB0 : B' = []
  · subst hB0
    simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_singleton] at heB
    rw [heB] at hbp
    simp only [leafPorts, List.mem_singleton] at hbp
    rw [hbp] at hkd
    have := portOccs_le_length (Cat.plusProgram ws) Qn _ _ hkd
    rw [show (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).length = 0 by
      simp [portWordAt, Cat.word_emptyAddr ws]] at this
    simp only at this; omega
  rw [leavesFrom_idPorts Cat ws B' hB0] at heB
  obtain ⟨i, hi, hie⟩ := List.mem_mapIdx.mp heB
  rw [← hie] at hbp h1
  simp only [leafPorts, List.mem_singleton] at hbp
  simp only at h1
  rw [hbp] at hkd h2
  have hmemB := leafX_B Cat ws x' A' M B' pk hi
  have hi' : B.leaf - (leafCount (shX Cat ws x' A' M B' pk) + (A' ++ [(pk, false)]).length + 1) = i := by omega
  rw [hi']
  obtain ⟨hD, hk⟩ := occ_transfer (E₁ := shX Cat ws x' A' M B' pk) (Cat.plusProgram ws)
    ⟨_, hmemB, by simp [leafPorts]⟩
    (s := Cat.pLen ws (A' ++ [(pk, false)]) + 2 * Cat.plen ws y + Cat.pLen ws (B'.take i))
    (fun t ht => (region_B Cat ws x' A' M B' pk y hM hi ht).2)
    (fun t ht => (region_B Cat ws x' A' M B' pk y hM hi ht).1)
    (B := B) (by rw [hlcA]; omega) h2.symm hkd
  refine ⟨hD, fun p hp => ?_⟩
  obtain ⟨k, hk1, -, hk3, hk4⟩ := hk p hp
  exact ⟨k, by omega, hk3, hk4⟩

end Regions

/-! ## The maps of the occurrences -/

/-- **The occurrence of the old diagram that an occurrence of the new one goes back to**: in the face `f₀`, an
occurrence in the old content (its leaves before `lX`) to itself, one in an identity before the pairing (its leaves
before `lX + nA`) to the leaf `phA` of the old content reading the same port, one in the pairing to the far side of
`K₀`, one in an identity after the pairing to the leaf `phB`; every other occurrence to itself. -/
def closeBB (K₀ f₀ lX nA : ℕ) (phA phB : ℕ → ℕ) : WBlock → WBlock
  | .content f D =>
      if f = f₀ then
        if D.leaf < lX then .content f D
        else if D.leaf < lX + nA then .content f { D with leaf := phA (D.leaf - lX) }
        else if D.leaf = lX + nA then .side K₀ 1 D.off D.rev
        else .content f { D with leaf := phB (D.leaf - (lX + nA + 1)) }
      else .content f D
  | .side κ c off rev => .side κ c off rev

/-- **The occurrence of the new diagram that an occurrence of the old one goes to**: an occurrence of a node with
`L` letters at the near side of `K₀` to the occurrence of the pairing (the leaf `lX + nA`, with `m` letters) at the
letters joined to it, reversed; one at the far side to the occurrence of the pairing at the same letters; every other
occurrence to itself. -/
def closeFB (K₀ f₀ lX nA m L : ℕ) : WBlock → WBlock
  | .content f D => .content f D
  | .side κ c off rev =>
      if κ = K₀ ∧ c = 0 then .content f₀ ⟨lX + nA, 0, m - L - off, !rev⟩
      else if κ = K₀ ∧ c = 1 then .content f₀ ⟨lX + nA, 0, off, rev⟩
      else .side κ c off rev

namespace Record.CloseHyp

section Maps

variable {r₀ r₁ : Record} {K₀ y top c₀ : ℕ} (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀)

/-- The map `closeBB` of the closing. -/
abbrev bB (f₀ : ℕ) (ee : List Item × List Item) (x' : CExpr P.R.signature) (A' M : List (ℕ × Bool)) (pk : ℕ) :
    WBlock → WBlock :=
  closeBB K₀ f₀ (leafCount (shX Cat H.r'.program x' A' M (H.pB ee) pk)) (A' ++ [(pk, false)]).length
    (phiA Cat H.r'.program x' A') (phiB Cat H.r'.program x' A' M)

/-- The map `closeFB` of the closing, for the node `q`. -/
abbrev fB (f₀ : ℕ) (ee : List Item × List Item) (x' : CExpr P.R.signature) (A' M : List (ℕ × Bool)) (pk : ℕ)
    (q : ℕ) : WBlock → WBlock :=
  closeFB K₀ f₀ (leafCount (shX Cat H.r'.program x' A' M (H.pB ee) pk)) (A' ++ [(pk, false)]).length
    (Record.itemLen Cat r₀ y) (Record.itemLen Cat r₀ q)

end Maps

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
  (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
  (hRI : RunInv K H.r') {x' : CExpr P.R.signature} {A' M : List (ℕ × Bool)} {pk : ℕ}
  (hX : H.Xr = shX Cat H.r'.program x' A' M (H.pB ee) pk) (hA : H.pA cc = A' ++ [(pk, false)])
  (hM : Cat.pLen H.r'.program M + Cat.plen H.r'.program (pk, false) = 2 * Cat.plen H.r'.program H.pY)

include H

theorem Qc_eq (hA : H.pA cc = A' ++ [(pk, false)]) : H.Qc cc ee = shQ Cat H.r'.program A' (H.pB ee) pk H.pY := by
  show Cat.capStepM H.r'.program (H.pA cc) H.pY (H.pB ee) = _; rw [hA]

theorem lenW {q : ℕ} (hq : q < r₀.program.length) :
    ((Cat.plusProgram H.r'.program).word (Cat.flatAddr H.r'.program q)).length = Record.itemLen Cat r₀ q := by
  rw [H.word_ren hq, ← H.itemLen_word hq]

theorem mem_close_cap : (leafCount (shX Cat H.r'.program x' A' M (H.pB ee) pk) + (A' ++ [(pk, false)]).length,
    (CExpr.cap H.pY : CExpr P.R.signature)) ∈ leavesFrom (.comp (shX Cat H.r'.program x' A' M (H.pB ee) pk)
      (shQ Cat H.r'.program A' (H.pB ee) pk H.pY)) 0 := by
  rw [leaves_close Cat H.r'.program H.pY _ _ _ (by simp)]; simp

theorem sideDual_near : Record.sideDual r₀ K₀ 0 = true := by
  unfold Record.sideDual; rw [H.stub.inv]; rfl

/-- **The near side read as the pairing**: an occurrence in the near side of `K₀` (the dual of `Y`) is an
occurrence in the pairing at the reversed place. -/
theorem near_pair (hF : Cat.FlatCat) {q : ℕ} (hq : q < r₀.program.length) {off : ℕ} {rev : Bool}
    (hkd : (off, rev) ∈ portOccs (Cat.plusProgram r₀.program) (Cat.flatAddr r₀.program q)
      (Cat.flatAddr r₀.program y, true)) :
    (Record.itemLen Cat r₀ y - Record.itemLen Cat r₀ q - off, !rev) ∈
      portOccs (Cat.plusProgram H.r'.program) (Cat.flatAddr H.r'.program q) H.pY := by
  have hy₀ : y < r₀.program.length := by rw [← H.len0]; exact H.hy
  rw [← H.portOccs_ren hq hy₀ true, portOccs_true_eq] at hkd
  obtain ⟨kd, hkd, he⟩ := List.mem_map.mp hkd
  have hle := portOccs_le_length _ _ _ _ hkd
  rw [portWordAt_length] at hle
  simp only at hle
  rw [H.lenW hy₀, H.lenW hq] at hle he
  simp only [Prod.mk.injEq] at he
  obtain ⟨h1, h2⟩ := he
  have : (Record.itemLen Cat r₀ y - Record.itemLen Cat r₀ q - off, !rev) = kd := by
    rw [← h2, ← h1]; ext <;> simp <;> omega
  rw [this]
  exact (portOccs_pair hF H.core.backward H.hy (by rw [H.len0]; exact hq) _).mpr hkd

theorem far_pair (hF : Cat.FlatCat) {q : ℕ} (hq : q < r₀.program.length) {off : ℕ} {rev : Bool}
    (hkd : (off, rev) ∈ portOccs (Cat.plusProgram r₀.program) (Cat.flatAddr r₀.program q)
      (Cat.flatAddr r₀.program y, false)) :
    (off, rev) ∈ portOccs (Cat.plusProgram H.r'.program) (Cat.flatAddr H.r'.program q) H.pY := by
  have hy₀ : y < r₀.program.length := by rw [← H.len0]; exact H.hy
  rw [← H.portOccs_ren hq hy₀ false] at hkd
  exact (portOccs_pair hF H.core.backward H.hy (by rw [H.len0]; exact hq) _).mpr hkd

include C U hsome hRI hX hA hM

theorem tagS : Record.nodeTagged Cat K H.r' (Record.faceContent H.r' f₀) =
    .comp (shX Cat H.r'.program x' A' M (H.pB ee) pk) (shQ Cat H.r'.program A' (H.pB ee) pk H.pY) := by
  rw [H.tag' C U hsome hRI ⟨x', A', M, pk, hX, hA, hM⟩, H.Qc_eq hA, hX]

/-- **An occurrence of an old node in the new diagram goes back to an occurrence of the old one.** -/
theorem bb_block (hF : Cat.FlatCat) {q : ℕ} (hq : q < r₀.program.length) (hL : 0 < Record.itemLen Cat r₀ q)
    {B : WBlock} (hB : Record.WBlockAt Cat K H.r' q B) :
    Record.WBlockAt Cat K r₀ q (H.bB f₀ ee x' A' M pk B) := by
  have hLw : 0 < ((Cat.plusProgram H.r'.program).word (Cat.flatAddr H.r'.program q)).length := by
    rw [H.lenW hq]; exact hL
  cases B with
  | content f D =>
    obtain ⟨hf, hD⟩ := hB
    rw [H.facesLenC] at hf
    by_cases hf0 : f = f₀
    · subst hf0
      rw [H.tagS C U hsome hRI hX hA hM] at hD
      have hX' : ∀ D', OccAt (Cat.plusProgram H.r'.program) (shX Cat H.r'.program x' A' M (H.pB ee) pk)
          (Cat.flatAddr H.r'.program q) D' → Record.WBlockAt Cat K r₀ q (.content f D') := by
        intro D' h'
        refine ⟨C.ok, ?_⟩
        rw [H.tag₀ C, ← H.occAt_Xr hq, hX]; exact h'
      simp only [bB, closeBB, ite_true]
      split_ifs with h1 h2 h3
      · rcases (occAt_comp0 _ _ _ _ D).mp hD with ⟨-, h⟩ | ⟨h, -⟩
        · exact hX' D h
        · omega
      · push_neg at h1
        exact hX' _ (block_QA_at Cat H.r'.program x' A' M pk H.pY hD h1 h2).1
      · obtain ⟨e, he, he1, bp, hbp, hb2, hkd⟩ := hD
        have he' := leavesFrom_eq_of_fst he (H.mem_close_cap) (by rw [he1, h3])
        rw [he'] at hbp
        simp only [leafPorts, List.mem_singleton] at hbp
        rw [hbp] at hkd
        have hy₀ : y < r₀.program.length := by rw [← H.len0]; exact H.hy
        have hkd₀ : (D.off, D.rev) ∈ portOccs (Cat.plusProgram r₀.program) (Cat.flatAddr r₀.program q)
            (Cat.flatAddr r₀.program y, false) := by
          have := (portOccs_pair hF H.core.backward H.hy (by rw [H.len0]; exact hq) _).mp hkd
          rw [← H.portOccs_ren hq hy₀ false]; exact this
        exact ⟨Or.inl ⟨y, H.stub.cross, by omega⟩, y, Or.inl H.stub.cross, by rw [H.sideDual_far]; exact hkd₀⟩
      · push_neg at h1 h2
        exact hX' _ (block_QB_at Cat H.r'.program x' A' M pk H.pY hM hLw hD (by omega)).1
    · simp only [bB, closeBB, if_neg hf0]
      refine ⟨hf, ?_⟩
      rw [H.tagged_old C hf hf0, H.flat_ren hq, occAt_progRename H.ren₀] at hD
      exact hD
  | side κ c off rev =>
    obtain ⟨hcr, p', hp', hkd⟩ := hB
    have hκ : κ ≠ K₀ := by
      rintro rfl
      rcases hcr with ⟨p'', h, -⟩ | ⟨p'', d, h, -⟩
      · rw [H.crossings'] at h; simp at h
      · rw [H.readouts'] at h; exact H.stub.noRead p'' d h
    have hcross : ∀ {p'' : ℕ}, (κ, p'') ∈ Record.crossingItems H.r' → (κ, p'') ∈ Record.crossingItems r₀ :=
      fun h => by rw [H.crossings'] at h; exact (List.mem_filter.mp h).1
    have hp'' : p' < r₀.program.length := by
      rcases hp' with h | ⟨d, h⟩
      · exact H.crossNode_lt (hcross h)
      · rw [H.readouts'] at h; exact H.readNode_lt h
    show Record.WBlockAt Cat K r₀ q (.side κ c off rev)
    refine ⟨?_, p', ?_, ?_⟩
    · rcases hcr with ⟨p'', h, hc⟩ | ⟨p'', d, h, hc⟩
      · exact Or.inl ⟨p'', hcross h, hc⟩
      · rw [H.readouts'] at h; exact Or.inr ⟨p'', d, h, hc⟩
    · rcases hp' with h | ⟨d, h⟩
      · exact Or.inl (hcross h)
      · rw [H.readouts'] at h; exact Or.inr ⟨d, h⟩
    · rw [← H.sideDual' κ c hκ, ← H.portOccs_ren hq hp'']; exact hkd

/-- **An occurrence of an old node in the old diagram goes to an occurrence of the new one.** -/
theorem fb_block (hF : Cat.FlatCat) {q : ℕ} (hq : q < r₀.program.length) {B : WBlock}
    (hB : Record.WBlockAt Cat K r₀ q B) : Record.WBlockAt Cat K H.r' q (H.fB f₀ ee x' A' M pk q B) := by
  have hf₀ : f₀ < H.r'.faces.length := by rw [H.facesLenC]; exact C.ok
  cases B with
  | content f D =>
    obtain ⟨hf, hD⟩ := hB
    show Record.WBlockAt Cat K H.r' q (.content f D)
    refine ⟨by rw [H.facesLenC]; exact hf, ?_⟩
    by_cases hf0 : f = f₀
    · subst hf0
      rw [H.tagS C U hsome hRI hX hA hM, ← hX]
      rw [H.tag₀ C, ← H.occAt_Xr hq] at hD
      exact occAt_comp_left _ _ hD
    · rw [H.tagged_old C hf hf0, H.flat_ren hq, occAt_progRename H.ren₀]; exact hD
  | side κ c off rev =>
    obtain ⟨hcr, p', hp', hkd⟩ := hB
    by_cases hκ : κ = K₀
    · rw [hκ] at hcr hp' hkd ⊢
      have hc : c < 2 := by
        rcases hcr with ⟨p'', -, hc⟩ | ⟨p'', d, h, -⟩
        · exact hc
        · exact absurd h (H.stub.noRead p'' d)
      have hp'y : p' = y := by
        rcases hp' with h | ⟨d, h⟩
        · exact H.stub.crossUniq p' h
        · exact absurd h (H.stub.noRead p' d)
      subst hp'y
      obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
      · simp only [fB, closeFB, and_self, ite_true]
        rw [H.sideDual_near] at hkd
        refine ⟨hf₀, ?_⟩
        rw [H.tagS C U hsome hRI hX hA hM]
        exact ⟨_, H.mem_close_cap, rfl, (0, H.pY), by simp [leafPorts], rfl,
          H.near_pair hF hq hkd⟩
      · simp only [fB, closeFB, and_false, ite_false, and_self, ite_true]
        rw [H.sideDual_far] at hkd
        refine ⟨hf₀, ?_⟩
        rw [H.tagS C U hsome hRI hX hA hM]
        exact ⟨_, H.mem_close_cap, rfl, (0, H.pY), by simp [leafPorts], rfl,
          H.far_pair hF hq hkd⟩
    · simp only [fB, closeFB, hκ, false_and, ite_false]
      have hcross : ∀ {p'' : ℕ}, (κ, p'') ∈ Record.crossingItems r₀ → (κ, p'') ∈ Record.crossingItems H.r' :=
        fun h => by rw [H.crossings']; exact List.mem_filter.mpr ⟨h, by simpa using hκ⟩
      have hp'' : p' < r₀.program.length := by
        rcases hp' with h | ⟨d, h⟩
        · exact H.crossNode_lt h
        · exact H.readNode_lt h
      refine ⟨?_, p', ?_, ?_⟩
      · rcases hcr with ⟨p'', h, hc⟩ | ⟨p'', d, h, hc⟩
        · exact Or.inl ⟨p'', hcross h, hc⟩
        · rw [H.readouts']; exact Or.inr ⟨p'', d, h, hc⟩
      · rcases hp' with h | ⟨d, h⟩
        · exact Or.inl (hcross h)
        · rw [H.readouts']; exact Or.inr ⟨d, h⟩
      · rw [H.sideDual' κ c hκ, H.portOccs_ren hq hp'']; exact hkd

/-- **Every occurrence of the new diagram is chained to the image of the occurrence it goes back to.** -/
theorem chain_fb_bb {q : ℕ} (hq : q < r₀.program.length) (hL : 0 < Record.itemLen Cat r₀ q) {B : WBlock}
    (hB : Record.WBlockAt Cat K H.r' q B) :
    Record.WChainLinked Cat K H.r' q B (H.fB f₀ ee x' A' M pk q (H.bB f₀ ee x' A' M pk B)) := by
  have hLw : 0 < ((Cat.plusProgram H.r'.program).word (Cat.flatAddr H.r'.program q)).length := by
    rw [H.lenW hq]; exact hL
  cases B with
  | content f D =>
    by_cases hf0 : f = f₀
    · subst hf0
      have hB' := hB
      obtain ⟨hf, hD⟩ := hB
      rw [H.tagS C U hsome hRI hX hA hM] at hD
      simp only [bB, closeBB, ite_true]
      split_ifs with h1 h2 h3
      · exact Relation.EqvGen.refl _
      · push_neg at h1
        obtain ⟨hD', hk⟩ := block_QA_at Cat H.r'.program x' A' M pk H.pY hD h1 h2
        refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨⟨hf, ?_⟩, hB', rfl, ?_⟩)
        · rw [H.tagS C U hsome hRI hX hA hM]; exact occAt_comp_left _ _ hD'
        · rw [H.tagS C U hsome hRI hX hA hM]
          exact chainStep_band _ fun p hp => (hk p hp).imp fun k hk => ⟨hk.2.1, hk.2.2⟩
      · obtain ⟨e, he, he1, bp, hbp, hb2, hkd⟩ := hD
        have he' := leavesFrom_eq_of_fst he H.mem_close_cap (by rw [he1, h3])
        rw [he'] at hbp
        simp only [leafPorts, List.mem_singleton] at hbp
        rw [hbp] at hb2
        have hD : D = ⟨(leafCount (shX Cat H.r'.program x' A' M (H.pB ee) pk) + (A' ++ [(pk, false)]).length), 0,
            D.off, D.rev⟩ := by
          cases D; simp only at h3 hb2 ⊢; rw [h3, ← hb2]
        simp only [fB, closeFB, and_false, ite_false, and_self, ite_true]
        rw [← hD]
        exact Relation.EqvGen.refl _
      · push_neg at h1 h2
        obtain ⟨hD', hk⟩ := block_QB_at Cat H.r'.program x' A' M pk H.pY hM hLw hD (by omega)
        refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨⟨hf, ?_⟩, hB', rfl, ?_⟩)
        · rw [H.tagS C U hsome hRI hX hA hM]; exact occAt_comp_left _ _ hD'
        · rw [H.tagS C U hsome hRI hX hA hM]
          exact chainStep_band _ fun p hp => (hk p hp).imp fun k hk => ⟨hk.2.1, hk.2.2⟩
    · simp only [bB, closeBB, if_neg hf0]
      exact Relation.EqvGen.refl _
  | side κ c off rev =>
    have hκ : κ ≠ K₀ := by
      rintro rfl
      rcases hB.1 with ⟨p'', h, -⟩ | ⟨p'', d, h, -⟩
      · rw [H.crossings'] at h; simp at h
      · rw [H.readouts'] at h; exact H.stub.noRead p'' d h
    simp only [bB, closeBB, fB, closeFB, hκ, false_and, ite_false]
    exact Relation.EqvGen.refl _

end Record.CloseHyp

end SymPlGH.Paper.Section14Record
