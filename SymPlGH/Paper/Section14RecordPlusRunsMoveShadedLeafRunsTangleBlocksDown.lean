module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksLayers
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChainOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFreshRotE
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleStubChain

/-!
# Occurrences carried down to the target, layer by layer (Lemma 14.40, (R3); Lemma 14.22)

Every occurrence of an expression with no occurrence is chained to its target (`FreshRepX.dead`); the property
passes through juxtapositions (`FreshRepX.tensor`), holds for identities on ports (`FreshRepX.idPorts`), and passes
through placed cups (`FreshRepX.cupStep`, `FreshRepX.cupChainE`).

At a composite whose second arm begins with leaves on the ports `Wg`, an occurrence standing at the target `Wf` of the
first arm passes by a band into the second arm when the ports carry the occurrences down (`PortMap`): every
occurrence of a port of `Wf` is one of a port of `Wg`, at the same places of the letters (`hdown_of_portMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem FreshRepX.dead {c : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ}
    (h : ∀ B, ¬ OccAtO Cat ws c 0 Q B) : FreshRepX Cat ws c W Q := fun B hB => (h B hB).elim

theorem srcLs_offset' (c : CExpr P.R.signature) (o : ℕ) :
    srcLs (Cat.plusProgram ws) c o = (srcLs (Cat.plusProgram ws) c 0).map (shiftL o) := by
  simp only [srcLs, runSrc_offset _ c o, List.map_map]
  rfl

theorem TgtBlockAt.tensor_left {f g : CExpr P.R.signature} {W₁ W₂ : List (ℕ × Bool)} {Q : ℕ} {TB : OccBlock}
    {L : List (ℕ × Bool)} {w : ℕ × Bool} {R : List (ℕ × Bool)} {kd : ℕ × Bool}
    (h : TgtBlockAt (Cat := Cat) (ws := ws) f W₁ Q TB L w R kd) :
    TgtBlockAt (Cat := Cat) (ws := ws) (.tensor f g) (W₁ ++ W₂) Q TB L w (R ++ W₂) kd := by
  obtain ⟨hW, hk, hTB, hlet⟩ := h
  refine ⟨by rw [hW]; simp, hk, hTB.tensor_left, fun p hp => ?_⟩
  have h1 := hlet p hp
  rw [tgtL_tensor, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
  exact h1

theorem TgtBlockAt.tensor_right {f g : CExpr P.R.signature} {W₁ W₂ : List (ℕ × Bool)} {Q : ℕ} {TB : OccBlock}
    {L : List (ℕ × Bool)} {w : ℕ × Bool} {R : List (ℕ × Bool)} {kd : ℕ × Bool}
    (hl : (tgtL (Cat.plusProgram ws) f 0).length = Cat.pLen ws W₁)
    (h : TgtBlockAt (Cat := Cat) (ws := ws) g W₂ Q TB L w R kd) :
    TgtBlockAt (Cat := Cat) (ws := ws) (.tensor f g) (W₁ ++ W₂) Q (shiftB (leafCount f) TB) (W₁ ++ L) w R kd := by
  obtain ⟨hW, hk, hTB, hlet⟩ := h
  refine ⟨by rw [hW]; simp, hk,
    OccAtO.tensor_right (by rw [Nat.zero_add]; exact (OccAtO.offset_iff g _ Q TB).mpr hTB), fun p hp => ?_⟩
  have h1 := hlet p hp
  rw [tgtL_tensor, pLen_append, Nat.add_assoc, List.getElem?_append_right (by omega), hl,
    Nat.add_sub_cancel_left, Nat.zero_add, tgtL_offset Cat ws g, List.getElem?_map, h1]
  rfl

/-- An occurrence of the second arm of a juxtaposition, read from its own first leaf. -/
theorem occ_unshift {f g : CExpr P.R.signature} {Q : ℕ} {B : OccBlock} (h : OccAtO Cat ws g (0 + leafCount f) Q B) :
    ∃ B₀, OccAtO Cat ws g 0 Q B₀ ∧ B = shiftB (leafCount f) B₀ := by
  have hle : leafCount f ≤ B.leaf := by
    have := (occ_leaf_range h).1; simp only [Nat.zero_add] at this; exact this
  refine ⟨⟨B.leaf - leafCount f, B.port, B.off, B.rev⟩, ?_, ?_⟩
  · apply (OccAtO.offset_iff g (leafCount f) Q _).mp
    have e : shiftB (leafCount f) ⟨B.leaf - leafCount f, B.port, B.off, B.rev⟩ = B := by
      simp only [shiftB]; congr 1; omega
    rw [e]; rw [Nat.zero_add] at h; exact h
  · obtain ⟨l, pt, off, rev⟩ := B
    simp only [shiftB] at hle ⊢; congr 1; omega

/-- **Through a juxtaposition.** -/
theorem FreshRepX.tensor {f g : CExpr P.R.signature} {W₁ W₂ : List (ℕ × Bool)} {Q : ℕ}
    (hl : (tgtL (Cat.plusProgram ws) f 0).length = Cat.pLen ws W₁)
    (h₁ : FreshRepX Cat ws f W₁ Q) (h₂ : FreshRepX Cat ws g W₂ Q) : FreshRepX Cat ws (.tensor f g) (W₁ ++ W₂) Q := by
  intro B hB
  rcases hB.of_tensor with h | h
  · obtain ⟨L, w, R, kd, TB, ht, hch⟩ := h₁ B h
    exact ⟨L, w, R ++ W₂, kd, TB, ht.tensor_left, hch.tensor_left⟩
  · obtain ⟨B₀, h₀, rfl⟩ := occ_unshift h
    obtain ⟨L, w, R, kd, TB, ht, hch⟩ := h₂ B₀ h₀
    exact ⟨W₁ ++ L, w, R, kd, _, ht.tensor_right hl,
      ChainX.tensor_right (by rw [Nat.zero_add]; exact ChainX.offset hch)⟩

/-- **The identities on ports**: every occurrence stands at the target. -/
theorem FreshRepX.idPorts {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) (W : List (ℕ × Bool)) :
    FreshRepX Cat ws (Cat.idPorts ws W) W Q := fun B hB => by
  obtain ⟨i, R, hR, hk, hBe⟩ := idPorts_blocks hQ W 0 B hB
  have ht := tgtBlock_runs (tgtL_idPorts_runs Cat ws W 0) (idRuns_ports W 0) (fun R h => runLeaf_idRuns Cat ws W 0 h)
    hR hk
  exact ⟨_, _, _, _, _, ht, by rw [← hBe]; exact Relation.EqvGen.refl _⟩

/-- **Through a placed cup.** -/
theorem FreshRepX.cupStep {x : CExpr P.R.signature} {A B : List (ℕ × Bool)} {y : ℕ × Bool} {Q : ℕ}
    (hQ : 0 < Cat.qLen ws Q) (h : FreshRepX Cat ws x (A ++ B) Q) :
    FreshRepX Cat ws (.comp x (Cat.cupStepM ws A y B)) (A ++ y :: dualP y :: B) Q := by
  have hb := FreshRep.cupStep (y := y) hQ (FreshRep.base (Cat := Cat) (ws := ws) x (A ++ B) Q)
  intro B' hB'
  rcases hb B' hB' with ⟨B'', hI, hch⟩ | ⟨L, w, R, kd, TB, ht, hch⟩
  · obtain ⟨L, w, R, kd, TB, ht, hc⟩ := h B'' hI
    obtain ⟨TB', L', R', ht', hch', -⟩ := tgtBlock_cupStep (y := y) ht
    exact ⟨L', w, R', kd, TB', ht',
      (ChainX.of_chainO hch).trans _ _ _ (hc.comp_left.trans _ _ _ (ChainX.of_chainO hch'))⟩
  · exact ⟨L, w, R, kd, TB, ht, ChainX.of_chainO hch⟩

/-- **Through a chain of placed cups**, on the ports of the items. -/
theorem FreshRepX.cupChainE {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) {l : List (ℕ × ℕ)}
    {a b : CExpr P.R.signature × List Item} (hc : CupChainE Cat ws l a b)
    (h : FreshRepX Cat ws a.1 (Cat.ports ws a.2) Q) : FreshRepX Cat ws b.1 (Cat.ports ws b.2) Q := by
  induction hc with
  | nil => exact h
  | @cons x t c₁ c₂ k q l b hs _ ih =>
    apply ih
    have ht : t = c₁ ++ c₂ := splitItems_append (ws := ws) k t c₁ c₂ hs
    rw [ht, PlusCatalogue.ports, List.flatMap_append] at h
    have e : Cat.ports ws (c₁ ++ [Item.node q false, Item.node q true] ++ c₂) =
        Cat.ports ws c₁ ++ (Cat.flatAddr ws q, false) :: dualP (Cat.flatAddr ws q, false) :: Cat.ports ws c₂ := by
      simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, dualP]
    rw [e]
    exact FreshRepX.cupStep hQ h

/-! ## Bands at a composite -/

variable (Cat ws) in
/-- **The ports `Wf` carry the occurrences down to the ports `Wg`**: every occurrence of `Q` in a port of `Wf` is an
occurrence in a port of `Wg`, at the same places of the letters. -/
def PortMap (Q : ℕ) (Wf Wg : List (ℕ × Bool)) : Prop :=
  ∀ L w R kd, Wf = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w →
    ∃ L' w' R' kd', Wg = L' ++ w' :: R' ∧ kd' ∈ portOccs (Cat.plusProgram ws) Q w' ∧
      ∀ p < Cat.qLen ws Q, Cat.pLen ws L' + Cat.occPos ws Q kd' p = Cat.pLen ws L + Cat.occPos ws Q kd p

theorem PortMap.refl (Q : ℕ) (W : List (ℕ × Bool)) : PortMap Cat ws Q W W :=
  fun L w R kd h hk => ⟨L, w, R, kd, h, hk, fun _ _ => rfl⟩

/-- The run of a list of runs at a place of its ports. -/
theorem run_at_port {Rs : List PRun} {W L R : List (ℕ × Bool)} {w : ℕ × Bool} (hp : Rs.map (·.2.1) = W)
    (hW : W = L ++ w :: R) : ∃ Ri, Rs[L.length]? = some Ri ∧ Ri.2.1 = w := by
  have h : (Rs.map (·.2.1))[L.length]? = some w := by rw [hp, hW]; simp
  rw [List.getElem?_map] at h
  obtain ⟨Ri, hRi, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨Ri, hRi, he⟩

/-- **The bands into a second arm beginning with leaves on the ports `Wg`** (see the head of the file). -/
theorem hdown_of_portMap {f g : CExpr P.R.signature} {Wf Wg : List (ℕ × Bool)} {Q : ℕ} {Rs : List PRun}
    (hS : srcLs (Cat.plusProgram ws) g 0 = Cat.runsLetters ws Rs) (hp : Rs.map (·.2.1) = Wg)
    (hocc : ∀ R ∈ Rs, RunLeaf Cat ws g 0 R) (hM : PortMap Cat ws Q Wf Wg) :
    ∀ L w R kd TB, TgtBlockAt (Cat := Cat) (ws := ws) f Wf Q TB L w R kd →
      ∃ B', OccAtO Cat ws g 0 Q B' ∧ StepO Cat ws (.comp f g) 0 Q TB (shiftB (leafCount f) B') := by
  intro L w R kd TB ht
  obtain ⟨hW, hk, -, hlet⟩ := ht
  obtain ⟨L', w', R', kd', hW', hk', hpos⟩ := hM L w R kd hW hk
  obtain ⟨Ri, hRi, hRw⟩ := run_at_port hp hW'
  have hk'' : kd' ∈ portOccs (Cat.plusProgram ws) Q Ri.2.1 := by rw [hRw]; exact hk'
  refine ⟨Cat.runBlock ws Q Ri kd', (hocc Ri (List.mem_of_getElem? hRi)).occ Cat ws hk'', ?_⟩
  refine ⟨_, _, List.mem_cons_self, fun p hp' => ⟨Cat.pLen ws L + Cat.occPos ws Q kd p, ?_, ?_⟩⟩
  · have := hlet p hp'
    simp only [tgtL] at this
    exact this
  · have hL' : (Rs.map (·.2.1)).take L'.length = L' := by rw [hp, hW']; simp
    have hx := runsLetters_at hRi hk'' hp'
    rw [hL', hpos p hp', ← hS] at hx
    have e : (runSrc (Cat.plusProgram ws) g (0 + leafCount f)).map Prod.fst =
        srcLs (Cat.plusProgram ws) g (leafCount f) := by rw [Nat.zero_add]; rfl
    rw [e, srcLs_offset', List.getElem?_map, hx]
    rfl

end SymPlGH.Paper.Section14Record
