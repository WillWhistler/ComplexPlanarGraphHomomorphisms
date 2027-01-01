module

public import SymPlGH.Even.Direct.Seed.SeedOwnerReplay
public import SymPlGH.Even.Direct.JunctionOwnerLabels

/-!
# The owners of the owner seed are typed by the labels of their ports

Lemma 14.34 (an owner recipe has empty source and target equal to the
concatenation of its ordered port words; each segment references a ribbon interval or starts a fresh letter) and
Lemma 14.23 (the strands of a recipe).

A completed owner `(v_B ⊗ v_A) ∘ (v_c ⊗ id_w) ∘ (id_V ⊗ cap_w)` is typed by the labels of its ports
(`completedOwner_labelTyped`): its port word reads the labels of the ports, the output word of its coupon those labels
followed by the strands the coupon starts, which meet no port and carry no label, and the vacuum word the duals of these
strands, split between the two vacua. The two compositions match since the dual of the dual labels is the labels
(`dualLabels_dualLabels`). Every owner of the owner seed is such a completed owner, and the labels of its ports are as
many as the letters of its ribbons (`SeedPlan.ownerState_portLabels_length`), so the owner seed is typed by the labels
of its ports (`SeedPlan.ownerState_ownerLabels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## The labels of a completed owner -/

/-- **A completed owner is typed by the labels of its ports** (for Lemma 14.13): the port word reads the labels
`P` of the ports, the output word of the coupon `P` followed by the strands the coupon starts (meeting no port, no
label), the vacuum word their duals, split between the two vacua; every other word reads no segment. -/
theorem completedOwner_labelTyped (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    {lb la lc e₀ xB xA xc w xV : ℕ} (P : List LabelSeg)
    (hl : listOne lb = false ∧ listOne la = false ∧ listOne lc = false) (nodup : [xB, xA, xc, w, xV].Nodup)
    (empty : ws.word e₀ = []) (vacua : ws.word w = ws.word xB ++ ws.word xA)
    (coupon : ws.word xc = ws.word xV ++ WordNode.dualWord (ws.word w)) (hP : P.length = (ws.word xV).length) :
    ∃ lab : ℕ → List LabelSeg, (completedOwner lb la lc e₀ xB xA xc w xV w).LabelTyped lab ws listOne tsrc ∧
      (completedOwner lb la lc e₀ xB xA xc w xV w).lblSrc lab = [] ∧
      (completedOwner lb la lc e₀ xB xA xc w xV w).lblTgt lab = P := by
  have hn : xB ≠ xA ∧ xB ≠ xc ∧ xB ≠ w ∧ xB ≠ xV ∧ xA ≠ xc ∧ xA ≠ w ∧ xA ≠ xV ∧ xc ≠ w ∧ xc ≠ xV ∧ w ≠ xV := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nodup
    omega
  obtain ⟨nBA, nBc, nBw, nBV, nAc, nAw, nAV, ncw, ncV, nwV⟩ := hn
  have hw : (ws.word w).length = (ws.word xB).length + (ws.word xA).length := by
    rw [vacua, List.length_append]
  have hc : (ws.word xc).length = (ws.word xV).length + (ws.word w).length := by
    rw [coupon, List.length_append]
    simp [WordNode.dualWord]
  set I : List LabelSeg := List.replicate (ws.word w).length (none, true, true) with hI
  have hlenI : I.length = (ws.word w).length := List.length_replicate
  have hlenD : (dualLabels I).length = (ws.word w).length := by rw [length_dualLabels, hlenI]
  let lab : ℕ → List LabelSeg := fun a =>
    if a = xV then P else if a = xc then P ++ I else if a = w then dualLabels I
    else if a = xB then (dualLabels I).take (ws.word xB).length
    else if a = xA then (dualLabels I).drop (ws.word xB).length else []
  have lV : lab xV = P := by simp [lab]
  have lc' : lab xc = P ++ I := by simp [lab, ncV]
  have lw : lab w = dualLabels I := by simp [lab, nwV, Ne.symm ncw]
  have lB : lab xB = (dualLabels I).take (ws.word xB).length := by simp [lab, nBV, nBc, nBw]
  have lA : lab xA = (dualLabels I).drop (ws.word xB).length := by simp [lab, nAV, nAc, nAw, Ne.symm nBA]
  have hle : ∀ a, (lab a).length ≤ (ws.word a).length := by
    intro a
    by_cases h1 : a = xV
    · subst h1
      rw [lV, hP]
    by_cases h2 : a = xc
    · subst h2
      rw [lc', List.length_append, hP, hlenI, hc]
    by_cases h3 : a = w
    · subst h3
      rw [lw, hlenD]
    by_cases h4 : a = xB
    · subst h4
      rw [lB]
      exact List.length_take_le _ _
    by_cases h5 : a = xA
    · subst h5
      rw [lA, List.length_drop, hlenD]
      omega
    simp [lab, h1, h2, h3, h4, h5]
  have l0 : lab e₀ = [] := by
    have h := hle e₀
    rw [empty, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at h
    exact h
  refine ⟨lab, ?_, ?_, ?_⟩
  · simp only [completedOwner, completedMap, Expr.LabelTyped]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩, ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp [l0, empty]
    · rw [lB, List.length_take, hlenD]
      omega
    · intro h
      rw [hl.1] at h
      cases h
    · simp [l0, empty]
    · rw [lA, List.length_drop, hlenD]
      omega
    · intro h
      rw [hl.2.1] at h
      cases h
    · simp [l0, empty]
    · rw [lc', List.length_append, hP, hlenI, hc]
    · intro h
      rw [hl.2.2] at h
      cases h
    · rw [lw, hlenD]
    · rw [lV, hP]
    · rw [lw, hlenD]
    · simp only [Expr.lblTgt, Expr.lblSrc, lc', lw, lV]
      rw [dualLabels_dualLabels, List.append_assoc]
    · simp only [Expr.lblTgt, Expr.lblSrc, lB, lA, l0, lw]
      rw [List.take_append_drop, List.nil_append]
  · simp only [completedOwner, Expr.lblSrc, l0, List.append_nil]
  · simp only [completedOwner, completedMap, Expr.lblTgt, lV, List.append_nil]

/-! ## The owner seed -/

section Seed

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') {Fld : Type} [Field Fld] {ι : Fld →+* K'}
  {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld} (E : EntranceCoupons T ι block field) (S : SeedPlan)

/-- **The labelled segments of a port of the owner seed are as many as the letters of its ribbon.** -/
theorem SeedPlan.ownerState_portLabels_length (inj : NamesInj seedName)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore)
    {q : ℕ × Bool} (hq : q.1 ∈ (S.ownerState T E seedName).1.ribbonNames) :
    (SymPlGH.Record.Direct.portLabels (S.ownerState T E seedName) q).length =
      (macroWord (S.ownerState T E seedName).1 q.1).length := by
  unfold SymPlGH.Record.Direct.portLabels
  rw [S.ownerState_replay_ribbon T E inj darts states hq]
  split_ifs <;> simp [dualLabels]

/-- **The owners of the owner seed are typed by the labels of their ports** (I1 at the seed, Lemma 14.34), when the
coupons of the fixed recipes of the entrance are of no list `1`. -/
theorem SeedPlan.ownerState_ownerLabels (inj : NamesInj seedName) (darts : (S.verts.flatMap SeedVertex.darts).Nodup)
    (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) (nx : ℕ → ℕ) (cyc : S.Cycles seedName nx)
    (pairing : S.Pairing) (layout : E.FixedLayout) (ty : EntranceTyped T E)
    (good : S.Good T E seedName (macroWord (S.macro T E seedName)))
    (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (hl : ∀ r, E.FixedRecipe r → ∀ c ∈ recipeTriples r, listOne c.1 = false) :
    OwnerLabels listOne tsrc (S.ownerState T E seedName) := by
  have wf := S.ownerState_wellFormed T E inj darts nx cyc pairing states
  intro v hv r' hr'
  have hfix : ∀ c ∈ recipeTriples r', listOne c.1 = false := by
    obtain ⟨k, hk, r, hn, rfl, -⟩ := S.ownerState_owner T E seedName hv hr'
    intro c hc
    rw [recipeTriples_shiftWords] at hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact hl r (S.nodes_fixedRecipe states _ (List.getElem_mem hk) r hn) c' hc'
  obtain ⟨lb, la, lc, e₀, xB, xA, xc, w, xV, rfl, hnd, h0, h1, h2, h3⟩ :=
    S.ownerState_completed T E seedName states layout ty good pairing hv hr'
  have hlab : listOne lb = false ∧ listOne la = false ∧ listOne lc = false :=
    ⟨hfix (lb, e₀, xB) (by simp [completedOwner, completedMap, recipeTriples]),
      hfix (la, e₀, xA) (by simp [completedOwner, completedMap, recipeTriples]),
      hfix (lc, e₀, xc) (by simp [completedOwner, completedMap, recipeTriples])⟩
  have hP : (v.2.flatMap (SymPlGH.Record.Direct.portLabels (S.ownerState T E seedName))).length =
      ((S.ownerState T E seedName).1.1.word xV).length := by
    rw [h3, List.length_flatMap, List.length_flatMap]
    congr 1
    refine List.map_congr_left fun q hq => ?_
    rw [S.ownerState_portLabels_length T E inj darts states (wf.ports v hv q hq)]
    unfold portWord
    split_ifs <;> simp [WordNode.dualWord]
  obtain ⟨lab, ht, hs, hg⟩ := completedOwner_labelTyped _ listOne tsrc _ hlab hnd h0 h1 h2 hP
  exact ownerTyped_of_addr ht hs hg

end Seed

end SymPlGH.Record.Direct
