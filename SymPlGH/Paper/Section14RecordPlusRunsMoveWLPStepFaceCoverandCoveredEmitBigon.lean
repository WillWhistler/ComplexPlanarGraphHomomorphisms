module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFaceCoverandCoveredFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlots
public import SymPlGH.Paper.Section14RecordPlusRunsSimOccParts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotExpr
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFresh
public import SymPlGH.Paper.Section14RecordPlusRunsFormStepsAt
public import SymPlGH.Paper.Section14RecordPlusRunsFormChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNodePlus
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpBox
public import SymPlGH.Paper.Section14RecordPlusValueFold
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeEmbed

/-!
# The bigon with the emitted vector before its last rotation is covered (proof of Lemma 14.23, the cover of the faces)

At the emission of the unshaded doubled leaf the content of the bigon becomes the emitted vector before its last
rotation: a fixed scalar times a composite applied to a base vector, whose last arm is the tensor of the aligned map
`J` with the identity of the dual `M^∨` of the exposed wire, on the side of the hub (`WEmitShape`). Its target items
are those of the aligned content with the node of `M^∨` beside them (`Record.ExpOK.emitShape_parts`). The bigon now
reads the aligned reading with the readout of (B2) beside it. The occurrences in the ports of the aligned items stand
where they stood for the aligned content, at its sides or, through the runs of the aligned form (`TgtBlocksTo`), at
the target of `J`, which the emitted vector carries; those of `M^∨` stand at the side of the readout leaf
(`faceCoverAt_emitted`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

section Tagged

variable {s : Record} (hE : Record.ExpOK Cat K s)
include hE

theorem Record.ExpOK.plusAt_lt {i : ℕ} (hi : i < s.exprs.length) :
    Record.plusAt Cat (Cat.legTag s.program) K s i = some (Record.nodeTagged Cat K s i) := by
  obtain ⟨src, tgt, hl, -⟩ := hE.typed i hi
  exact hE.plusAt hl

theorem Record.ExpOK.tagged_apply {i m a : ℕ} (he : s.exprs[i]? = some (.apply m a)) (hm : m < i) (ha : a < i) :
    Record.nodeTagged Cat K s i = .comp (Record.nodeTagged Cat K s a) (Record.nodeTagged Cat K s m) := by
  obtain ⟨hi, hei⟩ := List.getElem?_eq_some_iff.mp he
  have h := hE.plusAt_lt hi
  have ha' := hE.plusAt_lt (i := a) (by omega)
  have hm' := hE.plusAt_lt (i := m) (by omega)
  unfold Record.plusAt at h ha' hm'
  rw [PlusCatalogue.plusFrom_apply Cat s.program (Cat.legTag s.program) K (s.exprLegs K) s.exprs hi hei hm ha,
    ha', hm'] at h
  simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
  exact h.symm

theorem Record.ExpOK.tagged_mcomp {i a b : ℕ} (he : s.exprs[i]? = some (.mcomp a b)) (ha : a < i) (hb : b < i) :
    Record.nodeTagged Cat K s i = .comp (Record.nodeTagged Cat K s a) (Record.nodeTagged Cat K s b) := by
  obtain ⟨hi, hei⟩ := List.getElem?_eq_some_iff.mp he
  have h := hE.plusAt_lt hi
  have ha' := hE.plusAt_lt (i := a) (by omega)
  have hb' := hE.plusAt_lt (i := b) (by omega)
  unfold Record.plusAt at h ha' hb'
  rw [PlusCatalogue.plusFrom_mcomp Cat s.program (Cat.legTag s.program) K (s.exprLegs K) s.exprs hi hei ha hb,
    ha', hb'] at h
  simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
  exact h.symm

theorem Record.ExpOK.tagged_mtensor {i a b : ℕ} (he : s.exprs[i]? = some (.mtensor a b)) (ha : a < i) (hb : b < i) :
    Record.nodeTagged Cat K s i = .tensor (Record.nodeTagged Cat K s a) (Record.nodeTagged Cat K s b) := by
  obtain ⟨hi, hei⟩ := List.getElem?_eq_some_iff.mp he
  have h := hE.plusAt_lt hi
  have ha' := hE.plusAt_lt (i := a) (by omega)
  have hb' := hE.plusAt_lt (i := b) (by omega)
  unfold Record.plusAt at h ha' hb'
  rw [PlusCatalogue.plusFrom_mtensor Cat s.program (Cat.legTag s.program) K (s.exprLegs K) s.exprs hi hei ha hb,
    ha', hb'] at h
  simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
  exact h.symm

theorem Record.ExpOK.tagged_scalar {i c a : ℕ} (he : s.exprs[i]? = some (.scalar c a)) (ha : a < i) :
    Record.nodeTagged Cat K s i = Record.nodeTagged Cat K s a := by
  obtain ⟨hi, hei⟩ := List.getElem?_eq_some_iff.mp he
  have h := hE.plusAt_lt hi
  have ha' := hE.plusAt_lt (i := a) (by omega)
  unfold Record.plusAt at h ha'
  rw [PlusCatalogue.plusFrom_scalar_sl Cat s.program (Cat.legTag s.program) K (s.exprLegs K) s.exprs hi hei ha,
    ha'] at h
  exact (Option.some.inj h).symm

theorem Record.ExpOK.tagged_ident {i p : ℕ} (he : s.exprs[i]? = some (.ident p)) :
    Record.nodeTagged Cat K s i = .identity (Cat.flatAddr s.program p, false) := by
  obtain ⟨hi, hei⟩ := List.getElem?_eq_some_iff.mp he
  have h := hE.plusAt_lt hi
  unfold Record.plusAt at h
  rw [PlusCatalogue.plusFrom_ident_sl Cat s.program (Cat.legTag s.program) K (s.exprLegs K) s.exprs hi hei] at h
  exact (Option.some.inj h).symm

end Tagged

/-! ## The emitted vector at the bigon -/

/-- **The nodes of the emitted vector before its last rotation** (`emitNodes` with an exposed wire): the node `E`
applies a fixed scalar times a composite whose second arm is the tensor of the aligned map `mA` with the identity of
the dual `pD` of the exposed wire, on the side of the hub. -/
def WEmitShape (s : Record) (E mA pD : ℕ) (side : Bool) : Prop :=
  ∃ m5 a6 ci m4 a1 m3 m2 : ℕ, s.exprs[E]? = some (.apply m5 a6) ∧ m5 < E ∧ a6 < E ∧
    s.exprs[m5]? = some (.scalar ci m4) ∧ m4 < m5 ∧ s.exprs[m4]? = some (.mcomp a1 m3) ∧ a1 < m4 ∧ m3 < m4 ∧
    s.exprs[m3]? = some (if side then .mtensor m2 mA else .mtensor mA m2) ∧ m2 < m3 ∧ mA < m3 ∧
    s.exprs[m2]? = some (.ident pD)

/-- The target items of the emitted vector, and its expansion. -/
theorem Record.ExpOK.emitShape_parts {s : Record} (hE : Record.ExpOK Cat K s) {E mA pD : ℕ} {side : Bool}
    (hsh : WEmitShape s E mA pD side) {sa ta : List Item} (hlm : s.exprLegs K mA = some (sa, ta)) :
    (∀ u, s.exprLegs K E = some u → u.2 = if side then Item.node pD false :: ta else ta ++ [Item.node pD false]) ∧
    ∃ X6 X1 : CExpr Pd.R.signature, Record.nodeTagged Cat K s E = .comp X6 (.comp X1
      (if side then .tensor (.identity (Cat.flatAddr s.program pD, false)) (Record.nodeTagged Cat K s mA)
        else .tensor (Record.nodeTagged Cat K s mA) (.identity (Cat.flatAddr s.program pD, false)))) := by
  obtain ⟨m5, a6, ci, m4, a1, m3, m2, hEe, h5, h6, hS5, h45, hM4, h14, h34, hT3, h23, hA3, hI2⟩ := hsh
  have L2 : s.exprLegs K m2 = some ([Item.node pD false], [Item.node pD false]) := by
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hI2
    rw [exprLegs_eq K s m2 hi, he]; rfl
  have L3 : s.exprLegs K m3 = some (if side then (Item.node pD false :: sa, Item.node pD false :: ta)
      else (sa ++ [Item.node pD false], ta ++ [Item.node pD false])) := by
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hT3
    rw [exprLegs_eq K s m3 hi, he]
    cases side <;> simp [ENode.legs, h23, hA3, L2, hlm]
  have L4 : ∀ u, s.exprLegs K m4 = some u → u.2 = if side then Item.node pD false :: ta
      else ta ++ [Item.node pD false] := by
    intro u hu
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hM4
    rw [exprLegs_eq K s m4 hi, he] at hu
    simp only [ENode.legs] at hu
    rw [if_pos h14, if_pos h34, L3] at hu
    obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.mp hu
    dsimp only [Option.bind] at hx
    cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hx ⊢ <;> split_ifs at hx <;>
      (cases hx; rfl)
  have L5 : s.exprLegs K m5 = s.exprLegs K m4 := by
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hS5
    rw [exprLegs_eq K s m5 hi, he]
    simp only [ENode.legs, h45, ite_true]
  refine ⟨fun u hu => ?_, ?_⟩
  · obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hEe
    rw [exprLegs_eq K s E hi, he] at hu
    simp only [ENode.legs] at hu
    rw [if_pos h6, if_pos h5] at hu
    obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨y, hy, hy'⟩ := Option.bind_eq_some_iff.mp hx
    split_ifs at hy'
    cases hy'; exact L4 y (L5 ▸ hy)
  · refine ⟨Record.nodeTagged Cat K s a6, Record.nodeTagged Cat K s a1, ?_⟩
    rw [hE.tagged_apply hEe h5 h6, hE.tagged_scalar hS5 h45, hE.tagged_mcomp hM4 h14 h34]
    cases side
    · rw [hE.tagged_mtensor (by simpa using hT3) hA3 h23, hE.tagged_ident hI2]; rfl
    · rw [hE.tagged_mtensor (by simpa using hT3) h23 hA3, hE.tagged_ident hI2]; rfl

variable (Cat K) in
/-- **The occurrences at the target of a node go over to the target of a map**, at the same places of the targets
(the clause `tgtBlock` of the runs of a stored form, for every node of the program). -/
def TgtBlocksTo (s : Record) (m c : ℕ) : Prop :=
  ∀ q < s.program.length, ∀ (B : OccBlock) (ks : ℕ → ℕ),
    OccAt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s c) (Cat.flatAddr s.program q) B →
    (∀ p < ((Cat.plusProgram s.program).word (Cat.flatAddr s.program q)).length, ∃ a,
      (runTgt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s c) 0)[ks p]? =
        some (blockLetter (Cat.plusProgram s.program) (Cat.flatAddr s.program q) B p, a)) →
    ∃ D, OccAt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s m) (Cat.flatAddr s.program q) D ∧
      (∀ p < ((Cat.plusProgram s.program).word (Cat.flatAddr s.program q)).length, ∃ a,
        (runTgt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s m) 0)[ks p]? =
          some (blockLetter (Cat.plusProgram s.program) (Cat.flatAddr s.program q) D p, a))

/-- The runs of a stored form at a record with the program and the expressions of `s` and no shared leaf carry the
occurrences at the target of its node to the target of its map. -/
theorem tgtBlocksTo_of_formRunsX {R s : Record} (hp : R.program = s.program) (he : R.exprs = s.exprs)
    (hsh : ∀ q, ¬ Record.SharedLeaf K R q) {m c : ℕ} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NM NC : ℕ × ℕ → Prop}
    (h : FormRunsX Cat K R (Record.nodeTagged Cat K R m) (Record.nodeTagged Cat K R c) back fwd bBack bFwd NM NC) :
    TgtBlocksTo Cat K s m c := by
  have e : ∀ i, Record.nodeTagged Cat K R i = Record.nodeTagged Cat K s i := nodeTagged_congr_fc hp he
  intro q hq B ks hB hk
  have := h.tgtBlock q (by rw [hp]; exact hq) (hsh q) B ks (by rw [e, hp]; exact hB) (by rw [e, hp]; exact hk)
  rw [e, hp] at this
  obtain ⟨D, h1, h2, -⟩ := this
  exact ⟨D, h1, h2⟩

/-- **The bigon with the emitted vector before its last rotation is covered** (proof of Lemma 14.23): the record `s`
has the program and the expressions of `s₀`, keeps its occurrences at the sides, and its face `b` holds the emitted
vector `E` and reads the reading of the face `b` of `s₀` with the readout of (B2) beside it, on the side of the hub.
The occurrences in the ports of the aligned reading stand where they stood for the aligned content `cA` of `s₀`, at
its sides or, through the runs of the aligned form, at the target of its map `mA`; those of the dual of the exposed
wire stand at the side of the readout leaf. -/
theorem faceCoverAt_emitted {s₀ s : Record} {b E mA cA pD key : ℕ} {side : Bool}
    (hp : s.program = s₀.program) (he : s.exprs = s₀.exprs)
    (hside : ∀ q κ c sd, Record.SideOcc Cat s₀ q κ c sd → Record.SideOcc Cat s q κ c sd)
    (hb : b < s.faces.length) (hcov₀ : FaceCoverAt (Cat := Cat) (K := K) s₀ b)
    (hcA : Record.faceContent s₀ b = cA) (hcE : Record.faceContent s b = E)
    (hread : Record.faceReading (s.faces.getD b ([], [], 0)) =
      if side then ⟨key, none, pD⟩ :: Record.faceReading (s₀.faces.getD b ([], [], 0))
      else Record.faceReading (s₀.faces.getD b ([], [], 0)) ++ [⟨key, none, pD⟩])
    (hpD : pD < s.program.length) (hro : (key, pD, 0) ∈ Record.readoutItems s)
    (hE : Record.ExpOK Cat K s) {sa ta : List Item} (hlm : s.exprLegs K mA = some (sa, ta))
    (hlc : s.exprLegs K cA = some ([], ta))
    (htgt : (tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s mA) 0).length =
      (tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s cA) 0).length)
    (hTB : TgtBlocksTo Cat K s mA cA) (hsh : WEmitShape s E mA pD side) :
    FaceCoverAt (Cat := Cat) (K := K) s b := by
  obtain ⟨hlegs, X6, X1, hX⟩ := hE.emitShape_parts hsh hlm
  have hL : Record.itemLen Cat s = Record.itemLen Cat s₀ := by funext q; unfold Record.itemLen; rw [hp]
  intro t ht
  rw [hcE] at ht ⊢
  have htE := hlegs _ ht
  simp only at htE
  have hlc₀ : s₀.exprLegs K (Record.faceContent s₀ b) = some ([], ta) := by
    rw [hcA, ← exprLegs_congr_fc hp he]; exact hlc
  have h0 := hcov₀ ta hlc₀
  rw [hcA, ← nodeTagged_congr_fc hp he cA, ← hp] at h0
  obtain ⟨h1, h2, h3⟩ := h0
  -- the ports of the aligned reading
  have P1 : ∀ o₁ : ℕ, (∀ (Q : ℕ) (D : OccBlock), OccAt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s mA) Q D →
      OccAt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s E) Q (shiftB o₁ D)) →
      Record.SlotOcc Cat K s (Cat.ports s.program ta) (Record.readingSlots Cat s₀ b)
        ((tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s mA) o₁).map (WPos.content b)) := by
    intro o₁ hocc
    refine ⟨by rw [h1, hp], ?_, fun q hq hpos L w R hW kd hk => ?_⟩
    · simp only [List.length_map] at h2 ⊢
      rw [tgtL_offset, List.length_map, htgt]; exact h2
    have hq₀ : q < s₀.program.length := hp ▸ hq
    have hidx : ∀ p, Cat.pLen s.program L + occPos (Record.itemLen Cat s q) kd p =
        Cat.pLen s₀.program L + occPos (Record.itemLen Cat s₀ q) kd p := fun p => by rw [hp, hL]
    rcases h3 q hq₀ (hL ▸ hpos) L w R hW kd (by rw [← hp]; exact hk) with ⟨κ, c, sd, hs, hS⟩ | ⟨f, X, hX', hTX⟩
    · refine .inl ⟨κ, c, sd, hside q κ c sd hs, fun p hp' => ?_⟩
      rw [hidx, hL]; exact hS p (hL ▸ hp')
    · right
      have hpos₀ : 0 < Record.itemLen Cat s₀ q := hL ▸ hpos
      have hletX : ∀ p < Record.itemLen Cat s₀ q,
          (tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s cA) 0)[
            Cat.pLen s₀.program L + occPos (Record.itemLen Cat s₀ q) kd p]? =
            some (blockLetter (Cat.plusProgram s₀.program) (Cat.flatAddr s₀.program q) X p) ∧ f = b := by
        intro p hp'
        have e := hTX p hp'
        rw [List.getElem?_map] at e
        simp only [Record.wLetter] at e
        cases hx : (tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s cA) 0)[
            Cat.pLen s₀.program L + occPos (Record.itemLen Cat s₀ q) kd p]? with
        | none => rw [hx] at e; cases e
        | some u =>
          rw [hx] at e
          simp only [Option.map_some, Option.some.injEq, WPos.content.injEq] at e
          exact ⟨by rw [e.2], e.1.symm⟩
      have hfb : f = b := (hletX 0 hpos₀).2
      subst hfb
      have hOcc : OccAt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s cA) (Cat.flatAddr s.program q) X := by
        have := hX'.2
        rw [hcA, ← nodeTagged_congr_fc hp he cA, ← hp] at this
        exact this
      have hwl : ((Cat.plusProgram s.program).word (Cat.flatAddr s.program q)).length = Record.itemLen Cat s q :=
        (itemLen_eq_qLen hq).symm
      obtain ⟨D, hD, hDl⟩ := hTB q hq X (fun p => Cat.pLen s₀.program L + occPos (Record.itemLen Cat s₀ q) kd p) hOcc
        (fun p hp' => by
          have hp₀ : p < Record.itemLen Cat s₀ q := by rw [← hL, ← hwl]; exact hp'
          have e := (hletX p hp₀).1
          rw [hp] at e ⊢
          unfold tgtL at e
          rw [List.getElem?_map] at e
          cases hx : (runTgt (Cat.plusProgram s₀.program) (Record.nodeTagged Cat K s cA) 0)[
              Cat.pLen s₀.program L + occPos (Record.itemLen Cat s₀ q) kd p]? with
          | none => rw [hx] at e; cases e
          | some u =>
            rw [hx] at e
            simp only [Option.map_some, Option.some.injEq] at e
            exact ⟨u.2, by rw [← e]⟩)
      refine ⟨f, shiftB o₁ D, ⟨hb, by rw [hcE]; exact hocc _ D hD⟩, fun p hp' => ?_⟩
      obtain ⟨a, ha⟩ := hDl p (by rw [hwl]; exact hp')
      rw [hidx, tgtL_offset, List.getElem?_map, List.getElem?_map]
      unfold tgtL
      rw [List.getElem?_map, ha]
      simp only [Option.map_some, Record.wLetter, blockLetter_shiftB]
  -- the dual of the exposed wire
  have hro2 : Record.sideDual s key readSide = false := by
    unfold Record.sideDual readSide
    split <;> simp_all
  have hplen : Cat.plen s.program (Cat.flatAddr s.program pD, false) = Record.itemLen Cat s pD := by
    rw [itemLen_eq_qLen hpD]; exact portWordAt_length _ _
  have P2 : ∀ o₂ : ℕ, Record.SlotOcc Cat K s [(Cat.flatAddr s.program pD, false)]
      ((List.range (Record.itemLen Cat s pD)).map fun k => (key, readSide, k))
      ((tgtL (Cat.plusProgram s.program) (.identity (Cat.flatAddr s.program pD, false) : CExpr Pd.R.signature) o₂).map
        (WPos.content b)) := by
    intro o₂
    refine ⟨by simp [PlusCatalogue.pLen, hplen], ?_, fun q hq hpos L w R hW kd hk => ?_⟩
    · simp only [List.length_map, List.length_range]
      rw [← hplen]
      simp [tgtL, runTgt, PlusCatalogue.plen, lettersAt]
    have hL0 : L = [] := by
      cases L with
      | nil => rfl
      | cons x L' => simp at hW
    subst hL0
    simp only [List.nil_append, List.cons.injEq] at hW
    obtain ⟨rfl, -⟩ := hW
    refine .inl ⟨key, readSide, kd, ⟨.inr ⟨pD, 0, hro, rfl⟩, pD, .inr ⟨0, hro⟩, by rw [hro2]; exact hk⟩,
      fun p hp' => ?_⟩
    have hlt := occPos_lt_plen hq hk hp'
    rw [hplen] at hlt
    simp only [PlusCatalogue.pLen, List.map_nil, List.sum_nil, Nat.zero_add]
    rw [List.getElem?_map, List.getElem?_range hlt]
    rfl
  -- the slots of the reading
  have hslots₀ : (Record.faceReading (s₀.faces.getD b ([], [], 0))).flatMap (fun it =>
      (List.range (Record.itemLen Cat s it.node)).map fun k => (it.key, it.sideCode, k)) =
      Record.readingSlots Cat s₀ b := by
    unfold Record.readingSlots; rw [hL]
  have hT : tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s E) 0 =
      tgtL (Cat.plusProgram s.program) (if side then .tensor (.identity (Cat.flatAddr s.program pD, false))
        (Record.nodeTagged Cat K s mA) else .tensor (Record.nodeTagged Cat K s mA)
          (.identity (Cat.flatAddr s.program pD, false))) (leafCount X6 + leafCount X1) := by
    rw [hX, tgtL_comp, tgtL_comp, Nat.zero_add]
  rw [hT, htE]
  unfold Record.readingSlots
  rw [hread]
  cases side
  · simp only [Bool.false_eq_true, ite_false] at hT ⊢
    rw [List.flatMap_append, hslots₀, tgtL_tensor, List.map_append]
    have ep : Cat.ports s.program (ta ++ [Item.node pD false]) =
        Cat.ports s.program ta ++ [(Cat.flatAddr s.program pD, false)] := by
      simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]
    rw [ep]
    have hro' : [(⟨key, none, pD⟩ : RItem)].flatMap (fun it =>
        (List.range (Record.itemLen Cat s it.node)).map fun k => (it.key, it.sideCode, k)) =
        (List.range (Record.itemLen Cat s pD)).map fun k => (key, readSide, k) := by
      simp [RItem.sideCode]
    rw [hro']
    refine (P1 _ fun Q D hD => ?_).append (P2 _)
    rw [hX]
    simp only [Bool.false_eq_true, ite_false]
    have := occAt_comp_right0 (f := X6) (occAt_comp_right0 (f := X1) (occAt_tensor_left0
      (g := (.identity (Cat.flatAddr s.program pD, false) : CExpr Pd.R.signature)) hD))
    rwa [shiftB_shiftB, Nat.add_comm] at this
  · simp only [ite_true] at hT ⊢
    rw [List.flatMap_cons, hslots₀, tgtL_tensor, List.map_append]
    have ep : Cat.ports s.program (Item.node pD false :: ta) =
        [(Cat.flatAddr s.program pD, false)] ++ Cat.ports s.program ta := by
      simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]
    rw [ep]
    have hro' : (List.range (Record.itemLen Cat s (⟨key, none, pD⟩ : RItem).node)).map
        (fun k => ((⟨key, none, pD⟩ : RItem).key, (⟨key, none, pD⟩ : RItem).sideCode, k)) =
        (List.range (Record.itemLen Cat s pD)).map fun k => (key, readSide, k) := by
      simp [RItem.sideCode]
    rw [hro']
    refine (P2 _).append (P1 _ fun Q D hD => ?_)
    rw [hX]
    simp only [ite_true]
    have := occAt_comp_right0 (f := X6) (occAt_comp_right0 (f := X1) (occAt_tensor_right0
      (f := (.identity (Cat.flatAddr s.program pD, false) : CExpr Pd.R.signature)) hD))
    rw [shiftB_shiftB, shiftB_shiftB] at this
    have e : leafCount (CExpr.identity (Cat.flatAddr s.program pD, false) : CExpr Pd.R.signature) +
        (leafCount X1 + leafCount X6) = leafCount X6 + leafCount X1 +
          leafCount (CExpr.identity (Cat.flatAddr s.program pD, false) : CExpr Pd.R.signature) := by omega
    rwa [e] at this

end SymPlGH.Paper.Section14Record
