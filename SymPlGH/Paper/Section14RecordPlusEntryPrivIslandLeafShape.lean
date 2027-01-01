module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoCopiesRecord
public import SymPlGH.Paper.Section14RecordPlusEntryDecoderLeafHalf

/-!
# The chain of a letter of a decoder leaf (Section 14.10, Lemma 14.47; Lemma 14.37)

The enlarged leaf of a listed readout (`decoderLeafC`): the decoder read on `Z` beside the identity of `Aᵛ`, capped
against `Aᵛ` between the identities of the rails, followed by the leaf table. At a position of an expression the chain
of the letter `k` of the target of its leaf table (`islLeafChain`) is found: from the letter `k` of the reader of the
outputs of the decoder, along the band of the inner composite to the letter `k` of the identity of `Z`, along the band
of the leaf to the source letter `k + 1` of the table, and across the table; its start carries the variable `k` after
the variables of the reader of the inputs and of the occurrence of the decoder (`islLeafChain_decoderLeafC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)

/-- The leaf of the decoder leaf at an index, read at a position. -/
theorem leaf_at_posAt {c d : CExpr R₀.signature} {o i vb : ℕ} (h : PosAt c d o i vb) {e : ℕ × CExpr R₀.signature}
    (he : e ∈ leavesFrom d o) : ∀ e' ∈ leavesFrom c 0, e'.1 = e.1 → e' = e := fun e' he' h1 =>
  leavesFrom_eq_of_fst he' (leavesFrom_posAt h e he) h1

/-- **The chain of the letter `k` of a decoder leaf** at a position of an expression, when the port of `Aᵛ` has one
letter, `k` is a letter of `Z` and of the outputs of the decoder but the last, the empty port has no letter, and the
leaf continues the letter `k` of its target from the letter `k + 1` of its source. -/
theorem islLeafChain_decoderLeafC {c : CExpr R₀.signature} {kd : Fin R₀.signature.coupons} {pV pw pe : ℕ × Bool}
    {pa l : ℕ} {p₁ p₀ : ℕ × Bool} {o₀ i₀ vb₀ : ℕ} (hpos : PosAt c (decoderLeafC kd pV pw pe pa l p₁ p₀) o₀ i₀ vb₀)
    (hV : (portWordAt ws pV).length = 1) (he : (portWordAt ws pe).length = 0) {k : ℕ}
    (hk : k < (portWordAt ws pw).length) (hko : k < ((R₀.signature.output kd).dropLast).length)
    (hs : 1 + k < (portWordAt ws p₁).length) (hcont : tableCont ws p₁ (portWordAt ws p₁).length k = 1 + k) :
    islLeafChain ws c (o₀ + 10) p₁ k = some (vb₀ + (R₀.signature.input kd).length + 1 + k,
      [(some (FlowStep.band (i₀ + 1) k), true), (some (FlowStep.band i₀ (1 + k)), true),
        (some (FlowStep.cross (o₀ + 10) k), true)]) := by
  set D := decoderLeafC kd pV pw pe pa l p₁ p₀ with hD
  -- the two composites of the decoder leaf
  have hc0 : (compPairs ws D o₀)[0]? = some ((runTgt ws (CExpr.tensor (S := R₀.signature) (.identity pV) (.tensor (.comp (.tensor
      (decoderExpr kd pa) (.identity pV)) (.tensor (.identity pw) (.tensor (.cap pV) (.identity pe))))
      (.identity (pa, false)))) o₀).map Prod.fst, (runSrc ws (CExpr.table (S := R₀.signature) l p₁ p₀) (o₀ + 10)).map Prod.fst) := by
    simp [hD, decoderLeafC, compPairs, leafCount, decoderExpr]
  have hc1 : (compPairs ws D o₀)[1]? = some ((runTgt ws (CExpr.tensor (decoderExpr kd pa) (.identity pV)) (o₀ + 1)).map
      Prod.fst, (runSrc ws (CExpr.tensor (S := R₀.signature) (.identity pw) (.tensor (.cap pV) (.identity pe))) (o₀ + 6)).map Prod.fst) := by
    simp [hD, decoderLeafC, compPairs, leafCount, decoderExpr]
  -- the letters at the places
  have hT0 : ((runTgt ws (CExpr.tensor (S := R₀.signature) (.identity pV) (.tensor (.comp (.tensor (decoderExpr kd pa) (.identity pV))
      (.tensor (.identity pw) (.tensor (.cap pV) (.identity pe)))) (.identity (pa, false)))) o₀).map
      Prod.fst)[1 + k]? = some (o₀ + 6, k) := by
    simp [runTgt, leafCount, decoderExpr, lettersAt, hV, he, List.getElem?_append_right, List.getElem?_append_left,
      hk, Nat.add_comm 1 k]
  have hS0 : ((runSrc ws (CExpr.table (S := R₀.signature) l p₁ p₀) (o₀ + 10)).map Prod.fst)[1 + k]? =
      some (o₀ + 10, tableCont ws p₁ (portWordAt ws p₁).length k) := by
    rw [hcont]
    simp [runSrc, lettersAt, hs]
  have hT1 : ((runTgt ws (CExpr.tensor (decoderExpr kd pa) (.identity pV)) (o₀ + 1)).map Prod.fst)[k]? =
      some (o₀ + 3, ((R₀.signature.output kd).dropLast).length + k) := by
    have hko' : k < (R₀.signature.output kd).length - 1 := by simpa using hko
    simp only [runTgt, leafCount, decoderExpr, lettersAt, List.map_append, List.map_map]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    simp only [List.getElem?_map, List.getElem?_range hko', Option.map_some, Function.comp_apply]
    simp [List.getElem?_range hko']
  have hS1 : ((runSrc ws (CExpr.tensor (S := R₀.signature) (.identity pw) (.tensor (.cap pV) (.identity pe))) (o₀ + 6)).map Prod.fst)[k]? =
      some (o₀ + 6, k) := by
    simp [runSrc, lettersAt, List.getElem?_append_left, hk]
  have hb1 := bandNbrs_posAt hpos hc0 hT0 hS0
  have hb2 := bandNbrs_posAt hpos hc1 hT1 hS1
  rw [Nat.add_zero] at hb1
  -- the leaves of the two letters are no caps
  have hoff1 : ∀ e ∈ leavesFrom c 0, e.1 = (o₀ + 10, tableCont ws p₁ (portWordAt ws p₁).length k).1 →
      ∀ w, e.2 ≠ .cap w := by
    intro e hec h1 w hw
    have hm : (o₀ + 10, (CExpr.table l p₁ p₀ : CExpr R₀.signature)) ∈ leavesFrom D o₀ := by
      simp [hD, decoderLeafC, leavesFrom, leafCount, decoderExpr]
    have := leaf_at_posAt hpos hm e hec h1
    rw [this] at hw
    cases hw
  have hoff2 : ∀ e ∈ leavesFrom c 0, e.1 = (o₀ + 6, k).1 → ∀ w, e.2 ≠ .cap w := by
    intro e hec h1 w hw
    have hm : (o₀ + 6, (CExpr.identity pw : CExpr R₀.signature)) ∈ leavesFrom D o₀ := by
      simp [hD, decoderLeafC, leavesFrom, leafCount, decoderExpr]
    have := leaf_at_posAt hpos hm e hec h1
    rw [this] at hw
    cases hw
  have hp1 := bandTlPartner_eq ws hoff1 hb1
  have hp2 := bandTlPartner_eq ws hoff2 hb2
  -- the variable of the start
  have hvm : ((o₀ + 3, ((R₀.signature.output kd).dropLast).length + k),
      vb₀ + (R₀.signature.input kd).length + 1 + k) ∈ varLetters c 0 0 := by
    refine varLetters_posAt hpos _ ?_
    have hko' : k < (R₀.signature.output kd).length - 1 := by simpa using hko
    simp [hD, decoderLeafC, varLetters, leafCount, decoderExpr, nVars, CExpr.varKinds, hko']
  have hva : varAt c (o₀ + 3, ((R₀.signature.output kd).dropLast).length + k) =
      some (vb₀ + (R₀.signature.input kd).length + 1 + k) := by
    unfold varAt
    cases hf : (varLetters c 0 0).find? (fun p => p.1 == (o₀ + 3, ((R₀.signature.output kd).dropLast).length + k)) with
    | none =>
        have := List.find?_eq_none.mp hf _ hvm
        simp at this
    | some p =>
        have hp := List.mem_of_find?_eq_some hf
        have h1 : p.1 = (o₀ + 3, ((R₀.signature.output kd).dropLast).length + k) := by simpa using List.find?_some hf
        obtain ⟨px, pv⟩ := p
        simp only at h1
        subst h1
        simp only [Option.map_some]
        rw [varLetters_unique c 0 0 hp hvm]
  unfold islLeafChain
  rw [hp1]
  simp only [Option.bind_some]
  rw [hp2]
  simp only [Option.bind_some, hva, Option.map_some, Nat.add_zero]

/-! ## The decoder leaves of an island core -/

section Core

/-- **A listed readout of a tree at the index of its written words**: the readout `.dec l Z` at the index `k'` of
the tree whose written words start at `k`. -/
inductive DecIn : GTree → ℕ → ℕ → ℕ → Word → Prop
  | dec (l : ℕ) (Z : Word) (k : ℕ) : DecIn (.dec l Z) k k l Z
  | prodL {a b : GTree} {k k' l : ℕ} {Z : Word} : DecIn a k k' l Z → DecIn (.prod a b) k k' l Z
  | prodR {a b : GTree} {k k' l : ℕ} {Z : Word} : DecIn b (k + a.islandWords) k' l Z → DecIn (.prod a b) k k' l Z
  | strip {Y : Word} {c : GTree} {k k' l : ℕ} {Z : Word} : DecIn c (k + 3) k' l Z → DecIn (.strip Y c) k k' l Z

variable {n : ℕ} {S : CouponSignature n} (I : IslandPorts S) (leafL : ℕ → Bool)

/-- **A leaf table of an island body with a leaf label is the last leaf of a decoder leaf at a position.** -/
theorem islandBody_decLeaf (hDp : leafL I.labDp = false) (hSl : ∀ Y, leafL (I.labSl Y) = false) :
    ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e → ∀ (o₁ : ℕ) {o l : ℕ} {s t : ℕ × Bool},
      (o, CExpr.table l s t) ∈ leavesFrom e o₁ → leafL l = true →
        ∃ (Zw : Word) (k' l' : ℕ) (kd : Fin S.coupons) (o₀ i₀ vb₀ : ℕ), I.dec l' = some kd ∧ l = I.labDl Zw ∧
          PosAt e (decoderLeafC kd I.aV (I.wp k') I.empty I.a (I.labDl Zw) (I.wp (k' + 1)) (I.wp k')) o₀ i₀ vb₀ ∧
          o = o₁ + o₀ + 10 ∧ s = I.wp (k' + 1) ∧ t = I.wp k' ∧ DecIn g k k' l' Zw
  | .unit, _, _, h, _, _, _, _, _, _, _ => by simp [islandBody] at h
  | .prod a b, k, e, h, o₁, o, l, s, t, he, hl => by
      unfold islandBody at h
      cases ha : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => rw [ha, hb] at h; cases h
          | some eb =>
              rw [ha, hb] at h
              cases h
              obtain ⟨Zw, k', l', kd, o₀, i₀, vb₀, h1, h2, hp, h3, h4, h5, h6⟩ :=
                islandBody_decLeaf hDp hSl b _ _ hb o₁ he hl
              exact ⟨Zw, k', l', kd, o₀, i₀, vb₀, h1, h2, hp, h3, h4, h5, .prodR h6⟩
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha, hb] at h
              cases h
              obtain ⟨Zw, k', l', kd, o₀, i₀, vb₀, h1, h2, hp, h3, h4, h5, h6⟩ :=
                islandBody_decLeaf hDp hSl a _ _ ha o₁ he hl
              exact ⟨Zw, k', l', kd, o₀, i₀, vb₀, h1, h2, hp, h3, h4, h5, .prodL h6⟩
          | some eb =>
              rw [ha, hb] at h
              cases h
              simp only [leavesFrom, List.mem_append, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq,
                leafCount] at he
              rcases he with ⟨-, rfl, -, -⟩ | he | he
              · rw [hDp] at hl; cases hl
              · obtain ⟨Zw, k', l', kd, o₀, i₀, vb₀, h1, h2, hp, h3, h4, h5, h6⟩ :=
                  islandBody_decLeaf hDp hSl a _ _ ha _ he hl
                refine ⟨Zw, k', l', kd, 1 + o₀, 1 + i₀, 0 + vb₀, h1, h2, ?_, by omega, h4, h5, .prodL h6⟩
                exact PosAt.trans (PosAt.tens_l (PosAt.compR (c := CExpr.comp (.table I.labDp I.leg I.leg2)
                  (.tensor ea eb)) .refl)) hp
              · obtain ⟨Zw, k', l', kd, o₀, i₀, vb₀, h1, h2, hp, h3, h4, h5, h6⟩ :=
                  islandBody_decLeaf hDp hSl b _ _ hb _ he hl
                refine ⟨Zw, k', l', kd, 1 + leafCount ea + o₀, 1 + nComp ea + i₀, nVars ea + vb₀, h1, h2, ?_,
                  by omega, h4, h5, .prodR h6⟩
                have := PosAt.trans (PosAt.tens_r (PosAt.compR (c := CExpr.comp (.table I.labDp I.leg I.leg2)
                  (.tensor ea eb)) .refl)) hp
                simpa [leafCount, nComp, nVars, CExpr.varKinds, Nat.add_assoc] using this
  | .strip Y c, k, e, h, o₁, o, l, s, t, he, hl => by
      unfold islandBody at h
      cases hc : islandBody I c (k + 3) with
      | none => rw [hc] at h; cases h
      | some ec =>
          rw [hc] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          simp only [leavesFrom, List.mem_append, List.mem_singleton, Prod.mk.injEq, leafCount] at he
          rcases he with ⟨-, h0⟩ | h0 | he | h0
          · cases h0; rw [hSl] at hl; cases hl
          · cases h0.2
          · obtain ⟨Zw, k', l', kd, o₀, i₀, vb₀, h1, h2, hp, h3, h4, h5, h6⟩ :=
              islandBody_decLeaf hDp hSl c _ _ hc _ he hl
            refine ⟨Zw, k', l', kd, 2 + o₀, 1 + i₀, 0 + vb₀, h1, h2, ?_, by omega, h4, h5, .strip h6⟩
            have := PosAt.trans (PosAt.tens_l (PosAt.tens_r (PosAt.compR (c := CExpr.comp
              (.table (I.labSl Y) I.leg (I.wp (k + 2))) (.tensor (.identity (I.wp k)) (.tensor ec
                (.identity (I.wp (k + 1)))))) .refl))) hp
            simpa [leafCount, nComp, nVars, CExpr.varKinds, Nat.add_assoc] using this
          · cases h0.2
  | .dec l' Zw, k, e, h, o₁, o, l, s, t, he, hl => by
      unfold islandBody at h
      cases hd : I.dec l' with
      | none => rw [hd] at h; cases h
      | some kd =>
          have hD := islandBody_dec I l' k Zw hd
          rw [islandBody, h] at hD
          cases hD
          simp [decoderLeafC, decoderExpr, leavesFrom, leafCount] at he
          obtain ⟨ho, rfl, rfl, rfl⟩ := he
          exact ⟨Zw, k, l', kd, 0, 0, 0, hd, rfl, .refl, by omega, rfl, rfl, .dec l' Zw k⟩
/-- **A leaf table of an island core with a leaf label is the last leaf of a decoder leaf at a position.** -/
theorem islandCore_decLeaf (hDp : leafL I.labDp = false) (hSl : ∀ Y, leafL (I.labSl Y) = false)
    (hCl : leafL I.labCl = false) (hCu : leafL I.labCu = false) {pN : ℕ × Bool} {g : GTree} {J : CExpr S}
    (h : islandCore I pN g = some J) (o₁ : ℕ) {o l : ℕ} {s t : ℕ × Bool}
    (he : (o, CExpr.table l s t) ∈ leavesFrom J o₁) (hl : leafL l = true) :
    ∃ (Zw : Word) (k' l' : ℕ) (kd : Fin S.coupons) (o₀ i₀ vb₀ : ℕ), I.dec l' = some kd ∧ l = I.labDl Zw ∧
      PosAt J (decoderLeafC kd I.aV (I.wp k') I.empty I.a (I.labDl Zw) (I.wp (k' + 1)) (I.wp k')) o₀ i₀ vb₀ ∧
      o = o₁ + o₀ + 10 ∧ s = I.wp (k' + 1) ∧ t = I.wp k' ∧ DecIn g 0 k' l' Zw := by
  unfold islandCore at h
  cases hb : islandBody I g 0 with
  | none => rw [hb] at h; cases h
  | some e =>
      rw [hb] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp only [leavesFrom, List.mem_append, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq, leafCount] at he
      rcases he with ⟨-, rfl, -, -⟩ | ⟨-, rfl, -, -⟩ | he
      · rw [hCl] at hl; cases hl
      · rw [hCu] at hl; cases hl
      · obtain ⟨Zw, k', l', kd, o₀, i₀, vb₀, h1, h2, hp, h3, h4, h5, h6⟩ :=
          islandBody_decLeaf I leafL hDp hSl g 0 e hb _ he hl
        refine ⟨Zw, k', l', kd, 2 + o₀, 2 + i₀, 0 + vb₀, h1, h2, ?_, by omega, h4, h5, h6⟩
        have := PosAt.trans (PosAt.compR (PosAt.compR (c := CExpr.comp (.table I.labCl pN I.root)
          (.comp (.table I.labCu I.root I.leg) e)) .refl)) hp
        simpa [leafCount, nComp, nVars, CExpr.varKinds, Nat.add_assoc] using this

end Core

/-! ## The chains of the leaves of an expression -/

section Leaves

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)

/-- **The decoder leaves of an island core**: every leaf table with a leaf label is the last leaf of a decoder leaf at
a position, whose port of `Aᵛ` has one letter, whose empty port has none, whose target is read by its identity of
`Z`, and whose decoder has more outputs than letters in the target. -/
def DecLeaves (leafL : ℕ → Bool) (J : CExpr R₀.signature) : Prop :=
  ∀ (o₁ o l : ℕ) (s t : ℕ × Bool), (o, CExpr.table l s t) ∈ leavesFrom J o₁ → leafL l = true →
    ∃ (kd : Fin R₀.signature.coupons) (pV pe : ℕ × Bool) (pa o₀ i₀ vb₀ : ℕ),
      PosAt J (decoderLeafC kd pV t pe pa l s t) o₀ i₀ vb₀ ∧ o = o₁ + o₀ + 10 ∧
      (portWordAt ws pV).length = 1 ∧ (portWordAt ws pe).length = 0 ∧
      (portWordAt ws t).length ≤ ((R₀.signature.output kd).dropLast).length

/-- **The chain of every letter of every leaf of an expression is found** (Lemma 14.47): when the leaves
outside the island cores are no leaf tables and the island cores have their decoder leaves, the chain of the letter
`k` of the target of a leaf table that passes it (`islLeafChain`) starts at the reader of the outputs of its decoder
and runs along the bands of the decoder leaf. -/
theorem islLeafChain_found (leafL : ℕ → Bool) {island : CExpr R₀.signature → Bool}
    {Lf : CExpr R₀.signature → Prop} {c : CExpr R₀.signature} (hLO : LeavesOut island Lf (DecLeaves ws leafL) c)
    (hLf : ∀ l a b, Lf (.table l a b) → leafL l = false) {o l : ℕ} {s t : ℕ × Bool}
    (he : (o, CExpr.table l s t) ∈ leavesFrom c 0) (hl : leafL l = true) {k : ℕ} (hk : k < (portWordAt ws t).length)
    (hs : 1 + k < (portWordAt ws s).length) (hcont : tableCont ws s (portWordAt ws s).length k = 1 + k) :
    ∃ (v i₀ : ℕ), islLeafChain ws c o s k = some (v, [(some (FlowStep.band (i₀ + 1) k), true),
      (some (FlowStep.band i₀ (1 + k)), true), (some (FlowStep.cross o k), true)]) := by
  obtain ⟨J, o', i', vb', hJ, -, hcore, hJe⟩ := leaf_in_core c hLO 0 he (fun h => by
    have := hLf l s t h; rw [hl] at this; cases this)
  obtain ⟨kd, pV, pe, pa, o₀, i₀, vb₀, hp, ho, hV, hpe, hout⟩ := hcore _ _ _ _ _ hJe hl
  have hpos := PosAt.trans hJ hp
  have h := islLeafChain_decoderLeafC ws hpos hV hpe hk (by omega) hs hcont
  rw [show o' + o₀ + 10 = o by omega] at h
  exact ⟨_, _, h⟩

/-- **An island core has its decoder leaves** (`DecLeaves`), when its port of `Aᵛ` has one letter, its empty port has
none, and the decoder of every leaf has more outputs than letters in its target. -/
theorem islandCore_decLeaves {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)
    (I : IslandPorts R₀.signature) (leafL : ℕ → Bool) (hDp : leafL I.labDp = false)
    (hSl : ∀ Y, leafL (I.labSl Y) = false) (hCl : leafL I.labCl = false) (hCu : leafL I.labCu = false)
    (hV : (portWordAt ws I.aV).length = 1) (hE : (portWordAt ws I.empty).length = 0)
    {pN : ℕ × Bool} {g : GTree} {J : CExpr R₀.signature}
    (hZ : ∀ (k' l' : ℕ) (Zw : Word) (kd : Fin R₀.signature.coupons), DecIn g 0 k' l' Zw → I.dec l' = some kd →
      (portWordAt ws (I.wp k')).length ≤ ((R₀.signature.output kd).dropLast).length)
    (h : islandCore I pN g = some J) :
    DecLeaves ws leafL J := by
  intro o₁ o l s t he hl
  obtain ⟨Zw, k', l', kd, o₀, i₀, vb₀, h1, rfl, hp, h3, rfl, rfl, h6⟩ :=
    islandCore_decLeaf I leafL hDp hSl hCl hCu h o₁ he hl
  exact ⟨kd, I.aV, I.empty, I.a, o₀, i₀, vb₀, hp, h3, hV, hE, hZ k' l' Zw kd h6 h1⟩

end Leaves

end SymPlGH.Paper.Section14Record
