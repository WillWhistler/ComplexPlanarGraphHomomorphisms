module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripStart
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitTree

/-!
# Every strip of an island core in a hole is reached along a chain following the value of its cup (Section 14.10,
Lemma 14.47; Lemma 14.37)

A hole of the first filling holding a detached node of `D⁺` (its inclusion, the tree `tm` after the unit of the
equality tensor between the identities of the colour wires, then the rail) and the hole of the second filling its
island core (the identity of the empty word beside the legs of the bank wire, the closure, the unit of the enlarged
COPY and the enlarged tree `body`): the inclusion and the unit have no cup, so the cups of the tree are the first cups
of the node, shifted (`cupOffs_detachedE`); the legs, the closure and the unit have no strip, so the strips of the
island core are those of the enlarged tree, shifted (`stripOffs_islandE`). So the strip `n` of the island core, read
from its leaf in the hole, is reached from every start whose chains splice, along a chain following the value of the
chain to the letter of the cup `2n + 1` of the node at the same place (`stripBranch_hole`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Offsets

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

theorem cupOffs_identity (p : ℕ × Bool) (o : ℕ) : cupOffs (CExpr.identity (S := R₀.signature) p) o = [] := by
  simp [cupOffs, leavesFrom]

theorem stripOffs_identity (stripL : ℕ → Bool) (p : ℕ × Bool) (o : ℕ) :
    stripOffs stripL (CExpr.identity (S := R₀.signature) p) o = [] := by
  simp [stripOffs, leavesFrom]

theorem stripOffs_table_false (stripL : ℕ → Bool) {l : ℕ} (hl : stripL l = false) (s t : ℕ × Bool) (o : ℕ) :
    stripOffs stripL (CExpr.table (S := R₀.signature) l s t) o = [] := by
  simp [stripOffs, leavesFrom, hl]

/-- **The cups of a detached node of `D⁺` begin with the cups of its tree**, shifted past the inclusion, the identity
of the dual colour wire and the unit of the equality tensor, when the inclusion and the unit have no cup. -/
theorem cupOffs_detachedE (incl one tm R : CExpr R₀.signature) (cpT cpF : ℕ × Bool) (hincl : cupOffs incl 0 = [])
    (hone : cupOffs one 0 = []) :
    cupOffs (.comp incl (.comp (.tensor (.identity cpT) (.tensor (.comp one tm) (.identity cpF))) R)) 0 =
      (cupOffs tm 0).map (· + (leafCount incl + 1 + leafCount one)) ++
        cupOffs R (leafCount incl + (1 + (leafCount one + leafCount tm + 1))) := by
  simp only [cupOffs_comp, cupOffs_tensor, cupOffs_identity, hincl]
  rw [cupOffs_shift one, hone, cupOffs_shift tm]
  simp only [leafCount, List.map_nil, List.nil_append, List.append_nil, Nat.zero_add]

/-- **The strips of an island core are the strips of its enlarged tree**, shifted past the identity of the empty
word, the legs of the bank wire, the closure and the unit of the enlarged COPY, when the legs have no strip and the
closure and the unit no strip label. -/
theorem stripOffs_islandE (stripL : ℕ → Bool) (pe : ℕ × Bool) (rd body : CExpr R₀.signature) (lCl lCu : ℕ)
    (pN rt lg : ℕ × Bool) (hrd : stripOffs stripL rd 0 = []) (hCl : stripL lCl = false) (hCu : stripL lCu = false) :
    stripOffs stripL (.tensor (.identity pe) (.comp rd (.comp (.table lCl pN rt) (.comp (.table lCu rt lg) body)))) 0 =
      (stripOffs stripL body 0).map (· + (1 + leafCount rd + 1 + 1)) := by
  simp only [stripOffs_comp, stripOffs_tensor, stripOffs_identity, stripOffs_table_false stripL hCl,
    stripOffs_table_false stripL hCu]
  rw [stripOffs_shift stripL rd, hrd, stripOffs_shift stripL body]
  simp only [leafCount, List.map_nil, List.nil_append, Nat.zero_add]

end Offsets

theorem PosAtL.congr_ov {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
    {outP : CExpr R₀.signature → H} {ρ : H} {c d : CExpr R₀.signature} {o o' i vb vb' : ℕ} {ρd : H}
    (h : PosAtL outP ρ c d o i vb ρd) (ho : o = o') (hv : vb = vb') : PosAtL outP ρ c d o' i vb' ρd := by
  subst ho hv; exact h

section Placed

variable {n : ℕ} {S : CouponSignature n} {I : IslandPorts S} {ws : WordProgram} {W : ℕ → Word}
  {leafP : Letter → ℕ × Bool} {A : Letter} {Zw : ℕ → Word}

theorem length_portWord_dual (W : ℕ → Word) (y : ℕ × Bool) :
    (SymPlGH.Record.Direct.portWord W (y.1, !y.2)).length = (SymPlGH.Record.Direct.portWord W y).length := by
  unfold SymPlGH.Record.Direct.portWord
  cases y.2 <;> simp [length_dualWord]

/-- **The target word of a strip of a placed tree is its word, the leg word and the word again**, in lengths: at a
strip of the tree read on its strings at the written word `k'`, the word `k' + 2` is as long as twice the word `k'`
and the word of the legs. -/
theorem stripIn_placed (word : ℕ → Word) (lab : ℕ → ℕ) :
    ∀ (g : GPTree) (k : ℕ), IslandPlaced I ws W leafP A Zw k g → ∀ {k' : ℕ} {Y : Word} {c : GTree},
      StripIn (g.toG word lab Zw) k k' Y c →
      (portWordAt ws (I.wp (k' + 2))).length =
        2 * (portWordAt ws (I.wp k')).length + (SymPlGH.Record.Direct.crossWord W (legPorts leafP A)).length
  | .unit, _, _, _, _, _, h => by cases h
  | .dec _, _, _, _, _, _, h => by cases h
  | .prod a b, k, hp, k', Y, c, h => by
      cases h with
      | prodL h => exact stripIn_placed word lab a k (islandPlaced_prod hp).1 h
      | prodR h =>
          rw [GPTree.islandWords_toG] at h
          exact stripIn_placed word lab b _ (islandPlaced_prod hp).2 h
  | .strip y c₀, k, hp, k', Y, c, h => by
      obtain ⟨hc, h0, -, h2⟩ := islandPlaced_strip hp
      cases h with
      | here =>
          rw [h0, h2]
          simp only [SymPlGH.Record.Direct.crossWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append, length_portWord_dual]
          omega
      | inner h => exact stripIn_placed word lab c₀ (k + 3) hc h

end Placed

variable {Q : PlusData} (Cat : PlusCatalogue Q) {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = Q.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {carries : Fin Q.R.signature.coupons → Bool}
  {X X' : CompressedExpansion Q.R.signature} {ws ws' ws₀ : WordProgram}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {y y' t t' : List (Fin d)} {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {sm : Fin Q.R.letters → Bool} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {K : SiteCtx Q.R.signature} {σ : TSel Q.R.readerCount}

set_option hygiene false in
local notation "𝐓𝐩" => chainTransport T code act (inPC T X ws) (outPC T X ws) X ws 1 K.fillL y
set_option hygiene false in
local notation "𝐓𝐪" => chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR y'
set_option hygiene false in
local notation "𝐋𝐒" => LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR
set_option hygiene false in
local notation "𝐋𝐎" => LetterChainOK ws passes K.fillL

variable (hlo : X'.letterOf = X.letterOf)
  (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
    0 0 0 0 1 σ)

include hlo hM in
/-- **Every strip of the island core in a hole is reached along a chain following the value of its cup** (Lemma
14.47): at a hole holding a detached node of `D⁺` and its island core, the tree `tm` and the enlarged tree
`body` with their strips matched (`StripPart`) and the tuples matched on their island sites, every letter of the target
of `tm` joined to the letter at its place of the target of the hole by a chain of move `1`, the strip `n` of the island
core at its leaf `os` (a strip table on the target `I.wp (k₁ + 2)` and the identity of `I.wp k₁` after it) stands for
the cup `2n + 1` of the node at its leaf `oc`: every chain of the first filling to the letter `k` of that cup following
`Φ` from a start whose chains splice gives a chain with share steps of the second filling to the letter `k` of `Y` of
the target of the strip table following `Φ`. -/
theorem stripBranch_hole (hactOne : ∀ t, act t 1 = 1) (fc : Fin Q.R.signature.coupons → Bool) (c₁ : Fin d)
    (I : IslandPorts Q.R.signature) (stripL : ℕ → Bool) (cs : Bool) {incl one tm R rd body : CExpr Q.R.signature}
    {cpT cpF pe pN : ℕ × Bool} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K 0 0 1 0 0
      (.comp incl (.comp (.tensor (.identity cpT) (.tensor (.comp one tm) (.identity cpF))) R))
      (.tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body))))
      vbE vbE' ρE oE oE')
    (hincl : cupOffs incl 0 = []) (hone : cupOffs one 0 = []) (hrd : stripOffs stripL rd 0 = [])
    (hCl : stripL I.labCl = false) (hCu : stripL I.labCu = false)
    (hcol : outPC T X ws (.identity cpF) = 1) (hemp : portWordAt ws' pe = [])
    (hSP : StripPart Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs tm body)
    (hR : ∀ (q : ℕ) (x : ℕ × ℕ), ((runTgt ws tm (oE + (leafCount incl + 1 + leafCount one)))[q]?).map Prod.fst =
        some x →
      ∃ (b : ℕ × ℕ) (sT : List (FlowStep × Bool)),
        holeBnd ws (.comp incl (.comp (.tensor (.identity cpT) (.tensor (.comp one tm) (.identity cpF))) R)) oE false q =
          some b ∧ LetterChainOK ws passes K.fillL b sT x ∧ 𝐓𝐩 sT = 1)
    (hval : ValidT fc c₁ tm body ((y.drop (vbE + (nVars incl + nVars one))).take (nVars tm))
      ((y'.drop (vbE' + nVars rd)).take (nVars body)))
    {n os : ℕ} (hn : (stripOffs stripL
      (.tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body))))
        0)[n]? = some os) :
    ∃ (oc : ℕ) (Yw : Word) (k₁ osb : ℕ), os = osb + (1 + leafCount rd + 1 + 1) ∧
      (osb, CExpr.table (I.labSl Yw) I.leg (I.wp (k₁ + 2))) ∈ leavesFrom body 0 ∧
      (osb + 1, CExpr.identity (I.wp k₁)) ∈ leavesFrom body 0 ∧
      (cupOffs (.comp incl (.comp (.tensor (.identity cpT) (.tensor (.comp one tm) (.identity cpF))) R)) 0)[2 * n + 1]? =
        some oc ∧
      (∃ Y : ℕ × Bool, (oc, CExpr.cup Y) ∈ leavesFrom
          (.comp incl (.comp (.tensor (.identity cpT) (.tensor (.comp one tm) (.identity cpF))) R)) 0 ∧
        (portWordAt ws' (I.wp k₁)).length = (portWordAt ws Y).length) ∧
      (os, CExpr.table (I.labSl Yw) I.leg (I.wp (k₁ + 2))) ∈ leavesFrom
        (.tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body))))
          0 ∧
      (os + 1, CExpr.identity (I.wp k₁)) ∈ leavesFrom
        (.tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body))))
          0 ∧
      ∀ k < (portWordAt ws' (I.wp k₁)).length, ∀ (x₀ : ℕ × ℕ) (Φ : Equiv.Perm (Σ s, Fin (RT.slots s)))
        (St : ℕ × ℕ → Prop),
        (∀ (s : List (FlowStep × Bool)) (z z' : ℕ × ℕ), 𝐋𝐎 x₀ s z → EndCorr T X ws ws' K 1 z z' →
          ∃ u' s', St u' ∧ 𝐋𝐒 u' s' z' ∧ 𝐓𝐪 s' = 𝐓𝐩 s) →
        PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 K.fillL y x₀ (oE + oc, k) Φ →
        (∀ a, LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 K.fillL 0 x₀ a → ∀ u', St u' →
          ∃ a', LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 u' a' ∧
            RT.letterSort a' = RT.letterSort a) →
        ∃ (u' : ℕ × ℕ) (s' : List (Option FlowStep × Bool)) (a a' : Fin RT.letters), St u' ∧
          𝐋𝐒 u' s' (oE' + os, (portWordAt ws' I.leg).length + k) ∧
          LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 u' a ∧
          Follows (𝐓𝐪 s') Φ a a' := by
  set e : CExpr Q.R.signature :=
    .comp incl (.comp (.tensor (.identity cpT) (.tensor (.comp one tm) (.identity cpF))) R) with he
  set e' : CExpr Q.R.signature :=
    .tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body)))
    with he'
  -- the tree in the node and the enlarged tree in the island core, at the right lift of the hole
  have hTm : ∃ iT, PosAtL (outPC T X ws) ρE e tm (leafCount incl + 1 + leafCount one) iT
      (nVars incl + nVars one) ρE := by
    have h := ((((PosAtL.refl (outP := outPC T X ws) (ρ := ρE) (c := e)).compR).compL).tens_r).tens_l.compR
    rw [hcol] at h
    simp only [permLift, inv_one, one_mul] at h
    exact ⟨_, h.congr_ov (by simp [leafCount]) (by simp [nVars, CExpr.varKinds])⟩
  obtain ⟨iT, hTm⟩ := hTm
  have hBd : ∃ iB, PosAtL (outPC T X' ws') ρE e' body (1 + leafCount rd + 1 + 1) iB (nVars rd) ρE := by
    have h := ((((PosAtL.refl (outP := outPC T X' ws') (ρ := ρE) (c := e')).tens_r).compR).compR).compR
    exact ⟨_, h.congr_ov (by simp [leafCount]) (by simp [nVars, CExpr.varKinds])⟩
  obtain ⟨iB, hBd⟩ := hBd
  have hP : ∀ q, holeBnd ws' e' oE' false q =
      ((runTgt ws' body (oE' + (1 + leafCount rd + 1 + 1)))[q]?).map Prod.fst := by
    intro q
    simp only [he', holeBnd, runTgt, lettersAt, hemp, List.length_nil, List.range_zero, List.map_nil,
      List.nil_append]
    congr 3
    simp only [leafCount]
    omega
  -- the strip `n` of the island core is the strip `n` of the enlarged tree
  have hso := stripOffs_islandE stripL pe rd body I.labCl I.labCu pN I.root I.leg hrd hCl hCu
  rw [hso, List.getElem?_map] at hn
  obtain ⟨osb, hosb, rfl⟩ := Option.map_eq_some_iff.mp hn
  have hnl : n < (stripOffs stripL body 0).length := (List.getElem?_eq_some_iff.mp hosb).1
  obtain ⟨osb', oc, Yw, k₁, h1, h2, hl1, hl2, ⟨Y, hYl, hYw⟩, hch⟩ := stripBranchG Cat hlo hM hactOne hH fc c₁ I stripL cs hTm hBd hSP
    hR hP hval hnl
  rw [hosb] at h1
  cases h1
  have hco := cupOffs_detachedE incl one tm R cpT cpF hincl hone
  have hlvB := leavesFrom_posAt hBd.posAt
  have hsh : ∀ x ∈ leavesFrom body 0, (x.1 + (1 + leafCount rd + 1 + 1), x.2) ∈ leavesFrom e' 0 := by
    intro x hx
    refine hlvB _ ?_
    rw [leavesFrom_offShift body 0 (1 + leafCount rd + 1 + 1)]
    exact List.mem_map.mpr ⟨x, hx, by simp⟩
  have hYe : (leafCount incl + 1 + leafCount one + (oc + 2), CExpr.cup Y) ∈ leavesFrom e 0 := by
    refine leavesFrom_posAt hTm.posAt _ ?_
    rw [leavesFrom_offShift tm 0 (leafCount incl + 1 + leafCount one)]
    exact List.mem_map.mpr ⟨_, hYl, by simp; omega⟩
  refine ⟨leafCount incl + 1 + leafCount one + (oc + 2), Yw, k₁, osb, rfl, hl1, hl2, ?_, ⟨Y, hYe, hYw⟩, hsh _ hl1, ?_,
    fun k hk x₀ Φ St hspl hpub hent => ?_⟩
  · rw [hco, List.getElem?_append_left (by
      rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp h2).1), List.getElem?_map, h2]
    simp only [Option.map_some]
    congr 1
    omega
  · have := hsh _ hl2
    rwa [show osb + 1 + (1 + leafCount rd + 1 + 1) = osb + (1 + leafCount rd + 1 + 1) + 1 by omega] at this
  · obtain ⟨u', s', a, a', hu', hs', ha, hf⟩ := hch k hk x₀ Φ St hspl (by
      rw [show oE + (leafCount incl + 1 + leafCount one) + oc + 2 =
        oE + (leafCount incl + 1 + leafCount one + (oc + 2)) by omega]
      exact hpub) hent
    exact ⟨u', s', a, a', hu', by
      rw [show oE' + (osb + (1 + leafCount rd + 1 + 1)) = oE' + (1 + leafCount rd + 1 + 1) + osb by omega]
      exact hs', ha, hf⟩

end SymPlGH.Paper.Section14Record
