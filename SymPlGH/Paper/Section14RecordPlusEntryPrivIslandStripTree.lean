module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripFrontier
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLNodes

/-!
# The strips of an enlarged tree stand for the crossing nodes of the tree (Section 14.10, Lemma 14.47;
Lemma 14.37)

A tree of a detached tree and the enlarged recursion of its tree of the strand have their strips matched
(`StripPart`): the tree has twice as many cups as the enlarged tree has strips, and the strip `n` (in the order of the
leaves) is an enlarged strip on the frontier whose crossing node, on the frontier of the tree at the same right lift
and the same block of the target, has its second cup at the cup `2n + 1`, on a word of the same letters, and whose
subtree and enlarged child write the same letters and have the same top labels at the tuples matched on the island
sites of the whole trees. A crossing node and an enlarged strip around matched trees have their strips matched
(`stripPart_strip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {Q : PlusData} (Cat : PlusCatalogue Q) {RT : RecordDatum Q.L} {H : Type} [Group H]
  (T : LiftedLetters RT Q.R.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (X X' : CompressedExpansion Q.R.signature) (ws ws' ws₀ : WordProgram) (fc : Fin Q.R.signature.coupons → Bool)
  (c₁ : Fin d) (I : IslandPorts Q.R.signature) (stripL : ℕ → Bool) (cs : Bool)

/-- **Tuples matched on the island sites** of a tree and an enlarged tree. -/
def ValidT (F e : CExpr Q.R.signature) (y y' : List (Fin d)) : Prop :=
  y.length = nVars F ∧ y'.length = nVars e ∧ ForcedOK (islandSites fc c₁ F e).2 y ∧
    SrcMatch (islandSites fc c₁ F e).1 y y'

/-- **The strips of an enlarged tree stand for the crossing nodes of a tree**: twice as many cups as strips, and the
strip `n` is an enlarged strip on the frontier whose crossing node is on the frontier of the tree at the same right
lift and block of the target, has its second cup at the cup `2n + 1`, its word of the letters of the word of the strip,
and its subtree with the letters and, at matched tuples, the top labels of the enlarged child. -/
def StripPart (F e : CExpr Q.R.signature) : Prop :=
  (cupOffs F 0).length = 2 * (stripOffs stripL e 0).length ∧
  ∀ n < (stripOffs stripL e 0).length, ∃ (Yw : Word) (k₁ : ℕ) (ec : CExpr Q.R.signature) (os is vbs : ℕ)
    (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature) (oc ic vbc p : ℕ),
    (stripOffs stripL e 0)[n]? = some os ∧ (cupOffs F 0)[2 * n + 1]? = some (oc + 2) ∧
    (∀ ρ : H, ∃ ρs : H, TgtIn ws' (outPC T X' ws') e ρ (stripNodeC I Yw k₁ ec) os is vbs ρs p ∧
      TgtIn ws (outPC T X ws) F ρ (Cat.crossNodeC ws₀ cs Y Yd cj) oc ic vbc ρs p) ∧
    (portWordAt ws' (I.wp k₁)).map X'.letterOf = (portWordAt ws Y).map X.letterOf ∧
    (portWordAt ws' (I.wp (k₁ + 1))).map X'.letterOf = (portWordAt ws Yd).map X.letterOf ∧
    (portWordAt ws' (I.wp k₁)).length ≤ (portWordAt ws' (I.wp (k₁ + 2))).length ∧
    outLettersC X' ws' ec = outLettersC X ws cj ∧
    ∀ y y', ValidT fc c₁ F e y y' → ∀ ρ' : H,
      topCL code act (inPC T X' ws') (outPC T X' ws') ec ((y'.drop vbs).take (nVars ec)) ρ' =
        topCL code act (inPC T X ws) (outPC T X ws) cj ((y.drop vbc).take (nVars cj)) ρ'

theorem cupOffs_crossNodeC (cj : CExpr Q.R.signature) (Y Yd : ℕ × Bool) :
    cupOffs (Cat.crossNodeC ws₀ cs Y Yd cj) 0 = [1, 2] ++ (cupOffs cj 0).map (· + 16) := by
  rw [← cupOffs_shift]
  simp [PlusCatalogue.crossNodeC, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.idPorts,
    PlusCatalogue.crossPinv, PlusCatalogue.crossProgram, cupOffs, leavesFrom, leafCount, List.filterMap_append]

theorem stripOffs_stripNodeC (Yw : Word) (k₁ : ℕ) (ec : CExpr Q.R.signature) (hl : stripL (I.labSl Yw) = true) :
    stripOffs stripL (stripNodeC I Yw k₁ ec) 0 = [0] ++ (stripOffs stripL ec 0).map (· + 2) := by
  rw [← stripOffs_shift]
  simp [stripNodeC, stripOffs, leavesFrom, leafCount, List.filterMap_append, hl]

theorem islandSites_crossNodeC_stripNodeC (cj ec : CExpr Q.R.signature) (Y Yd : ℕ × Bool) (Yw : Word) (k₁ : ℕ) :
    islandSites fc c₁ (Cat.crossNodeC ws₀ cs Y Yd cj) (stripNodeC I Yw k₁ ec) = islandSites fc c₁ cj ec := by
  have hW : wrapUnits (Cat.crossNodeC ws₀ cs Y Yd cj) = wrapUnits cj := by
    simp [PlusCatalogue.crossNodeC, wrapUnits, wrapUnits_noVars _ (cexprNoVars_crossRight Cat ws₀ cs false [Y])]
  have hD : decoderUnits (stripNodeC I Yw k₁ ec) = decoderUnits ec := by simp [stripNodeC, decoderUnits]
  rw [islandSites_eq_U, islandSites_eq_U, hW, hD]

theorem nVars_crossNodeC (cj : CExpr Q.R.signature) (Y Yd : ℕ × Bool) :
    nVars (Cat.crossNodeC ws₀ cs Y Yd cj) = nVars cj := by
  simp [PlusCatalogue.crossNodeC, EvenProg.nVars_comp, EvenProg.nVars_tensor,
    nVars_of_cexprNoVars _ (cexprNoVars_crossRight Cat ws₀ cs false [Y]), nVars, CExpr.varKinds]

theorem nVars_stripNodeC (Yw : Word) (k₁ : ℕ) (ec : CExpr Q.R.signature) :
    nVars (stripNodeC I Yw k₁ ec) = nVars ec := by
  simp [stripNodeC, EvenProg.nVars_comp, EvenProg.nVars_tensor, nVars, CExpr.varKinds]

/-- **A crossing node and an enlarged strip around matched trees have their strips matched.** -/
theorem stripPart_strip {cj ec : CExpr Q.R.signature} (Y Yd : ℕ × Bool) (Yw : Word) (kk : ℕ)
    (hl : stripL (I.labSl Yw) = true)
    (hw₀ : (portWordAt ws' (I.wp kk)).map X'.letterOf = (portWordAt ws Y).map X.letterOf)
    (hw₁ : (portWordAt ws' (I.wp (kk + 1))).map X'.letterOf = (portWordAt ws Yd).map X.letterOf)
    (hlen : (portWordAt ws' (I.wp kk)).length ≤ (portWordAt ws' (I.wp (kk + 2))).length)
    (hT : TopRel T code act X X' ws ws' fc c₁ cj ec)
    (hS : StripPart Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs cj ec) :
    StripPart Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs (Cat.crossNodeC ws₀ cs Y Yd cj) (stripNodeC I Yw kk ec) := by
  obtain ⟨hcnt, hS⟩ := hS
  have hV : ∀ y y', ValidT fc c₁ (Cat.crossNodeC ws₀ cs Y Yd cj) (stripNodeC I Yw kk ec) y y' →
      ValidT fc c₁ cj ec y y' := by
    intro y y' h
    unfold ValidT at h ⊢
    rwa [islandSites_crossNodeC_stripNodeC, nVars_crossNodeC, nVars_stripNodeC] at h
  refine ⟨by rw [cupOffs_crossNodeC, stripOffs_stripNodeC I stripL Yw kk ec hl]; simp; omega, ?_⟩
  intro n hn
  rw [stripOffs_stripNodeC I stripL Yw kk ec hl] at hn ⊢
  rw [cupOffs_crossNodeC]
  cases n with
  | zero =>
      refine ⟨Yw, kk, ec, 0, 0, 0, Y, Yd, cj, 0, 0, 0, 0, rfl, rfl, fun ρ => ⟨ρ, .refl, .refl⟩, hw₀, hw₁, hlen,
        hT.2.2.1, fun y y' hv ρ' => ?_⟩
      obtain ⟨hy, hy', hok, hsrc⟩ := hV y y' hv
      rw [List.drop_zero, List.drop_zero, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      exact hT.2.2.2.2.2.2.2 y y' hy hy' hok hsrc ρ'
  | succ n =>
      have hn' : n < (stripOffs stripL ec 0).length := by simp at hn; omega
      obtain ⟨Yw', k₁', ec', os, is, vbs, Y', Yd', cj', oc, ic, vbc, p, h1, h2, hpos, hw₀', hw₁', hlen', ho', htop⟩ :=
        hS n hn'
      have hlift : permLift (outPC T X' ws' (.identity (I.wp (kk + 1)))) = permLift (outPC T X ws (.identity Yd)) := by
        show permLift (wordPerm T.σ ((portWordAt ws' (I.wp (kk + 1))).map X'.letterOf)) =
          permLift (wordPerm T.σ ((portWordAt ws Yd).map X.letterOf))
        rw [hw₁]
      have hpl : (runTgt ws' (CExpr.identity (S := Q.R.signature) (I.wp kk)) 0).length =
          (runTgt ws (CExpr.identity (S := Q.R.signature) Y) 0).length := by
        have := congrArg List.length hw₀
        simp only [List.length_map] at this
        simp [runTgt, lettersAt, this]
      refine ⟨Yw', k₁', ec', 1 + (1 + 0) + os, 1 + (0 + 0) + is, 0 + (0 + 0) + vbs, Y', Yd', cj', 16 + oc,
        1 + nComp (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ cs false)) (.cup Y)) +
          (1 + nComp (CExpr.tensor (Cat.crossRight ws₀ cs false [Y]) (.identity Yd)) +
            (nComp (CExpr.identity (S := Q.R.signature) Y) + 0)) + ic,
        nVars (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ cs false)) (.cup Y)) +
          (nVars (CExpr.tensor (Cat.crossRight ws₀ cs false [Y]) (.identity Yd)) +
            (nVars (CExpr.identity (S := Q.R.signature) Y) + 0)) + vbc,
        (runTgt ws (CExpr.identity (S := Q.R.signature) Y) 0).length + 0 + p, ?_, ?_, fun ρ => ?_, hw₀', hw₁', hlen',
        ho', fun y y' hv ρ' => ?_⟩
      · simp [List.getElem?_map, h1]; omega
      · rw [show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by omega, List.getElem?_append_right (by simp)]
        simp [List.getElem?_map, h2]; omega
      · obtain ⟨ρs, hs1, hs2⟩ := hpos (permLift (outPC T X ws (.identity Yd)) ρ)
        refine ⟨ρs, ?_, ?_⟩
        · have h0 : TgtIn ws' (outPC T X' ws') (stripNodeC I Yw kk ec) ρ ec (1 + (1 + 0)) (1 + (0 + 0))
              (0 + (0 + 0)) (permLift (outPC T X ws (.identity Yd)) ρ)
              ((runTgt ws' (CExpr.identity (S := Q.R.signature) (I.wp kk)) 0).length + 0) := by
            have := TgtIn.compR (ws := ws') (outP := outPC T X' ws') (f := CExpr.table (I.labSl Yw) I.leg (I.wp (kk + 2)))
              (TgtIn.tens_r (f := CExpr.identity (I.wp kk)) (TgtIn.tens_l (g := CExpr.identity (I.wp (kk + 1)))
                (TgtIn.refl (c := ec) (ρ := permLift (outPC T X' ws' (.identity (I.wp (kk + 1)))) ρ))))
            rw [hlift] at this
            simpa [stripNodeC, leafCount, nComp, nVars, CExpr.varKinds] using this
          have := h0.trans hs1
          rw [hpl] at this
          exact this
        · have h0 : TgtIn ws (outPC T X ws) (Cat.crossNodeC ws₀ cs Y Yd cj) ρ cj
              (leafCount (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ cs false)) (.cup Y)) +
                (leafCount (CExpr.tensor (Cat.crossRight ws₀ cs false [Y]) (.identity Yd)) +
                  (leafCount (CExpr.identity (S := Q.R.signature) Y) + 0)))
              (1 + nComp (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ cs false)) (.cup Y)) +
                (1 + nComp (CExpr.tensor (Cat.crossRight ws₀ cs false [Y]) (.identity Yd)) +
                  (nComp (CExpr.identity (S := Q.R.signature) Y) + 0)))
              (nVars (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ cs false)) (.cup Y)) +
                (nVars (CExpr.tensor (Cat.crossRight ws₀ cs false [Y]) (.identity Yd)) +
                  (nVars (CExpr.identity (S := Q.R.signature) Y) + 0)))
              (permLift (outPC T X ws (.identity Yd)) ρ)
              ((runTgt ws (CExpr.identity (S := Q.R.signature) Y) 0).length + 0) :=
            TgtIn.compR (TgtIn.compR (TgtIn.tens_r (TgtIn.tens_l TgtIn.refl)))
          have := h0.trans hs2
          have hlc : leafCount (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ cs false)) (.cup Y)) +
              (leafCount (CExpr.tensor (Cat.crossRight ws₀ cs false [Y]) (.identity Yd)) +
                (leafCount (CExpr.identity (S := Q.R.signature) Y) + 0)) = 16 := by
            simp [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.idPorts,
              PlusCatalogue.crossPinv, PlusCatalogue.crossProgram, leafCount]
          rw [hlc] at this
          exact this
      · have hz : nVars (CExpr.tensor (S := Q.R.signature) (.identity (Cat.colourPort ws₀ cs false)) (.cup Y)) +
            (nVars (CExpr.tensor (Cat.crossRight ws₀ cs false [Y]) (.identity Yd)) +
              (nVars (CExpr.identity (S := Q.R.signature) Y) + 0)) = 0 := by
          simp [EvenProg.nVars_tensor, nVars_of_cexprNoVars _ (cexprNoVars_crossRight Cat ws₀ cs false [Y]), nVars,
            CExpr.varKinds]
        rw [hz, Nat.zero_add, Nat.zero_add]
        exact htop y y' (hV y y' hv) ρ'

/-- **Tuples matched on the island sites of a product node** split into the forced label and tuples matched on the
island sites of the two pairs. -/
theorem validT_prod {Fa Fb ea eb : CExpr Q.R.signature} (dupC : CExpr Q.R.signature) (ud : WrapUnit Q.R.signature)
    (hdupU : wrapUnits dupC = [ud]) (hfd : fc ud.1 = true) (hnd : ud.nVars = 1) (hdupN : nVars dupC = 1)
    (l : ℕ) (pl ql : ℕ × Bool)
    (hA : TopRel T code act X X' ws ws' fc c₁ Fa ea) (hB : TopRel T code act X X' ws ws' fc c₁ Fb eb)
    {y y' : List (Fin d)}
    (h : ValidT fc c₁ (.comp dupC (.tensor Fa Fb)) (.comp (.table l pl ql) (.tensor ea eb)) y y') :
    ∃ t ya yb ya' yb', y = t :: (ya ++ yb) ∧ y' = ya' ++ yb' ∧ ValidT fc c₁ Fa ea ya ya' ∧
      ValidT fc c₁ Fb eb yb yb' := by
  obtain ⟨hiA, hiA', hoA, hlsa, hlfa, hbda, hrda, Ha⟩ := hA
  obtain ⟨hiB, hiB', hoB, hlsb, hlfb, hbdb, hrdb, Hb⟩ := hB
  have hW : wrapUnits (CExpr.comp dupC (.tensor Fa Fb)) = [ud] ++ (wrapUnits Fa ++ wrapUnits Fb) := by
    simp [wrapUnits, hdupU]
  have hD : decoderUnits (CExpr.comp (.table l pl ql) (.tensor ea eb)) = [] ++ (decoderUnits ea ++ decoderUnits eb) := by
    simp [decoderUnits]
  have hR1 : (readoutUnits fc 0 [ud]).length = ([] : List (Fin Q.R.signature.coupons × ℕ)).length := by
    simp [readoutUnits, hfd]
  have hU1 : islandSitesU fc c₁ [ud] [] = ([], [some c₁]) := by
    have h0 : ud.2.1.count true = 0 ∧ ud.2.2.count true = 0 := by
      simp only [WrapUnit.nVars] at hnd; omega
    simp [islandSitesU, unitsForced, hfd, h0.1, h0.2]
  have hS : islandSites fc c₁ (CExpr.comp dupC (.tensor Fa Fb)) (CExpr.comp (.table l pl ql) (.tensor ea eb)) =
      catSites ([], [some c₁]) (catSites (islandSites fc c₁ Fa ea) (islandSites fc c₁ Fb eb)) := by
    rw [islandSites_eq_U, hW, hD, islandSitesU_append _ _ _ _ _ _ hR1, hU1,
      islandSitesU_append _ _ _ _ _ _ hrda]
    rfl
  have nP : nVars (CExpr.comp dupC (.tensor Fa Fb)) = 1 + nVars Fa + nVars Fb := by
    rw [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  have nQ : nVars (CExpr.comp (.table l pl ql) (.tensor ea eb)) = nVars ea + nVars eb := by
    rw [EvenProg.nVars_comp, EvenProg.nVars_tensor, nVars_table]; omega
  unfold ValidT
  obtain ⟨hy, hy', hok, hsrc⟩ := h
  rw [hS] at hok hsrc
  rw [nP] at hy
  rw [nQ] at hy'
  obtain ⟨t, y₀, rfl⟩ : ∃ t y₀, y = t :: y₀ := by
    cases y with
    | nil => exact absurd hy (by simp; omega)
    | cons t y₀ => exact ⟨t, y₀, rfl⟩
  obtain ⟨ya, yb, rfl, hya⟩ : ∃ ya yb, y₀ = ya ++ yb ∧ ya.length = nVars Fa :=
    ⟨y₀.take (nVars Fa), y₀.drop (nVars Fa), (List.take_append_drop _ _).symm, by
      simp only [List.length_take]; simp only [List.length_cons] at hy; omega⟩
  have hyb : yb.length = nVars Fb := by simp only [List.length_cons, List.length_append] at hy; omega
  obtain ⟨ya', yb', rfl, hya'⟩ : ∃ ya' yb', y' = ya' ++ yb' ∧ ya'.length = nVars ea :=
    ⟨y'.take (nVars ea), y'.drop (nVars ea), (List.take_append_drop _ _).symm, by
      simp only [List.length_take]; omega⟩
  have hyb' : yb'.length = nVars eb := by simp only [List.length_append] at hy'; omega
  generalize islandSites fc c₁ Fa ea = sA at hlsa hlfa hbda Ha hok hsrc ⊢
  generalize islandSites fc c₁ Fb eb = sB at hlsb hlfb hbdb Hb hok hsrc ⊢
  obtain ⟨sa, fa⟩ := sA
  obtain ⟨sb, fb⟩ := sB
  simp only at hlsa hlfa hbda hlsb hlfb hbdb
  simp only [catSites, List.nil_append] at hok
  rw [forcedOK_forced_cons_iff, forcedOK_append_iff (by omega)] at hok
  obtain ⟨-, hokA, hokB⟩ := hok
  rw [srcMatch_forced_cons_iff] at hsrc
  rw [srcMatch_catSites_iff (sa, fa) (sb, fb) (by simp only; omega) (by simp only; omega)
    (fun s hs i hi => by have := hbda s hs i hi; omega)] at hsrc
  exact ⟨t, ya, yb, ya', yb', rfl, rfl, ⟨hya, hya', hokA, hsrc.1⟩, ⟨hyb, hyb', hokB, hsrc.2⟩⟩

theorem slice_left {α : Type} (l₁ l₂ : List α) {v m : ℕ} (h : v + m ≤ l₁.length) :
    ((l₁ ++ l₂).drop v).take m = (l₁.drop v).take m := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem slice_right {α : Type} (l₁ l₂ : List α) {n v m : ℕ} (h : l₁.length = n) :
    ((l₁ ++ l₂).drop (n + v)).take m = (l₂.drop v).take m := by
  subst h
  rw [← List.drop_drop, List.drop_left]

/-- **A product node and the split of the enlarged COPY around matched pairs have their strips matched.** -/
theorem stripPart_prod {Fa Fb ea eb : CExpr Q.R.signature} (dupC : CExpr Q.R.signature) (ud : WrapUnit Q.R.signature)
    (hdupU : wrapUnits dupC = [ud]) (hfd : fc ud.1 = true) (hnd : ud.nVars = 1) (hdupN : nVars dupC = 1)
    (hdupc : cupOffs dupC 0 = []) (l : ℕ) (pl ql : ℕ × Bool) (hdpl : stripL l = false)
    (hA : TopRel T code act X X' ws ws' fc c₁ Fa ea) (hB : TopRel T code act X X' ws ws' fc c₁ Fb eb)
    (hSA : StripPart Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs Fa ea)
    (hSB : StripPart Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs Fb eb) :
    StripPart Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs (.comp dupC (.tensor Fa Fb))
      (.comp (.table l pl ql) (.tensor ea eb)) := by
  obtain ⟨ca, hSA⟩ := hSA
  obtain ⟨cb, hSB⟩ := hSB
  have hcF : cupOffs (.comp dupC (.tensor Fa Fb)) 0 =
      (cupOffs Fa 0).map (· + leafCount dupC) ++ (cupOffs Fb 0).map (· + (leafCount dupC + leafCount Fa)) := by
    rw [cupOffs_comp, cupOffs_tensor, hdupc, cupOffs_shift Fa, cupOffs_shift Fb]
    simp
  have hsE : stripOffs stripL (.comp (.table l pl ql) (.tensor ea eb)) 0 =
      (stripOffs stripL ea 0).map (· + 1) ++ (stripOffs stripL eb 0).map (· + (1 + leafCount ea)) := by
    rw [stripOffs_comp, stripOffs_tensor, stripOffs_shift stripL ea, stripOffs_shift stripL eb]
    simp [stripOffs, leavesFrom, hdpl, leafCount]
  have houtB : outPC T X' ws' eb = outPC T X ws Fb := outPC_eq_of_letters hB.2.2.1
  have hpA : (runTgt ws' ea 0).length = (runTgt ws Fa 0).length := by
    rw [length_runTgt_outLettersC X', length_runTgt_outLettersC X, hA.2.2.1]
  have hta : (nVars (CExpr.table (S := Q.R.signature) l pl ql)) = 0 := rfl
  refine ⟨by rw [hcF, hsE]; simp; omega, ?_⟩
  intro n hn
  rw [hsE] at hn ⊢
  rw [hcF]
  by_cases hna : n < (stripOffs stripL ea 0).length
  · obtain ⟨Yw, k₁, ec, os, is, vbs, Y, Yd, cj, oc, ic, vbc, p, h1, h2, hpos, hw0, hw1, hlen, ho, htop⟩ :=
      hSA n hna
    refine ⟨Yw, k₁, ec, leafCount (CExpr.table (S := Q.R.signature) l pl ql) + 0 + os,
      1 + nComp (CExpr.table (S := Q.R.signature) l pl ql) + 0 + is, nVars (CExpr.table (S := Q.R.signature) l pl ql) +
        0 + vbs, Y, Yd, cj, leafCount dupC + 0 + oc, 1 + nComp dupC + 0 + ic, nVars dupC + 0 + vbc, 0 + p,
      ?_, ?_, fun ρ => ?_, hw0, hw1, hlen, ho, fun y y' hv ρ' => ?_⟩
    · rw [List.getElem?_append_left (by simpa using hna)]
      simp [List.getElem?_map, h1, leafCount]; omega
    · rw [List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_map, h2]; omega
    · obtain ⟨ρs, hs1, hs2⟩ := hpos (permLift (outPC T X ws Fb) ρ)
      refine ⟨ρs, ?_, ?_⟩
      · have h0 := TgtIn.compR (ws := ws') (outP := outPC T X' ws') (f := CExpr.table (S := Q.R.signature) l pl ql)
          (TgtIn.tens_l (g := eb) (TgtIn.refl (c := ea) (ρ := permLift (outPC T X' ws' eb) ρ)))
        rw [houtB] at h0
        exact h0.trans hs1
      · exact (TgtIn.compR (ws := ws) (outP := outPC T X ws) (f := dupC)
          (TgtIn.tens_l (g := Fb) (TgtIn.refl (c := Fa) (ρ := permLift (outPC T X ws Fb) ρ)))).trans hs2
    · obtain ⟨t, ya, yb, ya', yb', rfl, rfl, hva, hvb⟩ :=
        validT_prod T code act X X' ws ws' fc c₁ dupC ud hdupU hfd hnd hdupN l pl ql hA hB hv
      obtain ⟨ρs, hs1, hs2⟩ := hpos 1
      have b1 := hs1.nVars_le
      have b2 := hs2.nVars_le
      rw [nVars_stripNodeC] at b1
      rw [nVars_crossNodeC] at b2
      rw [hta, hdupN, Nat.add_zero, Nat.zero_add, Nat.add_comm 1 vbc, List.drop_succ_cons,
        slice_left _ _ (by have := hva.1; have := hva.2.1; omega),
        slice_left _ _ (by have := hva.1; have := hva.2.1; omega)]
      exact htop ya ya' hva ρ'
  · have hna' : (stripOffs stripL ea 0).length ≤ n := by omega
    have hn' : n - (stripOffs stripL ea 0).length < (stripOffs stripL eb 0).length := by simp at hn; omega
    obtain ⟨Yw, k₁, ec, os, is, vbs, Y, Yd, cj, oc, ic, vbc, p, h1, h2, hpos, hw0, hw1, hlen, ho, htop⟩ :=
      hSB _ hn'
    refine ⟨Yw, k₁, ec, leafCount (CExpr.table (S := Q.R.signature) l pl ql) + (leafCount ea + 0) + os,
      1 + nComp (CExpr.table (S := Q.R.signature) l pl ql) + (nComp ea + 0) + is,
      nVars (CExpr.table (S := Q.R.signature) l pl ql) + (nVars ea + 0) + vbs, Y, Yd, cj,
      leafCount dupC + (leafCount Fa + 0) + oc, 1 + nComp dupC + (nComp Fa + 0) + ic,
      nVars dupC + (nVars Fa + 0) + vbc, (runTgt ws Fa 0).length + 0 + p,
      ?_, ?_, fun ρ => ?_, hw0, hw1, hlen, ho, fun y y' hv ρ' => ?_⟩
    · rw [List.getElem?_append_right (by simpa using hna')]
      simp [List.getElem?_map, h1, leafCount]; omega
    · rw [List.getElem?_append_right (by simp; omega), List.length_map, ca,
        show 2 * n + 1 - 2 * (stripOffs stripL ea 0).length = 2 * (n - (stripOffs stripL ea 0).length) + 1 by omega]
      simp [List.getElem?_map, h2]; omega
    · obtain ⟨ρs, hs1, hs2⟩ := hpos ρ
      refine ⟨ρs, ?_, ?_⟩
      · have h0 := TgtIn.compR (ws := ws') (outP := outPC T X' ws') (f := CExpr.table (S := Q.R.signature) l pl ql)
          (TgtIn.tens_r (f := ea) (g := eb) (TgtIn.refl (c := eb) (ρ := ρ)))
        rw [hpA] at h0
        exact h0.trans hs1
      · exact (TgtIn.compR (ws := ws) (outP := outPC T X ws) (f := dupC)
          (TgtIn.tens_r (f := Fa) (g := Fb) (TgtIn.refl (c := Fb) (ρ := ρ)))).trans hs2
    · obtain ⟨t, ya, yb, ya', yb', rfl, rfl, hva, hvb⟩ :=
        validT_prod T code act X X' ws ws' fc c₁ dupC ud hdupU hfd hnd hdupN l pl ql hA hB hv
      rw [hta, hdupN, show 1 + (nVars Fa + 0) + vbc = (nVars Fa + vbc) + 1 by omega, List.drop_succ_cons,
        show 0 + (nVars ea + 0) + vbs = nVars ea + vbs by omega, slice_right _ _ hva.1, slice_right _ _ hva.2.1]
      exact htop yb yb' hvb ρ'

/-- **Tuples matched on the island sites of a forest nested on the left** give tuples matched on the island sites of
the forest nested on the right, with the second forced label moved behind the first tree. -/
theorem validT_reassoc {FA FB FC e : CExpr Q.R.signature} (dupC : CExpr Q.R.signature) (ud : WrapUnit Q.R.signature)
    (hdupU : wrapUnits dupC = [ud]) (hfd : fc ud.1 = true) (hnd : ud.nVars = 1) (hdupN : nVars dupC = 1)
    (hvA : TreeVars T X ws FA) (hvB : TreeVars T X ws FB) (hvC : TreeVars T X ws FC)
    (h : TopRel T code act X X' ws ws' fc c₁ (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e)
    {y y' : List (Fin d)} (hv : ValidT fc c₁ (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e y y') :
    ∃ yA yB yC, yA.length = nVars FA ∧ yB.length = nVars FB ∧ yC.length = nVars FC ∧
      y = c₁ :: (c₁ :: (yA ++ yB) ++ yC) ∧
      ValidT fc c₁ (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e (c₁ :: (yA ++ (c₁ :: (yB ++ yC)))) y' := by
  obtain ⟨-, hie, hoR, hlsR, hlfR, hbdR, hrdR, HR⟩ := h
  obtain ⟨hsa, hiFA⟩ := hvA
  obtain ⟨hsb, hiFB⟩ := hvB
  obtain ⟨hsc, hiFC⟩ := hvC
  have hR0 : (readoutUnits fc 0 [ud]).length = ([] : List (Fin Q.R.signature.coupons × ℕ)).length := by
    simp [readoutUnits, hfd]
  have hU1 : islandSitesU fc c₁ [ud] [] = ([], [some c₁]) := by
    have h0 : ud.2.1.count true = 0 ∧ ud.2.2.count true = 0 := by
      simp only [WrapUnit.nVars] at hnd; omega
    simp [islandSitesU, unitsForced, hfd, h0.1, h0.2]
  have hWL : wrapUnits (CExpr.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) =
      [ud] ++ (([ud] ++ (wrapUnits FA ++ wrapUnits FB)) ++ wrapUnits FC) := by simp [wrapUnits, hdupU]
  have hWR : wrapUnits (CExpr.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) =
      [ud] ++ (wrapUnits FA ++ ([ud] ++ (wrapUnits FB ++ wrapUnits FC))) := by simp [wrapUnits, hdupU]
  set rA := (readoutUnits fc 0 (wrapUnits FA)).length with hrA
  set rB := (readoutUnits fc 0 (wrapUnits FB)).length with hrB
  set rC := (readoutUnits fc 0 (wrapUnits FC)).length with hrC
  have hRR : (readoutUnits fc 0 (wrapUnits (CExpr.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))))).length =
      rA + rB + rC := by
    rw [hWR]
    simp only [readoutUnits_append, List.length_append, length_readoutUnits_off fc _ (wrapUnits FA),
      length_readoutUnits_off fc _ (wrapUnits FB), length_readoutUnits_off fc _ (wrapUnits FC)]
    simp [readoutUnits, hfd]
    omega
  set D := decoderUnits e with hDdef
  have hlD : D.length = rA + rB + rC := by rw [← hrdR, hRR]
  set DA := D.take rA with hDA
  set DB := (D.drop rA).take rB with hDB
  set DC := (D.drop rA).drop rB with hDC
  have hlA : DA.length = rA := by simp [hDA]; omega
  have hlB : DB.length = rB := by simp [hDB]; omega
  have hDsp : D = DA ++ (DB ++ DC) := by simp [hDA, hDB, hDC]
  set sA := islandSitesU fc c₁ (wrapUnits FA) DA with hsA
  set sB := islandSitesU fc c₁ (wrapUnits FB) DB with hsB
  set sC := islandSitesU fc c₁ (wrapUnits FC) DC with hsC
  have hSL : islandSites fc c₁ (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e =
      catSites ([], [some c₁]) (catSites (catSites ([], [some c₁]) (catSites sA sB)) sC) := by
    rw [islandSites_eq_U, hWL, ← hDdef, show D = [] ++ (([] ++ (DA ++ DB)) ++ DC) by simp [hDsp]]
    rw [islandSitesU_append _ _ _ _ _ _ hR0, hU1, islandSitesU_append _ _ _ _ _ _ (by
      simp only [readoutUnits_append, List.length_append, length_readoutUnits_off fc _ (wrapUnits FA),
        length_readoutUnits_off fc _ (wrapUnits FB), List.length_nil]
      simp [readoutUnits, hfd, hlA, hlB, hrA, hrB]),
      islandSitesU_append _ _ _ _ _ _ hR0, hU1, islandSitesU_append _ _ _ _ _ _ hlA.symm]
  have hSR : islandSites fc c₁ (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e =
      catSites ([], [some c₁]) (catSites sA (catSites ([], [some c₁]) (catSites sB sC))) := by
    rw [islandSites_eq_U, hWR, ← hDdef, show D = [] ++ (DA ++ ([] ++ (DB ++ DC))) by simp [hDsp]]
    rw [islandSitesU_append _ _ _ _ _ _ hR0, hU1, islandSitesU_append _ _ _ _ _ _ hlA.symm,
      islandSitesU_append _ _ _ _ _ _ hR0, hU1, islandSitesU_append _ _ _ _ _ _ hlB.symm]
  have nL : nVars (CExpr.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) =
      1 + (1 + nVars FA + nVars FB) + nVars FC := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  have nR : nVars (CExpr.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) =
      1 + nVars FA + (1 + nVars FB + nVars FC) := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  have hfa : sA.2.length = nVars FA := by rw [hsA]; simp only [islandSitesU]; rw [length_unitsForced_eq, hsa]
  have hfb : sB.2.length = nVars FB := by rw [hsB]; simp only [islandSitesU]; rw [length_unitsForced_eq, hsb]
  have hfc : sC.2.length = nVars FC := by rw [hsC]; simp only [islandSitesU]; rw [length_unitsForced_eq, hsc]
  have hba : ∀ s ∈ sA.1, ∀ i ∈ s, i < nVars FA := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hsa] at this
  have hbb : ∀ s ∈ sB.1, ∀ i ∈ s, i < nVars FB := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hsb] at this
  rw [hSR] at hlsR
  unfold ValidT
  rw [hSR, nR]
  obtain ⟨hy, hy', hok, hsrc⟩ := hv
  rw [hSL] at hok hsrc
  rw [nL] at hy
  clear_value sA sB sC
  obtain ⟨sa, fa⟩ := sA
  obtain ⟨sb, fb⟩ := sB
  obtain ⟨sc, fc'⟩ := sC
  simp only at hfa hfb hfc hba hbb
  rcases y with _ | ⟨t₁, y₁⟩
  · exact absurd hy (by simp; omega)
  obtain ⟨y₂, yC, rfl, hy₂⟩ : ∃ y₂ yC, y₁ = y₂ ++ yC ∧ y₂.length = 1 + nVars FA + nVars FB :=
    ⟨y₁.take (1 + nVars FA + nVars FB), y₁.drop (1 + nVars FA + nVars FB), (List.take_append_drop _ _).symm,
      by simp at hy ⊢; omega⟩
  rcases y₂ with _ | ⟨t₂, y₃⟩
  · exact absurd hy₂ (by simp; omega)
  obtain ⟨yA, yB, rfl, hyA⟩ : ∃ yA yB, y₃ = yA ++ yB ∧ yA.length = nVars FA :=
    ⟨y₃.take (nVars FA), y₃.drop (nVars FA), (List.take_append_drop _ _).symm, by simp at hy₂ ⊢; omega⟩
  have hyB : yB.length = nVars FB := by simp at hy₂; omega
  have hyC : yC.length = nVars FC := by simp at hy hy₂; omega
  have hls : sa.length + sb.length + sc.length = nVars e := by
    rw [← hlsR]; simp [catSites, shiftSrc]; omega
  obtain ⟨yA', y₄, rfl, hyA'⟩ : ∃ yA' y₄, y' = yA' ++ y₄ ∧ yA'.length = sa.length :=
    ⟨y'.take sa.length, y'.drop sa.length, (List.take_append_drop _ _).symm, by simp; omega⟩
  obtain ⟨yB', yC', rfl, hyB'⟩ : ∃ yB' yC', y₄ = yB' ++ yC' ∧ yB'.length = sb.length :=
    ⟨y₄.take sb.length, y₄.drop sb.length, (List.take_append_drop _ _).symm, by simp at hy' ⊢; omega⟩
  have hyC' : yC'.length = sc.length := by simp at hy'; omega
  simp only [catSites, List.nil_append, List.append_assoc, List.cons_append] at hok
  rw [forcedOK_cons_iff, forcedOK_cons_iff, forcedOK_append_iff (show fa.length = yA.length by omega),
    forcedOK_append_iff (show fb.length = yB.length by omega)] at hok
  obtain ⟨ht₁, ht₂, hokA, hokB, hokC⟩ := hok
  subst t₁ t₂
  have hsrcL := hsrc
  rw [← List.append_assoc yA' yB' yC'] at hsrcL
  rw [srcMatch_forced_cons_iff,
    srcMatch_catSites_iff (catSites ([], [some c₁]) (catSites (sa, fa) (sb, fb))) (sc, fc')
      (y₁ := c₁ :: (yA ++ yB)) (y₁' := yA' ++ yB') (by simp [catSites, shiftSrc]; omega)
      (by simp [catSites]; omega) (by
        intro s hs i hi
        simp only [catSites, shiftSrc, List.nil_append, List.map_append, List.map_map, List.mem_append,
          List.mem_map, Function.comp] at hs
        rcases hs with ⟨s₀, hs₀, rfl⟩ | ⟨s₀, hs₀, rfl⟩
        · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
          have := hba s₀ hs₀ i₀ hi₀; simp; omega
        · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
          obtain ⟨i₁, hi₁, rfl⟩ := Option.mem_map.mp hi₀
          have := hbb s₀ hs₀ i₁ hi₁; simp; omega),
    srcMatch_forced_cons_iff,
    srcMatch_catSites_iff (sa, fa) (sb, fb) (by simp only; omega) (by simp only; omega)
      (fun s hs i hi => by have := hba s hs i hi; omega)] at hsrcL
  obtain ⟨⟨hsA, hsB⟩, hsC⟩ := hsrcL
  refine ⟨yA, yB, yC, hyA, hyB, hyC, rfl, by simp; omega, by simp at hy' ⊢; omega, ?_, ?_⟩
  · simp only [catSites, List.nil_append]
    rw [forcedOK_forced_cons_iff, forcedOK_append_iff (by omega), forcedOK_forced_cons_iff,
      forcedOK_append_iff (by omega)]
    exact ⟨rfl, hokA, rfl, hokB, hokC⟩
  · rw [srcMatch_forced_cons_iff,
      srcMatch_catSites_iff (sa, fa) (catSites ([], [some c₁]) (catSites (sb, fb) (sc, fc'))) (by simp only; omega)
        (by simp only; omega) (fun s hs i hi => by have := hba s hs i hi; omega),
      srcMatch_forced_cons_iff,
      srcMatch_catSites_iff (sb, fb) (sc, fc') (by simp only; omega) (by simp only; omega)
        (fun s hs i hi => by have := hbb s hs i hi; omega)]
    exact ⟨hsA, hsB, hsC⟩

theorem drop_cons_one_add {α : Type} (a : α) (l : List α) (v : ℕ) : (a :: l).drop (1 + v) = l.drop v := by
  rw [Nat.add_comm, List.drop_succ_cons]

/-- **A crossing node on the frontier of a forest nested on the right** lies on the frontier of one of its three
trees. -/
theorem tgtIn_forestR {dupC FA FB FC : CExpr Q.R.signature}
    {Y Yd : ℕ × Bool} {cj : CExpr Q.R.signature} {ρ : H} {o i vb : ℕ} {ρd : H} {p : ℕ}
    (h : TgtIn ws (outPC T X ws) (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) ρ
      (Cat.crossNodeC ws₀ cs Y Yd cj) o i vb ρd p) :
    (∃ o' i' vb', TgtIn ws (outPC T X ws) FA (permLift (outPC T X ws (.comp dupC (.tensor FB FC))) ρ)
        (Cat.crossNodeC ws₀ cs Y Yd cj) o' i' vb' ρd p ∧
      o = leafCount dupC + o' ∧ i = 1 + nComp dupC + i' ∧ vb = nVars dupC + vb') ∨
    (∃ o' i' vb' p', TgtIn ws (outPC T X ws) FB (permLift (outPC T X ws FC) ρ)
        (Cat.crossNodeC ws₀ cs Y Yd cj) o' i' vb' ρd p' ∧
      o = leafCount dupC + (leafCount FA + (leafCount dupC + o')) ∧
      i = 1 + nComp dupC + (nComp FA + (1 + nComp dupC + i')) ∧
      vb = nVars dupC + (nVars FA + (nVars dupC + vb')) ∧ p = (runTgt ws FA 0).length + p') ∨
    (∃ o' i' vb' p', TgtIn ws (outPC T X ws) FC ρ (Cat.crossNodeC ws₀ cs Y Yd cj) o' i' vb' ρd p' ∧
      o = leafCount dupC + (leafCount FA + (leafCount dupC + (leafCount FB + o'))) ∧
      i = 1 + nComp dupC + (nComp FA + (1 + nComp dupC + (nComp FB + i'))) ∧
      vb = nVars dupC + (nVars FA + (nVars dupC + (nVars FB + vb'))) ∧
      p = (runTgt ws FA 0).length + ((runTgt ws FB 0).length + p')) := by
  cases h with
  | compR h1 =>
      cases h1 with
      | tens_l h2 => exact Or.inl ⟨_, _, _, h2, rfl, rfl, rfl⟩
      | tens_r h2 =>
          cases h2 with
          | compR h3 =>
              cases h3 with
              | tens_l h4 => exact Or.inr (Or.inl ⟨_, _, _, _, h4, rfl, rfl, rfl, rfl⟩)
              | tens_r h4 => exact Or.inr (Or.inr ⟨_, _, _, _, h4, rfl, rfl, rfl, rfl⟩)

section Lists

theorem strip_drop_len_add {α : Type} (l₁ l₂ : List α) (v : ℕ) : (l₁ ++ l₂).drop (l₁.length + v) = l₂.drop v := by
  rw [← List.drop_drop, List.drop_left]

variable {α : Type} (a b : α) (l1 l2 l3 : List α) (v m : ℕ)


theorem slice_reassocAL (h : v + m ≤ l1.length) : ((a :: (b :: (l1 ++ l2) ++ l3)).drop (1 + (1 + v))).take m = (l1.drop v).take m := by
  rw [drop_cons_one_add, List.cons_append, drop_cons_one_add, List.append_assoc, slice_left _ _ h]
theorem slice_reassocAR (h : v + m ≤ l1.length) : ((a :: (l1 ++ b :: (l2 ++ l3))).drop (1 + v)).take m = (l1.drop v).take m := by
  rw [drop_cons_one_add, slice_left _ _ h]
theorem slice_reassocBL (h : v + m ≤ l2.length) :
    ((a :: (b :: (l1 ++ l2) ++ l3)).drop (1 + (l1.length + (1 + v)))).take m = (l2.drop v).take m := by
  rw [drop_cons_one_add, List.cons_append, show l1.length + (1 + v) = 1 + (l1.length + v) by omega, drop_cons_one_add,
    List.append_assoc, strip_drop_len_add, slice_left _ _ h]
theorem slice_reassocBR (h : v + m ≤ l2.length) :
    ((a :: (l1 ++ b :: (l2 ++ l3))).drop (1 + (l1.length + (1 + v)))).take m = (l2.drop v).take m := by
  rw [drop_cons_one_add, strip_drop_len_add, drop_cons_one_add, slice_left _ _ h]
theorem slice_reassocCL :
    ((a :: (b :: (l1 ++ l2) ++ l3)).drop (1 + (l1.length + (1 + (l2.length + v))))).take m = (l3.drop v).take m := by
  rw [drop_cons_one_add, List.cons_append, show l1.length + (1 + (l2.length + v)) = 1 + ((l1 ++ l2).length + v) by
    simp; omega, drop_cons_one_add, strip_drop_len_add]
theorem slice_reassocCR :
    ((a :: (l1 ++ b :: (l2 ++ l3))).drop (1 + (l1.length + (1 + (l2.length + v))))).take m = (l3.drop v).take m := by
  rw [drop_cons_one_add, strip_drop_len_add, drop_cons_one_add, strip_drop_len_add]

end Lists

theorem TgtIn.congr_idx {w : WordProgram} {outP : CExpr Q.R.signature → H} {c : CExpr Q.R.signature} {ρ : H}
    {e : CExpr Q.R.signature} {o i vb : ℕ} {ρd : H} {p o' i' vb' p' : ℕ} (h : TgtIn w outP c ρ e o i vb ρd p)
    (h1 : o = o') (h2 : i = i') (h3 : vb = vb') (h4 : p = p') : TgtIn w outP c ρ e o' i' vb' ρd p' := by
  subst h1 h2 h3 h4; exact h

/-- **The bracketing of a forest keeps the strips matched**: a forest of three trees nested on the right with its
strips matched to an enlarged tree, nested on the left, has them matched too. -/
theorem stripPart_reassoc {FA FB FC e : CExpr Q.R.signature} (dupC : CExpr Q.R.signature) (ud : WrapUnit Q.R.signature)
    (hdupU : wrapUnits dupC = [ud]) (hfd : fc ud.1 = true) (hnd : ud.nVars = 1) (hdupN : nVars dupC = 1)
    (hdupc : cupOffs dupC 0 = [])
    (hvA : TreeVars T X ws FA) (hvB : TreeVars T X ws FB) (hvC : TreeVars T X ws FC)
    (hT : TopRel T code act X X' ws ws' fc c₁ (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e)
    (hS : StripPart Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs
      (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e) :
    StripPart Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs
      (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e := by
  have hd0 : ∀ o, cupOffs dupC o = [] := by intro o; rw [cupOffs_shift, hdupc]; rfl
  have hcRL : cupOffs (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) 0 =
      (cupOffs (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) 0).map
        (fun x => if x < leafCount dupC + leafCount FA then x + leafCount dupC else x) := by
    simp only [cupOffs_comp, cupOffs_tensor, hd0, List.nil_append, List.append_assoc, List.map_append]
    rw [cupOffs_shift FA (0 + leafCount dupC + leafCount dupC), cupOffs_shift FA (0 + leafCount dupC),
      cupOffs_shift FB (0 + leafCount dupC + leafCount dupC + leafCount FA),
      cupOffs_shift FB (0 + leafCount dupC + leafCount FA + leafCount dupC),
      cupOffs_shift FC (0 + leafCount dupC + leafCount (CExpr.comp dupC (.tensor FA FB))),
      cupOffs_shift FC (0 + leafCount dupC + leafCount FA + leafCount dupC + leafCount FB)]
    simp only [List.map_map]
    congr 1
    · refine List.map_congr_left fun a ha => ?_
      have := lt_of_mem_cupOffs ha
      simp only [Function.comp]
      rw [if_pos (by omega)]
      omega
    congr 1
    · refine List.map_congr_left fun a ha => ?_
      simp only [Function.comp, leafCount]
      rw [if_neg (by omega)]
      omega
    · refine List.map_congr_left fun a ha => ?_
      simp only [Function.comp, leafCount]
      rw [if_neg (by omega)]
      omega
  have hlc : ∀ (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature), 3 ≤ leafCount (Cat.crossNodeC ws₀ cs Y Yd cj) := by
    intro Y Yd cj
    simp [PlusCatalogue.crossNodeC, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.idPorts,
      PlusCatalogue.crossPinv, PlusCatalogue.crossProgram, leafCount]
    omega
  have hliftA : ∀ ρ : H, permLift (outPC T X ws (.comp dupC (.tensor FB FC))) ρ =
      permLift (outPC T X ws FB) (permLift (outPC T X ws FC) ρ) := by
    intro ρ
    simp only [permLift, outPC_comp, outPC_tensor, mul_inv_rev, mul_assoc]
  have hdn : ∀ y : List (Fin d), y.length = nVars (CExpr.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) →
      True := fun _ _ => trivial
  obtain ⟨hcnt, hS⟩ := hS
  refine ⟨by rw [hcRL, List.length_map]; exact hcnt, ?_⟩
  intro n hn
  obtain ⟨Yw, k₁, ec, os, is, vbs, Y, Yd, cj, oc, ic, vbc, p, h1, h2, hpos, hw0, hw1, hlen, ho, htop⟩ := hS n hn
  have hlcY := hlc Y Yd cj
  obtain ⟨ρ1, -, hp1⟩ := hpos 1
  rcases tgtIn_forestR Cat T X ws ws₀ cs hp1 with ⟨o', i', vb', hA, ho1, hi1, hv1⟩ |
    ⟨o', i', vb', p', hB, ho1, hi1, hv1, hpp⟩ | ⟨o', i', vb', p', hC, ho1, hi1, hv1, hpp⟩
  · -- in the first tree
    have hAl := hA.leaf_le
    have hAv := hA.nVars_le
    rw [nVars_crossNodeC] at hAv
    refine ⟨Yw, k₁, ec, os, is, vbs, Y, Yd, cj, leafCount dupC + (leafCount dupC + o'),
      1 + nComp dupC + (1 + nComp dupC + i'), nVars dupC + (nVars dupC + vb'), p, h1, ?_, fun ρ => ?_, hw0, hw1,
      hlen, ho, fun y y' hv ρ' => ?_⟩
    · rw [hcRL, List.getElem?_map, h2]
      simp only [Option.map_some, Option.some.injEq]
      rw [if_pos (by omega)]
      omega
    · obtain ⟨ρs, hs1, hs2⟩ := hpos ρ
      refine ⟨ρs, hs1, ?_⟩
      rcases tgtIn_forestR Cat T X ws ws₀ cs hs2 with ⟨o'', i'', vb'', hA', e1, e2, e3⟩ |
        ⟨o'', i'', vb'', p'', hB', e1, e2, e3, e4⟩ | ⟨o'', i'', vb'', p'', hC', e1, e2, e3, e4⟩
      · rw [hliftA] at hA'
        exact (TgtIn.compR (f := dupC) (TgtIn.tens_l (g := FC) (TgtIn.compR (f := dupC)
          (TgtIn.tens_l (g := FB) hA')))).congr_idx (by omega) (by omega) (by omega) rfl
      · exfalso; omega
      · exfalso; omega
    · obtain ⟨yA, yB, yC, hyA, hyB, hyC, rfl, hvR⟩ :=
        validT_reassoc T code act X X' ws ws' fc c₁ dupC ud hdupU hfd hnd hdupN hvA hvB hvC hT hv
      rw [htop _ y' hvR ρ', hv1, hdupN, slice_reassocAR _ _ _ _ _ _ _ (by omega),
        slice_reassocAL _ _ _ _ _ _ _ (by omega)]
  · -- in the second tree
    have hBl := hB.leaf_le
    have hBv := hB.nVars_le
    rw [nVars_crossNodeC] at hBv
    refine ⟨Yw, k₁, ec, os, is, vbs, Y, Yd, cj, oc, ic, vbc, p, h1, ?_, fun ρ => ?_, hw0, hw1, hlen, ho,
      fun y y' hv ρ' => ?_⟩
    · rw [hcRL, List.getElem?_map, h2]
      simp only [Option.map_some, Option.some.injEq]
      rw [if_neg (by omega)]
    · obtain ⟨ρs, hs1, hs2⟩ := hpos ρ
      refine ⟨ρs, hs1, ?_⟩
      rcases tgtIn_forestR Cat T X ws ws₀ cs hs2 with ⟨o'', i'', vb'', hA', e1, e2, e3⟩ |
        ⟨o'', i'', vb'', p'', hB', e1, e2, e3, e4⟩ | ⟨o'', i'', vb'', p'', hC', e1, e2, e3, e4⟩
      · exfalso
        have := hA'.leaf_le
        omega
      · exact (TgtIn.compR (f := dupC) (TgtIn.tens_l (g := FC) (TgtIn.compR (f := dupC)
          (TgtIn.tens_r (f := FA) hB')))).congr_idx (by omega) (by omega) (by omega) (by omega)
      · exfalso; omega
    · obtain ⟨yA, yB, yC, hyA, hyB, hyC, rfl, hvR⟩ :=
        validT_reassoc T code act X X' ws ws' fc c₁ dupC ud hdupU hfd hnd hdupN hvA hvB hvC hT hv
      rw [htop _ y' hvR ρ', hv1, hdupN, ← hyA, slice_reassocBR _ _ _ _ _ _ _ (by omega),
        slice_reassocBL _ _ _ _ _ _ _ (by omega)]
  · -- in the third tree
    refine ⟨Yw, k₁, ec, os, is, vbs, Y, Yd, cj, oc, ic, vbc, p, h1, ?_, fun ρ => ?_, hw0, hw1, hlen, ho,
      fun y y' hv ρ' => ?_⟩
    · rw [hcRL, List.getElem?_map, h2]
      simp only [Option.map_some, Option.some.injEq]
      rw [if_neg (by omega)]
    · obtain ⟨ρs, hs1, hs2⟩ := hpos ρ
      refine ⟨ρs, hs1, ?_⟩
      rcases tgtIn_forestR Cat T X ws ws₀ cs hs2 with ⟨o'', i'', vb'', hA', e1, e2, e3⟩ |
        ⟨o'', i'', vb'', p'', hB', e1, e2, e3, e4⟩ | ⟨o'', i'', vb'', p'', hC', e1, e2, e3, e4⟩
      · exfalso
        have := hA'.leaf_le
        omega
      · exfalso
        have := hB'.leaf_le
        omega
      · refine (TgtIn.compR (f := dupC) (TgtIn.tens_r (f := .comp dupC (.tensor FA FB)) hC')).congr_idx
          (by simp only [leafCount]; omega) (by simp only [nComp]; omega)
          (by simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor]; omega) ?_
        simp only [runTgt, List.length_append]
        have := length_runTgt_shift (ws := ws) FA (0 + leafCount dupC) 0
        have := length_runTgt_shift (ws := ws) FB (0 + leafCount dupC + leafCount FA) 0
        omega
    · obtain ⟨yA, yB, yC, hyA, hyB, hyC, rfl, hvR⟩ :=
        validT_reassoc T code act X X' ws ws' fc c₁ dupC ud hdupU hfd hnd hdupN hvA hvB hvC hT hv
      rw [htop _ y' hvR ρ', hv1, hdupN, ← hyA, ← hyB, slice_reassocCR, slice_reassocCL]

/-- **The top labels and the strips of a tree matched to an enlarged tree.** -/
def SRel (F e : CExpr Q.R.signature) : Prop :=
  TopRel T code act X X' ws ws' fc c₁ F e ∧ StripPart Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs F e

/-- **Accumulated forests have their top labels and strips matched** when every pair of trees has, and the product
and bracketing steps keep them. -/
theorem sRel_pubAcc (dupC dp : CExpr Q.R.signature)
    (hprod : ∀ {Fa Fb ea eb : CExpr Q.R.signature}, SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs Fa ea →
      SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs Fb eb →
      SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs (.comp dupC (.tensor Fa Fb)) (.comp dp (.tensor ea eb)))
    (hassoc : ∀ {FA FB FC e : CExpr Q.R.signature}, TreeVars T X ws FA → TreeVars T X ws FB → TreeVars T X ws FC →
      SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e →
      SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e)
    (hvacc : ∀ {FA FB : CExpr Q.R.signature}, TreeVars T X ws FA → TreeVars T X ws FB →
      TreeVars T X ws (.comp dupC (.tensor FA FB))) :
    ∀ (Ls : List (CExpr Q.R.signature × CExpr Q.R.signature)) (Facc eacc : CExpr Q.R.signature),
      (∀ p ∈ Ls, SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs p.1 p.2) →
      SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs Facc eacc →
      SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs (pubAcc dupC Facc (Ls.map Prod.fst))
        (privAcc dp eacc (Ls.map Prod.snd))
  | [], Facc, eacc, _, hT => hT
  | (Ft, et) :: rest, Facc, eacc, hL, hT => by
      have hTt := hL (Ft, et) List.mem_cons_self
      have hL' : ∀ p ∈ rest, SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs p.1 p.2 :=
        fun p hp => hL p (List.mem_cons_of_mem _ hp)
      have ih := sRel_pubAcc dupC dp hprod hassoc hvacc rest (.comp dupC (.tensor Ft Facc))
        (.comp dp (.tensor et eacc)) hL' (hprod hTt hT)
      simp only [List.map_cons, privAcc]
      cases rest with
      | nil => exact ih
      | cons q rest' =>
          simp only [List.map_cons, pubAcc] at ih ⊢
          have hVr : TreeVars T X ws (pubForest dupC q.1 (rest'.map Prod.fst)) :=
            treeVars_pubForest dupC hvacc q.1 _ (treeVars_of_topRel (hL' q List.mem_cons_self).1) fun G hG => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hG
              exact treeVars_of_topRel (hL' p (List.mem_cons_of_mem _ hp)).1
          show SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs
            (.comp dupC (.tensor (pubForest dupC Ft (q.1 :: rest'.map Prod.fst)) Facc)) _
          exact hassoc hVr (treeVars_of_topRel hTt.1) (treeVars_of_topRel hT.1) ih

/-- **Forests have their top labels and strips matched** when every pair of trees has. -/
theorem sRel_forest (dupC dp : CExpr Q.R.signature)
    (hprod : ∀ {Fa Fb ea eb : CExpr Q.R.signature}, SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs Fa ea →
      SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs Fb eb →
      SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs (.comp dupC (.tensor Fa Fb)) (.comp dp (.tensor ea eb)))
    (hassoc : ∀ {FA FB FC e : CExpr Q.R.signature}, TreeVars T X ws FA → TreeVars T X ws FB → TreeVars T X ws FC →
      SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e →
      SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e)
    (hvacc : ∀ {FA FB : CExpr Q.R.signature}, TreeVars T X ws FA → TreeVars T X ws FB →
      TreeVars T X ws (.comp dupC (.tensor FA FB)))
    (F₁ e₁ : CExpr Q.R.signature) (Ls : List (CExpr Q.R.signature × CExpr Q.R.signature))
    (h₁ : SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs F₁ e₁)
    (hL : ∀ p ∈ Ls, SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs p.1 p.2) :
    SRel Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs (pubForest dupC F₁ (Ls.map Prod.fst))
      (privAcc dp e₁ (Ls.map Prod.snd)) := by
  rw [pubForest_eq_pubAcc]
  exact sRel_pubAcc Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs dupC dp hprod hassoc hvacc Ls F₁ e₁ hL h₁

/-- **Trees with no cup and enlarged trees with no strip have their strips matched.** -/
theorem stripPart_nil {F e : CExpr Q.R.signature} (hF : cupOffs F 0 = []) (he : stripOffs stripL e 0 = []) :
    StripPart Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs F e := by
  refine ⟨by rw [hF, he]; rfl, fun n hn => ?_⟩
  rw [he] at hn
  exact absurd hn (by simp)

theorem cupOffs_legChain (lg : ℕ → Letter → CExpr Q.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true)
    (pE : ℕ × Bool) : ∀ (o : ℕ) (w : Word) (o' : ℕ), cupOffs (legChain lg (.identity pE) o w) o' = []
  | _, [], _ => rfl
  | o, a :: rest, o' => by
      simp only [legChain, cupOffs_tensor, cupOffs_legChain lg hlg pE (o + 1) rest, List.append_nil]
      have := hlg o a
      generalize lg o a = c at this
      cases c <;> simp_all [legPiece, cupOffs, leavesFrom]

theorem cupOffs_readoutLeafC (pA pE : ℕ × Bool) (kr : Fin Q.R.signature.coupons) (lg : ℕ → Letter → CExpr Q.R.signature)
    (hlg : ∀ o a, legPiece (lg o a) = true) (Zw : Word) : cupOffs (readoutLeafC pA pE kr lg Zw) 0 = [] := by
  simp only [readoutLeafC, cupOffs_comp, cupOffs_tensor, cupOffs_legChain lg hlg pE]
  simp [cupOffs, leavesFrom]

theorem stripOffs_decoderLeafC (kd : Fin Q.R.signature.coupons) (pV pw pe : ℕ × Bool) (pa l : ℕ) (p₁ p₀ : ℕ × Bool)
    (hl : stripL l = false) : stripOffs stripL (decoderLeafC kd pV pw pe pa l p₁ p₀) 0 = [] := by
  simp [decoderLeafC, decoderExpr, stripOffs, leavesFrom, hl]

theorem cupOffs_wrapOcc_idLegs (k : Fin Q.R.signature.coupons) (u v : Word) :
    cupOffs (Cat.wrapOcc ws₀ (Cat.idLegs ws₀) k u v) 0 = [] := by
  have h : ∀ (o : ℕ) (w : Word) (o' : ℕ), cupOffs (Cat.readsAt ws₀ (Cat.idLegs ws₀) o w) o' = [] := by
    intro o w
    induction w generalizing o with
    | nil => intro o'; simp [PlusCatalogue.readsAt, cupOffs, leavesFrom]
    | cons a rest ih =>
        intro o'
        simp only [PlusCatalogue.readsAt, cupOffs_tensor, ih, List.append_nil]
        simp [PlusCatalogue.idLegs, cupOffs, leavesFrom]
  simp only [PlusCatalogue.wrapOcc, cupOffs_comp, h, List.nil_append]
  simp [cupOffs, leavesFrom]

/-- **The subtree and the enlarged child move the letters of `Y` alike** (the hypothesis `harm` of
`stripEnd_chain`): when the words of `Y` and `Yd` have the letters of the words of the strip, the subtree and the child
write the same letters and have the same top labels at the two tuples, at every right lift. -/
theorem armMove_strip_eq (hactOne : ∀ t, act t 1 = 1) {cj ec : CExpr Q.R.signature} {Y Yd : ℕ × Bool} {k₁ : ℕ}
    (hw0 : (portWordAt ws' (I.wp k₁)).map X'.letterOf = (portWordAt ws Y).map X.letterOf)
    (hw1 : (portWordAt ws' (I.wp (k₁ + 1))).map X'.letterOf = (portWordAt ws Yd).map X.letterOf)
    (ho : outLettersC X' ws' ec = outLettersC X ws cj) (y y' : List (Fin d)) (vb vb' : ℕ) (ρ : H)
    (htop : ∀ ρ' : H, topCL code act (inPC T X' ws') (outPC T X' ws') ec ((y'.drop vb').take (nVars ec)) ρ' =
      topCL code act (inPC T X ws) (outPC T X ws) cj ((y.drop vb).take (nVars cj)) ρ') (k : ℕ) :
    armMove T code act (inPC T X' ws') (outPC T X' ws') X' ws' (.identity (I.wp k₁))
        (.tensor ec (.identity (I.wp (k₁ + 1)))) ρ y' vb' k =
      armMove T code act (inPC T X ws) (outPC T X ws) X ws (.identity Y) (.tensor cj (.identity Yd)) ρ y vb k := by
  have hout1 : outPC T X' ws' (.identity (I.wp (k₁ + 1))) = outPC T X ws (.identity Yd) := by
    show wordPerm T.σ ((portWordAt ws' (I.wp (k₁ + 1))).map X'.letterOf) =
      wordPerm T.σ ((portWordAt ws Yd).map X.letterOf)
    rw [hw1]
  have hin0 : inPC T X' ws' (.identity (I.wp k₁)) = inPC T X ws (.identity Y) := by
    show wordPerm T.σ ((portWordAt ws' (I.wp k₁)).map X'.letterOf) = wordPerm T.σ ((portWordAt ws Y).map X.letterOf)
    rw [hw0]
  have houtT : outPC T X' ws' (.tensor ec (.identity (I.wp (k₁ + 1)))) =
      outPC T X ws (.tensor cj (.identity Yd)) := by
    rw [outPC_tensor, outPC_tensor, hout1, outPC_eq_of_letters ho]
  have hinL : inLettersC X' ws' (CExpr.identity (S := Q.R.signature) (I.wp k₁)) =
      inLettersC X ws (CExpr.identity (S := Q.R.signature) Y) := hw0
  unfold armMove
  rw [hin0, houtT, hinL]
  congr 1
  have hz : nVars (CExpr.identity (S := Q.R.signature) (I.wp k₁)) = 0 := rfl
  have hz' : nVars (CExpr.identity (S := Q.R.signature) Y) = 0 := rfl
  rw [hz, hz', Nat.add_zero, Nat.add_zero,
    topCL_tensor_free_right code act (inPC T X' ws') (outPC T X' ws') hactOne _ _ rfl,
    topCL_tensor_free_right code act (inPC T X ws) (outPC T X ws) hactOne _ _ rfl, hout1, EvenProg.nVars_tensor,
    EvenProg.nVars_tensor]
  simp only [nVars, CExpr.varKinds, List.filterMap_nil, List.length_nil, Nat.add_zero, List.take_take, min_self]
  exact htop _

end SymPlGH.Paper.Section14Record
