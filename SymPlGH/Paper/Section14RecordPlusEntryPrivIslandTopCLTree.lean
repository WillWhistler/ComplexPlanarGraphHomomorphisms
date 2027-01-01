module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLAlg
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitTree

/-!
# The top labels of a tree and of its enlarged tree (Section 14.10; proof of Lemma 14.23)

A tree of a detached tree in `D⁺` and an enlarged tree of its island core **have the same top labels**
(`TopRel`) when they read words of permutation `1`, write the same letters, their island sites have the lengths of
their variables, the listed readouts are as many as the decoders, and at every pair of tuples matched on the island
sites (the forced labels present, `ForcedOK`; every private variable with a source equal to its source, `SrcMatch`)
the two top labels agree at every right lift.

The relation passes through the product node (`topRel_prod`: the equality tensor of three legs is forced, so its label
is `1`, and the split of the enlarged COPY is a table), through the bracketing of a forest (`topRel_reassoc`: the top
label of a tensor product is associative, `topCL_tensor_assoc`), and so through forests (`topRel_forest`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## Tuples matched on the sources -/

section Src

variable {d : ℕ}

/-- **A private tuple matched on the sources**: every private variable with a source is the public variable there. -/
def SrcMatch (src : List (Option ℕ)) (y y' : List (Fin d)) : Prop :=
  ∀ (j i : ℕ), src[j]? = some (some i) → y'[j]? = y[i]?

/-- **Matching on concatenated sites** is matching on both parts. -/
theorem srcMatch_catSites_iff (a b : List (Option ℕ) × List (Option (Fin d))) {y₁ y₂ y₁' y₂' : List (Fin d)}
    (h1' : a.1.length = y₁'.length) (h1 : a.2.length = y₁.length) (hb : ∀ s ∈ a.1, ∀ i ∈ s, i < y₁.length) :
    SrcMatch (catSites a b).1 (y₁ ++ y₂) (y₁' ++ y₂') ↔ SrcMatch a.1 y₁ y₁' ∧ SrcMatch b.1 y₂ y₂' := by
  simp only [catSites]
  constructor
  · intro h
    refine ⟨fun j i hj => ?_, fun j i hj => ?_⟩
    · have hjl : j < a.1.length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
      have hi : i < y₁.length := hb _ (List.mem_of_getElem? hj) i rfl
      have := h j i (by rw [List.getElem?_append_left hjl]; exact hj)
      rwa [List.getElem?_append_left (by omega), List.getElem?_append_left hi] at this
    · have := h (j + a.1.length) (i + a.2.length) (by
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel, shiftSrc, List.getElem?_map, hj]; rfl)
      rwa [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), h1', h1,
        Nat.add_sub_cancel, Nat.add_sub_cancel] at this
  · rintro ⟨ha, hb'⟩ j i hj
    by_cases hjl : j < a.1.length
    · rw [List.getElem?_append_left hjl] at hj
      have hi : i < y₁.length := hb _ (List.mem_of_getElem? hj) i rfl
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left hi]
      exact ha j i hj
    · rw [List.getElem?_append_right (by omega), shiftSrc, List.getElem?_map] at hj
      cases hk : b.1[j - a.1.length]? with
      | none => rw [hk] at hj; cases hj
      | some s =>
          rw [hk] at hj
          cases s with
          | none => cases hj
          | some i₀ =>
              simp only [Option.map_some, Option.some.injEq] at hj
              subst hj
              rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), ← h1', ← h1,
                Nat.add_sub_cancel]
              exact hb' _ _ hk

/-- Matching after one forced variable with no private source. -/
theorem srcMatch_forced_cons_iff (c : Fin d) (b : List (Option ℕ) × List (Option (Fin d))) (t : Fin d)
    (y y' : List (Fin d)) :
    SrcMatch (catSites ([], [some c]) b).1 (t :: y) y' ↔ SrcMatch b.1 y y' := by
  have := srcMatch_catSites_iff ([], [some c]) b (y₁ := [t]) (y₂ := y) (y₁' := []) (y₂' := y') rfl rfl
    (by intro s hs; simp at hs)
  simp only [List.singleton_append, List.nil_append] at this
  rw [this]
  exact ⟨fun h => h.2, fun h => ⟨fun j i hj => by simp at hj, h⟩⟩

theorem forcedOK_forced_cons_iff (c : Fin d) (f : List (Option (Fin d))) (t : Fin d) (y : List (Fin d)) :
    ForcedOK ([some c] ++ f) (t :: y) ↔ t = c ∧ ForcedOK f y := by
  rw [show t :: y = [t] ++ y from rfl, forcedOK_append_iff rfl, forcedOK_single_iff]

theorem forcedOK_cons_iff (c : Fin d) (f : List (Option (Fin d))) (t : Fin d) (y : List (Fin d)) :
    ForcedOK (some c :: f) (t :: y) ↔ t = c ∧ ForcedOK f y :=
  forcedOK_forced_cons_iff c f t y

end Src

/-! ## The relation -/

section Rel

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (X X' : CompressedExpansion R₀.signature) (ws ws' : WordProgram) (fc : Fin R₀.signature.coupons → Bool)
  (c₁ : Fin d)

/-- **A tree and an enlarged tree have the same top labels**: both read words of permutation `1`, they write the same
letters, their island sites have the lengths of their variables and sources among the public variables, the listed
readouts are as many as the decoders, and at every pair of tuples matched on the island sites the top labels agree
at every right lift. -/
def TopRel (F e : CExpr R₀.signature) : Prop :=
  inPC T X ws F = 1 ∧ inPC T X' ws' e = 1 ∧ outLettersC X' ws' e = outLettersC X ws F ∧
  (islandSites fc c₁ F e).1.length = nVars e ∧ (islandSites fc c₁ F e).2.length = nVars F ∧
  (∀ s ∈ (islandSites fc c₁ F e).1, ∀ i ∈ s, i < nVars F) ∧
  (readoutUnits fc 0 (wrapUnits F)).length = (decoderUnits e).length ∧
  ∀ (y y' : List (Fin d)), y.length = nVars F → y'.length = nVars e →
    ForcedOK (islandSites fc c₁ F e).2 y → SrcMatch (islandSites fc c₁ F e).1 y y' →
    ∀ ρ : H, topCL code act (inPC T X' ws') (outPC T X' ws') e y' ρ =
      topCL code act (inPC T X ws) (outPC T X ws) F y ρ

/-- **A tree with its variables**: the variables are those of its local tensors, and it reads a word of permutation
`1`. -/
def TreeVars (F : CExpr R₀.signature) : Prop :=
  ((wrapUnits F).map WrapUnit.nVars).sum = nVars F ∧ inPC T X ws F = 1

variable {T code act X X' ws ws' fc c₁}

theorem treeVars_of_topRel {F e : CExpr R₀.signature} (h : TopRel T code act X X' ws ws' fc c₁ F e) :
    TreeVars T X ws F := by
  refine ⟨?_, h.1⟩
  have := h.2.2.2.2.1
  rw [islandSites_eq_U] at this
  simp only [islandSitesU] at this
  rwa [length_unitsForced_eq] at this

theorem nVars_table (l : ℕ) (p q : ℕ × Bool) : nVars (CExpr.table (S := R₀.signature) l p q) = 0 := rfl

theorem inPC_comp (f g : CExpr R₀.signature) : inPC T X ws (.comp f g) = inPC T X ws f := rfl

theorem outPC_comp (f g : CExpr R₀.signature) : outPC T X ws (.comp f g) = outPC T X ws g := rfl

theorem inPC_tensor (f g : CExpr R₀.signature) : inPC T X ws (.tensor f g) = inPC T X ws g * inPC T X ws f := by
  simp only [inPC, inLettersC, wordPerm_append]

theorem outPC_tensor (f g : CExpr R₀.signature) :
    outPC T X ws (.tensor f g) = outPC T X ws g * outPC T X ws f := by
  simp only [outPC, outLettersC, wordPerm_append]

theorem outPC_eq_of_letters {e F : CExpr R₀.signature} (h : outLettersC X' ws' e = outLettersC X ws F) :
    outPC T X' ws' e = outPC T X ws F := by
  simp only [outPC, h]

variable (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1)

include hactOne in
/-- The top label of the equality tensor followed by an expression, at the forced label. -/
theorem topCL_comp_forced (dupC g : CExpr R₀.signature) (hdupN : nVars dupC = 1)
    (hdupTop : ∀ ρ : H, topCL code act (inPC T X ws) (outPC T X ws) dupC [c₁] ρ = 1) (y : List (Fin d)) (ρ : H) :
    topCL code act (inPC T X ws) (outPC T X ws) (.comp dupC g) (c₁ :: y) ρ =
      topCL code act (inPC T X ws) (outPC T X ws) g y ρ := by
  simp only [topCL, hdupN, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  rw [hdupTop, hactOne, mul_one]

/-- The top label of a tensor product of two pairs with the same top labels, inputs and outputs. -/
theorem topCL_tensor_congr {f g f' g' : CExpr R₀.signature} {y y' : List (Fin d)}
    (hin : inPC T X' ws' f' = inPC T X ws f) (houtf : outPC T X' ws' f' = outPC T X ws f)
    (houtg : outPC T X' ws' g' = outPC T X ws g)
    (hf : ∀ ρ : H, topCL code act (inPC T X' ws') (outPC T X' ws') f' (y'.take (nVars f')) ρ =
      topCL code act (inPC T X ws) (outPC T X ws) f (y.take (nVars f)) ρ)
    (hg : ∀ ρ : H, topCL code act (inPC T X' ws') (outPC T X' ws') g' (y'.drop (nVars f')) ρ =
      topCL code act (inPC T X ws) (outPC T X ws) g (y.drop (nVars f)) ρ) (ρ : H) :
    topCL code act (inPC T X' ws') (outPC T X' ws') (.tensor f' g') y' ρ =
      topCL code act (inPC T X ws) (outPC T X ws) (.tensor f g) y ρ := by
  simp only [topCL]
  rw [houtg, hf, hg, hin, houtf]

/-! ## The product node -/

include hactOne in
/-- **The product node**: the equality tensor of three legs after two trees side by side, and the split of the
enlarged COPY after the two enlarged trees side by side, have the same top labels when the two pairs do. -/
theorem topRel_prod {Fa Fb ea eb : CExpr R₀.signature} (dupC : CExpr R₀.signature) (ud : WrapUnit R₀.signature)
    (hdupU : wrapUnits dupC = [ud]) (hfd : fc ud.1 = true) (hnd : ud.nVars = 1) (hdupN : nVars dupC = 1)
    (hdupIn : inPC T X ws dupC = 1)
    (hdupTop : ∀ ρ : H, topCL code act (inPC T X ws) (outPC T X ws) dupC [c₁] ρ = 1)
    (l : ℕ) (pl ql : ℕ × Bool) (hdpIn : inPC T X' ws' (.table l pl ql) = 1)
    (hA : TopRel T code act X X' ws ws' fc c₁ Fa ea) (hB : TopRel T code act X X' ws ws' fc c₁ Fb eb) :
    TopRel T code act X X' ws ws' fc c₁ (.comp dupC (.tensor Fa Fb)) (.comp (.table l pl ql) (.tensor ea eb)) := by
  obtain ⟨hiA, hiA', hoA, hlsa, hlfa, hbda, hrda, Ha⟩ := hA
  obtain ⟨hiB, hiB', hoB, hlsb, hlfb, hbdb, hrdb, Hb⟩ := hB
  have hW : wrapUnits (CExpr.comp dupC (.tensor Fa Fb)) = [ud] ++ (wrapUnits Fa ++ wrapUnits Fb) := by
    simp [wrapUnits, hdupU]
  have hD : decoderUnits (CExpr.comp (.table l pl ql) (.tensor ea eb)) = [] ++ (decoderUnits ea ++ decoderUnits eb) := by
    simp [decoderUnits]
  have hR1 : (readoutUnits fc 0 [ud]).length = ([] : List (Fin R₀.signature.coupons × ℕ)).length := by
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
  have hRo : (readoutUnits fc 0 (wrapUnits (CExpr.comp dupC (.tensor Fa Fb)))).length =
      (readoutUnits fc 0 (wrapUnits Fa)).length + (readoutUnits fc 0 (wrapUnits Fb)).length := by
    rw [hW, readoutUnits_append, readoutUnits_append, List.length_append, List.length_append,
      length_readoutUnits_off fc _ (wrapUnits Fa), length_readoutUnits_off fc _ (wrapUnits Fb)]
    simp [readoutUnits, hfd]
  have nP : nVars (CExpr.comp dupC (.tensor Fa Fb)) = 1 + nVars Fa + nVars Fb := by
    rw [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  have nQ : nVars (CExpr.comp (.table l pl ql) (.tensor ea eb)) = nVars ea + nVars eb := by
    rw [EvenProg.nVars_comp, EvenProg.nVars_tensor, nVars_table]; omega
  unfold TopRel
  rw [hS, nP, nQ]
  generalize islandSites fc c₁ Fa ea = sA at hlsa hlfa hbda Ha
  generalize islandSites fc c₁ Fb eb = sB at hlsb hlfb hbdb Hb
  obtain ⟨sa, fa⟩ := sA
  obtain ⟨sb, fb⟩ := sB
  simp only at hlsa hlfa hbda Ha hlsb hlfb hbdb Hb
  refine ⟨by rw [inPC_comp]; exact hdupIn, by rw [inPC_comp]; exact hdpIn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [outLettersC, hoA, hoB]
  · simp only [catSites, shiftSrc, List.nil_append, List.length_append, List.length_map, hlsa, hlsb]
  · simp only [catSites, List.length_append, List.length_cons, List.length_nil, hlfa, hlfb]; omega
  · intro s hs i hi
    simp only [catSites, shiftSrc, List.nil_append, List.map_append, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨s₀, hs₀, rfl⟩ | ⟨s₀, ⟨s₁, hs₁, rfl⟩, rfl⟩
    · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
      have := hbda s₀ hs₀ i₀ hi₀; simp only [List.length_cons, List.length_nil]; omega
    · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
      obtain ⟨i₁, hi₁, rfl⟩ := Option.mem_map.mp hi₀
      have := hbdb s₁ hs₁ i₁ hi₁; simp only [List.length_cons, List.length_nil]; omega
  · rw [hRo, hD, hrda, hrdb]; simp
  intro y y' hy hy' hok hsrc ρ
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
  simp only [catSites, List.nil_append] at hok
  rw [forcedOK_forced_cons_iff, forcedOK_append_iff (by omega)] at hok
  obtain ⟨rfl, hokA, hokB⟩ := hok
  rw [srcMatch_forced_cons_iff] at hsrc
  rw [srcMatch_catSites_iff (sa, fa) (sb, fb) (by simp only; omega) (by simp only; omega)
    (fun s hs i hi => by have := hbda s hs i hi; omega)] at hsrc
  obtain ⟨hsA, hsB⟩ := hsrc
  rw [topCL_comp_free_left code act _ _ hactOne _ _ rfl, nVars_table, List.drop_zero,
    topCL_comp_forced hactOne dupC _ hdupN hdupTop]
  refine topCL_tensor_congr (by rw [hiA, hiA']) (outPC_eq_of_letters hoA) (outPC_eq_of_letters hoB)
    (fun ρ' => ?_) (fun ρ' => ?_) ρ
  · rw [← hya', ← hya, List.take_left, List.take_left]
    exact Ha ya ya' hya hya' hokA hsA ρ'
  · rw [← hya', ← hya, List.drop_left, List.drop_left]
    exact Hb yb yb' hyb hyb' hokB hsB ρ'

/-! ## The bracketing of a forest -/

omit hact1 in
include hactOne in
/-- **The bracketing of a forest**: a forest of three trees nested on the right with the same top labels as an
enlarged tree, nested on the left has the same top labels as it (the top label of a tensor product is associative). -/
theorem topRel_reassoc (hactMul : ∀ t g h, act t (g * h) = act t g * act t h)
    (hactComp : ∀ s t g, act (s * t) g = act s (act t g))
    {FA FB FC e : CExpr R₀.signature} (dupC : CExpr R₀.signature) (ud : WrapUnit R₀.signature)
    (hdupU : wrapUnits dupC = [ud]) (hfd : fc ud.1 = true) (hnd : ud.nVars = 1) (hdupN : nVars dupC = 1)
    (hdupIn : inPC T X ws dupC = 1)
    (hdupTop : ∀ ρ : H, topCL code act (inPC T X ws) (outPC T X ws) dupC [c₁] ρ = 1)
    (hvA : TreeVars T X ws FA) (hvB : TreeVars T X ws FB) (hvC : TreeVars T X ws FC)
    (h : TopRel T code act X X' ws ws' fc c₁ (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e) :
    TopRel T code act X X' ws ws' fc c₁ (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e := by
  obtain ⟨-, hie, hoR, hlsR, hlfR, hbdR, hrdR, HR⟩ := h
  obtain ⟨hsa, hiFA⟩ := hvA
  obtain ⟨hsb, hiFB⟩ := hvB
  obtain ⟨hsc, hiFC⟩ := hvC
  have hR0 : (readoutUnits fc 0 [ud]).length = ([] : List (Fin R₀.signature.coupons × ℕ)).length := by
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
  have hRL : (readoutUnits fc 0 (wrapUnits (CExpr.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)))).length =
      rA + rB + rC := by
    rw [hWL]
    simp only [readoutUnits_append, List.length_append, length_readoutUnits_off fc _ (wrapUnits FA),
      length_readoutUnits_off fc _ (wrapUnits FB), length_readoutUnits_off fc _ (wrapUnits FC)]
    simp [readoutUnits, hfd]
    omega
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
  rw [hSR] at hlsR hlfR hbdR HR
  have nL : nVars (CExpr.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) =
      1 + (1 + nVars FA + nVars FB) + nVars FC := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  have nR : nVars (CExpr.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) =
      1 + nVars FA + (1 + nVars FB + nVars FC) := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  rw [nR] at hlfR hbdR HR
  unfold TopRel
  rw [hSL, nL]
  have hfa : sA.2.length = nVars FA := by rw [hsA]; simp only [islandSitesU]; rw [length_unitsForced_eq, hsa]
  have hfb : sB.2.length = nVars FB := by rw [hsB]; simp only [islandSitesU]; rw [length_unitsForced_eq, hsb]
  have hfc : sC.2.length = nVars FC := by rw [hsC]; simp only [islandSitesU]; rw [length_unitsForced_eq, hsc]
  have hba : ∀ s ∈ sA.1, ∀ i ∈ s, i < nVars FA := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hsa] at this
  have hbb : ∀ s ∈ sB.1, ∀ i ∈ s, i < nVars FB := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hsb] at this
  have hbc : ∀ s ∈ sC.1, ∀ i ∈ s, i < nVars FC := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hsc] at this
  clear_value sA sB sC
  obtain ⟨sa, fa⟩ := sA
  obtain ⟨sb, fb⟩ := sB
  obtain ⟨sc, fc'⟩ := sC
  simp only at hfa hfb hfc hba hbb hbc
  refine ⟨by rw [inPC_comp]; exact hdupIn, hie, ?_, ?_, ?_, ?_, by rw [hRL, hlD], ?_⟩
  · rw [hoR]; simp only [outLettersC, List.append_assoc]
  · rw [← hlsR]; simp [catSites, shiftSrc] <;> omega
  · simp only [catSites, List.length_append, List.length_cons, List.length_nil, hfa, hfb, hfc]; omega
  · intro s hs i hi
    simp only [catSites, shiftSrc, List.nil_append, List.map_append, List.map_map, List.mem_append, List.mem_map,
      Function.comp] at hs
    rcases hs with (⟨s₀, hs₀, rfl⟩ | ⟨s₀, hs₀, rfl⟩) | ⟨s₀, hs₀, rfl⟩
    · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
      obtain ⟨i₁, hi₁, rfl⟩ := Option.mem_map.mp hi₀
      have := hba s₀ hs₀ i₁ hi₁; simp; omega
    · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
      obtain ⟨i₁, hi₁, rfl⟩ := Option.mem_map.mp hi₀
      obtain ⟨i₂, hi₂, rfl⟩ := Option.mem_map.mp hi₁
      have := hbb s₀ hs₀ i₂ hi₂; simp; omega
    · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
      obtain ⟨i₁, hi₁, rfl⟩ := Option.mem_map.mp hi₀
      have := hbc s₀ hs₀ i₁ hi₁; simp; omega
  intro y y' hy hy' hok hsrc ρ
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
  -- the forced labels
  simp only [catSites, List.nil_append, List.append_assoc, List.cons_append] at hok
  rw [forcedOK_cons_iff, forcedOK_cons_iff, forcedOK_append_iff (show fa.length = yA.length by omega),
    forcedOK_append_iff (show fb.length = yB.length by omega)] at hok
  obtain ⟨ht₁, ht₂, hokA, hokB, hokC⟩ := hok
  subst t₁ t₂
  -- the sources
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
  -- the bracketing on the right
  have hR := HR (c₁ :: (yA ++ (c₁ :: (yB ++ yC)))) (yA' ++ (yB' ++ yC')) (by simp; omega) (by simp; omega)
    (by
      simp only [catSites, List.nil_append]
      rw [forcedOK_forced_cons_iff, forcedOK_append_iff (by omega), forcedOK_forced_cons_iff,
        forcedOK_append_iff (by omega)]
      exact ⟨rfl, hokA, rfl, hokB, hokC⟩)
    (by
      rw [srcMatch_forced_cons_iff,
        srcMatch_catSites_iff (sa, fa) (catSites ([], [some c₁]) (catSites (sb, fb) (sc, fc'))) (by simp only; omega)
          (by simp only; omega) (fun s hs i hi => by have := hba s hs i hi; omega),
        srcMatch_forced_cons_iff,
        srcMatch_catSites_iff (sb, fb) (sc, fc') (by simp only; omega) (by simp only; omega)
          (fun s hs i hi => by have := hbb s hs i hi; omega)]
      exact ⟨hsA, hsB, hsC⟩) ρ
  rw [hR]
  -- the two bracketings have the same top label
  have hinAB : inPC T X ws (.comp dupC (.tensor FA FB)) = inPC T X ws (.tensor FA FB) := by
    rw [inPC_comp, hdupIn, inPC_tensor, hiFA, hiFB, one_mul]
  have hinBC : inPC T X ws (.comp dupC (.tensor FB FC)) = inPC T X ws (.tensor FB FC) := by
    rw [inPC_comp, hdupIn, inPC_tensor, hiFB, hiFC, one_mul]
  have nAB : nVars (CExpr.comp dupC (.tensor FA FB)) = 1 + (nVars FA + nVars FB) := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]
  have nBC : nVars (CExpr.comp dupC (.tensor FB FC)) = 1 + (nVars FB + nVars FC) := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]
  have eL : topCL code act (inPC T X ws) (outPC T X ws) (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC))
      (c₁ :: (c₁ :: (yA ++ yB) ++ yC)) ρ =
      topCL code act (inPC T X ws) (outPC T X ws) (.tensor (.tensor FA FB) FC) (yA ++ yB ++ yC) ρ := by
    rw [topCL_comp_forced hactOne dupC _ hdupN hdupTop]
    have l1 : (yA ++ yB).length = nVars FA + nVars FB := by rw [List.length_append]; omega
    have l2 : (c₁ :: (yA ++ yB)).length = 1 + (nVars FA + nVars FB) := by rw [List.length_cons]; omega
    refine (topCL_tensor_congr hinAB.symm (outPC_comp _ _).symm rfl (fun ρ' => ?_) (fun ρ' => ?_) ρ).symm
    · rw [nAB, EvenProg.nVars_tensor, List.take_left' l1, List.take_left' l2,
        topCL_comp_forced hactOne dupC _ hdupN hdupTop]
    · rw [nAB, EvenProg.nVars_tensor, List.drop_left' l1, List.drop_left' l2]
  have eR : topCL code act (inPC T X ws) (outPC T X ws) (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC))))
      (c₁ :: (yA ++ (c₁ :: (yB ++ yC)))) ρ =
      topCL code act (inPC T X ws) (outPC T X ws) (.tensor FA (.tensor FB FC)) (yA ++ (yB ++ yC)) ρ := by
    rw [topCL_comp_forced hactOne dupC _ hdupN hdupTop]
    refine (topCL_tensor_congr rfl rfl (outPC_comp _ _).symm (fun ρ' => ?_) (fun ρ' => ?_) ρ).symm
    · rw [List.take_left' hyA, List.take_left' hyA]
    · rw [List.drop_left' hyA, List.drop_left' hyA, topCL_comp_forced hactOne dupC _ hdupN hdupTop]
  rw [eR, eL, ← List.append_assoc]
  exact (topCL_tensor_assoc code act _ _ hactMul hactComp FA FB FC (inPC_tensor FA FB) (outPC_tensor FA FB)
    (outPC_tensor FB FC) _ ρ).symm

/-! ## Forests -/

omit hact1 hactOne in
/-- The equality tensor of three legs after two trees side by side is a tree with its variables. -/
theorem treeVars_dup {FA FB : CExpr R₀.signature} (dupC : CExpr R₀.signature) (ud : WrapUnit R₀.signature)
    (hdupU : wrapUnits dupC = [ud]) (hnd : ud.nVars = 1) (hdupN : nVars dupC = 1) (hdupIn : inPC T X ws dupC = 1)
    (hA : TreeVars T X ws FA) (hB : TreeVars T X ws FB) : TreeVars T X ws (.comp dupC (.tensor FA FB)) := by
  refine ⟨?_, by rw [inPC_comp]; exact hdupIn⟩
  have hW : wrapUnits (CExpr.comp dupC (.tensor FA FB)) = [ud] ++ (wrapUnits FA ++ wrapUnits FB) := by
    simp [wrapUnits, hdupU]
  rw [hW, EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hnd,
    hA.1, hB.1]
  omega

omit hact1 hactOne in
theorem treeVars_pubForest (dupC : CExpr R₀.signature)
    (hvacc : ∀ {FA FB : CExpr R₀.signature}, TreeVars T X ws FA → TreeVars T X ws FB →
      TreeVars T X ws (.comp dupC (.tensor FA FB))) :
    ∀ (F : CExpr R₀.signature) (Ls : List (CExpr R₀.signature)), TreeVars T X ws F → (∀ G ∈ Ls, TreeVars T X ws G) →
      TreeVars T X ws (pubForest dupC F Ls)
  | F, [], hF, _ => hF
  | F, G :: rest, hF, hL => hvacc (treeVars_pubForest dupC hvacc G rest (hL G List.mem_cons_self)
      fun G' hG' => hL G' (List.mem_cons_of_mem _ hG')) hF

omit hact1 hactOne in
/-- **Accumulated forests have the same top labels**: when every pair of trees has, and the product and bracketing
steps hold, the forest nested on the left beside an accumulated tree and the enlarged forest accumulated on the
right have the same top labels. -/
theorem topRel_pubAcc (dupC dp : CExpr R₀.signature)
    (hprod : ∀ {Fa Fb ea eb : CExpr R₀.signature}, TopRel T code act X X' ws ws' fc c₁ Fa ea →
      TopRel T code act X X' ws ws' fc c₁ Fb eb →
      TopRel T code act X X' ws ws' fc c₁ (.comp dupC (.tensor Fa Fb)) (.comp dp (.tensor ea eb)))
    (hassoc : ∀ {FA FB FC e : CExpr R₀.signature}, TreeVars T X ws FA → TreeVars T X ws FB → TreeVars T X ws FC →
      TopRel T code act X X' ws ws' fc c₁ (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e →
      TopRel T code act X X' ws ws' fc c₁ (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e)
    (hvacc : ∀ {FA FB : CExpr R₀.signature}, TreeVars T X ws FA → TreeVars T X ws FB →
      TreeVars T X ws (.comp dupC (.tensor FA FB))) :
    ∀ (Ls : List (CExpr R₀.signature × CExpr R₀.signature)) (Facc eacc : CExpr R₀.signature),
      (∀ p ∈ Ls, TopRel T code act X X' ws ws' fc c₁ p.1 p.2) →
      TopRel T code act X X' ws ws' fc c₁ Facc eacc →
      TopRel T code act X X' ws ws' fc c₁ (pubAcc dupC Facc (Ls.map Prod.fst)) (privAcc dp eacc (Ls.map Prod.snd))
  | [], Facc, eacc, _, hT => hT
  | (Ft, et) :: rest, Facc, eacc, hL, hT => by
      have hTt := hL (Ft, et) List.mem_cons_self
      have hL' : ∀ p ∈ rest, TopRel T code act X X' ws ws' fc c₁ p.1 p.2 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
      have ih := topRel_pubAcc dupC dp hprod hassoc hvacc rest (.comp dupC (.tensor Ft Facc))
        (.comp dp (.tensor et eacc)) hL' (hprod hTt hT)
      simp only [List.map_cons, privAcc]
      cases rest with
      | nil => exact ih
      | cons q rest' =>
          simp only [List.map_cons, pubAcc] at ih ⊢
          have hVr : TreeVars T X ws (pubForest dupC q.1 (rest'.map Prod.fst)) :=
            treeVars_pubForest dupC hvacc q.1 _ (treeVars_of_topRel (hL' q List.mem_cons_self)) fun G hG => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hG
              exact treeVars_of_topRel (hL' p (List.mem_cons_of_mem _ hp))
          show TopRel T code act X X' ws ws' fc c₁
            (.comp dupC (.tensor (pubForest dupC Ft (q.1 :: rest'.map Prod.fst)) Facc)) _
          exact hassoc hVr (treeVars_of_topRel hTt) (treeVars_of_topRel hT) ih

omit hact1 hactOne in
/-- **Forests have the same top labels**: the forest nested on the left and the enlarged forest nested on the right,
the first tree innermost, when every pair of trees has. -/
theorem topRel_forest (dupC dp : CExpr R₀.signature)
    (hprod : ∀ {Fa Fb ea eb : CExpr R₀.signature}, TopRel T code act X X' ws ws' fc c₁ Fa ea →
      TopRel T code act X X' ws ws' fc c₁ Fb eb →
      TopRel T code act X X' ws ws' fc c₁ (.comp dupC (.tensor Fa Fb)) (.comp dp (.tensor ea eb)))
    (hassoc : ∀ {FA FB FC e : CExpr R₀.signature}, TreeVars T X ws FA → TreeVars T X ws FB → TreeVars T X ws FC →
      TopRel T code act X X' ws ws' fc c₁ (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e →
      TopRel T code act X X' ws ws' fc c₁ (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e)
    (hvacc : ∀ {FA FB : CExpr R₀.signature}, TreeVars T X ws FA → TreeVars T X ws FB →
      TreeVars T X ws (.comp dupC (.tensor FA FB)))
    (F₁ e₁ : CExpr R₀.signature) (Ls : List (CExpr R₀.signature × CExpr R₀.signature))
    (h₁ : TopRel T code act X X' ws ws' fc c₁ F₁ e₁) (hL : ∀ p ∈ Ls, TopRel T code act X X' ws ws' fc c₁ p.1 p.2) :
    TopRel T code act X X' ws ws' fc c₁ (pubForest dupC F₁ (Ls.map Prod.fst)) (privAcc dp e₁ (Ls.map Prod.snd)) := by
  rw [pubForest_eq_pubAcc]
  exact topRel_pubAcc dupC dp hprod hassoc hvacc Ls F₁ e₁ hL h₁

end Rel

end SymPlGH.Paper.Section14Record
