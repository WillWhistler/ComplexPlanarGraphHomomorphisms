module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingLiftsIsland

/-!
# The start data of the private copies of the readers along a forest (Section 14.10; Lemma 14.37)

The island sites keep the start data of the readers (`LiftRel`) through the bracketing of a forest
(`liftRel_reassoc`): the private sites stay and the forced entries of the equality tensors move, so the public
variables of the first tree are re-indexed past the second equality tensor (`pairLifts_reindex`), with the same
kinds and, the output of a composite being that of its second arm, the same lifts. With the product node this gives
accumulated forests (`liftRel_pubAcc`) and forests (`liftRel_forest`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)

/-! ## Re-indexing the public variables -/

section Reindex

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws ws' : WordProgram} {d : ℕ}

/-- **Re-indexing the public variables keeps the start data**: sites whose sources are moved by a map of the public
variables, to a public expression with the same output letters and, at every moved source, the same kind and lift. -/
theorem pairLifts_reindex {c c₂ e : CExpr R₀.signature} {s s₂ : List (Option ℕ) × List (Option (Fin d))}
    (φ : ℕ → ℕ) (h : PairLifts T X ws ws' c e s) (h2 : s₂.2.length = nVars c₂)
    (h1 : s₂.1 = s.1.map (Option.map φ)) (hb : ∀ o ∈ s.1, ∀ i ∈ o, φ i < nVars c₂)
    (hout : outLettersC X ws c₂ = outLettersC X ws c)
    (hk : ∀ o ∈ s.1, ∀ i ∈ o, (CExpr.varKinds c₂)[φ i]? = (CExpr.varKinds c)[i]? ∧
      ∀ ρ, (varLifts T (outPC T X ws) ρ c₂)[φ i]? = (varLifts T (outPC T X ws) ρ c)[i]?) :
    PairLifts T X ws ws' c₂ e s₂ := by
  obtain ⟨-, l1, -, lo, l5⟩ := h
  refine ⟨h2, by rw [h1, List.length_map, l1], ?_, by rw [lo, hout], ?_⟩
  · intro o ho i hi
    rw [h1] at ho
    obtain ⟨o₀, ho₀, rfl⟩ := List.mem_map.mp ho
    obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
    exact hb o₀ ho₀ i₀ hi₀
  · intro j i a hj hi
    rw [h1, List.getElem?_map] at hj
    cases hsj : s.1[j]? with
    | none => rw [hsj] at hj; cases hj
    | some o =>
        rw [hsj] at hj
        cases o with
        | none => cases hj
        | some i₀ =>
            simp only [Option.map_some, Option.some.injEq] at hj
            subst hj
            obtain ⟨k1, k2⟩ := hk _ (List.mem_of_getElem? hsj) i₀ rfl
            rw [k1] at hi
            obtain ⟨m1, m2⟩ := l5 j i₀ a hsj hi
            exact ⟨m1, fun ρ => by rw [k2 ρ]; exact m2 ρ⟩

/-- The entries of the two bracketings of three lists after two singletons, at the first list. -/
theorem getElem?_bracket_head {α : Type} (P Q P' Q' A A' M N : List α) (hP : P.length = 1) (hP' : P'.length = 1)
    (hQ' : Q'.length = 1) (x : ℕ) (hx : x < A.length) (hx' : x < A'.length) :
    (P' ++ ((Q' ++ (A' ++ M)) ++ N))[x + 2]? = A'[x]? ∧ (P ++ (A ++ (Q ++ M)))[x + 1]? = A[x]? := by
  constructor
  · rw [List.getElem?_append_right (by omega), hP', List.append_assoc, List.getElem?_append_right (by omega), hQ',
      show x + 2 - 1 - 1 = x by omega, List.append_assoc, List.getElem?_append_left hx']
  · rw [List.getElem?_append_right (by omega), hP, show x + 1 - 1 = x by omega, List.getElem?_append_left hx]

/-- The entries of the two bracketings of three lists after two singletons, past the first list. -/
theorem getElem?_bracket_tail {α : Type} (P Q P' Q' A A' B C : List α) (hP : P.length = 1) (hQ : Q.length = 1)
    (hP' : P'.length = 1) (hQ' : Q'.length = 1) (hA : A'.length = A.length) (k : ℕ) (hk : 2 + A.length ≤ k) :
    (P' ++ ((Q' ++ (A' ++ B)) ++ C))[k]? = (P ++ (A ++ (Q ++ (B ++ C))))[k]? := by
  have e : (P' ++ Q' ++ A').length = (P ++ A ++ Q).length := by
    simp only [List.length_append, hP, hQ, hP', hQ', hA]; omega
  have e2 : (P ++ A ++ Q).length = 2 + A.length := by
    simp only [List.length_append, hP, hQ]; omega
  rw [show P' ++ ((Q' ++ (A' ++ B)) ++ C) = (P' ++ Q' ++ A') ++ (B ++ C) by simp,
    show P ++ (A ++ (Q ++ (B ++ C))) = (P ++ A ++ Q) ++ (B ++ C) by simp,
    List.getElem?_append_right (l₁ := P' ++ Q' ++ A') (by omega),
    List.getElem?_append_right (l₁ := P ++ A ++ Q) (by omega), e]

end Reindex

/-! ## The bracketing of a forest -/

section Forest

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws ws' : WordProgram} {d : ℕ}
  {fc : Fin R₀.signature.coupons → Bool} {c₁ : Fin d}

theorem treeVarsL_of_liftRel {F e : CExpr R₀.signature} (h : LiftRel T X ws ws' fc c₁ F e) : TreeVarsL F := by
  have := h.1.1
  rw [islandSites_eq_U] at this
  simp only [islandSitesU] at this
  rw [length_unitsForced_eq] at this
  exact this

/-- **The bracketing of a forest**: a forest of three trees nested on the right keeping the start data of the readers
against an enlarged tree, nested on the left keeps them too (the private sites stay, the forced entries of the
equality tensors move). -/
theorem liftRel_reassoc {FA FB FC e : CExpr R₀.signature} (dupC : CExpr R₀.signature) (ud : WrapUnit R₀.signature)
    (hdupU : wrapUnits dupC = [ud]) (hfd : fc ud.1 = true) (hnd : ud.nVars = 1)
    (hdupK : CExpr.varKinds dupC = [none])
    (hvA : TreeVarsL FA) (hvB : TreeVarsL FB) (hvC : TreeVarsL FC)
    (h : LiftRel T X ws ws' fc c₁ (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e) :
    LiftRel T X ws ws' fc c₁ (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e := by
  obtain ⟨hP, hrdR⟩ := h
  have hdupN : nVars dupC = 1 := by simp [nVars, hdupK]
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
  rw [hSR] at hP
  refine ⟨?_, by rw [hRL, ← hDdef, hlD]⟩
  rw [hSL]
  have hfa : sA.2.length = nVars FA := by rw [hsA]; simp only [islandSitesU]; rw [length_unitsForced_eq, hvA]
  have hfb : sB.2.length = nVars FB := by rw [hsB]; simp only [islandSitesU]; rw [length_unitsForced_eq, hvB]
  have hfc : sC.2.length = nVars FC := by rw [hsC]; simp only [islandSitesU]; rw [length_unitsForced_eq, hvC]
  have hba : ∀ s ∈ sA.1, ∀ i ∈ s, i < nVars FA := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hvA] at this
  have hbb : ∀ s ∈ sB.1, ∀ i ∈ s, i < nVars FB := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hvB] at this
  have hbc : ∀ s ∈ sC.1, ∀ i ∈ s, i < nVars FC := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hvC] at this
  clear_value sA sB sC
  obtain ⟨sa, fa⟩ := sA
  obtain ⟨sb, fb⟩ := sB
  obtain ⟨sc, fc'⟩ := sC
  simp only at hfa hfb hfc hba hbb hbc
  set nA := nVars FA with hnA
  set nB := nVars FB with hnB
  set nC := nVars FC with hnC
  have eR : (catSites ([], [some c₁]) (catSites (sa, fa) (catSites ([], [some c₁]) (catSites (sb, fb) (sc, fc'))))).1 =
      sa.map (Option.map (· + 1)) ++ (sb.map (Option.map (· + (2 + nA))) ++
        sc.map (Option.map (· + (2 + nA + nB)))) := by
    simp only [catSites, shiftSrc, List.nil_append, List.map_append, List.map_map, List.length_cons,
      List.length_nil, hfa, hfb]
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_) <;>
      refine List.map_congr_left fun o _ => ?_ <;> cases o <;> simp <;> omega
  have eL : (catSites ([], [some c₁]) (catSites (catSites ([], [some c₁]) (catSites (sa, fa) (sb, fb))) (sc, fc'))).1 =
      sa.map (Option.map (· + 2)) ++ (sb.map (Option.map (· + (2 + nA))) ++
        sc.map (Option.map (· + (2 + nA + nB)))) := by
    simp only [catSites, shiftSrc, List.nil_append, List.map_append, List.map_map, List.length_cons,
      List.length_nil, List.length_append, hfa, hfb, List.append_assoc]
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_) <;>
      refine List.map_congr_left fun o _ => ?_ <;> cases o <;> simp <;> omega
  -- the public variables: the first tree moves past the second equality tensor
  let φ : ℕ → ℕ := fun i => if i < 1 + nA then i + 1 else i
  -- the kinds and lifts of both bracketings
  have kL : CExpr.varKinds (CExpr.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) =
      CExpr.varKinds dupC ++ ((CExpr.varKinds dupC ++ (CExpr.varKinds FA ++ CExpr.varKinds FB)) ++
        CExpr.varKinds FC) := rfl
  have kR : CExpr.varKinds (CExpr.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) =
      CExpr.varKinds dupC ++ (CExpr.varKinds FA ++ (CExpr.varKinds dupC ++ (CExpr.varKinds FB ++
        CExpr.varKinds FC))) := rfl
  have hkA : (CExpr.varKinds FA).length = nA := rfl
  have hkB : (CExpr.varKinds FB).length = nB := rfl
  have hkC : (CExpr.varKinds FC).length = nC := rfl
  have hd1 : (CExpr.varKinds dupC).length = 1 := by rw [hdupK]; rfl
  have hdl : ∀ (outP : CExpr R₀.signature → H) ρ, (varLifts T outP ρ dupC).length = 1 := fun outP ρ => by
    rw [length_varLifts, hd1]
  have hlA : ∀ (outP : CExpr R₀.signature → H) ρ, (varLifts T outP ρ FA).length = nA := fun outP ρ => by
    rw [length_varLifts]
  have hperm : ∀ ρ, permLift (outPC T X ws (.comp dupC (.tensor FB FC))) ρ =
      permLift (outPC T X ws FB) (permLift (outPC T X ws FC) ρ) := fun ρ => by
    simp only [permLift, outPC_comp, outPC_tensor, mul_inv_rev, mul_assoc]
  have nL : nVars (CExpr.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) = 2 + nA + nB + nC := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  refine pairLifts_reindex φ hP ?_ ?_ ?_ ?_ ?_
  · simp only [catSites, List.length_append, List.length_cons, List.length_nil, hfa, hfb, hfc, nL]; omega
  · rw [eL, eR]
    simp only [List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_) <;>
      refine List.map_congr_left fun o ho => ?_ <;> cases o <;>
      simp only [Option.map_none, Option.map_some, Function.comp_apply, Option.some.injEq]
    · have := hba _ ho _ rfl; simp only [φ]; rw [if_pos (by omega)]
    · simp only [φ]; rw [if_neg (by omega)]
    · simp only [φ]; rw [if_neg (by omega)]
  · rw [eR]
    intro o ho i hi
    simp only [List.mem_append, List.mem_map] at ho
    rw [nL]
    rcases ho with ⟨o₀, ho₀, rfl⟩ | ⟨o₀, ho₀, rfl⟩ | ⟨o₀, ho₀, rfl⟩ <;>
      obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
    · have := hba o₀ ho₀ i₀ hi₀; simp only [φ]; rw [if_pos (by omega)]; omega
    · have := hbb o₀ ho₀ i₀ hi₀; simp only [φ]; rw [if_neg (by omega)]; omega
    · have := hbc o₀ ho₀ i₀ hi₀; simp only [φ]; rw [if_neg (by omega)]; omega
  · simp only [outLettersC, List.append_assoc]
  · rw [eR]
    intro o ho i hi
    simp only [List.mem_append, List.mem_map] at ho
    rcases ho with ⟨o₀, ho₀, rfl⟩ | ⟨o₀, ho₀, rfl⟩ | ⟨o₀, ho₀, rfl⟩ <;>
      obtain ⟨x, hx, rfl⟩ := Option.mem_map.mp hi
    · have hxb := hba o₀ ho₀ x hx
      simp only [φ]
      rw [if_pos (by omega)]
      refine ⟨?_, fun ρ => ?_⟩
      · rw [kL, kR, (getElem?_bracket_head _ (CExpr.varKinds dupC) _ _ _ (CExpr.varKinds FA) _ _ hd1 hd1 hd1
          x (by omega) (by omega)).1, (getElem?_bracket_head _ (CExpr.varKinds dupC) _ _ _ (CExpr.varKinds FA)
          _ (CExpr.varKinds FC) hd1 hd1 hd1 x (by omega) (by omega)).2]
      · simp only [varLifts]
        rw [(getElem?_bracket_head (varLifts T (outPC T X ws) ρ dupC) (varLifts T (outPC T X ws) ρ dupC)
          (varLifts T (outPC T X ws) ρ dupC) (varLifts T (outPC T X ws) (permLift (outPC T X ws FC) ρ) dupC)
          (varLifts T (outPC T X ws) (permLift (outPC T X ws (.comp dupC (.tensor FB FC))) ρ) FA)
          (varLifts T (outPC T X ws) (permLift (outPC T X ws FB) (permLift (outPC T X ws FC) ρ)) FA)
          (varLifts T (outPC T X ws) (permLift (outPC T X ws FC) ρ) FB) (varLifts T (outPC T X ws) ρ FC)
          (hdl _ _) (hdl _ _) (hdl _ _) x (by rw [hlA]; omega) (by rw [hlA]; omega)).1]
        rw [(getElem?_bracket_head (varLifts T (outPC T X ws) ρ dupC) (varLifts T (outPC T X ws) ρ dupC)
          (varLifts T (outPC T X ws) ρ dupC) (varLifts T (outPC T X ws) (permLift (outPC T X ws FC) ρ) dupC)
          (varLifts T (outPC T X ws) (permLift (outPC T X ws (.comp dupC (.tensor FB FC))) ρ) FA)
          (varLifts T (outPC T X ws) (permLift (outPC T X ws FB) (permLift (outPC T X ws FC) ρ)) FA)
          (varLifts T (outPC T X ws) (permLift (outPC T X ws FC) ρ) FB ++ varLifts T (outPC T X ws) ρ FC)
          (varLifts T (outPC T X ws) ρ FC)
          (hdl _ _) (hdl _ _) (hdl _ _) x (by rw [hlA]; omega) (by rw [hlA]; omega)).2, hperm]
    all_goals
      simp only [φ]
      rw [if_neg (by omega)]
      refine ⟨?_, fun ρ => ?_⟩
      · rw [kL, kR]
        exact getElem?_bracket_tail _ _ _ _ _ _ _ _ hd1 hd1 hd1 hd1 rfl _ (by rw [hkA]; omega)
      · simp only [varLifts]
        exact getElem?_bracket_tail _ _ _ _ _ _ _ _ (hdl _ _) (hdl _ _) (hdl _ _) (hdl _ _)
          (by rw [hlA, hlA]) _ (by rw [hlA]; omega)

/-! ## Forests -/

/-- The equality tensor of three legs after two trees side by side is a tree with its variables. -/
theorem treeVarsL_dup {FA FB : CExpr R₀.signature} (dupC : CExpr R₀.signature) (ud : WrapUnit R₀.signature)
    (hdupU : wrapUnits dupC = [ud]) (hnd : ud.nVars = 1) (hdupK : CExpr.varKinds dupC = [none])
    (hA : TreeVarsL FA) (hB : TreeVarsL FB) : TreeVarsL (.comp dupC (.tensor FA FB)) := by
  have hdupN : nVars dupC = 1 := by simp [nVars, hdupK]
  have hW : wrapUnits (CExpr.comp dupC (.tensor FA FB)) = [ud] ++ (wrapUnits FA ++ wrapUnits FB) := by
    simp [wrapUnits, hdupU]
  unfold TreeVarsL at hA hB ⊢
  rw [hW, EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hnd,
    hA, hB]
  omega

theorem treeVarsL_pubForest (dupC : CExpr R₀.signature)
    (hvacc : ∀ {FA FB : CExpr R₀.signature}, TreeVarsL FA → TreeVarsL FB → TreeVarsL (.comp dupC (.tensor FA FB))) :
    ∀ (F : CExpr R₀.signature) (Ls : List (CExpr R₀.signature)), TreeVarsL F → (∀ G ∈ Ls, TreeVarsL G) →
      TreeVarsL (pubForest dupC F Ls)
  | F, [], hF, _ => hF
  | F, G :: rest, hF, hL => hvacc (treeVarsL_pubForest dupC hvacc G rest (hL G List.mem_cons_self)
      fun G' hG' => hL G' (List.mem_cons_of_mem _ hG')) hF

/-- **Accumulated forests keep the start data of the readers**: when every pair of trees does, and the product and
bracketing steps hold, the forest nested on the left beside an accumulated tree and the enlarged forest accumulated on
the right keep them. -/
theorem liftRel_pubAcc (dupC dp : CExpr R₀.signature)
    (hprod : ∀ {Fa Fb ea eb : CExpr R₀.signature}, LiftRel T X ws ws' fc c₁ Fa ea → LiftRel T X ws ws' fc c₁ Fb eb →
      LiftRel T X ws ws' fc c₁ (.comp dupC (.tensor Fa Fb)) (.comp dp (.tensor ea eb)))
    (hassoc : ∀ {FA FB FC e : CExpr R₀.signature}, TreeVarsL FA → TreeVarsL FB → TreeVarsL FC →
      LiftRel T X ws ws' fc c₁ (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e →
      LiftRel T X ws ws' fc c₁ (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e)
    (hvacc : ∀ {FA FB : CExpr R₀.signature}, TreeVarsL FA → TreeVarsL FB → TreeVarsL (.comp dupC (.tensor FA FB))) :
    ∀ (Ls : List (CExpr R₀.signature × CExpr R₀.signature)) (Facc eacc : CExpr R₀.signature),
      (∀ p ∈ Ls, LiftRel T X ws ws' fc c₁ p.1 p.2) → LiftRel T X ws ws' fc c₁ Facc eacc →
      LiftRel T X ws ws' fc c₁ (pubAcc dupC Facc (Ls.map Prod.fst)) (privAcc dp eacc (Ls.map Prod.snd))
  | [], Facc, eacc, _, hT => hT
  | (Ft, et) :: rest, Facc, eacc, hL, hT => by
      have hTt := hL (Ft, et) List.mem_cons_self
      have hL' : ∀ p ∈ rest, LiftRel T X ws ws' fc c₁ p.1 p.2 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
      have ih := liftRel_pubAcc dupC dp hprod hassoc hvacc rest (.comp dupC (.tensor Ft Facc))
        (.comp dp (.tensor et eacc)) hL' (hprod hTt hT)
      simp only [List.map_cons, privAcc]
      cases rest with
      | nil => exact ih
      | cons q rest' =>
          simp only [List.map_cons, pubAcc] at ih ⊢
          have hVr : TreeVarsL (pubForest dupC q.1 (rest'.map Prod.fst)) :=
            treeVarsL_pubForest dupC hvacc q.1 _ (treeVarsL_of_liftRel (hL' q List.mem_cons_self)) fun G hG => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hG
              exact treeVarsL_of_liftRel (hL' p (List.mem_cons_of_mem _ hp))
          show LiftRel T X ws ws' fc c₁
            (.comp dupC (.tensor (pubForest dupC Ft (q.1 :: rest'.map Prod.fst)) Facc)) _
          exact hassoc hVr (treeVarsL_of_liftRel hTt) (treeVarsL_of_liftRel hT) ih

/-- **Forests keep the start data of the readers**: the forest nested on the left and the enlarged forest nested on
the right, the first tree innermost, when every pair of trees does. -/
theorem liftRel_forest (dupC dp : CExpr R₀.signature)
    (hprod : ∀ {Fa Fb ea eb : CExpr R₀.signature}, LiftRel T X ws ws' fc c₁ Fa ea → LiftRel T X ws ws' fc c₁ Fb eb →
      LiftRel T X ws ws' fc c₁ (.comp dupC (.tensor Fa Fb)) (.comp dp (.tensor ea eb)))
    (hassoc : ∀ {FA FB FC e : CExpr R₀.signature}, TreeVarsL FA → TreeVarsL FB → TreeVarsL FC →
      LiftRel T X ws ws' fc c₁ (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e →
      LiftRel T X ws ws' fc c₁ (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e)
    (hvacc : ∀ {FA FB : CExpr R₀.signature}, TreeVarsL FA → TreeVarsL FB → TreeVarsL (.comp dupC (.tensor FA FB)))
    (F₁ e₁ : CExpr R₀.signature) (Ls : List (CExpr R₀.signature × CExpr R₀.signature))
    (h₁ : LiftRel T X ws ws' fc c₁ F₁ e₁) (hL : ∀ p ∈ Ls, LiftRel T X ws ws' fc c₁ p.1 p.2) :
    LiftRel T X ws ws' fc c₁ (pubForest dupC F₁ (Ls.map Prod.fst)) (privAcc dp e₁ (Ls.map Prod.snd)) := by
  rw [pubForest_eq_pubAcc]
  exact liftRel_pubAcc dupC dp hprod hassoc hvacc Ls F₁ e₁ hL h₁

end Forest

end SymPlGH.Paper.Section14Record
