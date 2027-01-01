module

public import SymPlGH.Paper.Section14PlusC3CapNames
public import SymPlGH.Paper.Section14PlusC3BendVal
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapFeedRootOn
public import SymPlGH.Paper.Section14PlusDiscFamilyBandCup
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapBandAt
public import SymPlGH.Paper.Section14PlusWrapKeyWiring

/-!
# The turns of the nested cups of a bend at the readers of its read cups (Lemma 14.46, proof of Lemma 14.36)

For a listed string of letters, the turns `2ℓ` and `2ℓ + 1` of the nested cups of its leaf ports stand at the
coordinates of the two readers of the read cup of the letter `ℓ` (`plusCupPorts_wordCoords`), are carried by the one
letter of that cup (`plusCupPorts_turnLetters`), and read that letter and its dual (`plusCupPorts_kinds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐊𝐂" => plusLoopCaps X (routeTyping X) (concExtra X)

local notation "𝐂" => concreteCat X
local notation "𝐏𝐃" => plusDataKit X (routeBlocks X) (routeBanks X)
local notation "𝐖" => (concreteCat X).plusProgram wsr
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐰𝐩" => plusWp X (routeTyping X) (concExtra X) ((concreteCat X).plusProgram wsr)

/-- Two expressions related by a heterogeneous equality along equal words have one arity. -/
theorem arity_eq_of_heq {n : ℕ} {S : CouponSignature n} {u v u' v' : List (Fin n)} {e : Expr S u v}
    {e' : Expr S u' v'} (hu : u = u') (hv : v = v') (h : HEq e e') : Expr.arity e = Expr.arity e' := by
  subst hu hv
  cases h
  rfl

variable {X} in
/-- The coordinates of the two readers of the read cup of a letter, in any kit of caps. -/
theorem cupCoords1_eq {Lf : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum Lf} {laws : R.Laws}
    {n : ℕ} {H : Type} [Group H] {TL : LiftedLetters R n H} {S : CouponSignature n}
    {mat : ∀ k, Matrix (WordIdx TL.dim (S.output k)) (WordIdx TL.dim (S.input k)) Lf.K}
    {A : H → Matrix R.Reg R.Reg Lf.K} (K : LoopCaps R laws TL S mat A) (a : Fin n) :
    cupCoords1 K a = [10, 13] := by
  simp [cupCoords1, LoopCaps.cupE, Expr.arity_couponCast, readsSlots, Expr.arity]

variable {X} in
/-- The coordinates of the readers of the read cup of one letter, at the positions of the bend word. -/
theorem cupChainCoords_single {Lf : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum Lf}
    {laws : R.Laws} {n : ℕ} {H : Type} [Group H] {TL : LiftedLetters R n H} {S : CouponSignature n}
    {mat : ∀ k, Matrix (WordIdx TL.dim (S.output k)) (WordIdx TL.dim (S.input k)) Lf.K}
    {A : H → Matrix R.Reg R.Reg Lf.K} (K : LoopCaps R laws TL S mat A) (a : Fin n) :
    (cupChainCoords K [a]).getD 0 0 = 10 ∧ (cupChainCoords K [a]).getD 1 0 = 13 := by
  simp only [cupChainCoords, cupCoords1_eq]
  exact ⟨rfl, rfl⟩

variable {X} in
/-- **The coordinates of the readers of the nested read cups of a string of at least two letters**: the outer letter
at `11` and `14`, the inner string in between, shifted past the read cup of the outer letter and the identity of its
dual leg. -/
theorem cupChainCoords_cons₂ {Lf : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum Lf}
    {laws : R.Laws} {n : ℕ} {H : Type} [Group H] {TL : LiftedLetters R n H} {S : CouponSignature n}
    {mat : ∀ k, Matrix (WordIdx TL.dim (S.output k)) (WordIdx TL.dim (S.input k)) Lf.K}
    {A : H → Matrix R.Reg R.Reg Lf.K} (K : LoopCaps R laws TL S mat A) (a b : Fin n) (W : List (Fin n))
    {s : ℕ} (hs : Expr.arity (plusCupE K a) = s) :
    (cupChainCoords K (a :: b :: W)).getD 0 0 = 11 ∧
      (cupChainCoords K (a :: b :: W)).getD (2 * (W.length + 2) - 1) 0 = 14 ∧
      ∀ ℓ < 2 * (W.length + 1),
        (cupChainCoords K (a :: b :: W)).getD (ℓ + 1) 0 = (cupChainCoords K (b :: W)).getD ℓ 0 + (1 + s + 2 + 1) := by
  have hlen : (cupChainCoords K (b :: W)).length = 2 * (W.length + 1) := by
    rw [length_cupChainCoords, length_bendWord]; simp
  simp only [cupChainCoords, cupCoords1_eq]
  refine ⟨rfl, ?_, fun ℓ hℓ => ?_⟩
  · rw [show 2 * (W.length + 2) - 1 = (cupChainCoords K (b :: W)).length + 1 by rw [hlen]; omega]
    simp only [List.getD_cons_succ]
    exact getD_map_append_last _ _ _
  · simp only [List.getD_cons_succ]
    rw [getD_map_append_mid _ _ (by rw [hlen]; exact hℓ), hs]
    simp [Expr.arity]

variable (wsr : WordProgram)

theorem plus_portWord_leafAddr_one {x : Letter} (hx : x ∈ (𝐂).letters) :
    portWordAt (𝐖) ((𝐂).leafAddr wsr x, false) = [x] := by
  simp [portWordAt, PlusCatalogue.word_leafAddr (concreteCat X) wsr x hx]

/-- **The arity of the expansion of the cup of a letter** is that of the read cup of the datum letter of its dual. -/
theorem plus_arityC_cup {x : Letter} (hx : x ∈ (𝐂).letters) {E : Σ u v, Expr (𝐔).signature u v} {ps : List ℕ}
    (h : CExpr.expandVars (𝐗) (𝐖) (.cup ((𝐂).leafAddr wsr x, false)) = some (E, ps)) :
    arityC (𝐖) (𝐗) (.cup ((𝐂).leafAddr wsr x, false)) = Expr.arity (plusCupE (𝐊𝐂) (𝐥𝐨 (dualLetter x))) := by
  have hl : (𝐂).Listed [x] := fun a ha => by simp at ha; exact ha ▸ hx
  obtain ⟨hu, hv, hheq⟩ := plus_toMirrors_cupPorts_heq_all X wsr [x] hl E ps h
  rw [arityC_eq (𝐖) h]
  have hbw : bendWord (𝐊𝐂) ([x].map fun x => 𝐥𝐨 (dualLetter x)) = ([x] ++ WordNode.dualWord [x]).map 𝐥𝐨 :=
    bendWord_lo_dual (P := plusDataAt X (routeTyping X) (concExtra X)) (𝐡𝐝) (𝐊𝐂) (fun _ => rfl)
      (fun b => EvenDatumCore.dualAt_dualAt b) [x]
  rw [← mapSig_arity (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx E.2.2]
  exact arity_eq_of_heq hu (hv.trans hbw.symm) hheq

/-- The expansion of an identity has arity one. -/
theorem plus_arityC_identity (p : ℕ × Bool) {E : Σ u v, Expr (𝐔).signature u v} {ps : List ℕ}
    (h : CExpr.expandVars (𝐗) (𝐖) (.identity p) = some (E, ps)) :
    arityC (𝐖) (𝐗) (.identity p) = 1 := by
  obtain ⟨u, v, e⟩ := E
  obtain ⟨hu, hv, he, -⟩ := inv_identity (concreteCat X) wsr h
  rw [arityC_eq (𝐖) h]
  exact arity_eq_of_heq hu hv he

/-- The turn coordinates of an identity: none. -/
theorem plus_wordCoords_identity (p : ℕ × Bool) : (𝐰𝐩) (.identity p) = [] := rfl

/-- The turn coordinates of the cup of a listed letter. -/
theorem plus_wordCoords_cup {x : Letter} (hx : x ∈ (𝐂).letters) : (𝐰𝐩) (.cup ((𝐂).leafAddr wsr x, false)) = [10, 13] :=
  cupPos_wordCoords (ws := 𝐖) (X := 𝐗) (𝐡𝐝) (plus_portWord_leafAddr_one X wsr hx)

set_option maxHeartbeats 4000000 in
/-- **The turn coordinates of the nested cups of the leaf ports of a listed string** (Step 14.46): the turns `2ℓ` and
`2ℓ + 1` of the nested cups, those of the cup of the letter `ℓ`, are at the coordinates of the readers of the nested
read cups at the positions `ℓ` and `2m - 1 - ℓ` of the bend word (`cupChainCoords`, `m` the length of the string). -/
theorem plusCupPorts_wordCoords : ∀ (Xw : Word), Xw ≠ [] → (𝐂).Listed Xw →
    ∀ (E : Σ u v, Expr (𝐔).signature u v) (ps : List ℕ),
      CExpr.expandVars (𝐗) (𝐖) ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr Xw)) = some (E, ps) →
      ∀ ℓ < Xw.length,
        (wordCoords (𝐖) (𝐗) (𝐰𝐩) ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr Xw)))[2 * ℓ]? =
            some ((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).getD ℓ 0) ∧
          (wordCoords (𝐖) (𝐗) (𝐰𝐩) ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr Xw)))[2 * ℓ + 1]? =
            some ((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).getD (2 * Xw.length - 1 - ℓ) 0)
  | [], h, _, _, _, _, _, _ => absurd rfl h
  | [x], _, hl, E, ps, he, ℓ, hℓ => by
      have hx : x ∈ (𝐂).letters := hl x (by simp)
      have hℓ0 : ℓ = 0 := by simpa using hℓ
      subst hℓ0
      have hw := plus_wordCoords_cup X wsr hx
      obtain ⟨g0, g1⟩ := cupChainCoords_single (𝐊𝐂) (𝐥𝐨 (dualLetter x))
      have e0 : ((𝐰𝐩) (.cup ((𝐂).leafAddr wsr x, false)))[0]? = some 10 := by rw [hw]; rfl
      have e1 : ((𝐰𝐩) (.cup ((𝐂).leafAddr wsr x, false)))[1]? = some 13 := by rw [hw]; rfl
      exact ⟨e0.trans (congrArg some g0.symm), e1.trans (congrArg some g1.symm)⟩
  | x :: y :: Xs, _, hl, E, ps, he, ℓ, hℓ => by
      have hx : x ∈ (𝐂).letters := hl x (by simp)
      have hl' : (𝐂).Listed (y :: Xs) := fun a ha => hl a (List.mem_cons_of_mem _ ha)
      have hcp : (𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (x :: y :: Xs)) =
          .comp (.cup ((𝐂).leafAddr wsr x, false))
            (.tensor (.identity ((𝐂).leafAddr wsr x, false))
              (.tensor ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (y :: Xs)))
                (.identity ((𝐂).leafAddr wsr x, !false)))) := by
        simp [Section14Composite.leafPorts, PlusCatalogue.cupPorts]
      rw [hcp] at he
      obtain ⟨u₁, v₁, w₁, e₁, e₂, p₁, p₂, h₁, h₂, -, -⟩ := expandVars_comp_inv he
      obtain ⟨u₃, v₃, u₄, v₄, e₃, e₄, p₃, p₄, h₃, h₄, -, -⟩ := expandVars_tensor_inv h₂
      obtain ⟨u₅, v₅, u₆, v₆, e₅, e₆, p₅, p₆, h₅, -, -, -⟩ := expandVars_tensor_inv h₄
      have ih := plusCupPorts_wordCoords (y :: Xs) (List.cons_ne_nil _ _) hl' _ _ h₅
      have aC := plus_arityC_cup X wsr hx h₁
      have aI := plus_arityC_identity X wsr _ h₃
      have hw := plus_wordCoords_cup X wsr hx
      have hwc : wordCoords (𝐖) (𝐗) (𝐰𝐩) ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (x :: y :: Xs))) =
          [11, 14] ++ (wordCoords (𝐖) (𝐗) (𝐰𝐩)
            ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (y :: Xs)))).map
              (· + (1 + arityC (𝐖) (𝐗) (show CExpr (𝐏𝐃).R.signature from .cup ((𝐂).leafAddr wsr x, false)) +
                2 + 1)) := by
        have aI2 : arityC (𝐖) (𝐗) (show CExpr (𝐏𝐃).R.signature from .identity ((𝐂).leafAddr wsr x, false)) = 1 := aI
        rw [hcp]
        simp only [wordCoords]
        simp only [hw, plus_wordCoords_identity]
        simp only [List.map_cons, List.map_nil, List.nil_append, List.append_nil, List.map_map, List.cons_append]
        refine congrArg₂ _ rfl (congrArg₂ _ rfl (List.map_congr_left fun j _ => ?_))
        simp only [Function.comp_apply]
        show j + 1 + (1 + 1) + _ = _
        omega
      obtain ⟨g0, gL, gS⟩ := cupChainCoords_cons₂ (𝐊𝐂) (𝐥𝐨 (dualLetter x)) (𝐥𝐨 (dualLetter y))
        (Xs.map fun x => 𝐥𝐨 (dualLetter x)) aC.symm
      have hlx : (Xs.map fun x => 𝐥𝐨 (dualLetter x)).length = Xs.length := List.length_map _
      rcases ℓ with _ | ℓ
      · have e0 : (wordCoords (𝐖) (𝐗) (𝐰𝐩)
            ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (x :: y :: Xs))))[2 * 0]? = some 11 := by
          rw [hwc]; rfl
        have e1 : (wordCoords (𝐖) (𝐗) (𝐰𝐩)
            ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (x :: y :: Xs))))[2 * 0 + 1]? = some 14 := by
          rw [hwc]; rfl
        have hidx : 2 * (x :: y :: Xs).length - 1 - 0 = 2 * ((Xs.map fun x => 𝐥𝐨 (dualLetter x)).length + 2) - 1 := by
          rw [hlx]; simp only [List.length_cons]; omega
        exact ⟨e0.trans (congrArg some g0.symm), e1.trans (congrArg some ((congrArg
          (fun i => (cupChainCoords (𝐊𝐂) ((x :: y :: Xs).map fun x => 𝐥𝐨 (dualLetter x))).getD i 0) hidx).trans gL).symm)⟩
      · have hℓ' : ℓ < (y :: Xs).length := by simp at hℓ ⊢; omega
        obtain ⟨i1, i2⟩ := ih ℓ hℓ'
        have hs : ∀ m, (wordCoords (𝐖) (𝐗) (𝐰𝐩)
            ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (x :: y :: Xs))))[m + 2]? =
            (wordCoords (𝐖) (𝐗) (𝐰𝐩) ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (y :: Xs))))[m]?.map
              (· + (1 + arityC (𝐖) (𝐗) (show CExpr (𝐏𝐃).R.signature from .cup ((𝐂).leafAddr wsr x, false)) +
                2 + 1)) := by
          intro m
          rw [hwc, List.getElem?_append_right (by simp), List.getElem?_map]
          rfl
        have hy : (y :: Xs).length = Xs.length + 1 := rfl
        have hn : 2 * (x :: y :: Xs).length - 1 - (ℓ + 1) = (2 * (y :: Xs).length - 1 - ℓ) + 1 := by
          simp only [List.length_cons] at hℓ' ⊢; omega
        constructor
        · refine ((hs (2 * ℓ)).trans (congrArg (Option.map _) i1)).trans (congrArg some ?_)
          exact (gS ℓ (by rw [hlx]; simp only [List.length_cons] at hℓ'; omega)).symm
        · rw [hn]
          refine ((hs (2 * ℓ + 1)).trans (congrArg (Option.map _) i2)).trans (congrArg some ?_)
          exact (gS _ (by rw [hlx]; simp only [List.length_cons] at hℓ' ⊢; omega)).symm

set_option maxHeartbeats 4000000 in
/-- **The carriers of the turns of the nested cups of the leaf ports of a listed string**: the turns `2ℓ` and `2ℓ + 1`
are both carried by the one letter of the cup of the letter `ℓ`, the leaf `2ℓ` after the first one. -/
theorem plusCupPorts_turnLetters : ∀ (Xw : Word), Xw ≠ [] → (𝐂).Listed Xw → ∀ ℓ < Xw.length, ∀ tb o : ℕ,
    ((o + 2 * ℓ, 0), tb + 2 * ℓ) ∈
        turnLetters (𝐗) (𝐖) (𝐜𝐮) plusTabTurns ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr Xw)) tb o ∧
      ((o + 2 * ℓ, 0), tb + (2 * ℓ + 1)) ∈
        turnLetters (𝐗) (𝐖) (𝐜𝐮) plusTabTurns ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr Xw)) tb o
  | [], h, _, _, _, _, _ => absurd rfl h
  | [x], _, hl, ℓ, hℓ, tb, o => by
      have hx : x ∈ (𝐂).letters := hl x (by simp)
      have hℓ0 : ℓ = 0 := by simpa using hℓ
      subst hℓ0
      have e := cupPos_letters (ws := 𝐖) (X := 𝐗) (𝐜𝐮) plusTabTurns (plus_portWord_leafAddr_one X wsr hx) tb o
      change ((o + 2 * 0, 0), tb + 2 * 0) ∈ turnLetters (𝐗) (𝐖) (𝐜𝐮) plusTabTurns (.cup ((𝐂).leafAddr wsr x, false)) tb o ∧
        ((o + 2 * 0, 0), tb + (2 * 0 + 1)) ∈ turnLetters (𝐗) (𝐖) (𝐜𝐮) plusTabTurns (.cup ((𝐂).leafAddr wsr x, false)) tb o
      rw [e]
      simp
  | x :: y :: Xs, _, hl, ℓ, hℓ, tb, o => by
      have hx : x ∈ (𝐂).letters := hl x (by simp)
      have hl' : (𝐂).Listed (y :: Xs) := fun a ha => hl a (List.mem_cons_of_mem _ ha)
      have hcp : (𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (x :: y :: Xs)) =
          .comp (.cup ((𝐂).leafAddr wsr x, false))
            (.tensor (.identity ((𝐂).leafAddr wsr x, false))
              (.tensor ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (y :: Xs)))
                (.identity ((𝐂).leafAddr wsr x, !false)))) := by
        simp [Section14Composite.leafPorts, PlusCatalogue.cupPorts]
      have e := cupPos_letters (ws := 𝐖) (X := 𝐗) (𝐜𝐮) plusTabTurns (plus_portWord_leafAddr_one X wsr hx) tb o
      have hn : nTurns (𝐗) (𝐖) (𝐜𝐮) (.cup ((𝐂).leafAddr wsr x, false)) = 2 := by
        exact congrArg List.length (cupPos_wordCoords (ws := 𝐖) (X := 𝐗) (𝐡𝐝) (plus_portWord_leafAddr_one X wsr hx))
      rw [hcp]
      simp only [turnLetters, List.mem_append]
      rcases ℓ with _ | ℓ
      · change (_ ∈ turnLetters (𝐗) (𝐖) (𝐜𝐮) plusTabTurns (.cup ((𝐂).leafAddr wsr x, false)) tb o ∨ _) ∧
          (_ ∈ turnLetters (𝐗) (𝐖) (𝐜𝐮) plusTabTurns (.cup ((𝐂).leafAddr wsr x, false)) tb o ∨ _)
        rw [e]
        simp
      · have hℓ' : ℓ < (y :: Xs).length := by simp at hℓ ⊢; omega
        have hn' : nTurns (𝐗) (𝐖) (𝐜𝐮) (show CExpr (𝐏𝐃).R.signature from .cup ((𝐂).leafAddr wsr x, false)) = 2 := hn
        have hi' : nTurns (𝐗) (𝐖) (𝐜𝐮) (show CExpr (𝐏𝐃).R.signature from .identity ((𝐂).leafAddr wsr x, false)) = 0 :=
          rfl
        refine ⟨.inr (.inr (.inl ?_)), .inr (.inr (.inl ?_))⟩
        · convert (plusCupPorts_turnLetters (y :: Xs) (List.cons_ne_nil _ _) hl' ℓ hℓ' _ _).1 using 2
          · simp only [leafCount, Prod.mk.injEq, and_true]; omega
          · exact (fun (f g : ℕ) (h1 : f = 2) (h2 : g = 0) =>
              (by subst h1 h2; omega : tb + 2 * (ℓ + 1) = tb + f + g + 2 * ℓ)) _ _ hn rfl
        · convert (plusCupPorts_turnLetters (y :: Xs) (List.cons_ne_nil _ _) hl' ℓ hℓ' _ _).2 using 2
          · simp only [leafCount, Prod.mk.injEq, and_true]; omega
          · exact (fun (f g : ℕ) (h1 : f = 2) (h2 : g = 0) =>
              (by subst h1 h2; omega : tb + (2 * (ℓ + 1) + 1) = tb + f + g + (2 * ℓ + 1))) _ _ hn rfl

set_option maxHeartbeats 4000000 in
/-- **The kinds at the two readers of the expanded cup of a listed letter**: the letter at `10`, its dual at `13`. -/
theorem plus_cup_kinds {x : Letter} (hx : x ∈ (𝐂).letters) {E : Σ u v, Expr (𝐔).signature u v} {ps : List ℕ}
    (h : CExpr.expandVars (𝐗) (𝐖) (.cup ((𝐂).leafAddr wsr x, false)) = some (E, ps)) :
    (Expr.kindIdx E.2.2).getD 10 0 = (𝐥𝐨 x).succ ∧ (Expr.kindIdx E.2.2).getD 13 0 = (𝐥𝐨 (dualLetter x)).succ ∧
      13 < Expr.arity E.2.2 := by
  have hwc : (𝐰𝐩) (.cup ((𝐂).leafAddr wsr x, false)) = readSlots E.2.2 :=
    plusWp_eq_readSlots X (routeTyping X) (concExtra X) (𝐖) (.cup _) trivial h
  rw [plus_wordCoords_cup X wsr hx] at hwc
  have hrl : Expr.readLetters E.2.2 = ([x] ++ WordNode.dualWord [x]).map 𝐥𝐨 := by
    simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e, he, rfl, -⟩ := h
    have he' : readCup 𝐥𝐨 (𝐜𝐮) (portWordAt (𝐖) ((𝐂).leafAddr wsr x, false)) = e := Option.some.inj he
    subst he'
    refine (readLetters_readCup (lo := 𝐥𝐨) (letterCup := 𝐜𝐮) (readSlots_letterCupOf _ _) _).trans ?_
    rw [plus_portWord_leafAddr_one X wsr hx]
  obtain ⟨a, ha, hka⟩ := kindIdx_of_readSlots_getElem? E.2.2 (k := 0) (j := 10) (by rw [← hwc]; rfl)
  obtain ⟨b, hb, hkb⟩ := kindIdx_of_readSlots_getElem? E.2.2 (k := 1) (j := 13) (by rw [← hwc]; rfl)
  rw [hrl] at ha hb
  simp only [WordNode.dualWord, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha hb
  subst ha hb
  exact ⟨hka, hkb, readSlots_lt _ 13 (by rw [← hwc]; simp)⟩

set_option maxHeartbeats 4000000 in
/-- The turn coordinates of the nested cups of a string of at least two letters: those of the outer cup, then those
of the inner nested cups shifted past the outer cup and the identity of its first leg. -/
theorem plusCupPorts_wordCoords_cons {x y : Letter} {Xs : Word} (hx : x ∈ (𝐂).letters)
    {E : Σ u v, Expr (𝐔).signature u v} {ps : List ℕ}
    (he : CExpr.expandVars (𝐗) (𝐖) ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (x :: y :: Xs))) =
      some (E, ps)) :
    wordCoords (𝐖) (𝐗) (𝐰𝐩) ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (x :: y :: Xs))) =
      [11, 14] ++ (wordCoords (𝐖) (𝐗) (𝐰𝐩)
        ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (y :: Xs)))).map
          (· + (1 + arityC (𝐖) (𝐗) (show CExpr (𝐏𝐃).R.signature from .cup ((𝐂).leafAddr wsr x, false)) + 2 + 1)) := by
  have hcp : (𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (x :: y :: Xs)) =
      .comp (.cup ((𝐂).leafAddr wsr x, false))
        (.tensor (.identity ((𝐂).leafAddr wsr x, false))
          (.tensor ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (y :: Xs)))
            (.identity ((𝐂).leafAddr wsr x, !false)))) := by
    simp [Section14Composite.leafPorts, PlusCatalogue.cupPorts]
  rw [hcp] at he
  obtain ⟨u₁, v₁, w₁, e₁, e₂, p₁, p₂, h₁, h₂, -, -⟩ := expandVars_comp_inv he
  obtain ⟨u₃, v₃, u₄, v₄, e₃, e₄, p₃, p₄, h₃, h₄, -, -⟩ := expandVars_tensor_inv h₂
  have aI := plus_arityC_identity X wsr _ h₃
  have hw := plus_wordCoords_cup X wsr hx
  rw [hcp]
  simp only [wordCoords]
  simp only [hw, plus_wordCoords_identity]
  simp only [List.map_cons, List.map_nil, List.nil_append, List.append_nil, List.map_map, List.cons_append]
  refine congrArg₂ _ rfl (congrArg₂ _ rfl (List.map_congr_left fun j _ => ?_))
  simp only [Function.comp_apply]
  show j + 1 + (1 + 1) + _ = _
  omega

set_option maxHeartbeats 4000000 in
/-- **The kinds at the turn coordinates of the nested cups of the leaf ports of a listed string**: at the turn `2ℓ` the
reader reads the letter `Xw[ℓ]`, at the turn `2ℓ + 1` its dual. -/
theorem plusCupPorts_kinds : ∀ (Xw : Word), Xw ≠ [] → (𝐂).Listed Xw →
    ∀ (E : Σ u v, Expr (𝐔).signature u v) (ps : List ℕ),
      CExpr.expandVars (𝐗) (𝐖) ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr Xw)) = some (E, ps) →
      ∀ (ℓ : ℕ) (hℓ : ℓ < Xw.length) (j j' : ℕ),
        (wordCoords (𝐖) (𝐗) (𝐰𝐩) ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr Xw)))[2 * ℓ]? = some j →
        (wordCoords (𝐖) (𝐗) (𝐰𝐩) ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr Xw)))[2 * ℓ + 1]? =
          some j' →
        (Expr.kindIdx E.2.2).getD j 0 = (𝐥𝐨 Xw[ℓ]).succ ∧ (Expr.kindIdx E.2.2).getD j' 0 = (𝐥𝐨 (dualLetter Xw[ℓ])).succ
  | [], h, _, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | [x], _, hl, E, ps, he, ℓ, hℓ, j, j', hj, hj' => by
      have hx : x ∈ (𝐂).letters := hl x (by simp)
      have hℓ0 : ℓ = 0 := by simpa using hℓ
      subst hℓ0
      have hw := plus_wordCoords_cup X wsr hx
      have e0 : ((𝐰𝐩) (.cup ((𝐂).leafAddr wsr x, false)))[0]? = some j := hj
      have e1 : ((𝐰𝐩) (.cup ((𝐂).leafAddr wsr x, false)))[1]? = some j' := hj'
      rw [hw] at e0 e1
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at e0 e1
      subst e0 e1
      obtain ⟨k1, k2, -⟩ := plus_cup_kinds X wsr hx he
      exact ⟨k1, k2⟩
  | x :: y :: Xs, _, hl, E, ps, he, ℓ, hℓ, j, j', hj, hj' => by
      have hx : x ∈ (𝐂).letters := hl x (by simp)
      have hl' : (𝐂).Listed (y :: Xs) := fun a ha => hl a (List.mem_cons_of_mem _ ha)
      have hwc := plusCupPorts_wordCoords_cons X wsr hx he
      have hcp : (𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (x :: y :: Xs)) =
          .comp (.cup ((𝐂).leafAddr wsr x, false))
            (.tensor (.identity ((𝐂).leafAddr wsr x, false))
              (.tensor ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (y :: Xs)))
                (.identity ((𝐂).leafAddr wsr x, !false)))) := by
        simp [Section14Composite.leafPorts, PlusCatalogue.cupPorts]
      rw [hcp] at he
      obtain ⟨u₁, v₁, w₁, e₁, e₂, p₁, p₂, h₁, h₂, rfl, -⟩ := expandVars_comp_inv he
      obtain ⟨u₃, v₃, u₄, v₄, e₃, e₄, p₃, p₄, h₃, h₄, hE₂, -⟩ := expandVars_tensor_inv h₂
      cases hE₂
      obtain ⟨u₅, v₅, u₆, v₆, e₅, e₆, p₅, p₆, h₅, -, hE₄, -⟩ := expandVars_tensor_inv h₄
      cases hE₄
      have aC : arityC (𝐖) (𝐗) (show CExpr (𝐏𝐃).R.signature from .cup ((𝐂).leafAddr wsr x, false)) = Expr.arity e₁ :=
        arityC_eq (𝐖) h₁
      have aI : Expr.arity e₃ = 1 := (arityC_eq (𝐖) h₃).symm.trans (plus_arityC_identity X wsr _ h₃)
      rw [hwc] at hj hj'
      rcases ℓ with _ | ℓ
      · simp only [Nat.mul_zero, Nat.zero_add, List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hj hj'
        subst hj hj'
        obtain ⟨k1, k2, hlt⟩ := plus_cup_kinds X wsr hx h₁
        dsimp only at hlt k1 k2
        refine ⟨?_, ?_⟩
        · exact (kindIdx_comp_left e₁ _ (by omega)).trans k1
        · exact (kindIdx_comp_left e₁ _ (by omega)).trans k2
      · have hℓ' : ℓ < (y :: Xs).length := by simp at hℓ ⊢; omega
        rw [show 2 * (ℓ + 1) = 2 * ℓ + 2 by omega, List.getElem?_append_right (by simp), List.getElem?_map,
          show 2 * ℓ + 2 - [11, 14].length = 2 * ℓ by simp] at hj
        rw [show 2 * (ℓ + 1) + 1 = 2 * ℓ + 1 + 2 by omega, List.getElem?_append_right (by simp), List.getElem?_map,
          show 2 * ℓ + 1 + 2 - [11, 14].length = 2 * ℓ + 1 by simp] at hj'
        cases hi : (wordCoords (𝐖) (𝐗) (𝐰𝐩) ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (y :: Xs))))[2 * ℓ]?
          with
        | none => rw [hi] at hj; cases hj
        | some i =>
        cases hi' : (wordCoords (𝐖) (𝐗) (𝐰𝐩) ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (y :: Xs))))[2 * ℓ + 1]?
          with
        | none => rw [hi'] at hj'; cases hj'
        | some i' =>
        rw [hi, Option.map_some, Option.some.injEq] at hj
        rw [hi', Option.map_some, Option.some.injEq] at hj'
        subst hj hj'
        obtain ⟨ih1, ih2⟩ := plusCupPorts_kinds (y :: Xs) (List.cons_ne_nil _ _) hl' _ _ h₅ ℓ hℓ' i i' hi hi'
        have hb : ∀ {m k : ℕ}, (wordCoords (𝐖) (𝐗) (𝐰𝐩)
            ((𝐂).cupPorts wsr (Section14Composite.leafPorts (𝐂) wsr (y :: Xs))))[m]? = some k → k < Expr.arity e₅ :=
          fun hm => readSlots_lt _ _ (plusWordCoords_sub_readSlots X (routeTyping X) (concExtra X) (𝐖) _ h₅ _
            (List.mem_of_getElem? hm))
        have hidx : ∀ k : ℕ, k + (1 + arityC (𝐖) (𝐗)
            (show CExpr (𝐏𝐃).R.signature from .cup ((𝐂).leafAddr wsr x, false)) + 2 + 1) =
            ((k + 1) + (1 + Expr.arity e₃)) + (1 + Expr.arity e₁) := by
          intro k; rw [aC, aI]; omega
        refine ⟨?_, ?_⟩
        · rw [hidx, kindIdx_comp_right, kindIdx_tensor_right, kindIdx_tensor_left _ _ (hb hi)]
          exact ih1
        · rw [hidx, kindIdx_comp_right, kindIdx_tensor_right, kindIdx_tensor_left _ _ (hb hi')]
          exact ih2

end SymPlGH.Paper.Section14Record
