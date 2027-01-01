module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPos

/-!
# Reader coordinates and source letters of a closing in the compressed text
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.WalkTransport
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14RecordKit


theorem compressedSub_subArity {n : ℕ} {S : CouponSignature n} {ws : WordProgram} {X : CompressedExpansion S}
    {c f g : CExpr S} {p : List Step} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hp : compressedSub c p = some (.comp f g)) (he : CExpr.expandVars X ws c = some (E, ps)) :
    subArity E.2.2 (p ++ [.compL]) = arityC ws X f := by
  induction p generalizing c E ps with
  | nil =>
    simp only [compressedSub, Option.some.injEq] at hp
    subst c
    obtain ⟨u,v,w',e,f',a,b,h₁,hf,rfl,-⟩ := expandVars_comp_inv he
    simp only [List.nil_append, subArity, subArity_nil, arityC_eq ws h₁]
  | cons s p ih =>
    cases s <;> cases c <;> simp only [compressedSub, reduceCtorEq] at hp
    · obtain ⟨u,v,w',e,f',a,b,h₁,hf,rfl,-⟩ := expandVars_comp_inv he
      exact ih hp h₁
    · obtain ⟨u,v,w',e,f',a,b,h₁,hf,rfl,-⟩ := expandVars_comp_inv he
      exact ih hp hf
    · obtain ⟨u,v,u',v',e,f',a,b,h₁,hf,rfl,-⟩ := expandVars_tensor_inv he
      exact ih hp h₁
    · obtain ⟨u,v,u',v',e,f',a,b,h₁,hf,rfl,-⟩ := expandVars_tensor_inv he
      exact ih hp hf

section Carrier

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {X : CompressedExpansion R.signature} {ws : WordProgram}
  {cu : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tab : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

theorem compressedSub_turnLetter_at {c w : CExpr R.signature} {p : List Step} {m tb o : ℕ} {a : ℕ × ℕ}
    (hp : compressedSub c p = some w)
    (h : (a, m) ∈ turnLetters X ws cu tab w (tb + compressedTurnBase (nTurns X ws cu) c p)
      (compressedBase c p o)) :
    (a, m) ∈ turnLetters X ws cu tab c tb o := by
  induction p generalizing c tb o with
  | nil =>
    simp only [compressedSub, Option.some.injEq] at hp
    subst w
    simpa only [compressedBase, compressedTurnBase, Nat.add_zero] using h
  | cons s p ih =>
    cases s <;> cases c <;> simp only [compressedSub, reduceCtorEq] at hp
    all_goals
      simp only [compressedBase, compressedTurnBase, ← Nat.add_assoc] at h
      simp only [turnLetters, List.mem_append]
      first | exact .inl (ih hp h) | exact .inr (ih hp h)

theorem compressedPair_wordCoord {c f l w r : CExpr R.signature} {p : List Step} {k j : ℕ}
    {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}
    (hp : compressedSub c p = some (.comp f (.tensor l (.tensor w r))))
    (he : CExpr.expandVars X ws c = some (E, ps))
    (hj : (wordCoords ws X (turnCoords X cu ws) w)[k]? = some j) :
    let nt := nTurns X ws cu
    let m := compressedTurnBase nt c p + (nt f + (nt l + k))
    (wordCoords ws X (turnCoords X cu ws) c)[m]? =
      some (j + (subArity E.2.2 (p ++ [.compL]) + arityC ws X l + 3 + offAt E.2.2 p)) := by
  let wc := wordCoords ws X (turnCoords X cu ws)
  have hj' : (wc (.comp f (.tensor l (.tensor w r))))[(wc f).length + ((wc l).length + k)]? =
      some (j + 1 + (1 + arityC ws X l) + (1 + arityC ws X f)) := by
    unfold wc
    simp only [wordCoords]
    rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp hj).choose),
      List.getElem?_map, hj]
    rfl
  rw [compressedSub_subArity hp he]
  rw [show j + (arityC ws X f + arityC ws X l + 3 + offAt E.2.2 p) =
    offAt E.2.2 p + (j + 1 + (1 + arityC ws X l) + (1 + arityC ws X f)) by omega]
  exact compressedSub_wordCoord hp he hj'

theorem compressedPair_turnLetter {c f l w r : CExpr R.signature} {p : List Step} {k : ℕ} {a : ℕ × ℕ}
    (hp : compressedSub c p = some (.comp f (.tensor l (.tensor w r))))
    (h : ∀ tb, (a, tb + k) ∈ turnLetters X ws cu tab w tb
      (compressedBase c p 0 + leafCount f + leafCount l)) :
    let nt := nTurns X ws cu
    let m := compressedTurnBase nt c p + (nt f + (nt l + k))
    (a, m) ∈ turnLetters X ws cu tab c 0 0 := by
  apply compressedSub_turnLetter_at hp
  simp only [turnLetters, List.mem_append, Nat.zero_add, ← Nat.add_assoc]
  exact .inr (.inr (.inl (h _)))

end Carrier

section Data

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem capPos_ident_length : ∀ (w : Word), Cat.Listed w → ∀ o : ℕ,
    (runSrc (Cat.plusProgram ws) (flatten Cat ws (.ident w)) o).length = w.length
  | [], _, o => by
    change (runSrc (Cat.plusProgram ws) (.identity (S := P.R.signature) (Cat.emptyAddr ws, false)) o).length = 0
    simp [runSrc, lettersAt, portWordAt, Cat.word_emptyAddr ws]
  | [a], ha, o => by
    change (runSrc (Cat.plusProgram ws) (.identity (S := P.R.signature) (Cat.leafAddr ws a, false)) o).length = 1
    simp [runSrc, lettersAt, portWordAt, Cat.word_leafAddr ws a (ha a (by simp))]
  | a :: b :: w, ha, o => by
    change (runSrc (Cat.plusProgram ws) (.tensor (.identity (Cat.leafAddr ws a, false))
      (flatten Cat ws (.ident (b :: w)))) o).length = _
    have ih := capPos_ident_length (b :: w) (fun x h => ha x (List.mem_cons_of_mem _ h))
    simp [runSrc, ih, lettersAt, portWordAt, Cat.word_leafAddr ws a (ha a (by simp)), Nat.add_comm]

theorem capPos_source {l w r : CExpr P.R.signature} {o k : ℕ}
    (hk : k < (runSrc (Cat.plusProgram ws) w (o + leafCount l)).length) :
    let i := (runSrc (Cat.plusProgram ws) l o).length + k
    let vs := runSrc (Cat.plusProgram ws) (.tensor l (.tensor w r)) o
    i < vs.length ∧ vs.getD i letDflt = (runSrc (Cat.plusProgram ws) w (o + leafCount l)).getD k letDflt := by
  dsimp only
  simp only [runSrc]
  constructor
  · rw [List.length_append, List.length_append]
    omega
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
      Nat.add_sub_cancel_left, List.getElem?_append_left hk]


variable (hd : ∀ a, P.X.letterOf (dualLetter a) = P.R.dual (P.X.letterOf a))
  (hc : ∀ w, P.X.cap w = some (readCap P.X.letterOf (letterCapOf P.X.letterOf hd) w))

local notation "wsp" => Cat.plusProgram ws
local notation "cupP" => letterCupOf (R := P.R) P.X.letterOf hd

include hc in
theorem capPos_close (q : ℕ × Bool) :
    wordCoords (wsp) P.X (turnCoords P.X (cupP) (wsp)) (.cap q) =
      (readsSlots ((WordNode.dualWord (portWordAt (wsp) q) ++ portWordAt (wsp) q).map P.X.letterOf)).map (· + 1) := by
  simp only [wordCoords, turnCoords, hc]
  apply readSlots_readCap_of
  intro a
  simp only [letterCapOf, readSlots_castTarget, readSlots_castSource, readSlots]

theorem capPos_close_len (q : ℕ × Bool) (o : ℕ) :
    (readsSlots ((WordNode.dualWord (portWordAt (wsp) q) ++ portWordAt (wsp) q).map P.X.letterOf)).length =
    (runSrc (wsp) (CExpr.cap (S := P.R.signature) q) o).length := by
  simp [length_readsSlots', runSrc, lettersAt, WordNode.dualWord]

include hc in
theorem compressedClose_position (tab : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
    {c : CExpr P.R.signature} {p : List Step} {d : Disc Letter (Section14Composite.Piece P)}
    {Lw Y Rw : Word} {a : Section14Composite.Piece P} {q : ℕ × Bool} {k j : ℕ}
    {E : Σ u v, OExpr P.R.signature u v} {ps : List ℕ}
    (hp : compressedSub c p = some (flatten Cat ws ((Disc.pairing d Lw Y Rw a).term (plusKinds Cat ws))))
    (he : CExpr.expandVars P.X (wsp) c = some (E, ps))
    (hl : Cat.Listed Lw) (ha : a.expr = .cap q)
    (hj : (plusCapV Cat ws hd E.2.2 p (.pairing d Lw Y Rw a))[k]? = some j) :
    let o := compressedBase c p 0 + leafCount (flatten Cat ws (d.term (plusKinds Cat ws)))
    let vs := runSrc (wsp) (flatten Cat ws (.tensor (.ident Lw) (.tensor (.atom a) (.ident Rw)))) o
    let wc := wordCoords (wsp) P.X (turnCoords P.X (cupP) (wsp)) c
    let tl := turnLetters P.X (wsp) (cupP) tab c 0 0
    ∃ m, wc[m]? = some j ∧ ∃ hi : Lw.length + k < vs.length, (vs[Lw.length + k].1, m) ∈ tl := by
  let f := flatten Cat ws (d.term (plusKinds Cat ws))
  let l := flatten Cat ws (.ident Lw)
  let r := flatten Cat ws (.ident Rw)
  let o := compressedBase c p 0 + leafCount f
  change compressedSub c p = some (.comp f (.tensor l (.tensor a.expr r))) at hp
  dsimp only
  simp only [flatten, ha] at hp ⊢
  simp only [plusCapV, ha, List.getElem?_map, Option.map_eq_some_iff] at hj
  obtain ⟨v, hv, rfl⟩ := hj
  have hj' : (wordCoords (wsp) P.X (turnCoords P.X (cupP) (wsp)) (.cap q))[k]? = some (v + 1) := by
    rw [capPos_close Cat ws hd hc, List.getElem?_map, hv]
    rfl
  have hco := compressedPair_wordCoord hp he hj'
  have har : arityC (wsp) P.X l = Expr.arity (leafIdent P.R.signature (Lw.map P.X.letterOf)) :=
    arityC_eq (wsp) (expandVars_flatten_ident Cat ws Lw hl)
  have hk : k < (runSrc (wsp) (CExpr.cap (S := P.R.signature) q) (o + leafCount l)).length := by
    rw [← capPos_close_len Cat ws]
    exact (List.getElem?_eq_some_iff.mp hv).choose
  have hs := capPos_source Cat ws (l := l) (r := r) hk
  dsimp only at hs
  rw [show (runSrc (wsp) l o).length = Lw.length from capPos_ident_length Cat ws _ hl _] at hs
  let tl := turnLetters P.X (wsp) (cupP) tab
  let b := ((runSrc (wsp) (CExpr.cap (S := P.R.signature) q) (o + leafCount l)).getD k letDflt).1
  have ht (tb : ℕ) : (b, tb + k) ∈ tl (.cap q) tb (o + leafCount l) := by
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  have ht' := compressedPair_turnLetter hp ht
  dsimp only at hco ht'
  rw [har] at hco
  let nt := nTurns P.X (wsp) (cupP)
  refine ⟨compressedTurnBase nt c p + (nt f + (nt l + k)), ?_, hs.1, ?_⟩
  · convert hco using 2
    omega
  · unfold b at ht'
    rw [← hs.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.1] at ht'
    exact ht'

end Data

section Concrete

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false



local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => runWs X Cp r
local notation "𝐜𝐭" => runText X Cp r
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐰𝐜" => wordCoords (𝐰) (𝐗) (plusWp X (routeTyping X) (concExtra X) (𝐰)) (𝐜𝐭)
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
local notation "𝐇𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)

local notation "𝐂𝐚𝐭" => concreteCat X
local notation "𝐏" => plusDataKit X (routeBlocks X) (routeBanks X)

set_option maxHeartbeats 2000000 in
/-- A closing has the specified turn coordinate and the carrier of the corresponding
source letter of the pairing layer, at its offset in the whole compressed text. -/
theorem plusClose_position {r : Record} (t : PlusClosedText X Cp r) {z : PlusDiscKey X}
    {d : Disc Letter (Section14Composite.Piece 𝐏)} {Lw Y Rw : Word}
    {a : Section14Composite.Piece 𝐏} {u : ℕ × Bool} {k j : ℕ}
    (hz : z.1 = .pairing d Lw Y Rw a)
    (hp : compressedSub (𝐜𝐭) z.2.1 = some (plusKeyFlat X r z))
    (hl : (𝐂𝐚𝐭).Listed Lw) (ha : a.expr = .cap u)
    (hj : (plusCapV (𝐂𝐚𝐭) r.program (𝐇𝐝) t.E z.2.1 z.1)[k]? = some j) :
    let o := compressedBase (𝐜𝐭) z.2.1 0 +
      leafCount (flatten (𝐂𝐚𝐭) r.program (d.term (plusKinds (𝐂𝐚𝐭) r.program)))
    let vs := runSrc (𝐰) (flatten (𝐂𝐚𝐭) r.program (.tensor (.ident Lw) (.tensor (.atom a) (.ident Rw)))) o
    ∃ m, (𝐰𝐜)[m]? = some j ∧ ∃ hi : Lw.length + k < vs.length, (vs[Lw.length + k].1, m) ∈ (𝐓𝐬) := by
  unfold plusKeyFlat at hp
  rw [hz] at hp hj
  have hc : ∀ w, (𝐗).cap w = some (readCap (𝐗).letterOf (letterCapOf (R := (𝐏).R) (𝐗).letterOf (𝐇𝐝)) w) := by
    intro w
    exact congrArg some (wordCapAt_noRail w)
  exact compressedClose_position (𝐂𝐚𝐭) r.program (𝐇𝐝) hc plusTabTurns hp t.hE hl ha hj

end Concrete


end SymPlGH.Paper.Section14Record
