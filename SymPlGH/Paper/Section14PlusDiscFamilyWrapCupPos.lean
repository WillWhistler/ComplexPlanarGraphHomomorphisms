module

public import SymPlGH.Paper.Section14PlusWrapPosition
public import SymPlGH.Paper.Section14PlusWrapColourFree
public import SymPlGH.Paper.Section14PlusCupNamesOne
public import SymPlGH.Paper.Section14PlusHidCarriers
public import SymPlGH.Paper.Section14PlusDiscFrontVarsPlus

/-!
# The two reader slots of the genuine cup in a one-letter wrap

Following a compressed path gives a coordinate offset in the expanded expression,
a turn index in the compressed text, and a leaf number for the carrier.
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

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- The first turn index of the subexpression, as distinguished from its first leaf number. -/
def compressedTurnBase (nt : CExpr S → ℕ) : CExpr S → List Step → ℕ
  | .comp f _, .compL :: p => compressedTurnBase nt f p
  | .comp f g, .compR :: p => nt f + compressedTurnBase nt g p
  | .tensor f _, .tens_l :: p => compressedTurnBase nt f p
  | .tensor f g, .tens_r :: p => nt f + compressedTurnBase nt g p
  | _, _ => 0

private theorem cupPos_map_left (xs ys : List ℕ) (a b : ℕ) {m o j : ℕ}
    (h : xs[m]? = some (o + j)) :
    (xs.map (· + a) ++ ys.map (· + b))[m]? = some (a + o + j) := by
  have hm := (List.getElem?_eq_some_iff.mp h).choose
  rw [List.getElem?_append_left (by simpa using hm), List.getElem?_map, h, Option.map_some]
  congr 1
  omega

private theorem cupPos_map_right (xs ys : List ℕ) (a b : ℕ) {m o j : ℕ}
    (h : ys[m]? = some (o + j)) :
    (xs.map (· + a) ++ ys.map (· + b))[xs.length + m]? = some (b + o + j) := by
  rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
    List.getElem?_map, h, Option.map_some]
  congr 1
  omega

/-- A coordinate of a compressed subexpression lands at the sum of its
local coordinate and the coordinate of its position in the expanded expression. -/
theorem compressedSub_wordCoord {ws : WordProgram} {X : CompressedExpansion S}
    {wp : CExpr S → List ℕ} {c w : CExpr S} {p : List Step} {m j : ℕ}
    {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hp : compressedSub c p = some w) (he : CExpr.expandVars X ws c = some (E, ps))
    (hj : (wordCoords ws X wp w)[m]? = some j) :
    (wordCoords ws X wp c)[compressedTurnBase (fun t => (wordCoords ws X wp t).length) c p + m]? =
      some (offAt E.2.2 p + j) := by
  induction p generalizing c E ps with
  | nil =>
    simp only [compressedSub, Option.some.injEq] at hp
    subst w
    simpa only [compressedTurnBase, offAt_nil, Nat.zero_add] using hj
  | cons s p ih =>
    cases s <;> cases c <;> simp only [compressedSub, reduceCtorEq] at hp
    · obtain ⟨u,v,w',e,f,a,b,h₁,hf,rfl,-⟩ := expandVars_comp_inv he
      simp only [wordCoords, compressedTurnBase, offAt]
      exact cupPos_map_left _ _ _ _ (ih hp h₁)
    · rename_i cl cr
      obtain ⟨u,v,w',e,f,a,b,h₁,hf,rfl,-⟩ := expandVars_comp_inv he
      simp only [wordCoords, compressedTurnBase, offAt, arityC_eq ws h₁, Nat.add_assoc]
      simpa only [Nat.add_assoc] using
        cupPos_map_right (wordCoords ws X wp cl) _ 1 (1 + Expr.arity e) (ih hp hf)
    · obtain ⟨u,v,u',v',e,f,a,b,h₁,hf,rfl,-⟩ := expandVars_tensor_inv he
      simp only [wordCoords, compressedTurnBase, offAt]
      exact cupPos_map_left _ _ _ _ (ih hp h₁)
    · rename_i cl cr
      obtain ⟨u,v,u',v',e,f,a,b,h₁,hf,rfl,-⟩ := expandVars_tensor_inv he
      simp only [wordCoords, compressedTurnBase, offAt, arityC_eq ws h₁, Nat.add_assoc]
      simpa only [Nat.add_assoc] using
        cupPos_map_right (wordCoords ws X wp cl) _ 1 (1 + Expr.arity e) (ih hp hf)

end Generic

section Carrier

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {X : CompressedExpansion R.signature} {ws : WordProgram}
  {cu : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tab : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- Descent along a compressed path preserves a turn attachment with its two different offsets. -/
theorem compressedSub_turnLetter {c w : CExpr R.signature} {p : List Step} {m j k : ℕ}
    (hp : compressedSub c p = some w)
    (h : ∀ tb o, ((o + j, k), tb + m) ∈ turnLetters X ws cu tab w tb o) (tb o : ℕ) :
    ((compressedBase c p o + j, k), tb + (compressedTurnBase (nTurns X ws cu) c p + m)) ∈
      turnLetters X ws cu tab c tb o := by
  induction p generalizing c tb o with
  | nil =>
    simp only [compressedSub, Option.some.injEq] at hp
    subst w
    simpa only [compressedBase, compressedTurnBase, Nat.zero_add] using h tb o
  | cons s p ih =>
    cases s <;> cases c <;> simp only [compressedSub, reduceCtorEq] at hp
    · simp only [compressedBase, compressedTurnBase, turnLetters, List.mem_append]
      exact .inl (ih hp tb o)
    · simp only [compressedBase, compressedTurnBase, turnLetters, List.mem_append]
      right
      rw [Nat.add_assoc, ← Nat.add_assoc]
      exact ih hp _ _
    · simp only [compressedBase, compressedTurnBase, turnLetters, List.mem_append]
      exact .inl (ih hp tb o)
    · simp only [compressedBase, compressedTurnBase, turnLetters, List.mem_append]
      right
      rw [Nat.add_assoc, ← Nat.add_assoc]
      exact ih hp _ _

/-- A read cup of a single letter has two reader coordinates. The genuine cup has arity seven. -/
theorem cupPos_wordCoords (hd : ∀ a, X.letterOf (dualLetter a) = R.dual (X.letterOf a))
    {x : Letter} {q : ℕ × Bool} (hx : portWordAt ws q = [x]) :
    wordCoords ws X (turnCoords X (letterCupOf (R := R) X.letterOf hd) ws) (.cup q) = [10,13] := by
  simp only [wordCoords, turnCoords]
  generalize portWordAt ws q = w at hx ⊢
  subst w
  simp only [wordCup, letterCupOf, SymPlGH.Record.Direct.arity_castTarget, arity_castSource, Expr.arity]
  rfl

/-- A cup read in both directions has just one carrier for the pair. -/
theorem cupPos_letters (cu : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (tab : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
    {x : Letter} {q : ℕ × Bool} (hx : portWordAt ws q = [x]) (tb o : ℕ) :
    turnLetters X ws cu tab (.cup q) tb o = [((o,0),tb), ((o,0),tb+1)] := by
  simp only [turnLetters, runTgt, hx]
  rfl


/-- In a compressed wrap, the empty identity precedes the cup. Its leaf count is one,
its number of turns is zero, and it adds one to the arity of the left arm. -/
theorem compressedSub_cup_pair
    (hd : ∀ a, X.letterOf (dualLetter a) = R.dual (X.letterOf a))
    (tab : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
    {c g : CExpr R.signature} {u q : ℕ × Bool} {x : Letter} {p : List Step}
    {E : Σ a b, OExpr R.signature a b} {ps : List ℕ}
    (hx : portWordAt ws q = [x])
    (hp : compressedSub c p = some (.comp (.tensor (.identity u) (.cup q)) g))
    (he : CExpr.expandVars X ws c = some (E, ps)) :
    let cu := letterCupOf (R := R) X.letterOf hd
    let wc := wordCoords ws X (turnCoords X cu ws) c
    let tl := turnLetters X ws cu tab c 0 0
    let a := (compressedBase c p 0 + 1, 0)
    let m := compressedTurnBase (nTurns X ws cu) c p
    wc[m]? = some (offAt E.2.2 p + 13) ∧ wc[m+1]? = some (offAt E.2.2 p + 16) ∧
      (a, m) ∈ tl ∧ (a, m+1) ∈ tl := by
  let cu := letterCupOf (R := R) X.letterOf hd
  let w : CExpr R.signature := .comp (.tensor (.identity u) (.cup q)) g
  have hw : wordCoords ws X (turnCoords X cu ws) w =
      13 :: 16 :: (wordCoords ws X (turnCoords X cu ws) g).map
        (· + (1 + arityC ws X (.tensor (.identity u) (.cup q)))) := by
    unfold w cu
    rw [wordCoords, wordCoords, cupPos_wordCoords hd hx]
    rfl
  have h0 : (wordCoords ws X (turnCoords X cu ws) w)[0]? = some 13 := by rw [hw]; rfl
  have h1 : (wordCoords ws X (turnCoords X cu ws) w)[1]? = some 16 := by rw [hw]; rfl
  have ht (tb o : ℕ) : ((o+1,0),tb+0) ∈ turnLetters X ws cu tab w tb o ∧
      ((o+1,0),tb+1) ∈ turnLetters X ws cu tab w tb o := by
    unfold w
    rw [turnLetters, turnLetters, cupPos_letters cu tab hx]
    exact ⟨List.mem_append_left _ (List.mem_append_right _ (.head _)),
      List.mem_append_left _ (List.mem_append_right _ (.tail _ (.head _)))⟩
  refine ⟨compressedSub_wordCoord hp he h0, compressedSub_wordCoord hp he h1, ?_, ?_⟩
  · simpa only [Nat.zero_add, Nat.add_zero] using compressedSub_turnLetter hp (fun b o => (ht b o).1) 0 0
  · simpa only [Nat.zero_add] using compressedSub_turnLetter hp (fun b o => (ht b o).2) 0 0

end Carrier

/-- A list of carriers numbered from zero has exactly one carrier at each occupied turn. -/
theorem cupPos_carrier_unique {xs : List (ℕ × ℕ)} {a b : ℕ × ℕ} {m : ℕ}
    (ha : (a,m) ∈ xs.mapIdx (fun i x => (x,0+i)))
    (hb : (b,m) ∈ xs.mapIdx (fun i x => (x,0+i))) : b = a := by
  simp only [List.mem_mapIdx, Prod.mk.injEq, Nat.zero_add] at ha hb
  obtain ⟨i, hi, rfl, rfl⟩ := ha
  obtain ⟨j, hj, rfl, rfl⟩ := hb
  rfl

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

/-- The bound, first-index and carrier hypotheses for one reader, given its location. -/
theorem plusTurnSlot_of_get {r : Record} (t : PlusClosedText X Cp r)
    {m j : ℕ} {a : ℕ × ℕ} (hj : (𝐰𝐜)[m]? = some j) (ha : (a, m) ∈ (𝐓𝐬)) :
    ∃ hm : m < (𝐰𝐜).length, (𝐰𝐜)[m] = j ∧ (𝐰𝐜).idxOf (𝐰𝐜)[m] = m ∧
      m < nTurns (𝐗) (𝐰) (𝐜𝐮) (𝐜𝐭) ∧ (∀ b, (b, m) ∈ (𝐓𝐬) → b = a) := by
  obtain ⟨hm, he⟩ := List.getElem?_eq_some_iff.mp hj
  have hn : (𝐰𝐜).Nodup := nodup_wordCoords (𝐗) (𝐰) (turnCoords_lt (fun _ => rfl))
    (fun g _ => turnCoords_nodup (𝐗) _ (𝐰) g) (𝐜𝐭) t.hE
  refine ⟨hm, he, hn.idxOf_getElem m hm, hm, ?_⟩
  intro b hb
  rw [(turnLetters_carriers (𝐜𝐭) 0 0 t.hE).1] at ha hb
  exact cupPos_carrier_unique ha hb

set_option maxHeartbeats 2000000 in
/-- The two turn coordinates in a one-letter wrap at its actual position in the text.
They are consecutive in the list of turns and are carried by the same leaf letter. -/
theorem plusWrap1_cup_positions {r : Record} (t : PlusClosedText X Cp r) {k : PlusDiscKey X}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {x : Letter}
    (hk : k.1 = .wrap [] [x] (.ident [x]) da) (hx : x ∈ (concreteCat X).letters)
    (hp : compressedSub (𝐜𝐭) k.2.1 = some (plusKeyFlat X r k)) :
    ∃ m : ℕ, (𝐰𝐜)[m]? = some (offAt t.E k.2.1 + 13) ∧ (𝐰𝐜)[m+1]? = some (offAt t.E k.2.1 + 16) ∧
      ((compressedBase (𝐜𝐭) k.2.1 0 + 1, 0), m) ∈ (𝐓𝐬) ∧
      ((compressedBase (𝐜𝐭) k.2.1 0 + 1, 0), m+1) ∈ (𝐓𝐬) := by
  unfold plusKeyFlat at hp
  rw [hk] at hp
  have hw : portWordAt (𝐰) ((concreteCat X).leafAddr r.program x, false) = [x] := by
    change portWordAt ((concreteCat X).plusProgram r.program) _ = [x]
    simp [portWordAt, PlusCatalogue.word_leafAddr (concreteCat X) r.program x hx]
  let C := concreteCat X
  let W := r.program
  let i : Letter → CExpr (plusRD X (routeTyping X) (concExtra X)).signature :=
    fun y => .identity (C.leafAddr W y, false)
  change compressedSub (𝐜𝐭) k.2.1 = some
    (.comp (.tensor (.identity (C.emptyAddr W, false)) (.cup (C.leafAddr W x, false)))
      (.comp (.tensor (i x) (i (dualLetter x)))
        (.tensor (i x) (.tensor (flatten C W (da.term (plusKinds C W))) (i (dualLetter x)))))) at hp
  exact ⟨_, compressedSub_cup_pair (X := 𝐗) (𝐇𝐝) plusTabTurns hw hp t.hE⟩

end Concrete


end SymPlGH.Paper.Section14Record
