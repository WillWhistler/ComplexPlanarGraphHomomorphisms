module

public import SymPlGH.Even.Direct.Route.RouteWordTabsFacts
public import SymPlGH.Even.Direct.Route.RouteWordTabsWalk
public import SymPlGH.Even.Direct.RouteCore.RouteCoreWtPlace
public import SymPlGH.Even.Direct.RouteStrip.RouteStripSupParts
public import SymPlGH.Even.Direct.Route.RouteRootTopCodes
public import SymPlGH.Even.Direct.Route.RouteFoldInputsOf
public import SymPlGH.Even.Direct.Route.RouteTokenFields
public import SymPlGH.Evaluation.Odd.Record.Row.RowFoldParts
public import SymPlGH.Evaluation.Odd.Record.Core.CoreLabelSegment
public import SymPlGH.Evaluation.Odd.Record.TermTablesFacts
public import SymPlGH.Even.Direct.TermTablesP
public import SymPlGH.Even.Direct.TermAtomsP
public import SymPlGH.Even.Direct.TermSegment
public import SymPlGH.Evaluation.Odd.Record.UnionFibreDefsP

/-!
# The labels and the further definitions of the fold of the support at the route

See Lemmas 14.36 and 14.37, with Lemma 12.4, read in the labelled frame of Lemmas 13.19, 13.25, 13.27, 14.36 and 14.37.

The labels of the fold of the support at a walk of the route come in three segments: the readings of the word tables
of the typed program (`routeWordTabSegment`), the readings of the island cores (a segment of descriptors), and the
third segment of the legs, the last letters and the directions of the bent strips followed by the atoms of the terms
of the word nodes (`routeFIDg`), with the label of the root. The labels of the readings of each segment are label
congruences on the domain of the walk (`routeFI_hW`, `routeFI_hK`, `routeFI_hDg`); the domain is preserved
(`routeD_preserves`). The top label of the root is read by the program of the root at the codes of the tuple
(`routeFI_htop`).

The further definitions before the nodes are five parts one after the other on the environment of the walk paired
with the context (`routeFIps`): the word tables of the route, the tables of the input terms, the supports of the bent
strips at the transport tokens, the ok fibres of the transports and the word tables of the island cores. Each has the
facts of the fold at its start (`routeFI_part₀` to `routeFI_part₄`): the word tables after the fibres of the readings
(`routeWordTabs_preFacts`), the tables of the terms after them, the supports wherever they are placed, the ok fibres
after the supports, whose indices and relations they read (`stripSupFr_jB_lt`, `stripSupFr_hsupp`), and the word
tables of the cores after the earlier parts, whose word tables are preserved by the facts of the first part
(`routeCoreWt_preFacts`). So the five parts have the facts at their starts (`routeFI_hparts`, by
`preFacts_parts_five`). The facts of the parts hold on any preserved domain of the fold, in particular the domain of
the walk cut by the gate of the cap rows (`routeFI_hpartsOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (SubAt permsBits LedgerOps WEnvL wenvLBits)
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

/-! ## The domain of a walk is preserved -/

section Domain

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)} {L : ExactFieldPresentation} {f : ℂ → L.K}
  {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (C.datum f conj).Laws} {q : ℕ}
  {C₀ : EvenDatumCore K' e names dimOf}
  {A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms}
  {readers : Fin (C₀.datum f conj).letters → ℕ}
  {hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a}
  {hq : (C.datum f conj).slotWidth ≤ q} {d : ℕ} {code : (C.datum f conj).Perms ↪ Fin d}
  {hrd : ∀ a, (C.datum f conj).readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {M : MoritaLines (C.datum f conj) laws}
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  {X : CompressedExpansion (C₀.datum f conj).signature} {Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj)}
  {Φ : Finset (C.datum f conj).sorts} {words : List GroupWordNode} {op : Fin q → Fin q → Fin q → Fin q}
  {hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op}
  {couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers}
  {carries : Fin (C₀.datum f conj).signature.coupons → Bool} {island : CExpr (C₀.datum f conj).signature → Bool}
  {Context : Type} (arity : Context → ℕ)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island)
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf X (RW x).ws (RW x).hE) j)

/-- **The domain of a walk at the tuples of the record is preserved by the operation** (Lemmas 12.4 and 12.5): it is the
domain of the walk read through the cast of the tuples, coordinate by coordinate. -/
theorem routeD_preserves (x : Context) :
    PreservesRelation op (RouteD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
      couponOutL carries island arity RW harity x) :=
  preservesRelation_comp op (routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
    hop couponOutL carries island arity RW harity x) (fun _ _ _ => rfl) (RW x).hD

end Domain

/-! ## Five parts and their starts -/

section Lists

variable {I : Type} {eI : BitEncoding I} {r : ℕ}

/-- The start after two parts. -/
theorem restBaseProgram_run_two (b : Program I ℕ eI NB) (p₀ p₁ : Program I (FoldDefs r) eI (foldDefsBits r)) (i : I) :
    (restBaseProgram b [p₀, p₁] 2).run i = b.run i + ((p₀.run i).length + (p₁.run i).length) := by
  rw [restBaseProgram_run]
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.length_append]

/-- The start after four parts. -/
theorem restBaseProgram_run_four (b : Program I ℕ eI NB) (p₀ p₁ p₂ p₃ : Program I (FoldDefs r) eI (foldDefsBits r))
    (i : I) :
    (restBaseProgram b [p₀, p₁, p₂, p₃] 4).run i =
      b.run i + ((p₀.run i).length + ((p₁.run i).length + ((p₂.run i).length + (p₃.run i).length))) := by
  rw [restBaseProgram_run]
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.length_append]

/-- The further definitions of six parts are the parts one after the other. -/
theorem restListProgram_run_six (p₀ p₁ p₂ p₃ p₄ p₅ : Program I (FoldDefs r) eI (foldDefsBits r)) (i : I) :
    (restListProgram [p₀, p₁, p₂, p₃, p₄, p₅]).run i =
      p₀.run i ++ (p₁.run i ++ (p₂.run i ++ (p₃.run i ++ (p₄.run i ++ p₅.run i)))) := by
  simp only [restListProgram_run, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- The start after five parts. -/
theorem restBaseProgram_run_five (b : Program I ℕ eI NB) (p₀ p₁ p₂ p₃ p₄ : Program I (FoldDefs r) eI (foldDefsBits r))
    (i : I) :
    (restBaseProgram b [p₀, p₁, p₂, p₃, p₄] 5).run i = b.run i + ((p₀.run i).length + ((p₁.run i).length +
      ((p₂.run i).length + ((p₃.run i).length + (p₄.run i).length)))) := by
  rw [restBaseProgram_run]
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.length_append]

variable {n q : ℕ} {op : Fin q → Fin q → Fin q → Fin q} {dom : (Fin n → Fin q) → Prop}
  {lab : ℕ → (Fin n → Fin q) → Fin r}

/-- **Six parts of the further definitions have the facts of the fold at their starts**
(Lemmas 12.4 and 12.5) when every
part has them after the definitions `F` and the earlier parts. -/
theorem preFacts_parts_six (F : FoldDefs r) (p₀ p₁ p₂ p₃ p₄ p₅ : Program I (FoldDefs r) eI (foldDefsBits r)) (i : I)
    (h₀ : PreFacts op dom lab (F ++ (restListProgram [p₀, p₁, p₂, p₃, p₄, p₅]).run i) F.length (p₀.run i))
    (h₁ : PreFacts op dom lab (F ++ (restListProgram [p₀, p₁, p₂, p₃, p₄, p₅]).run i) (F.length + (p₀.run i).length)
      (p₁.run i))
    (h₂ : PreFacts op dom lab (F ++ (restListProgram [p₀, p₁, p₂, p₃, p₄, p₅]).run i)
      (F.length + ((p₀.run i).length + (p₁.run i).length)) (p₂.run i))
    (h₃ : PreFacts op dom lab (F ++ (restListProgram [p₀, p₁, p₂, p₃, p₄, p₅]).run i)
      (F.length + ((p₀.run i).length + ((p₁.run i).length + (p₂.run i).length))) (p₃.run i))
    (h₄ : PreFacts op dom lab (F ++ (restListProgram [p₀, p₁, p₂, p₃, p₄, p₅]).run i)
      (F.length + ((p₀.run i).length + ((p₁.run i).length + ((p₂.run i).length + (p₃.run i).length)))) (p₄.run i))
    (h₅ : PreFacts op dom lab (F ++ (restListProgram [p₀, p₁, p₂, p₃, p₄, p₅]).run i)
      (F.length + ((p₀.run i).length + ((p₁.run i).length + ((p₂.run i).length + ((p₃.run i).length +
        (p₄.run i).length))))) (p₅.run i)) :
    ∀ k (hk : k < [p₀, p₁, p₂, p₃, p₄, p₅].length), PreFacts op dom lab
      (F ++ (restListProgram [p₀, p₁, p₂, p₃, p₄, p₅]).run i)
      (F.length + (([p₀, p₁, p₂, p₃, p₄, p₅].take k).map fun p => p.run i).flatten.length)
      ([p₀, p₁, p₂, p₃, p₄, p₅][k].run i) := by
  intro k hk
  match k, hk with
  | 0, _ => simpa using h₀
  | 1, _ => simpa using h₁
  | 2, _ => simpa using h₂
  | 3, _ => simpa using h₃
  | 4, _ => simpa using h₄
  | 5, _ => simpa using h₅
  | k + 6, hk => exact absurd hk (by simp)

/-- A program of the context read on the environment paired with the context. -/
theorem pairEnv_first_run {Context E : Type} (bits : BitEncoding Context) (eE : BitEncoding E)
    (envProgram : Program Context E bits eE) {O : Type} {eO : BitEncoding O} (p : Program Context O bits eO) (x : Context) :
    (p.comp (projectFirst bits eE)).run ((pairEnvProgram bits eE envProgram).run x) = p.run x := by
  rw [Program.comp_run, pairEnvProgram_run, projectFirst_run]

end Lists

/-! ## The labels at the route -/

section Route

attribute [local instance] Classical.propDecidable

set_option hygiene false in
/-- The typed core of the route. -/
local macro "𝐂" : term => `(routeTD X (routeTyping X))
set_option hygiene false in
/-- The untyped core of the route. -/
local macro "𝐂₀" : term => `(routeDatumAt X (routeTyping X))
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local macro "𝐟" : term => `(rangeSection (routeLetters X).K)
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local macro "𝐜" : term => `(starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The expansion of the route. -/
local macro "𝐗" : term => `((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
set_option hygiene false in
/-- The compressed expressions of the route with the readers at the cuts. -/
local macro "𝐞" : term => `((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X))
set_option hygiene false in
/-- The action of the twists on the slot permutations of the route. -/
local macro "𝔞" : term => `(copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
set_option hygiene false in
/-- The reorders of the slots of the copies of the route. -/
local macro "𝔱𝔰" : term => `(copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local macro "𝔗" : term => `(routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
set_option hygiene false in
/-- The twisted product of the slot permutations of the route by its lifts. -/
local macro "𝔊" : term => `((routeTDatum X).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
  Equiv.Perm (ClassVariant D DL DR C))
set_option hygiene false in
/-- The arity of the record of the text at a context. -/
local macro "𝔞𝔯" : term => `(fun x => textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X))
  (RecordCodeLegs.ofSlots (𝐂.datum 𝐟 𝐜) (le_refl _) (routeTD_laws X (routeTyping X))) 𝐗 (EvenDatumCore.routeWordsC
    (routeCutsOf X)) 𝐞 (st x))
set_option hygiene false in
/-- The cast of a context. -/
local macro "𝕔" x:term : term =>
  `(routeCast 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries
  (isIslandC closeL) 𝔞𝔯 RW harity $x)
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local macro "𝔻" x:term : term =>
  `(RouteD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL)
  𝔞𝔯 RW harity $x)
set_option hygiene false in
/-- The top label of the root at a tuple of the record. -/
local macro "𝕥" : term => `(fun x a => topCL (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (RW x).inProgram (RW x).outP (RW x).c
  (List.ofFn ((RW x).cz ((𝕔 x) a))) 1)
set_option hygiene false in
/-- The domain of the fold at a context. -/
local macro "𝔻ₘ" x:term : term => `(Dm $x)
set_option hygiene false in
/-- The segment of the word tables at the route. -/
local macro "𝔚" : term =>
  `(routeWordTabSegment X 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG dfl)
set_option hygiene false in
/-- The third segment of the labels with the root. -/
local macro "𝔽𝟑" : term =>
  `(routeFIF₃ X M hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl Lg Ls TS nb tokP
  isTrP dirP c₀ topP htop)
set_option hygiene false in
/-- The labels of the three segments with the root. -/
local macro "𝕃𝔸𝔹" x:term:max : term => `(labelsLab 𝔚 Kd.segment 𝔽𝟑 $x)
set_option hygiene false in
/-- The fibres of the readings of the labels of the three segments with the root. -/
local macro "𝔽𝕀𝔹" x:term:max : term => `(fibreDefs id (labelsRds 𝔚 Kd.segment 𝔽𝟑 $x))
set_option hygiene false in
/-- The environment of the fold at a context, as a program. -/
local macro "𝔼" : term => `(routeWalkEnvP Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)) 𝔗 act_e (InputBits D) envInP 𝐗 letterP letter_run (textLabelCode (routeTDatum X))
  code₀)
set_option hygiene false in
/-- The encoding of the environments of the fold. -/
local macro "𝔈𝔅" : term => `(wenvLBits Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)))
set_option hygiene false in
/-- The paired environments of the fold. -/
local macro "𝔈𝔓" : term => `((Input D) × WEnvL Tb Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)))
set_option hygiene false in
/-- The encoding of the paired environments of the fold. -/
local macro "𝔈𝔓𝔅" : term => `(prodBitEncoding (InputBits D) 𝔈𝔅)
set_option hygiene false in
/-- The environment of the fold at a context paired with the context. -/
local macro "𝔼𝔓" : term => `(pairEnvProgram (InputBits D) 𝔈𝔅 𝔼)
set_option hygiene false in
/-- The definitions of the word tables at the route. -/
local macro "𝔇" : term => `(routeWordTabsDefs X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀
  hMK hWP hrS hrG dfl e₀w psw hEw Kd.segment 𝔽𝟑)
set_option hygiene false in
/-- The program of the word tables of the route on the paired environment. -/
local macro "𝐩₀" : term =>
  `(routeFIp₀ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop)
set_option hygiene false in
/-- The program of the tables of the input terms on the paired environment. -/
local macro "𝐩₁" : term => `(tdP.comp (projectFirst (InputBits D) 𝔈𝔅))
set_option hygiene false in
/-- The program of the supports of the bent strips. -/
local macro "𝐩₂" : term => `(routeFIp₂ X M r₀ Tb LB Gl toksP tagP dS frP trProgram)
set_option hygiene false in
/-- The number of the fibres of the readings on the paired environment. -/
local macro "𝐋₀" : term => `((labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑).comp (projectFirst (InputBits D) 𝔈𝔅))
set_option hygiene false in
/-- The start of the supports of the bent strips. -/
local macro "𝐛₁" : term =>
  `(routeFIb₁ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP)
set_option hygiene false in
/-- The program of the ok fibres of the transports. -/
local macro "𝐩₃" : term =>
  `(routeFIp₃ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    enc
    ℓP
  okvProgram)
set_option hygiene false in
/-- The start of the word tables of the island cores. -/
local macro "𝐛₄" : term =>
  `(routeFIb₄ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram)
set_option hygiene false in
/-- The program of the word tables of the island cores at their keys. -/
local macro "𝐩₄w" : term =>
  `(routeFIp₄w X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl
  KDP Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt)
set_option hygiene false in
/-- The unions of the fibres of the top labels at the left outer identities. -/
local macro "𝐩₄ᵤ" : term =>
  `(routeFIp₄ᵤ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl
  KDP Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP)
set_option hygiene false in
/-- The program of the word tables of the island cores and the unions at the left outer identities. -/
local macro "𝐩₄" : term =>
  `(routeFIp₄ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP)
set_option hygiene false in
/-- The start of the segments of the island cores. -/
local macro "𝐛₅" : term =>
  `(routeFIb₅ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP
    htop tdP toksP tagP dS frP trProgram enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP)
set_option hygiene false in
/-- The segments of the island cores. -/
local macro "𝐩₅" : term =>
  `(routeFIp₅ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP
    htop tdP toksP tagP dS frP trProgram enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP
      startK offK islK coreK islCK inPtK outPtK ρ₀K σ₀K nbK nPK nCK CpK
  repBK dcodeK outLeftBK repOK)
set_option hygiene false in
/-- The six parts. -/
local macro "𝐏𝐒" : term => `(([𝐩₀, 𝐩₁, 𝐩₂, 𝐩₃, 𝐩₄, 𝐩₅] : List (Program 𝔈𝔓 (FoldDefs r₀) 𝔈𝔓𝔅 (foldDefsBits r₀))))
set_option hygiene false in
/-- The paired environment of a context. -/
local macro "𝐄" x:term:max : term => `((𝔼𝔓).run $x)
set_option hygiene false in
/-- The word tables of the route at a context. -/
local macro "𝐰𝐭" : term =>
  `(routeWordTabDefsP X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP
  hpos₀ hMK hWP hrS hrG dfl Kd.segment 𝔽𝟑)
set_option hygiene false in
/-- The entries of the terms as a program. -/
local macro "𝐞𝐬𝐏" : term => `(termEntriesProgram rangeTP wordP termPbProgram
  (kTermProgram 𝔞𝔯 𝔚 Kd.segment (Lg.append (Ls.append (dirSeg (arity := 𝔞𝔯) nb tokP isTrP dirP c₀)))))
set_option hygiene false in
/-- The tables of the input terms as a program. -/
local macro "𝐭𝐝𝐏" : term => `(termDefsP (routeWordClasses X M hML hcol hrow)
  (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊) okT gsL (slotCodeOf hrS)
  (pairCodeOf hrG) 𝐞𝐬𝐏 (labelsRdsProgram 𝔚 Kd.segment 𝔽𝟑) (restBaseProgram (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑) [𝐰𝐭] 1)
  (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑))
set_option hygiene false in
/-- The entries of the terms at a context. -/
local macro "𝐄𝐒" x:term:max : term => `(termEntries (fun $x => (rangeTP.run $x).length) (fun $x p => wordP.run ($x, p))
  (fun $x p => termPbProgram.run ($x, p)) (fun $x => (kTermProgram 𝔞𝔯 𝔚 Kd.segment
    (Lg.append (Ls.append (dirSeg (arity := 𝔞𝔯) nb tokP isTrP dirP c₀)))).run $x) $x)
set_option hygiene false in
/-- The places of the readings of the letters of a key at a context. -/
local macro "𝔰" x:term:max : term =>
  `(fun t k o => posS ξS (fun t => yoffP.run (𝐄 $x, t)) (fun t => offAtP.run (𝐄 $x, t))
  (fun t k => farP.run (𝐄 $x, (t, k))) (fun t k => dualP.run (𝐄 $x, (t, k))) (readLP.run $x) t k o)
set_option hygiene false in
/-- The keys of the word tables of the island cores at a context. -/
local macro "𝐤𝐬" x:term:max : term => `((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 $x))
set_option hygiene false in
/-- The parts between the word tables of the route and those of the island cores. -/
local macro "𝐒𝐝" x:term:max : term => `(𝐩₁.run (𝐄 $x) ++ (𝐩₂.run (𝐄 $x) ++ 𝐩₃.run (𝐄 $x)))

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
  (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))
  (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c)
  (hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)
  (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
  (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
  (op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
    Fin (routeTDatum X).slotWidth)
  (hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op)
  (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons →
    (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X))
  (carries : Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool) (closeL : ℕ → Bool)
  (st : Input D → MacroState)
  (RW : Input D → RouteWalkAt 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
    (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
    (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL
    carries (isIslandC closeL))

variable (harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
      (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) =
    ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _)
      (RW x).e₀ (CExpr.selectOf 𝐗 (RW x).ws (RW x).hE) j)

variable {Dm : (x : Input D) → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Prop}

variable (r₀ : ℕ) (hqr : (routeTDatum X).slotWidth ≤ r₀) (dfl : Fin r₀)
  (KDP : Program (Input D) (List (Fin ((routeTDatum X).letters + 1))) (InputBits D)
    (kindListBits (routeTDatum X).letters))

/-! ### The segment of the island cores -/

variable {Δ Θ : Type} {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ}
  (Kd : DescLabels (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯 eΔ eΘ)

/-- **The labels of the segment of the island cores are label congruences on the domain of the
walk** (Lemmas 12.4, 12.5 and 14.36; `DescLabels.segment_congruent`): when the labels of its read descriptors are. -/
theorem routeFI_hK (hKd : ∀ x, ∀ d ∈ Kd.readP.run x, LabelCongruence op (𝔻 x) (Kd.labR x d)) :
    Kd.segment.Congruent op fun x => 𝔻 x :=
  Kd.segment_congruent hKd

/-! ### The third segment -/

variable (Lg Ls TS : LabelSegment (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯) (nb : ℕ)
  (tokP : Program (Input D) ℕ (InputBits D) NB)
  (isTrP : Program (Input D × ℕ) Bool (prodBitEncoding (InputBits D) NB) BB)
  (dirP : Fin nb → Program ((Input D × ℕ) × List (Fin (routeTDatum X).slotWidth)) (Fin r₀)
    (labelQueryBits (InputBits D) (routeTDatum X).slotWidth) (finBitEncoding r₀)) (c₀ : Fin r₀)

/-- **The directions and the atoms of the terms** (Lemma 14.36): the segment of the directions of the bent strips
followed by the segment of the terms of the word nodes. -/
abbrev routeFIDg : LabelSegment (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯 :=
  (dirSeg (arity := 𝔞𝔯) nb tokP isTrP dirP c₀).append TS

/-- **The labels of the directions and the atoms of the terms are label congruences on the domain**
(Lemmas 12.4 and 12.5):
the segment of the directions has no readings (`dirSeg_congruent`), and those of the terms are congruences. -/
theorem routeFI_hDg (hTS : TS.Congruent op fun x => 𝔻 x) :
    (routeFIDg X st r₀ TS nb tokP isTrP dirP c₀).Congruent op fun x => 𝔻 x :=
  (dirSeg_congruent (arity := 𝔞𝔯) nb tokP isTrP dirP c₀ op fun x => 𝔻 x).append hTS

/-! ### The top label of the root -/

variable {lawsE : (𝐂.datum 𝐟 𝐜).Laws} {ME : MoritaLines (𝐂.datum 𝐟 𝐜) lawsE} {hsizeE : ∀ b, 0 < ME.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ} (Tb : EvenTables ME hsizeE Λ val) (LB : LedgerOps Λ)
  (Gl : List ℕ)
  (envInP : Program ((Input D) × List (Fin (textLabelCount (routeTDatum X))))
    (((CExpr (𝐂₀.datum 𝐟 𝐜).signature × DecoProgram) × List (Fin (textLabelCount (routeTDatum X)))) ×
      EvenProg.TDBase Tb Gl)
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum X)))))
    (EvenProg.envLInBits Tb LB Gl (R₀ := 𝐂₀.datum 𝐟 𝐜) (d := textLabelCount (routeTDatum X))))
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (𝐗.letterOf x).val) {d₀ : ℕ}
  (code₀ : (𝐂₀.datum 𝐟 𝐜).Perms ↪ Fin d₀)

/-- **The program of the top label of the root** (Lemma 14.36): the program of the root on the environment of
the walk at the codes of the tuple (`tdRootTopCodesP`). -/
abbrev routeFItopP : Program ((Input D) × List (Fin (routeTDatum X).slotWidth)) (𝐂.datum 𝐟 𝐜).Perms
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth))) permsBits :=
  tdRootTopCodesP Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) 𝔗 𝔞
    (InputBits D) envInP 𝐗 letterP letter_run (textLabelCode (routeTDatum X)) code₀
    (RecordCodeLegs.ofSlots (𝐂.datum 𝐟 𝐜) (le_refl _) (routeTD_laws X (routeTyping X))) KDP

/-- **The program of the top label of the root reads the top label of the root of the walk** at the codes of the cast
tuple, at every tuple of the record (`routeTop_run`): when `KDP` lists the kinds of the variables of the text, the codes
of the walk are the decoded blocks, the permutations of its port words are those of its word program, and the
environment program reads its expression and a decorated program over its word program at every tuple of codes. -/
theorem routeFI_htop
    (hKD : ∀ x, KDP.run x = List.ofFn fun j => ((𝔗).liftKindAt 1 (RW x).e₀
      (CExpr.selectOf 𝐗 (RW x).ws (RW x).hE j)).kindIndex)
    (hcz : ∀ x z, (RW x).cz z = tupleBlockCode (RecordCodeLegs.ofSlots (𝐂.datum 𝐟 𝐜) (le_refl _)
      (routeTD_laws X (routeTyping X))) (textLabelCode (routeTDatum X))
      (fun j => ((𝔗).liftKindAt 1 (RW x).e₀ (CExpr.selectOf 𝐗 (RW x).ws (RW x).hE j)).kindIndex) z)
    (henvY : ∀ x y, ∃ (P : DecoProgram) (b' : EvenProg.TDBase Tb Gl),
      envInP.run (x, y) = ((((RW x).c, P), y), b') ∧ eraseDecorated P = (RW x).ws)
    (hin : ∀ x, (RW x).inProgram = EvenProg.inPC 𝔗 𝐗 (RW x).ws)
    (hout : ∀ x, (RW x).outP = EvenProg.outPC 𝔗 𝐗 (RW x).ws)
    (x : Input D) (a : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) :
    (routeFItopP X KDP Tb LB Gl envInP letterP letter_run code₀).run (x, List.ofFn a) = 𝕥 x a :=
  routeTop_run 𝔞𝔯 RW harity Tb LB Gl envInP letterP letter_run code₀ KDP hKD hcz henvY hin hout x a

/-! ### The segment of the word tables -/

variable (stP : Program (Input D) MacroState (InputBits D) macroStateBits)
  (cutsP : Program (Input D) (List (ℕ × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding NB NB)))
  {b : ℕ} (NTP : CompileProg.NodeTablePrograms (routeTableSide X).NT b)
  (S : Input D → SharedPositions (𝐂₀.datum 𝐟 𝐜)) (mk : Input D → StartMarks)
  (letterCup : ∀ a : Letter, OExpr (𝐂₀.datum 𝐟 𝐜).signature [] [(𝐗).letterOf a, (𝐗).letterOf (dualLetter a)])
  (PP : Program (Input D) DecoProgram (InputBits D) decoProgramBits)
  (MKP : Program (Input D) (List ((ℕ × ℕ) × ℕ)) (InputBits D)
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (WP : Program (Input D) (List GroupWordNode) (InputBits D) (listBitEncoding EvenProg.gwBits))
  (LNP SFP : Program (Input D) (List Bool) (InputBits D) (listBitEncoding BB))
  (hpos₀ : ∀ a, 0 < (𝐂₀.datum 𝐟 𝐜).readerCount a) (hMK : ∀ x, MKP.run x = (mk x).1)
  (hWP : ∀ x, WP.run x = (S x).words)
  (hrS : Fintype.card (Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) ≤ r₀)
  [Fintype 𝔊] (hrG : Fintype.card 𝔊 ≤ r₀)

/-- **The labels of the segment of the word tables are label congruences on the domain of the walk**
(Lemmas 12.4, 12.5 and 14.36; `routeWordTabSegment_congruent` on the preserved domain
`routeD_preserves`): when the lists of the values of the
group words commute with the operation and the start slots combine under it. -/
theorem routeFI_hW (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1 ≤ b)
    (hword : ∀ x h (z₁ z₂ z₃ : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), (𝔻 x) z₁ → (𝔻 x) z₂ → (𝔻 x) z₃ →
      hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₁ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₂ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₃ h),
        pairList (routeSlotTwistR X) (le_refl _)
          (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x (fun i => op (z₁ i) (z₂ i) (z₃ i)) h)))
    (hstart : ∀ x, StartsCombine (le_refl _) op (𝔻 x) (routeWordStarts X 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup hpos₀ x)
      fun lab => (routeTDatum X).letterSort ((𝔗).lo (routeWordLabelStarts X st mk PP x lab).1
        (routeWordLabelStarts X st mk PP x lab).2)) :
    (𝔚).Congruent op fun x => 𝔻 x :=
  routeWordTabSegment_congruent X 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG dfl hst
    hcutsP hb hop (fun x => 𝔻 x) (fun x => routeD_preserves (op := op) 𝔞𝔯 RW harity x) hword hstart
    fun x => routeWordLabel_fits (X := X) (arity := 𝔞𝔯) (stP := stP) (cutsP := cutsP) (NTP := NTP) (KDP := KDP)
      (S := S) (st := st) (x := x) (mk := mk) (letterCup := letterCup) (hpos₀ := hpos₀) (PP := PP)
      (Dom := fun x => 𝔻 x) hst hcutsP hb


/-! ### The labels of the fold -/

variable (topP : Program ((Input D) × List (Fin (routeTDatum X).slotWidth)) (𝐂.datum 𝐟 𝐜).Perms
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth))) permsBits)
  (htop : ∀ x (a : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), topP.run (x, List.ofFn a) = 𝕥 x a)

/-- The third segment of the labels with the root. -/
abbrev routeFIF₃ := (Lg.append (Ls.append (routeFIDg X st r₀ TS nb tokP isTrP dirP c₀))).append
  (rootSegment (le_refl _) hqr topP 𝕥 htop dfl)

/-! ### The environment of the fold -/

variable (act_e : Equiv.Perm (ClassVariant D DL DR C) → (𝐂.datum 𝐟 𝐜).Perms → (𝐂.datum 𝐟 𝐜).Perms)

/-! ### The five parts of the further definitions -/

variable (e₀w : Input D → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (psw : Input D → List ℕ)
  (hEw : ∀ x, CExpr.expandVars 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) =
    some (⟨[], [], e₀w x⟩, psw x))
  (tdP : Program (Input D) (FoldDefs r₀) (InputBits D) (foldDefsBits r₀))
  {A' : Type} {eA' : BitEncoding A'}
  (toksP : Program 𝔈𝔓 (List A') 𝔈𝔓𝔅 (listBitEncoding eA')) (tagP : Program (𝔈𝔓 × ℕ) ℕ (prodBitEncoding 𝔈𝔓𝔅 NB) NB)
  (dS : ℕ) (frP : Program (𝔈𝔓 × ℕ) (ℕ × ℕ × Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C))
    (prodBitEncoding 𝔈𝔓𝔅 NB) (tokFrameBits (liftBits (Equiv.Perm (ClassVariant D DL DR C)))))
  (trProgram : Program (𝔈𝔓 × ℕ) Bool (prodBitEncoding 𝔈𝔓𝔅 NB) BB) {nP : ℕ} (enc : Fin (nP + 1) → Fin r₀)
  (ℓP : Program (𝔈𝔓 × (ℕ × (ℕ × ℕ))) ℕ (keyInBits 𝔈𝔓𝔅) NB)
  (okvProgram : Program (𝔈𝔓 × ((ℕ × ℕ × Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)) ×
    (ℕ × ℕ × ℕ))) Bool (okvInBits (liftBits (Equiv.Perm (ClassVariant D DL DR C))) 𝔈𝔓𝔅) BB)
  {Xc : Type} {eX : BitEncoding Xc} (coresP : Program 𝔈𝔓 (List Xc) 𝔈𝔓𝔅 (listBitEncoding eX))
  (sitesP : Program (Xc × 𝔈𝔓) (List (ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ))
    (prodBitEncoding eX 𝔈𝔓𝔅) (listBitEncoding (stripSiteBits (prodBitEncoding NB BB))))
  {δ : Type} {eδ : BitEncoding δ} (descsP : Program 𝔈𝔓 (List δ) 𝔈𝔓𝔅 (listBitEncoding eδ))
  {Ξ : Type} [DecidableEq Ξ] (eΞ : BitEncoding Ξ) (ξS : Ξ)
  (readLP : Program (Input D) (List (ℕ × ℕ × (Ξ × Option ℕ))) (InputBits D) (listBitEncoding (stripDescBits eΞ)))
  (offAtP yoffP : Program (𝔈𝔓 × ℕ) ℕ (prodBitEncoding 𝔈𝔓𝔅 NB) NB)
  (farP dualP : Program (𝔈𝔓 × (ℕ × ℕ)) ℕ (prodBitEncoding 𝔈𝔓𝔅 (prodBitEncoding NB NB)) NB) (cnt : ℕ)
  (tabUP : Program (((ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ) × 𝔈𝔓) × (ℕ × Fin (Fintype.card 𝔊))) ℕ
    (prodBitEncoding (prodBitEncoding (stripSiteBits (prodBitEncoding NB BB)) 𝔈𝔓𝔅)
      (prodBitEncoding NB (finBitEncoding (Fintype.card 𝔊)))) NB)
  (ℓUP : Program ((ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ) × 𝔈𝔓) ℕ
    (prodBitEncoding (stripSiteBits (prodBitEncoding NB BB)) 𝔈𝔓𝔅) NB)
  (startK offK : Program (𝔈𝔓 × ℕ) ℕ (prodBitEncoding 𝔈𝔓𝔅 NB) NB)
  (islK coreK islCK : Program (𝔈𝔓 × ℕ) Bool (prodBitEncoding 𝔈𝔓𝔅 NB) BB)
  (inPtK outPtK : Program (𝔈𝔓 × ℕ) (Equiv.Perm (ClassVariant D DL DR C)) (prodBitEncoding 𝔈𝔓𝔅 NB) (liftBits (Equiv.Perm
    (ClassVariant D DL DR C))))
  (ρ₀K σ₀K : (Equiv.Perm (ClassVariant D DL DR C))) (nbK nPK nCK : ℕ) (CpK : CoreBlockProgs 𝔈𝔓 𝔈𝔓𝔅 (Equiv.Perm
    (ClassVariant D DL DR C)) nbK nPK nCK)
  (repBK : Fin nCK → Fin nbK) (dcodeK : Fin nPK → Fin r₀) (outLeftBK : Fin nPK → Fin nbK) (repOK : Fin nCK → Fin nbK)

/-- The program of the word tables of the route on the paired environment. -/
abbrev routeFIp₀ := (routeWordTabDefsP X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP hpos₀
  hMK hWP hrS hrG dfl Kd.segment 𝔽𝟑).comp (projectFirst (InputBits D) 𝔈𝔅)

/-- The program of the supports of the bent strips. -/
abbrev routeFIp₂ := stripSupFrProgram (r := r₀) (liftBits (Equiv.Perm (ClassVariant D DL DR C))) 𝔗 M toksP tagP dS frP trProgram

/-- The start of the supports of the bent strips. -/
abbrev routeFIb₁ := restBaseProgram 𝐋₀ [𝐩₀, 𝐩₁] 2

/-- The program of the ok fibres of the transports. -/
abbrev routeFIp₃ := okSegProgram (liftBits (Equiv.Perm (ClassVariant D DL DR C))) enc toksP tagP M.blocks dS
  (jBP toksP tagP M.blocks dS 𝐛₁) ℓP frP okvProgram

/-- The start of the word tables of the island cores. -/
abbrev routeFIb₄ := restBaseProgram 𝐋₀ [𝐩₀, 𝐩₁, 𝐩₂, 𝐩₃] 4

/-- The program of the word tables of the island cores at their keys. -/
abbrev routeFIp₄w := coreWtEnvProgram (projectFirst (InputBits D) 𝔈𝔅) coresP sitesP (0, 1, (0, false), 0) descsP eΞ ξS
  readLP offAtP yoffP farP dualP Kd.segment.rdsProgram (secondFibreBaseProgram 𝔚) (routeWordWPT X PP)
  (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑)
  (tabWidth (routeWordClasses X M hML hcol hrow) (Fintype.card (Equiv.Perm (ClassVariant D DL DR C)))
    (Fintype.card 𝔊))
  (coreWtKeyTab (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
    (Fintype.equivFin 𝔊) 1) 𝐛₄ cnt (M.blocks * (routeWordClasses X M hML hcol hrow).classes)

/-- **The unions of the fibres of the top labels at the left outer identities** (Lemma 14.36;
`unionBlocksProgram`), after the word tables of the island cores: the empty definition, then at every key of a word
subdivision, every column and every class, the union over the members of the fibre of the top label of the second arm
on the table at the member. The keys that are not word subdivisions read the empty definition as their table. -/
abbrev routeFIp₄ᵤ := EvenProg.appP (constant 𝔈𝔓𝔅 (foldDefsBits r₀) [([], none)])
  (unionBlocksProgram (Fintype.card 𝔊) (M.blocks * (routeWordClasses X M hML hcol hrow).classes)
    (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0))
    (EvenProg.addP (EvenProg.addP 𝐛₄ (SymPlGH.Record.Direct.CoreProg.lengthProgram 𝐩₄w)) (constant 𝔈𝔓𝔅 NB 1))
    tabUP ℓUP (fun i => pairCodeOf hrG ((Fintype.equivFin 𝔊).symm i)) (0, 1, (0, false), 0))

/-- **The fifth part**: the word tables of the island cores, then the unions at the left outer identities. -/
abbrev routeFIp₄ := EvenProg.appP 𝐩₄w 𝐩₄ᵤ

/-- **The start of the segments of the island cores**: after the fibres of the readings and the five parts. -/
abbrev routeFIb₅ := restBaseProgram 𝐋₀ [𝐩₀, 𝐩₁, 𝐩₂, 𝐩₃, 𝐩₄] 5

/-- **The segments of the island cores** (Lemma 14.36; `coreSegsP`), at their start `𝐛₅`. -/
abbrev routeFIp₅ := (coreSegsP 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK CpK
  repBK dcodeK outLeftBK repOK).comp ((Program.identity 𝔈𝔓𝔅).fanout 𝐛₅)

/-- **The six parts of the further definitions before the nodes** (Lemma 14.36), on the environment
of the walk paired with the context: the word tables of the route, the tables of the input terms, the supports of the
bent strips at the transport tokens, the ok fibres of the transports after them, the word tables of the island cores and
the segments of the island cores. -/
abbrev routeFIps : List (Program 𝔈𝔓 (FoldDefs r₀) 𝔈𝔓𝔅 (foldDefsBits r₀)) := [𝐩₀, 𝐩₁, 𝐩₂, 𝐩₃, 𝐩₄, 𝐩₅]

/-- **The word tables of the route have the facts of the fold at their start** (Lemmas 12.4, 12.5 and 14.36;
`routeWordTabs_preFacts`), after the fibres of the readings, whatever follows. -/
theorem routeFI_tabs (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1 ≤ b)
    (x : Input D)
    (hDm : ∀ x, PreservesRelation op (Dm x))
    (hpvΓ : ∀ z h, (𝔻ₘ x) z → routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z h ∈ routeWordGroup X M st e₀w psw hEw x)
    (Hc : TypedCouponsOf (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X)))
    (hmal : SymPlGH.IsMalTsev op)
    (hop' : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hΓc : ∀ g ∈ routeWordGroup X M st e₀w psw hEw x, hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) g,
      pairList (routeSlotTwistR X) (le_refl _) g, pairList (routeSlotTwistR X) (le_refl _) g,
      pairList (routeSlotTwistR X) (le_refl _) g))
    (hword : ∀ h (z₁ z₂ z₃ : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), (𝔻ₘ x) z₁ → (𝔻ₘ x) z₂ → (𝔻ₘ x) z₃ →
      hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₁ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₂ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₃ h),
        pairList (routeSlotTwistR X) (le_refl _)
          (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x (fun i => op (z₁ i) (z₂ i) (z₃ i)) h)))
    (hstart : StartsCombine (le_refl _) op (𝔻ₘ x) (routeWordStarts X 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup hpos₀ x)
      fun lab => (routeTDatum X).letterSort ((𝔗).lo (routeWordLabelStarts X st mk PP x lab).1
        (routeWordLabelStarts X st mk PP x lab).2))
    (rest : FoldDefs r₀) :
    PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ 𝔇 x ++ rest) (𝔽𝕀𝔹 x).length (𝔇 x) := by
  rw [length_fibreDefs_labels]
  exact routeWordTabs_preFacts X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS
    hrG dfl e₀w psw hEw Kd.segment 𝔽𝟑 (fun x => 𝔻ₘ x) hst hcutsP hb x hpvΓ Hc hop hmal hop'
    (hDm x) hΓc hword hstart rest

/-- **The first part, the word tables of the route, has the facts of the fold at its start** (`routeFI_tabs` at the
definitions after them). -/
theorem routeFI_part₀ (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1 ≤ b)
    (x : Input D)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i)
    (htabs : ∀ rest : FoldDefs r₀, PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ 𝔇 x ++ rest) (𝔽𝕀𝔹 x).length (𝔇 x)) :
    PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x)) (𝔽𝕀𝔹 x).length (𝐩₀.run (𝐄 x)) := by
  have hw : 𝐩₀.run (𝐄 x) = 𝔇 x := by
    rw [Program.comp_run, pairEnvProgram_run, projectFirst_run]
    exact routeWordTabDefsP_run X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP
      hrS hrG dfl e₀w psw hEw Kd.segment 𝔽𝟑 hst hcutsP hb x hLN hSF
  rw [restListProgram_run_six, hw, ← List.append_assoc]
  exact htabs _

/-- **The second part, the tables of the input terms, has the facts of the fold at its start** when it has them after
the fibres of the readings and the word tables, whatever follows (the facts of `termDefs_preFacts` at the route). -/
theorem routeFI_part₁
    (htd : ∀ x (rest : FoldDefs r₀), PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x)
      (𝔽𝕀𝔹 x ++ ((routeWordTabDefsP X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP hpos₀ hMK
        hWP hrS hrG dfl Kd.segment 𝔽𝟑).run x ++ (tdP.run x ++ rest)))
      ((𝔽𝕀𝔹 x).length + ((routeWordTabDefsP X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP
        hpos₀ hMK hWP hrS hrG dfl Kd.segment 𝔽𝟑).run x).length) (tdP.run x))
    (x : Input D) :
    PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
      ((𝔽𝕀𝔹 x).length + (𝐩₀.run (𝐄 x)).length) (𝐩₁.run (𝐄 x)) := by
  rw [restListProgram_run_six]
  simp only [Program.comp_run, pairEnvProgram_run, projectFirst_run]
  exact htd x _

/-- **The third part, the supports of the bent strips, has the facts of the fold at its start** on the preserved
domain (`preFacts_stripSupDefs`: they have them wherever they are placed). -/
theorem routeFI_part₂ (hDm : ∀ x, PreservesRelation op (Dm x)) (x : Input D) :
    PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
      ((𝔽𝕀𝔹 x).length + ((𝐩₀.run (𝐄 x)).length + (𝐩₁.run (𝐄 x)).length)) (𝐩₂.run (𝐄 x)) := by
  refine preFacts_of_split (A := 𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ 𝐩₁.run (𝐄 x)))
    (B := 𝐩₃.run (𝐄 x) ++ (𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
    ?_ ?_ ?_
  · rw [restListProgram_run_six]
    simp only [List.append_assoc]
  · simp only [List.length_append]
  · intro pre₀ rest
    simp only [routeFIp₂, stripSupFrProgram]
    rw [stripSupProgram_run]
    exact preFacts_stripSupDefs _ _ _ _ _ op (hDm x) pre₀ rest

/-- **The fourth part, the ok fibres of the transports, has the facts of the fold at its start** (`preFacts_okSegP`):
it follows the supports of the bent strips, so the indices of its supports lie before it (`stripSupFr_jB_lt`) and
its supports are the parts of the domain where the directions `dirTr` are not the last value (`stripSupFr_hsupp`),
when on the domain the direction at a transport token is defined exactly at the columns reached at the right lift of
its frame (`hdir`); the code of the values is injective, and at the tokens passing the test the labels read the
directions (`hlabD`), whose supports are preserved (`hpresD`) with the directions congruences of them (`hcongD`). -/
theorem routeFI_part₃ (x : Input D)
    (dir : ℕ → ℕ → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Fin (nP + 1))
    (hdir : ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), trProgram.run (𝐄 x, t) = true → ∀ (col : Fin M.blocks) z, (𝔻ₘ x) z →
      (dir t col z ≠ Fin.last _ ↔ (𝔗).Reached M (frP.run (𝐄 x, t)).2.2.1 col))
    (henc : Function.Injective enc)
    (hlabD : ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), ∀ col < M.blocks, ∀ a < dS, ∀ z, (𝔻ₘ x) z →
      trProgram.run (𝐄 x, t) = true → dir t col z ≠ Fin.last _ → (𝕃𝔸𝔹 x) (ℓP.run (𝐄 x, (t, (col, a)))) z = enc (dir t col z))
    (hpresD : ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), ∀ col < M.blocks, trProgram.run (𝐄 x, t) = true →
      PreservesRelation op (fun z => (𝔻ₘ x) z ∧ dir t col z ≠ Fin.last _))
    (hcongD : ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), ∀ col < M.blocks, trProgram.run (𝐄 x, t) = true →
      LabelCongruence op (fun z => (𝔻ₘ x) z ∧ dir t col z ≠ Fin.last _) (dir t col)) :
    PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
      ((𝔽𝕀𝔹 x).length + ((𝐩₀.run (𝐄 x)).length + ((𝐩₁.run (𝐄 x)).length + (𝐩₂.run (𝐄 x)).length)))
      (𝐩₃.run (𝐄 x)) := by
  have hpre : 𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x) =
      (𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ 𝐩₁.run (𝐄 x))) ++
        (𝐩₂.run (𝐄 x) ++ (𝐩₃.run (𝐄 x) ++ (𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))) := by
    rw [restListProgram_run_six]
    simp only [List.append_assoc]
  have hb₁ : 𝐛₁.run (𝐄 x) = (𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ 𝐩₁.run (𝐄 x))).length := by
    rw [restBaseProgram_run_two, pairEnv_first_run, ← length_fibreDefs_labels]
    simp only [List.length_append]
  rw [hpre]
  refine preFacts_okSegP (liftBits (Equiv.Perm (ClassVariant D DL DR C))) enc toksP tagP M.blocks dS
    (jBP toksP tagP M.blocks dS 𝐛₁) ℓP frP okvProgram op (𝔻ₘ x) (𝕃𝔸𝔹 x) (fun t col z => dirTr trProgram (𝐄 x) dir t col z) (𝐄 x)
    _ _ ?_ henc ?_ ?_ ?_ ?_
  · intro t ht col hc a ha
    have h := stripSupFr_jB_lt (r := r₀) (liftBits (Equiv.Perm (ClassVariant D DL DR C))) 𝔗 M toksP tagP dS frP trProgram
      𝐛₁ (𝐄 x) t ht col hc a ha
    rw [hb₁] at h
    simp only [routeFIp₂, List.length_append] at h ⊢
    omega
  · intro t ht col hc a ha z hz hne
    exact dirTr_lab (trProgram := trProgram) (lab := 𝕃𝔸𝔹 x) (𝐄 x) dir enc _ t col z
      (fun htr hne' => hlabD t ht col hc a ha z hz htr hne') hne
  · intro t ht col hc a ha z
    exact stripSupFr_hsupp (r := r₀) (liftBits (Equiv.Perm (ClassVariant D DL DR C))) 𝔗 M toksP tagP dS frP trProgram (𝔻ₘ x)
      (𝕃𝔸𝔹 x) 𝐛₁ (𝐄 x) _ _ hb₁ dir (hdir) t ht col hc a ha z
  · intro t ht col hc
    exact dirTr_pres (trProgram := trProgram) (dom := 𝔻ₘ x) (op := op) (𝐄 x) dir t col (hpresD t ht col hc)
  · intro t ht col hc
    exact dirTr_cong (trProgram := trProgram) (dom := 𝔻ₘ x) (op := op) (𝐄 x) dir t col (hcongD t ht col hc)

/-! ### The tables of the input terms -/

variable (rangeTP : Program (Input D) (List ℕ) (InputBits D) (listBitEncoding NB))
  (wordP : Program (Input D × ℕ) Bool (prodBitEncoding (InputBits D) NB) BB)
  (termPbProgram : Program (Input D × ℕ) (Equiv.Perm (ClassVariant D DL DR C) ×
      List (PreAtom (routeTDatum X) (Equiv.Perm (ClassVariant D DL DR C))) ×
      List (PreAtom (routeTDatum X) (Equiv.Perm (ClassVariant D DL DR C))))
    (prodBitEncoding (InputBits D) NB)
    (prodBitEncoding (liftBits (Equiv.Perm (ClassVariant D DL DR C)))
      (prodBitEncoding (listBitEncoding (preAtomBits (routeTDatum X) (Equiv.Perm (ClassVariant D DL DR C))))
        (listBitEncoding (preAtomBits (routeTDatum X) (Equiv.Perm (ClassVariant D DL DR C)))))))
  (okT : Equiv.Perm (ClassVariant D DL DR C) → Fin M.blocks → Bool) (gsL : List 𝔊)

include e₀w psw hEw in
/-- **The tables of the input terms have the facts of the fold after the word tables of the route**
(Lemmas 12.4, 12.5 and 14.36; `termDefs_preFacts`): their place is after the fibres of the readings
and the word tables of the typed program,
whatever follows, under the shape of the entries (`hshape`), the relations of the fold at their keys (`hrel`, from
`termDefs_rel` at the laws of the terms of the route) and the preserved tables of the entries (`hpres`, from
`routeTermTabs_preserved`). -/
theorem routeFI_td (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1 ≤ b)
    (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length) (x : Input D)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i)
    (Wt : ℕ → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → SelWord (routeTDatum X)) (lineN : ℕ → Prop)
    (hshape : TermShape (labelsRds 𝔚 Kd.segment 𝔽𝟑 x) (𝐄𝐒 x)
      (typedDecoProgram 𝔗 (𝐗).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
        (PP.run x)).length)
    (rest : FoldDefs r₀)
    (hrel : ∀ u < (𝐄𝐒 x).length, ∀ c K,
      FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (𝐰𝐭.run x ++
          (𝐭𝐝𝐏.run x ++ rest)))
        (termIdx (routeWordClasses X M hML hcol hrow) ((𝔽𝕀𝔹 x).length + (𝐰𝐭.run x).length) u c K) =
      termTab (routeWordClasses X M hML hcol hrow) okT (𝐄𝐒 x) (𝔻ₘ x) Wt lineN u c K)
    (hpres : ∀ u < (𝐄𝐒 x).length, ∀ c K, okT (termEntry (𝐄𝐒 x) u).2.1 c = true → TermLine (𝐄𝐒 x) lineN u →
      PreservesRelation op fun z => (𝔻ₘ x) z ∧
        (M.leftOf (Wt u z) c).bind ((routeWordClasses X M hML hcol hrow).classOf (termEntry (𝐄𝐒 x) u).2.2) =
          some K) :
    PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (𝐰𝐭.run x ++
        (𝐭𝐝𝐏.run x ++ rest)))
      ((𝔽𝕀𝔹 x).length + (𝐰𝐭.run x).length)
      (𝐭𝐝𝐏.run x) := by
  have hB : (restBaseProgram (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑) [𝐰𝐭] 1).run x = (𝔽𝕀𝔹 x).length + (𝐰𝐭.run x).length := by
    rw [restBaseProgram_run, ← length_fibreDefs_labels]
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]
  have hwt : 𝐰𝐭.run x = 𝔇 x :=
    routeWordTabDefsP_run X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS
      hrG dfl e₀w psw hEw Kd.segment 𝔽𝟑 hst hcutsP hb x hLN hSF
  have hes : (𝐞𝐬𝐏).run x = 𝐄𝐒 x :=
    termEntriesProgram_run rangeTP wordP termPbProgram _ hr x
  have e : (𝐭𝐝𝐏).run x = termDefs (routeWordClasses X M hML hcol hrow)
      (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊)
      ((labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑).run x) ((𝔽𝕀𝔹 x).length + (𝐰𝐭.run x).length) okT
      (labelsRds 𝔚 Kd.segment 𝔽𝟑 x) gsL (slotCodeOf hrS) (pairCodeOf hrG) (𝐄𝐒 x) := by
    rw [termDefsProgram_run, hes, hB, labelsRdsProgram_run]
  rw [e] at hrel ⊢
  rw [← List.append_assoc]
  refine termDefs_preFacts (VC := routeWordClasses X M hML hcol hrow)
    (eH := Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (eG := Fintype.equivFin 𝔊)
    (L0 := (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑).run x) (B := (𝔽𝕀𝔹 x).length + (𝐰𝐭.run x).length) (ok := okT)
    (rds := labelsRds 𝔚 Kd.segment 𝔽𝟑 x) (gs := gsL) (slotVal := slotCodeOf hrS) (pairVal := pairCodeOf hrG)
    (es := 𝐄𝐒 x) (nP := (typedDecoProgram 𝔗 (𝐗).letterOf
      (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) (PP.run x)).length)
    (D := 𝔻ₘ x) (W := Wt) (lab := 𝕃𝔸𝔹 x) (lineN := lineN)
    (Nat.le_add_right _ _) ?_ hshape ?_ (by rw [List.append_assoc]; exact hrel) hpres
  · rw [hwt, ← length_fibreDefs_labels]
    simp only [routeWordTabsDefs, wordTabsDefs, length_tabDefs]
    exact le_refl _
  · exact exists_getElem_append_mid (𝔽𝕀𝔹 x ++ 𝐰𝐭.run x) _ rest (List.length_append ..)

set_option maxHeartbeats 4000000 in
/-- **The word tables of the island cores have the facts of the fold at their place** after the word tables of the
route and the three parts after them (`routeCoreWt_preFacts` at the environment of the context; the hypothesis `hcw`
of `routeFI_part₄`): the relations of the word tables of the route are preserved (`routeWordTabs_rel_preserved`). -/
theorem routeFI_hcw (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1 ≤ b)
    (x : Input D)
    (hDm : ∀ x, PreservesRelation op (Dm x))
    (hpvΓ : ∀ z h, (𝔻ₘ x) z → routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z h ∈ routeWordGroup X M st e₀w psw hEw x)
    (Hc : TypedCouponsOf (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X)))
    (hmal : SymPlGH.IsMalTsev op)
    (hop' : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hΓc : ∀ g ∈ routeWordGroup X M st e₀w psw hEw x, hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) g,
      pairList (routeSlotTwistR X) (le_refl _) g, pairList (routeSlotTwistR X) (le_refl _) g,
      pairList (routeSlotTwistR X) (le_refl _) g))
    (hword : ∀ h (z₁ z₂ z₃ : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), (𝔻ₘ x) z₁ → (𝔻ₘ x) z₂ → (𝔻ₘ x) z₃ →
      hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₁ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₂ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₃ h),
        pairList (routeSlotTwistR X) (le_refl _)
          (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x (fun i => op (z₁ i) (z₂ i) (z₃ i)) h)))
    (hstart : StartsCombine (le_refl _) op (𝔻ₘ x) (routeWordStarts X 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup hpos₀ x)
      fun lab => (routeTDatum X).letterSort ((𝔗).lo (routeWordLabelStarts X st mk PP x lab).1
        (routeWordLabelStarts X st mk PP x lab).2))
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i)
    (hm : ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x), a.2.2.2 ≤ (descsP.run (𝐄 x)).length)
    (hjb : ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x), a.2.2.1.1 < (PP.run x).length)
    (hbF : ∀ i (hi : i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length),
      ∀ k < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i].2.2.2, ∀ j < cnt,
        coreWtBF 𝔚 Kd x (𝔰 x) false ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i] k + j <
            𝐛₄.run (𝐄 x) ∧
          coreWtBF 𝔚 Kd x (𝔰 x) true ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i] k + j <
            𝐛₄.run (𝐄 x))
    (hclEq : ∀ i (hi : i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length),
      ∀ k < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i].2.2.2,
        PreservesRelation op (FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x)
          (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
          (𝐛₄.run (𝐄 x) + i * coreWtWidth (descsP.run (𝐄 x)).length (M.blocks * (routeWordClasses X M hML hcol
            hrow).classes) +
            k)))
    (hu : PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
      (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length) (𝐩₄ᵤ.run (𝐄 x))) :
    PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x))) (𝐛₄.run (𝐄 x))
      (𝐩₄.run (𝐄 x)) := by
  have hp₄ : 𝐩₄.run (𝐄 x) = 𝐩₄w.run (𝐄 x) ++ 𝐩₄ᵤ.run (𝐄 x) := EvenProg.appP_run _ _ _
  have hL : 𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)) =
      𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄w.run (𝐄 x) ++ (𝐩₄ᵤ.run (𝐄 x) ++ 𝐩₅.run (𝐄 x))) := by
    rw [hp₄]
    simp only [List.append_assoc]
  rw [hL] at hclEq hu ⊢
  rw [hp₄]
  refine PreFacts.append ?_ hu
  have hw : 𝐩₀.run (𝐄 x) = 𝔇 x := by
    rw [Program.comp_run, pairEnvProgram_run, projectFirst_run]
    exact routeWordTabDefsP_run X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP
      hrS hrG dfl e₀w psw hEw Kd.segment 𝔽𝟑 hst hcutsP hb x hLN hSF
  have hb₄ : 𝐛₄.run (𝐄 x) = (𝔽𝕀𝔹 x).length + (𝔇 x).length + (𝐒𝐝 x).length := by
    rw [restBaseProgram_run_four, pairEnv_first_run, ← length_fibreDefs_labels, hw]
    simp only [List.length_append, Nat.add_assoc]
  exact routeCoreWt_preFacts X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG
    dfl e₀w psw hEw Kd.segment 𝔽𝟑 (fun x => 𝔻ₘ x) (projectFirst (InputBits D) 𝔈𝔅) coresP sitesP descsP eΞ ξS readLP
    offAtP yoffP farP dualP Kd 𝐛₄ cnt x (𝐄 x) (by rw [pairEnvProgram_run, projectFirst_run]) (𝐒𝐝 x)
    (𝐩₄ᵤ.run (𝐄 x) ++ 𝐩₅.run (𝐄 x))
    (hDm x) hm hb₄ hjb hbF hclEq
    (routeWordTabs_rel_preserved X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS
      hrG dfl e₀w psw hEw Kd.segment 𝔽𝟑 (fun x => 𝔻ₘ x) hst hcutsP hb x hpvΓ Hc hop hmal hop'
      (hDm x) hΓc hword hstart _)

/-- **The fifth part, the word tables of the island cores, has the facts of the fold at its start**: it follows the
word tables of the route and the three parts after them, where it has the facts of the fold of
`routeCoreWt_preFacts` (`hcw`, at the keys, the first fibres of the readings of the letters, the agreements of the
letters and the preserved word tables of the route). -/
theorem routeFI_part₄ (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1 ≤ b)
    (x : Input D)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i)
    (hcw : PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x))) (𝐛₄.run (𝐄 x))
      (𝐩₄.run (𝐄 x))) :
    PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
      ((𝔽𝕀𝔹 x).length + ((𝐩₀.run (𝐄 x)).length + ((𝐩₁.run (𝐄 x)).length + ((𝐩₂.run (𝐄 x)).length +
        (𝐩₃.run (𝐄 x)).length)))) (𝐩₄.run (𝐄 x)) := by
  have hw : 𝐩₀.run (𝐄 x) = 𝔇 x := by
    rw [Program.comp_run, pairEnvProgram_run, projectFirst_run]
    exact routeWordTabDefsP_run X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP
      hrS hrG dfl e₀w psw hEw Kd.segment 𝔽𝟑 hst hcutsP hb x hLN hSF
  have hb₄ : 𝐛₄.run (𝐄 x) = (𝔽𝕀𝔹 x).length + ((𝐩₀.run (𝐄 x)).length + ((𝐩₁.run (𝐄 x)).length +
      ((𝐩₂.run (𝐄 x)).length + (𝐩₃.run (𝐄 x)).length))) := by
    rw [restBaseProgram_run_four, pairEnv_first_run, ← length_fibreDefs_labels]
  have hl : 𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x) = 𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)) := by
    rw [restListProgram_run_six, hw]
    simp only [List.append_assoc]
  rw [hl, ← hb₄]
  exact hcw

/-- **The segments of the island cores follow the fibres of the readings and the five parts** (the placement of
`coreSegs` in the definitions before the nodes): the definitions are `A ++ coreSegs`, the length of `A` being the start
`𝐛₅` read by the program of the segments. -/
theorem routeFI_coreSplit (x : Input D) :
    𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x) = (𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++
      (𝐩₃.run (𝐄 x) ++ 𝐩₄.run (𝐄 x)))))) ++ 𝐩₅.run (𝐄 x) ∧
    𝐛₅.run (𝐄 x) = (𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++
      (𝐩₃.run (𝐄 x) ++ 𝐩₄.run (𝐄 x)))))).length := by
  refine ⟨?_, ?_⟩
  · rw [restListProgram_run_six]
    simp only [List.append_assoc]
  · rw [restBaseProgram_run_five, pairEnv_first_run, ← length_fibreDefs_labels]
    simp only [List.length_append]

/-- **The sixth part, the segments of the island cores, has the facts of the fold at its start** when it has them
after the fibres of the readings and the five parts (`hcs`, the facts of the segments of the cores at their place). -/
theorem routeFI_part₅ (x : Input D)
    (hcs : PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) ((𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++
      (𝐩₃.run (𝐄 x) ++ 𝐩₄.run (𝐄 x)))))) ++ 𝐩₅.run (𝐄 x)) (𝐛₅.run (𝐄 x)) (𝐩₅.run (𝐄 x))) :
    PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
      ((𝔽𝕀𝔹 x).length + ((𝐩₀.run (𝐄 x)).length + ((𝐩₁.run (𝐄 x)).length + ((𝐩₂.run (𝐄 x)).length +
        ((𝐩₃.run (𝐄 x)).length + (𝐩₄.run (𝐄 x)).length))))) (𝐩₅.run (𝐄 x)) := by
  have h₁ : 𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x) = (𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++
      (𝐩₃.run (𝐄 x) ++ 𝐩₄.run (𝐄 x)))))) ++ 𝐩₅.run (𝐄 x) := by
    rw [restListProgram_run_six]
    simp only [List.append_assoc]
  have h₂ : 𝐛₅.run (𝐄 x) = (𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++
      (𝐩₃.run (𝐄 x) ++ 𝐩₄.run (𝐄 x)))))).length := by
    rw [restBaseProgram_run_five, pairEnv_first_run, ← length_fibreDefs_labels]
    simp only [List.length_append]
  rw [h₁]
  rw [h₂] at hcs
  simpa only [List.length_append] using hcs

/-! ### The facts of the fold at the parts -/

/-- **The six parts of the further definitions have the facts of the fold at their starts**
(Lemmas 12.4, 12.5 and 14.36;
the hypothesis `hparts` of the inputs of the fold, by `preFacts_parts_six`). -/
theorem routeFI_hparts (x : Input D)
    (h₀ : PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x)) (𝔽𝕀𝔹 x).length (𝐩₀.run (𝐄 x)))
    (h₁ : PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
      ((𝔽𝕀𝔹 x).length + (𝐩₀.run (𝐄 x)).length) (𝐩₁.run (𝐄 x)))
    (h₂ : PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
      ((𝔽𝕀𝔹 x).length + ((𝐩₀.run (𝐄 x)).length + (𝐩₁.run (𝐄 x)).length)) (𝐩₂.run (𝐄 x)))
    (h₃ : PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
      ((𝔽𝕀𝔹 x).length + ((𝐩₀.run (𝐄 x)).length + ((𝐩₁.run (𝐄 x)).length + (𝐩₂.run (𝐄 x)).length)))
      (𝐩₃.run (𝐄 x)))
    (h₄ : PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
      ((𝔽𝕀𝔹 x).length + ((𝐩₀.run (𝐄 x)).length + ((𝐩₁.run (𝐄 x)).length + ((𝐩₂.run (𝐄 x)).length +
        (𝐩₃.run (𝐄 x)).length)))) (𝐩₄.run (𝐄 x)))
    (h₅ : PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
      ((𝔽𝕀𝔹 x).length + ((𝐩₀.run (𝐄 x)).length + ((𝐩₁.run (𝐄 x)).length + ((𝐩₂.run (𝐄 x)).length +
        ((𝐩₃.run (𝐄 x)).length + (𝐩₄.run (𝐄 x)).length))))) (𝐩₅.run (𝐄 x))) :
    ∀ k (hk : k < 𝐏𝐒.length), PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
      ((𝔽𝕀𝔹 x).length + ((𝐏𝐒.take k).map fun p => p.run (𝐄 x)).flatten.length) (𝐏𝐒[k].run (𝐄 x)) :=
  preFacts_parts_six (𝔽𝕀𝔹 x) 𝐩₀ 𝐩₁ 𝐩₂ 𝐩₃ 𝐩₄ 𝐩₅ (𝐄 x) h₀ h₁ h₂ h₃ h₄ h₅

end Route

end SymPlGH.Record.Direct
