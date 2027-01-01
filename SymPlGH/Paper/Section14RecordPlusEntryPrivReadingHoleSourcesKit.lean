module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingHoleSources
public import SymPlGH.Paper.Section14RecordPlusEntryPrivSiteSourcesSpec
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksRoute
public import SymPlGH.Paper.Section14RecordZstarGateAddedRoute
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxStripPremHoleSites
public import SymPlGH.Paper.Section14RecordZstarGateDecoders

/-!
# The added private variables of the evaluation expression at their holes (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

At the closed record at the end of the run of Lemma 14.23, along a context `Kc` of `D⁺` and its evaluation expression
whose holes are sites of the record, every added private variable `j` of the sites of the comparison lies in a hole
of `Kc` (`srcCover_ctx`), and there it is (`kit_added_hole`):

* at a fixed tensor with its legs, the variable of the selection at an identity leg `jl` of its target; the leg of
  rank `addedRank j` read backwards is that leg (`siteA_fixed_plusWith_spec`, `bwdLegLetter_of_rank`), and the
  letter of the selection at `jl` is a letter of `j` in the second filling;
* at a detached tree, a read of the decoder `m` of its island core at a position `q` with no source in the listed
  readout `m` (`islandSites`).

At every hole the added variable is kept, in the comparison with readers on the added legs, from the variable of a
reader at a leaf of the hole, and the leg of rank `addedRank j` read backwards is the leg at that leaf
(`kit_added_reader`, `addedReach_vars`); together, the ends of the added variables (`kit_added_ends`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Lists

/-- **An entry of a list built position by position** from a list numbered from `k`, when the length of the piece of
an element does not depend on its number: the entry lies in the piece of one element, after the pieces of the
elements before it. -/
theorem getElem?_flatMap_zipIdx {α β : Type} (F : α → ℕ → List β) (G : α → ℕ) (hF : ∀ a n, (F a n).length = G a) :
    ∀ (l : List α) (k p : ℕ) (x : β), ((l.zipIdx k).flatMap fun a => F a.1 a.2)[p]? = some x →
      ∃ (n : ℕ) (a : α) (q : ℕ), l[n]? = some a ∧ p = ((l.take n).map G).sum + q ∧ (F a (k + n))[q]? = some x
  | [], _, _, _, h => by simp at h
  | a :: l, k, p, x, h => by
      simp only [List.zipIdx_cons, List.flatMap_cons] at h
      by_cases hp : p < (F a k).length
      · rw [List.getElem?_append_left hp] at h
        exact ⟨0, a, p, rfl, by simp, by simpa using h⟩
      · rw [List.getElem?_append_right (by omega)] at h
        obtain ⟨n, b, q, h1, h2, h3⟩ := getElem?_flatMap_zipIdx F G hF l (k + 1) _ x h
        refine ⟨n + 1, b, q, by simpa using h1, ?_, by rw [show k + (n + 1) = k + 1 + n by omega]; exact h3⟩
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        rw [← hF a k]
        omega

theorem bankSrc_some {n : ℕ} {S : CouponSignature n} (fc : Fin S.coupons → Bool) :
    ∀ (U : List (WrapUnit S)) (o : Option ℕ), o ∈ bankSrc fc U → o ≠ none
  | [], _, h => by simp [bankSrc] at h
  | u :: _, o, h => by
      simp only [bankSrc] at h
      split_ifs at h
      · simp only [List.mem_map] at h
        obtain ⟨_, _, rfl⟩ := h
        simp
      · simp at h

/-- **An added position of the island sites with the bank start** is a read of a decoder `m` of the island core at
a position `q` without a source in the listed readout `m`, after the bank start and the decoders before `m`. -/
theorem islandSitesB_none {n : ℕ} {S : CouponSignature n} {d : ℕ} (fc : Fin S.coupons → Bool) (c₁ : Fin d)
    (c c' : CExpr S) (p : ℕ) (h : (islandSitesB fc c₁ c c').1[p]? = some none) :
    ∃ (m : ℕ) (du : Fin S.coupons × ℕ) (q : ℕ), (decoderUnits c')[m]? = some du ∧ q < 1 + du.2 ∧
      (decoderSrc (readoutUnits fc 0 (wrapUnits c))[m]? du.2)[q]? = some none ∧
      p = (bankSrc fc (wrapUnits c)).length + (((decoderUnits c').take m).map fun du => 1 + du.2).sum + q := by
  simp only [islandSitesB] at h
  by_cases hp : p < (bankSrc fc (wrapUnits c)).length
  · rw [List.getElem?_append_left hp] at h
    exact absurd rfl (bankSrc_some fc _ none (List.mem_of_getElem? h))
  rw [List.getElem?_append_right (by omega)] at h
  simp only [islandSites] at h
  obtain ⟨m, du, q, h1, h2, h3⟩ := getElem?_flatMap_zipIdx
    (fun (du : Fin S.coupons × ℕ) (m : ℕ) => decoderSrc (readoutUnits fc 0 (wrapUnits c))[m]? du.2)
    (fun du => 1 + du.2) (fun du m => length_decoderSrc _ _) (decoderUnits c') 0 _ none h
  rw [Nat.zero_add] at h3
  refine ⟨m, du, q, h1, ?_, h3, by omega⟩
  have := (List.getElem?_eq_some_iff.mp h3).1
  rwa [length_decoderSrc] at this

end Lists

section Legs

variable {P : PlusData} (Cat : PlusCatalogue P)

theorem legChain_congr {n : ℕ} {S : CouponSignature n} {lg lg' : ℕ → Letter → CExpr S} (c₀ : CExpr S) :
    ∀ (o : ℕ) (w : Word), (∀ o a, a ∈ w → lg o a = lg' o a) → legChain lg c₀ o w = legChain lg' c₀ o w
  | _, [], _ => rfl
  | o, a :: rest, h => by
      simp only [legChain]
      rw [h o a (by simp), legChain_congr c₀ (o + 1) rest (fun o' b hb => h o' b (by simp [hb]))]

theorem leafCount_legChain {n : ℕ} {S : CouponSignature n} (lg : ℕ → Letter → CExpr S) (c₀ : CExpr S)
    (hlg : ∀ o a, leafCount (lg o a) = 1) (hc : leafCount c₀ = 1) :
    ∀ (o : ℕ) (w : Word), leafCount (legChain lg c₀ o w) = w.length + 1
  | _, [] => by simpa [legChain] using hc
  | o, a :: rest => by
      simp only [legChain, leafCount, hlg, leafCount_legChain lg c₀ hlg hc (o + 1) rest, List.length_cons]
      omega

/-- The standard legs at the letters of the catalogue, a reader elsewhere. -/
def stdLegL (ws : WordProgram) (sel starts : ℕ → ℕ → ℕ → Bool) (i j : ℕ) (o : ℕ) (a : Letter) :
    CExpr P.R.signature :=
  if a ∈ Cat.letters then Cat.stdLegS ws sel starts i j o a else .read (P.X.letterOf a)

theorem legShape_stdLegL (ws : WordProgram) (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    LegShape P.X (Cat.plusProgram ws) (stdLegL Cat ws sel starts i j o a) a := by
  unfold stdLegL
  split_ifs with ha
  · unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
    split_ifs
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨_, rfl, by simp [portWordAt, Cat.word_leafAddr ws a ha]⟩
  · exact Or.inl (Or.inr rfl)

theorem leafCount_stdLegS (ws : WordProgram) (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    leafCount (Cat.stdLegS ws sel starts i j o a) = 1 := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split_ifs <;> rfl

end Legs

section Reach

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t : List (Fin d)} {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}

/-- **The pairs reached from the roots, read with readers on the added legs, with their readers** (`addedReach`):
besides, every reader of `cA₀` whose variable is a variable of the subterm `cA` is a reader of `cA`. -/
theorem addedReach_vars {Lt : ℕ → Prop}
    {special : CExpr R₀.signature → CExpr R₀.signature → List (Option ℕ) × List (Option (Fin d))}
    (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → Lt l) {c₀ c₀' : CExpr R₀.signature} {ρ₀ : H}
    {σ₀ : TSel R₀.readerCount} (h₀ : VarsInv X ws Lt special y y' c₀ c₀' 0 0)
    {cA₀ : CExpr R₀.signature} (hLU : LegRel LegUp c₀ cA₀)
    (hA₀ : LenGood X ws (SpecL Lt) special cA₀ c₀') (hEA₀ : ∃ E ps, CExpr.expandVars X ws cA₀ = some (E, ps))
    {c c' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
      c c' vb vb' tb tb' ob ob' lo lo' ρ σ) :
    ∃ (cA : CExpr R₀.signature) (vbA : ℕ), LegRel LegUp c cA ∧ LenGood X ws (SpecL Lt) special cA c' ∧
      (∃ E ps, CExpr.expandVars X ws cA = some (E, ps)) ∧
      SrcIn (pairSites X ws (SpecL Lt) special cA₀ c₀').1 (pairSites X ws (SpecL Lt) special cA c').1 vbA vb' ∧
      (∀ e ∈ varLetters cA vbA lo, e ∈ varLetters cA₀ 0 0) ∧
      ∀ (x : ℕ × ℕ) (v : ℕ), (x, v) ∈ varLetters cA₀ 0 0 → vbA ≤ v → v < vbA + nVars cA →
        (x, v) ∈ varLetters cA vbA lo := by
  induction h with
  | root => exact ⟨cA₀, 0, hLU, hA₀, hEA₀, fun j o hj => by simpa using hj, fun e he => he, fun x v h _ _ => h⟩
  | compL hp hf _ ih =>
      obtain ⟨cA, vbA, hl, hg, hE, hs, hv, hw⟩ := ih
      obtain ⟨fA, gA, rfl, hlf, -⟩ := legUp_comp_inv hl
      obtain ⟨-, -, hT, -⟩ := varsInv_reach hSiteT h₀ hp
      obtain ⟨⟨g1, e1⟩, -, s1, -⟩ := srcA_comp (tableL_of_sited hSiteT hf hT.1) hg hE hs
      refine ⟨fA, vbA, hlf, g1, e1, s1, fun e he => hv e (by simp only [varLetters, List.mem_append]; exact Or.inl he),
        fun x v hx h1 h2 => ?_⟩
      have hn := nVars_comp_sites fA gA
      have := hw x v hx h1 (by omega)
      simp only [varLetters, List.mem_append] at this
      rcases this with h | h
      · exact h
      · have := varLetters_bounds _ _ _ _ _ h; omega
  | compR hp hf _ ih =>
      obtain ⟨cA, vbA, hl, hg, hE, hs, hv, hw⟩ := ih
      obtain ⟨fA, gA, rfl, hlf, hlg⟩ := legUp_comp_inv hl
      obtain ⟨-, -, hT, -⟩ := varsInv_reach hSiteT h₀ hp
      obtain ⟨-, ⟨g2, e2⟩, -, s2⟩ := srcA_comp (tableL_of_sited hSiteT hf hT.1) hg hE hs
      refine ⟨gA, vbA + nVars fA, hlg, g2, e2, s2, fun e he => hv e ?_, fun x v hx h1 h2 => ?_⟩
      · simp only [varLetters, List.mem_append]
        right
        rw [leafCount_legUp hlf]
        exact he
      · have hn := nVars_comp_sites fA gA
        have := hw x v hx (by omega) (by omega)
        simp only [varLetters, List.mem_append] at this
        rcases this with h | h
        · have := varLetters_bounds _ _ _ _ _ h; omega
        · rw [leafCount_legUp hlf] at h; exact h
  | tensorL _ _ _ ih =>
      obtain ⟨cA, vbA, hl, hg, hE, hs, hv, hw⟩ := ih
      obtain ⟨fA, gA, rfl, hlf, -⟩ := legUp_tensor_inv hl
      obtain ⟨⟨g1, e1⟩, -, s1, -⟩ := srcA_tensor hg hE hs
      refine ⟨fA, vbA, hlf, g1, e1, s1, fun e he => hv e (by simp only [varLetters, List.mem_append]; exact Or.inl he),
        fun x v hx h1 h2 => ?_⟩
      have hn := nVars_tensor_sites fA gA
      have := hw x v hx h1 (by omega)
      simp only [varLetters, List.mem_append] at this
      rcases this with h | h
      · exact h
      · have := varLetters_bounds _ _ _ _ _ h; omega
  | tensorR _ _ _ ih =>
      obtain ⟨cA, vbA, hl, hg, hE, hs, hv, hw⟩ := ih
      obtain ⟨fA, gA, rfl, hlf, hlg⟩ := legUp_tensor_inv hl
      obtain ⟨-, ⟨g2, e2⟩, -, s2⟩ := srcA_tensor hg hE hs
      refine ⟨gA, vbA + nVars fA, hlg, g2, e2, s2, fun e he => hv e ?_, fun x v hx h1 h2 => ?_⟩
      · simp only [varLetters, List.mem_append]
        right
        rw [leafCount_legUp hlf]
        exact he
      · have hn := nVars_tensor_sites fA gA
        have := hw x v hx (by omega) (by omega)
        simp only [varLetters, List.mem_append] at this
        rcases this with h | h
        · have := varLetters_bounds _ _ _ _ _ h; omega
        · rw [leafCount_legUp hlf] at h; exact h

end Reach

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => concExtra X
set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐊" => recordKit X r'
set_option hygiene false in
local notation "𝐒𝐭" => Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r
set_option hygiene false in
local notation "𝐟𝐜" => kitForced X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐢𝐬𝐥" => islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
  ((plusDataKit X (routeBlocks X) (routeBanks X)).code
    (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms))
set_option hygiene false in
local notation "𝐋𝐭" => (fun l : ℕ => l = plusTrLabel X (routeTyping X))
set_option hygiene false in
local notation "𝐥𝐠" => (plusCatalogue X (routeBlocks X) (routeBanks X)).stdLegS r.program
  (Record.fwdOut (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r)
  (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r)
set_option hygiene false in
local notation "𝐬𝐫𝐜" => (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X
  (Record.tws (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r)
  (fun l : ℕ => l = plusTrLabel X (routeTyping X)) (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
    ((plusDataKit X (routeBlocks X) (routeBanks X)).code
      (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms))) Kc.fillL Kc.fillR).1
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))

/-- **An added private variable at a fixed tensor**: the hole `e`, `e'` is the fixed tensor `k` of the node `i` with
its legs between the words `U`, `V` and its evaluation, `j` is the variable of the selection at the identity leg `jl`
of its target, the leg of rank `addedRank src j` read backwards is the leaf of that leg, and the letter of the
selection at `jl` is a letter of `j` in the second filling. -/
def FixedAddedAt (r' : ℕ) (r : Record) (Kc : SiteCtx (𝐐).R.signature) (j : ℕ) (e e' : CExpr (𝐐).R.signature)
    (vbE' oE oE' : ℕ) : Prop :=
  ∃ (i t : ℕ) (s g : List ℕ) (k : Fin (𝐐).R.signature.coupons) (jl : ℕ),
    (r.exprs.getD i (.cup 0) = .fixed t s g ∨ r.exprs.getD i (.cup 0) = .fixedMap t s g) ∧
    (𝐂).fixed t (legWord r.program s) (legWord r.program g) = some k ∧
    e = (𝐂).wrapOcc r.program ((𝐥𝐠) i 0) k ((𝐂).flatW (legWord r.program s)) ((𝐂).flatW (legWord r.program g)) ∧
    e' = .comp ((𝐂).readsAt r.program ((𝐥𝐠) i 0) 0 ((𝐂).flatW (legWord r.program s)))
      (.comp (.occ k) (.select (((𝐂).flatW (legWord r.program g)).map (𝐐).X.letterOf))) ∧
    jl < ((𝐂).flatW (legWord r.program g)).length ∧
    (∃ p, (𝐥𝐠) i 0 (((𝐂).flatW (legWord r.program s)).length + jl)
      (((𝐂).flatW (legWord r.program g)).getD jl (0, false)) = .identity p) ∧
    j = vbE' + nVars ((𝐂).readsAt r.program ((𝐥𝐠) i 0) 0 ((𝐂).flatW (legWord r.program s))) + 1 + jl ∧
    addedRank (𝐬𝐫𝐜) j < (Record.bwdLegs (𝐂) (𝐊) r).length ∧
    Record.bwdLegLetter (𝐂) (𝐊) r (addedRank (𝐬𝐫𝐜) j) =
      (oE + (((𝐂).flatW (legWord r.program s)).length + 1) + 1 + jl, 0) ∧
    ((oE' + (((𝐂).flatW (legWord r.program s)).length + 1) + 1, ((𝐂).flatW (legWord r.program g)).length + jl), j) ∈
      varLetters Kc.fillR 0 0

/-- **An added private variable at a detached tree**: the hole `e`, `e'` is the detached tree of the node `i` with
its expansion and its island core, and `j` is the read at the position `q` of the decoder `m` of the island core
(`q = 0` its occurrence, `q = 1 + o` its read `o`), after the bank start and the decoders before `m`, with no source
in the listed readout `m`. -/
def IslandAddedAt (r : Record) (j : ℕ) (e e' : CExpr (𝐐).R.signature) (vbE' : ℕ) : Prop :=
  ∃ (i : ℕ) (t : RTree) (w m : ℕ) (du : Fin (𝐐).R.signature.coupons × ℕ) (qq : ℕ),
    r.exprs.getD i (.cup 0) = .detached t w ∧ (∃ a b, e = .comp a b) ∧ (∃ a b, e' = .tensor a b) ∧
    (decoderUnits e')[m]? = some du ∧ qq < 1 + du.2 ∧
    (decoderSrc (readoutUnits (𝐟𝐜) 0 (wrapUnits e))[m]? du.2)[qq]? = some none ∧
    j = vbE' + ((bankSrc (𝐟𝐜) (wrapUnits e)).length + (((decoderUnits e').take m).map fun du => 1 + du.2).sum + qq)

/-- **Every added private variable lies at its hole** (Lemmas 14.46 and 14.47; Lemma
14.37): at the closed record at the end of the run at the record kit, along a context `Kc` of `D⁺` and its evaluation
expression whose holes are sites of the record, every added private variable `j` of the sites of the comparison lies
among the private variables of a hole of `Kc`, a fixed tensor at which `j` is the selection at an identity leg read
backwards at the leg of rank `addedRank j` (`FixedAddedAt`), or a detached tree at which `j` is a read of a decoder of
the island core without a source in its listed readout (`IslandAddedAt`). -/
theorem kit_added_hole (r' : ℕ) {r : Record} {root : ℕ} (hinv : RunInv (𝐊) r) (hp : PlusInv (𝐂) (𝐊) r)
    (hcl : r.IsClosed root) (Kc : SiteCtx (𝐐).R.signature)
    (hKL : Kc.fillL = (Record.plusWith (𝐂) (𝐒𝐭) (𝐊) r).2) (hKR : Kc.fillR = (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2)
    (hHO : Kc.HolesOK (Record.SpecSite (𝐂) (𝐥𝐠) (𝐊) (𝐄) r))
    (j : ℕ) (hj : (𝐬𝐫𝐜)[j]? = some none) (hjl : j < nVars Kc.fillR) :
    ∃ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm (𝐕)) (oE oE' : ℕ),
      CtxHole (concTL X) (𝐐).X (Record.tws (𝐂) (𝐊) r) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' ∧
      vbE' ≤ j ∧ j < vbE' + nVars e' ∧
      (FixedAddedAt X r' r Kc j e e' vbE' oE oE' ∨ IslandAddedAt X r j e e' vbE') := by
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂) (𝐊) hinv hp hcl
  have hpr := kit_plus_root X (𝐊) r (𝐒𝐭) hwt hcov hroot
  obtain ⟨⟨E, ps⟩, hE⟩ := Option.isSome_iff_exists.mp hpr.2
  have hSiteT : ∀ e e' l s t, Record.SpecSite (𝐂) (𝐥𝐠) (𝐊) (𝐄) r e e' → e' = .table l s t →
      l = plusTrLabel X (𝐑) := fun e e' l s t hS he =>
    specSite_not_table (𝐂) (𝐄) (𝐊) r (𝐥𝐠) (fun l : ℕ => l = plusTrLabel X (𝐑)) e e' l s t hS he
  have h₀ : VarsInv (𝐐).X (Record.tws (𝐂) (𝐊) r) (𝐋𝐭) (chainOrIsland (𝐢𝐬𝐥)) ([] : List (Fin (𝐐).labels))
      ([] : List (Fin (𝐐).labels)) Kc.fillL Kc.fillR 0 0 := by
    rw [hKL, hKR]
    exact ⟨lenGood_plusWith_outcome X r' hinv hp hcl, ⟨_, _, hE⟩, tablesIn_plusD_outcome X r' hinv hp hcl,
      fun j i _ => by simp⟩
  have hr₀ : PairReach (concTL X) (concReaders X) (textLabelCode (plusTDatum X (𝐑) (𝐱))) (plusAct X (𝐑) (𝐱))
      (fun _ _ _ s => s) (𝐐).X (𝐐).X (Record.tws (𝐂) (𝐊) r) (Record.tws (𝐂) (𝐊) r) (𝐜𝐮) (𝐜𝐮)
      (fun _ _ _ _ _ s => s) [] [] (Record.SpecSite (𝐂) (𝐥𝐠) (𝐊) (𝐄) r) Kc.fillL Kc.fillR 1 []
      Kc.fillL Kc.fillR 0 0 0 0 0 0 0 0 1 [] := .root
  rcases srcCover_ctx (special := chainOrIsland (𝐢𝐬𝐥)) hSiteT h₀ Kc hHO hr₀ j (Nat.zero_le _)
      (by rw [Nat.zero_add]; exact hjl) with ⟨i, hi⟩ | ⟨e, e', vbE, vbE', ρE, oE, oE', hH, h1, h2⟩
  · have := hi.symm.trans hj
    cases this
  refine ⟨e, e', vbE, vbE', ρE, oE, oE', hH, h1, h2, ?_⟩
  obtain ⟨tbE, tbE', obE, obE', σE, hrE⟩ := pairReach_ctxHole hH hHO hr₀
  have hVE := varsInv_reach hSiteT h₀ hrE
  have hSE := srcIn_reach (special := chainOrIsland (𝐢𝐬𝐥)) hSiteT h₀ hrE
  have hnone : (pairSites (𝐐).X (Record.tws (𝐂) (𝐊) r) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥)) Kc.fillL
      Kc.fillR).1[vbE' + (j - vbE')]? = some none := by
    rw [show vbE' + (j - vbE') = j by omega]; exact hj
  obtain ⟨hgE, ⟨Ee, pe, hEe⟩, -, -⟩ := id hVE
  obtain ⟨-, l2, -⟩ := pairSites_ok _ _ hgE hEe
  have hloc : ∀ o, (pairSites (𝐐).X (Record.tws (𝐂) (𝐊) r) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥)) e e').1[j - vbE']? =
      some o → o = none := by
    intro o ho
    have := (hSE (j - vbE') o ho).symm.trans hnone
    cases o with
    | none => rfl
    | some _ => simp at this
  obtain ⟨ii, hspec, hnp, hev⟩ := hH.site hHO
  unfold Record.specNode at hspec
  suffices hfix : ∀ (t : ℕ) (s g : List ℕ) (k : Fin (𝐐).R.signature.coupons),
      (r.exprs.getD ii (.cup 0) = .fixed t s g ∨ r.exprs.getD ii (.cup 0) = .fixedMap t s g) →
      (𝐂).fixed t (legWord r.program s) (legWord r.program g) = some k →
      e = (𝐂).wrapOcc r.program ((𝐥𝐠) ii 0) k ((𝐂).flatW (legWord r.program s)) ((𝐂).flatW (legWord r.program g)) →
      e' = .comp ((𝐂).readsAt r.program ((𝐥𝐠) ii 0) 0 ((𝐂).flatW (legWord r.program s)))
        (.comp (.occ k) (.select (((𝐂).flatW (legWord r.program g)).map (𝐐).X.letterOf))) →
      FixedAddedAt X r' r Kc j e e' vbE' oE oE' by
    cases hx : r.exprs.getD ii (.cup 0) with
    | detached t w =>
        rw [hx] at hnp hev
        right
        obtain ⟨a, b, rfl⟩ := nodePlus_detached_comp (𝐂) (𝐊) r.program _ _ _ hnp
        obtain ⟨c, c', rfl⟩ := evalIsland_tensor (𝐂) (𝐄) (𝐊) _ r hev
        have hps := pairSites_comp_tensor (𝐐).X (Record.tws (𝐂) (𝐊) r) (𝐋𝐭) (𝐢𝐬𝐥) a b c c'
        have hlt : j - vbE' < (pairSites (𝐐).X (Record.tws (𝐂) (𝐊) r) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥))
            (.comp a b) (.tensor c c')).1.length := by rw [l2]; exact Nat.sub_lt_left_of_lt_add h1 h2
        have hg := List.getElem?_eq_getElem hlt
        have hl1 := hloc _ hg
        have hl : (pairSites (𝐐).X (Record.tws (𝐂) (𝐊) r) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥))
            (.comp a b) (.tensor c c')).1[j - vbE']? = some none := by rw [hg, hl1]
        rw [hps] at hl
        obtain ⟨m, du, qq, h3, h4, h5, h6⟩ := islandSitesB_none _ _ _ _ _ hl
        have hjj : j = vbE' + (j - vbE') := (Nat.add_sub_cancel' h1).symm
        rw [h6] at hjj
        exact ⟨ii, t, w, m, du, qq, hx, ⟨a, b, rfl⟩, ⟨c, c', rfl⟩, h3, h4, h5, hjj⟩
    | fixed t s g =>
        rw [hx] at hnp hev
        simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, evalNode, evalFixed]
          at hnp hev
        cases hk : (𝐂).fixed t (legWord r.program s) (legWord r.program g) with
        | none => rw [hk] at hnp; cases hnp
        | some k =>
            rw [hk] at hnp hev
            exact Or.inl (hfix t s g k (Or.inl hx) hk (Option.some.inj hnp).symm (Option.some.inj hev).symm)
    | fixedMap t s g =>
        rw [hx] at hnp hev
        simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, evalNode, evalFixed]
          at hnp hev
        cases hk : (𝐂).fixed t (legWord r.program s) (legWord r.program g) with
        | none => rw [hk] at hnp; cases hnp
        | some k =>
            rw [hk] at hnp hev
            exact Or.inl (hfix t s g k (Or.inr hx) hk (Option.some.inj hnp).symm (Option.some.inj hev).symm)
    | _ => rw [hx] at hspec; cases hspec
  intro t s g k hx hk he he'
  set U := (𝐂).flatW (legWord r.program s) with hUdef
  set V := (𝐂).flatW (legWord r.program g) with hVdef
  have hUl : ∀ a ∈ U, a ∈ (𝐂).letters := flatW_mem_letters (𝐂) _
  have hVl : ∀ a ∈ V, a ∈ (𝐂).letters := flatW_mem_letters (𝐂) _
  set lg' := stdLegL (𝐂) r.program (Record.fwdOut (𝐂) (𝐊) r) (𝐒𝐭) ii 0 with hlg'
  have hshape : ∀ o a, LegShape (𝐐).X (Record.tws (𝐂) (𝐊) r) (lg' o a) a := fun o a =>
    legShape_stdLegL (𝐂) r.program _ _ ii 0 o a
  have heq : ∀ (o : ℕ) (w : Word), (∀ a ∈ w, a ∈ (𝐂).letters) →
      (𝐂).readsAt r.program ((𝐥𝐠) ii 0) o w = legChain lg' (.identity ((𝐂).emptyAddr r.program, false)) o w := by
    intro o w hw
    rw [readsAt_eq_legChain]
    exact legChain_congr _ o w (fun o a ha => by simp only [hlg', stdLegL, if_pos (hw a ha)])
  have hlc : ∀ (o : ℕ) (w : Word), leafCount (legChain lg' (.identity ((𝐂).emptyAddr r.program, false)) o w) =
      w.length + 1 := leafCount_legChain lg' _ (fun o a => by
        simp only [hlg', stdLegL]; split_ifs
        · exact leafCount_stdLegS (𝐂) _ _ _ _ _ _ _
        · rfl) rfl
  subst he he'
  have hlR : leafCount ((𝐂).readsAt r.program ((𝐥𝐠) ii 0) 0 U) = U.length + 1 := by rw [heq 0 U hUl, hlc]
  simp only [PlusCatalogue.wrapOcc] at hrE hSE hVE
  rw [heq 0 U hUl, heq U.length V hVl] at hrE hSE hVE
  rw [heq 0 U hUl] at h2
  obtain ⟨jl, hjlt, hch, hmj⟩ := fixed_added_pos (X := (𝐐).X) (ws := Record.tws (𝐂) (𝐊) r) (Lt := 𝐋𝐭)
    (isl := 𝐢𝐬𝐥) lg' _ k U V _ hVE hSE (j - vbE') (Nat.sub_lt_left_of_lt_add h1 h2) hnone
  have hjeq : j = vbE' + nVars (legChain lg' (.identity ((𝐂).emptyAddr r.program, false)) 0 U) + 1 + jl := by
    omega
  obtain ⟨-, pI, hidp⟩ := identity_of_chainSrc_none (X := (𝐐).X) (ws := Record.tws (𝐂) (𝐊) r) lg' _ hshape
    U.length V jl hch
  have hmemV : V.getD jl (0, false) ∈ (𝐂).letters := by
    rw [List.getD_eq_getElem _ _ hjlt]; exact hVl _ (List.getElem_mem hjlt)
  have hid : (𝐥𝐠) ii 0 (U.length + jl) (V.getD jl (0, false)) = .identity pI := by
    have := hidp; simp only [hlg', stdLegL, if_pos hmemV] at this; exact this
  -- the rank of `j` names the leg at its leaf
  have hj2 : (siteFrom (𝐐).X ((𝐂).plusProgram r.program) (𝐋𝐭) (𝐢𝐬𝐥) (Record.plusWith (𝐂) (𝐒𝐭) (𝐊) r).2
      (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2).1[j]? = some none := by
    rw [← hKL, ← hKR]; exact hj
  obtain ⟨pp, hpp, hk', hmem⟩ := kit_addedReaders_ranks X r' hinv hp hcl (𝐋𝐭)
    ((𝐐).code (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms)) j hj2
  have h₀' := h₀
  rw [hKL, hKR] at h₀' hrE
  obtain ⟨⟨EA, psA⟩, hEA⟩ := Option.isSome_iff_exists.mp
    (kit_plus_root X (𝐊) r (Record.addStarts (𝐂) (𝐊) r (𝐒𝐭)) hwt hcov hroot).2
  have hA := siteA_fixed_plusWith_spec (𝐂) (𝐄) (𝐊) r (𝐥𝐠) (𝐒𝐭) (Lt := 𝐋𝐭) (isl := 𝐢𝐬𝐥) h₀'
    (lenGood_plusWith_addStarts_outcome X r' hinv hp hcl) ⟨_, _, hEA⟩ lg' _ hshape k U V hrE jl hch
  obtain ⟨hrk, hlet⟩ := bwdLegLetter_of_rank (𝐂) (𝐊) r (Record.plusWith (𝐂) (Record.addStarts (𝐂) (𝐊) r (𝐒𝐭)) (𝐊) r).2
    _ _ j (oE + leafCount (legChain lg' (.identity ((𝐂).emptyAddr r.program, false)) 0 U) + 1 + jl)
    ⟨pp, hpp, hk', hmem⟩ (fun p' hp' => hA p' (by rw [← hjeq]; exact hp'))
  have hrk' : addedRank (𝐬𝐫𝐜) j = addedRank (siteFrom (𝐐).X ((𝐂).plusProgram r.program) (𝐋𝐭) (𝐢𝐬𝐥)
      (Record.plusWith (𝐂) (𝐒𝐭) (𝐊) r).2 (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2).1 j := by
    rw [hKL, hKR]; rfl
  have hjeq' : j = vbE' + nVars ((𝐂).readsAt r.program ((𝐥𝐠) ii 0) 0 U) + 1 + jl := by
    rw [heq 0 U hUl]; exact hjeq
  have hz : ((oE' + (U.length + 1) + 1, V.length + jl), j) ∈ varLetters (CExpr.comp
      ((𝐂).readsAt r.program ((𝐥𝐠) ii 0) 0 U) (.comp (.occ k) (.select (V.map (𝐐).X.letterOf)))) vbE' oE' := by
    simp only [varLetters, List.mem_append, List.mem_map, List.mem_range, List.length_map]
    refine Or.inr (Or.inr ⟨jl, hjlt, ?_⟩)
    rw [hlR, hjeq']
    rfl
  refine ⟨ii, t, s, g, k, jl, hx, hk, rfl, rfl, hjlt, ⟨pI, hid⟩, hjeq', hrk' ▸ hrk, ?_, ?_⟩
  · rw [hrk', hlet, hlc]
  · exact hH.varLetters_fillR _ hz

/-- **The leg read backwards of an added private variable at its hole** (Lemmas 14.46 and
14.47; Lemma 14.37): at the closed record at the end of the run at the record kit, along a context `Kc` of
`D⁺` and its evaluation expression whose holes are sites of the record, an added private variable `j` among the
private variables of a hole `e`, `e'` of `Kc` is kept, at the subterm `cA` of `D⁺` with readers on the added legs at
the place of `e`, from a variable `q` of the comparison of `cA` with `e'`; the reader of `q` stands at the leaf `ℓ`,
and the leg of rank `addedRank j` read backwards is the leg at `ℓ`. -/
theorem kit_added_reader (r' : ℕ) {r : Record} {root : ℕ} (hinv : RunInv (𝐊) r) (hp : PlusInv (𝐂) (𝐊) r)
    (hcl : r.IsClosed root) (Kc : SiteCtx (𝐐).R.signature)
    (hKL : Kc.fillL = (Record.plusWith (𝐂) (𝐒𝐭) (𝐊) r).2) (hKR : Kc.fillR = (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2)
    (hHO : Kc.HolesOK (Record.SpecSite (𝐂) (𝐥𝐠) (𝐊) (𝐄) r))
    (j : ℕ) (hj : (𝐬𝐫𝐜)[j]? = some none)
    {e e' : CExpr (𝐐).R.signature} {vbE vbE' : ℕ} {ρE : Equiv.Perm (𝐕)} {oE oE' : ℕ}
    (hH : CtxHole (concTL X) (𝐐).X (Record.tws (𝐂) (𝐊) r) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE')
    (h1 : vbE' ≤ j) (h2 : j < vbE' + nVars e') :
    ∃ (cA : CExpr (𝐐).R.signature) (vbA q ℓ : ℕ), LegRel LegUp e cA ∧
      (pairSites (𝐐).X (Record.tws (𝐂) (𝐊) r) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥)) cA e').1[j - vbE']? =
        some (some q) ∧
      ((ℓ, 1), vbA + q) ∈ varLetters cA vbA oE ∧
      addedRank (𝐬𝐫𝐜) j < (Record.bwdLegs (𝐂) (𝐊) r).length ∧
      Record.bwdLegLetter (𝐂) (𝐊) r (addedRank (𝐬𝐫𝐜) j) = (ℓ, 0) := by
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂) (𝐊) hinv hp hcl
  obtain ⟨⟨E, ps⟩, hE⟩ := Option.isSome_iff_exists.mp (kit_plus_root X (𝐊) r (𝐒𝐭) hwt hcov hroot).2
  obtain ⟨⟨EA, psA⟩, hEA⟩ := Option.isSome_iff_exists.mp
    (kit_plus_root X (𝐊) r (Record.addStarts (𝐂) (𝐊) r (𝐒𝐭)) hwt hcov hroot).2
  have hSiteT : ∀ e e' l s t, Record.SpecSite (𝐂) (𝐥𝐠) (𝐊) (𝐄) r e e' → e' = .table l s t →
      l = plusTrLabel X (𝐑) := fun e e' l s t hS he =>
    specSite_not_table (𝐂) (𝐄) (𝐊) r (𝐥𝐠) (fun l : ℕ => l = plusTrLabel X (𝐑)) e e' l s t hS he
  have h₀ : VarsInv (𝐐).X (Record.tws (𝐂) (𝐊) r) (𝐋𝐭) (chainOrIsland (𝐢𝐬𝐥)) ([] : List (Fin (𝐐).labels))
      ([] : List (Fin (𝐐).labels)) (Record.plusWith (𝐂) (𝐒𝐭) (𝐊) r).2 (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2 0 0 :=
    ⟨lenGood_plusWith_outcome X r' hinv hp hcl, ⟨_, _, hE⟩, tablesIn_plusD_outcome X r' hinv hp hcl,
      fun j i _ => by simp⟩
  have hr₀ : PairReach (concTL X) (concReaders X) (textLabelCode (plusTDatum X (𝐑) (𝐱))) (plusAct X (𝐑) (𝐱))
      (fun _ _ _ s => s) (𝐐).X (𝐐).X (Record.tws (𝐂) (𝐊) r) (Record.tws (𝐂) (𝐊) r) (𝐜𝐮) (𝐜𝐮)
      (fun _ _ _ _ _ s => s) [] [] (Record.SpecSite (𝐂) (𝐥𝐠) (𝐊) (𝐄) r) (Record.plusWith (𝐂) (𝐒𝐭) (𝐊) r).2
      (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2 1 [] Kc.fillL Kc.fillR 0 0 0 0 0 0 0 0 1 [] := by
    rw [hKL, hKR]; exact .root
  obtain ⟨tbE, tbE', obE, obE', σE, hrE⟩ := pairReach_ctxHole hH hHO hr₀
  obtain ⟨cA, vbA, hLU, hgA, ⟨EcA, pcA, hEcA⟩, hsA, -, hwA⟩ := addedReach_vars hSiteT h₀
    (plusWith_legUp (𝐂) (𝐊) r (𝐒𝐭)) (lenGood_plusWith_addStarts_outcome X r' hinv hp hcl) ⟨_, _, hEA⟩ hrE
  obtain ⟨-, l2, l3⟩ := pairSites_ok _ _ hgA hEcA
  have hlt : j - vbE' < (pairSites (𝐐).X (Record.tws (𝐂) (𝐊) r) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥)) cA e').1.length := by
    rw [l2]; exact Nat.sub_lt_left_of_lt_add h1 h2
  have hj2 : (siteFrom (𝐐).X ((𝐂).plusProgram r.program) (𝐋𝐭) (𝐢𝐬𝐥) (Record.plusWith (𝐂) (𝐒𝐭) (𝐊) r).2
      (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2).1[j]? = some none := by
    rw [← hKL, ← hKR]; exact hj
  obtain ⟨pp, hpp, hk', hmem⟩ := kit_addedReaders_ranks X r' hinv hp hcl (𝐋𝐭)
    ((𝐐).code (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms)) j hj2
  have hg := List.getElem?_eq_getElem hlt
  have hsj := hsA (j - vbE') _ hg
  rw [show vbE' + (j - vbE') = j by omega] at hsj
  have hsj' := hsj.symm.trans hpp
  have hrk' : addedRank (𝐬𝐫𝐜) j = addedRank (siteFrom (𝐐).X ((𝐂).plusProgram r.program) (𝐋𝐭) (𝐢𝐬𝐥)
      (Record.plusWith (𝐂) (𝐒𝐭) (𝐊) r).2 (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2).1 j := by
    rw [hKL, hKR]; rfl
  revert hg hsj'
  generalize (pairSites (𝐐).X (Record.tws (𝐂) (𝐊) r) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥)) cA e').1[j - vbE'] = o
  intro hg hsj'
  cases o with
  | none => cases hsj'
  | some qv =>
      simp only [Option.map_some, Option.some.injEq] at hsj'
      have hq : qv < nVars cA := l3 _ (List.mem_of_getElem? hg) qv rfl
      have hl1 : ((((Record.bwdLegs (𝐂) (𝐊) r)[addedRank (siteFrom (𝐐).X ((𝐂).plusProgram r.program) (𝐋𝐭) (𝐢𝐬𝐥)
          (Record.plusWith (𝐂) (𝐒𝐭) (𝐊) r).2 (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2).1 j]).1, 1), vbA + qv) ∈
          varLetters cA vbA oE := by
        apply hwA
        · rw [Nat.add_comm, hsj']; exact hmem
        · omega
        · omega
      obtain ⟨hrk, hbl⟩ := bwdLegLetter_of_rank (𝐂) (𝐊) r
        (Record.plusWith (𝐂) (Record.addStarts (𝐂) (𝐊) r (𝐒𝐭)) (𝐊) r).2 _ _ j _ ⟨pp, hpp, hk', hmem⟩
        (fun p' hp' => by rw [hpp] at hp'; cases hp'; exact hmem)
      exact ⟨cA, vbA, qv, _, hLU, hg, hl1, hrk' ▸ hrk, by rw [hrk', hbl]⟩

/-- **The ends of the added private variables** (Lemmas 14.46 and 14.47; Lemma 14.37):
at the closed record at the end of the run at the record kit, along a context `Kc` of `D⁺` and its evaluation
expression whose holes are sites of the record, every added private variable `j` of the second filling has a rank
below the number of legs read backwards, and lies at a hole of `Kc` whose first site holds the leaf of the leg of
that rank: a fixed tensor at which `j` is the selection at that identity leg (`FixedAddedAt`), or a detached tree at
which `j` is a read of a decoder without a source in its listed readout (`IslandAddedAt`), kept in the comparison
with readers on the added legs from the variable of the reader at that leaf. -/
theorem kit_added_ends (r' : ℕ) {r : Record} {root : ℕ} (hinv : RunInv (𝐊) r) (hp : PlusInv (𝐂) (𝐊) r)
    (hcl : r.IsClosed root) (Kc : SiteCtx (𝐐).R.signature)
    (hKL : Kc.fillL = (Record.plusWith (𝐂) (𝐒𝐭) (𝐊) r).2) (hKR : Kc.fillR = (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2)
    (hHO : Kc.HolesOK (Record.SpecSite (𝐂) (𝐥𝐠) (𝐊) (𝐄) r)) :
    ∀ j, (∃ x, (x, j) ∈ varLetters Kc.fillR 0 0) → (𝐬𝐫𝐜)[j]? = some none →
      addedRank (𝐬𝐫𝐜) j < (Record.bwdLegs (𝐂) (𝐊) r).length ∧
      ∃ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm (𝐕)) (oE oE' : ℕ),
        CtxHole (concTL X) (𝐐).X (Record.tws (𝐂) (𝐊) r) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' ∧
        oE ≤ (Record.bwdLegLetter (𝐂) (𝐊) r (addedRank (𝐬𝐫𝐜) j)).1 ∧
        (Record.bwdLegLetter (𝐂) (𝐊) r (addedRank (𝐬𝐫𝐜) j)).1 < oE + leafCount e ∧
        vbE' ≤ j ∧ j < vbE' + nVars e' ∧
        (FixedAddedAt X r' r Kc j e e' vbE' oE oE' ∨
          (IslandAddedAt X r j e e' vbE' ∧ ∃ (cA : CExpr (𝐐).R.signature) (vbA q : ℕ), LegRel LegUp e cA ∧
            (islandSitesB (𝐟𝐜) ((𝐐).code (1 : (plusTDatum X (routeTyping X)
              (kitExtra X (routeBlocks X) (routeBanks X))).Perms)) cA e').1[j - vbE']? = some (some q) ∧
            (((Record.bwdLegLetter (𝐂) (𝐊) r (addedRank (𝐬𝐫𝐜) j)).1, 1), vbA + q) ∈ varLetters cA vbA oE)) := by
  intro j ⟨x, hx⟩ hj
  have hjl : j < nVars Kc.fillR := by have := varLetters_bounds _ _ _ _ _ hx; omega
  obtain ⟨e, e', vbE, vbE', ρE, oE, oE', hH, h1, h2, hcase⟩ := kit_added_hole X r' hinv hp hcl Kc hKL hKR hHO j hj hjl
  obtain ⟨cA, vbA, q, ℓ, hLU, hq, hl, hrk, hbl⟩ := kit_added_reader X r' hinv hp hcl Kc hKL hKR hHO j hj hH h1 h2
  have hb := varLetters_bounds _ _ _ _ _ hl
  rw [leafCount_legUp hLU] at hb
  refine ⟨hrk, e, e', vbE, vbE', ρE, oE, oE', hH, by rw [hbl]; exact hb.1, by rw [hbl]; exact hb.2.1, h1, h2, ?_⟩
  rcases hcase with hf | hi
  · exact Or.inl hf
  · refine Or.inr ⟨hi, cA, vbA, q, hLU, ?_, by rw [hbl]; exact hl⟩
    obtain ⟨-, -, -, -, -, -, -, ⟨a, b, rfl⟩, ⟨c, c', rfl⟩, -⟩ := hi
    obtain ⟨fA, gA, rfl, -, -⟩ := legUp_comp_inv hLU
    rw [pairSites_comp_tensor (𝐐).X (Record.tws (𝐂) (𝐊) r) (𝐋𝐭) (𝐢𝐬𝐥) fA gA c c'] at hq
    exact hq

end Kit

end SymPlGH.Paper.Section14Record
