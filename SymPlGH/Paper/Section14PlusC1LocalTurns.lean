module

public import SymPlGH.Paper.Section14PlusC1PresLocal
public import SymPlGH.Paper.Section14PlusColourCoords
public import SymPlGH.Paper.Section14PlusHidStart

/-!
# The turns of a written-out local tensor, from its tokens (proof of Lemma 14.36)

The turn coordinates of an expansion of `D⁺` are read off the annotated tokens of its compressed expression: at every
table, cup and cap the reader slots `plusLR` of its expansion, shifted by its coordinate (`wordCoords_eq_ecTurns'`, at
the word nodes that expand, `plusLR_turns`). The carriers of the turns are read off the leaf tokens (`leafCarT`), leaf
by leaf in the same order (`hidCarriers_info`). So the turns of a compressed expression with an expansion, each with its
coordinate and its carrier, are one list read leaf token by leaf token (`c1LocTurns`, `c1LocTurns_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

section Turns

variable {lw : CToken → ℕ} {lt : CToken → List ℕ}

/-- The hypothesis on the turn coordinates of the word nodes that expand: those `lt` of the tables, the cups and the
caps, none at an identity. -/
def EcLeafT' (lt : CToken → List ℕ) (X : CompressedExpansion S) (ws : WordProgram) (wp : CExpr S → List ℕ) : Prop :=
  (∀ l s t E ps, CExpr.expandVars X ws (.table l s t) = some (E, ps) → wp (.table l s t) = lt (2, l, s, t)) ∧
  (∀ w E ps, CExpr.expandVars X ws (.cup w) = some (E, ps) → wp (.cup w) = lt (cupTok w)) ∧
  (∀ w E ps, CExpr.expandVars X ws (.cap w) = some (E, ps) → wp (.cap w) = lt (capTok w)) ∧
  ∀ w, wp (.identity w) = []

/-- **The turn coordinates of an expansion are the turn coordinates of the annotated tokens**, under the hypothesis on
the word nodes that expand. -/
theorem wordCoords_eq_ecTurns' {X : CompressedExpansion S} {ws : WordProgram} {wp : CExpr S → List ℕ}
    (hw : EcLeafW lw X ws) (ht : EcLeafT' lt X ws wp) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      wordCoords ws X wp c = ecTurns lt (ecAnn lw c)
  | .occ _, _, _, _ => rfl
  | .read _, _, _, _ => rfl
  | .table l s t, _, _, h => by
      simp only [wordCoords, ecAnn, ecTurns, List.flatMap_cons, List.flatMap_nil, List.append_nil, ecTurnOf]
      simp [ht.1 l s t _ _ h]
  | .identity w, _, _, _ => by
      simp only [wordCoords, ht.2.2.2]
      rfl
  | .cup w, _, _, h => by
      simp only [wordCoords, ecAnn, ecTurns, List.flatMap_cons, List.flatMap_nil, List.append_nil, ecTurnOf]
      simp [ht.2.1 w _ _ h, cupTok]
  | .cap w, _, _, h => by
      simp only [wordCoords, ecAnn, ecTurns, List.flatMap_cons, List.flatMap_nil, List.append_nil, ecTurnOf]
      simp [ht.2.2.1 w _ _ h, capTok]
  | .select ls, _, _, _ => by
      show [] = ecTurns lt ([((6, 0, (0, false), (0, false)), 0)] ++ ecSel ls)
      rw [ecTurns_append, ecTurns_ecSelAt]
      rfl
  | .comp f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      rcases hf : CExpr.expandVars X ws f with _ | ⟨⟨u, v, ef⟩, pf⟩
      · simp [hf] at h
      rcases hg : CExpr.expandVars X ws g with _ | ⟨⟨v', w, eg⟩, pg⟩
      · simp [hf, hg] at h
      have a1 := arity_eq_ecAr hw f hf
      simp only at a1
      have e0 : ∀ t : CToken, t.1 = 8 ∨ t.1 = 9 → ecTurns lt [(t, (0 : ℕ))] = [] := by
        intro t ht8
        simp only [ecTurns, List.flatMap_cons, List.flatMap_nil, List.append_nil, ecTurnOf]
        exact if_neg (by omega)
      simp only [wordCoords, arityC_eq ws hf, a1, wordCoords_eq_ecTurns' hw ht f hf,
        wordCoords_eq_ecTurns' hw ht g hg, ecAnn, ecTurns_append, ecTurns_map_sh, e0 compTok (Or.inl rfl),
        e0 tensTok (Or.inr rfl), List.append_nil]
  | .tensor f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      rcases hf : CExpr.expandVars X ws f with _ | ⟨⟨u, v, ef⟩, pf⟩
      · simp [hf] at h
      rcases hg : CExpr.expandVars X ws g with _ | ⟨⟨u', v', eg⟩, pg⟩
      · simp [hf, hg] at h
      have a1 := arity_eq_ecAr hw f hf
      simp only at a1
      have e0 : ∀ t : CToken, t.1 = 8 ∨ t.1 = 9 → ecTurns lt [(t, (0 : ℕ))] = [] := by
        intro t ht8
        simp only [ecTurns, List.flatMap_cons, List.flatMap_nil, List.append_nil, ecTurnOf]
        exact if_neg (by omega)
      simp only [wordCoords, arityC_eq ws hf, a1, wordCoords_eq_ecTurns' hw ht f hf,
        wordCoords_eq_ecTurns' hw ht g hg, ecAnn, ecTurns_append, ecTurns_map_sh, e0 compTok (Or.inl rfl),
        e0 tensTok (Or.inr rfl), List.append_nil]

end Turns

/-! ## Lists -/

section Lists

variable {α β γ : Type}

theorem c1_zip_flatMap (f : γ → List α) (g : γ → List β) :
    ∀ L : List γ, (∀ x ∈ L, (f x).length = (g x).length) →
      (L.flatMap f).zip (L.flatMap g) = L.flatMap fun x => (f x).zip (g x)
  | [], _ => rfl
  | x :: L, h => by
    simp only [List.flatMap_cons]
    rw [List.zip_append (h x List.mem_cons_self),
      c1_zip_flatMap f g L fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem c1_flatMap_filter (p : α → Bool) (f : α → List β) (hf : ∀ a, p a = false → f a = []) :
    ∀ L : List α, L.flatMap f = (L.filter p).flatMap f
  | [] => rfl
  | a :: L => by
    rw [List.filter_cons]
    cases hp : p a
    · simp only [List.flatMap_cons, hf a hp, List.nil_append, Bool.false_eq_true, ite_false]
      exact c1_flatMap_filter p f hf L
    · simp only [List.flatMap_cons, ite_true, c1_flatMap_filter p f hf L]

theorem c1_mapIdx_pair (L : List α) (g : ℕ → α → β) :
    L.mapIdx g = (L.mapIdx fun o e => (o, e)).map fun q => g q.1 q.2 := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp

theorem c1_mapIdx_map (L : List α) (f : α → β) :
    (L.map f).mapIdx (fun o e => (o, e)) = (L.mapIdx fun o e => (o, e)).map fun q => (q.1, f q.2) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp

theorem c1_flatMap_mapIdx_snd (L : List α) (f : α → List β) :
    (L.mapIdx fun o e => (o, e)).flatMap (fun q => f q.2) = L.flatMap f := by
  have h : (L.mapIdx fun o e => (o, e)).map Prod.snd = L := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp
  conv_rhs => rw [← h]
  rw [List.flatMap_map]

end Lists

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CoreProg (wordLens)

/-! ## The turns of a compressed expression from its leaf tokens -/

/-- The leaf tokens of annotated tokens, numbered. -/
def c1LeafTs (ann : List (CToken × ℕ)) : List (ℕ × (CToken × ℕ)) :=
  (ann.filter fun e => isLeafTok e.1).mapIdx fun o e => (o, e)

/-- **The turns of annotated tokens**: at every leaf token in order, its turn coordinates (`ecTurnOf` at the reader
slots `plusLR`) with their carriers (`leafCarT`). -/
def c1LocTurns (lens : List ℕ) (ann : List (CToken × ℕ)) : List (ℕ × (ℕ × ℕ)) :=
  (c1LeafTs ann).flatMap fun q => (ecTurnOf (plusLR lens) q.2).zip (leafCarT lens (q.1, q.2.1, 0, 0))

theorem leafCarT_vars (lens : List ℕ) (o : ℕ) (t : CToken) (a b : ℕ) :
    leafCarT lens (o, t, a, b) = leafCarT lens (o, t, 0, 0) := by
  unfold leafCarT; rfl

theorem c1Turn_length (lens : List ℕ) (o : ℕ) (e : CToken × ℕ) :
    (ecTurnOf (plusLR lens) e).length = (leafCarT lens (o, e.1, 0, 0)).length := by
  rcases e with ⟨⟨tg, a, ⟨s, sb⟩, ⟨t', tb⟩⟩, c⟩
  unfold ecTurnOf plusLR leafCarT
  by_cases h2 : tg = 2
  · subst h2; simp
  by_cases h4 : tg = 4
  · subst h4; simp; omega
  by_cases h5 : tg = 5
  · subst h5; simp; omega
  · simp [h2, h4, h5]


/-! ## The turns of a leaf token with a bound on the lengths of the words -/

/-- **The turns of a numbered leaf token**, the turn indices of a cup or a cap read below `2 N`. -/
def c1LeafTurnsB (N : ℕ) (lens : List ℕ) (q : ℕ × (CToken × ℕ)) : List (ℕ × (ℕ × ℕ)) :=
  if q.2.1.1 = 2 then [(6 * (lens.getD q.2.1.2.2.1.1 0 - 1) + 6 + q.2.2, (q.1, lens.getD q.2.1.2.2.1.1 0))]
  else if q.2.1.1 = 4 ∨ q.2.1.1 = 5 then
    ((List.range (2 * N)).filter fun k => decide (k < 2 * lens.getD q.2.1.2.2.1.1 0)).map fun k =>
      (if q.2.1.1 = 4 then 3 * k + 6 * lens.getD q.2.1.2.2.1.1 0 + 4 + q.2.2 else 3 * k + 3 + q.2.2,
        leafCarAt lens (q.1, q.2.1, 0, 0) k)
  else []

theorem c1_range_filter : ∀ {N n : ℕ}, n ≤ N →
    (List.range N).filter (fun k => decide (k < n)) = List.range n
  | 0, n, h => by rw [show n = 0 by omega]; rfl
  | N + 1, n, h => by
    by_cases hn : n ≤ N
    · rw [List.range_succ, List.filter_append, c1_range_filter hn]
      simp [show ¬ N < n by omega]
    · rw [show n = N + 1 by omega]
      exact List.filter_eq_self.mpr fun a ha => by simpa using List.mem_range.mp ha

/-- **With the words of the leaf at most `N` long, the bounded turns of a leaf are its turns with their carriers.** -/
theorem c1LeafTurnsB_eq (N : ℕ) (lens : List ℕ) (q : ℕ × (CToken × ℕ)) (hN : lens.getD q.2.1.2.2.1.1 0 ≤ N) :
    c1LeafTurnsB N lens q = (ecTurnOf (plusLR lens) q.2).zip (leafCarT lens (q.1, q.2.1, 0, 0)) := by
  rcases q with ⟨o, ⟨tg, a, ⟨s, sb⟩, ⟨t', tb⟩⟩, c⟩
  dsimp only at hN ⊢
  unfold c1LeafTurnsB ecTurnOf plusLR
  dsimp only
  by_cases h2 : tg = 2
  · subst h2; simp [leafCarT]
  by_cases h45 : tg = 4 ∨ tg = 5
  · have hcnt : leafCnt lens (o, (tg, a, (s, sb), (t', tb)), 0, 0) = 2 * lens.getD s 0 := by
      unfold leafCnt; simp only [h45, if_true]; omega
    have hl : (leafCarT lens (o, (tg, a, (s, sb), (t', tb)), 0, 0)).length = 2 * lens.getD s 0 := by
      rw [length_leafCarT, hcnt]
    rw [if_neg h2, if_pos h45, if_pos (Or.inr h45), if_neg h2, c1_range_filter (by omega)]
    apply List.ext_getElem
    · rcases h45 with rfl | rfl <;> simp [hl]
    · intro k h1 h2'
      have hk : k < 2 * lens.getD s 0 := by simpa using h1
      obtain ⟨_, hc⟩ := List.getElem?_eq_some_iff.mp
        (getElem?_leafCarT lens (o, (tg, a, (s, sb), (t', tb)), 0, 0) k (by rw [hcnt]; exact hk))
      rw [List.getElem_map, List.getElem_zip, hc]
      rcases h45 with rfl | rfl <;> simp
  · have h4 : ¬ tg = 4 := fun h => h45 (Or.inl h)
    have h5 : ¬ tg = 5 := fun h => h45 (Or.inr h)
    simp [h2, h4, h5]

/-- **The turns of annotated tokens with a bound on the lengths of the words.** -/
def c1LocTurnsB (N : ℕ) (lens : List ℕ) (ann : List (CToken × ℕ)) : List (ℕ × (ℕ × ℕ)) :=
  (c1LeafTs ann).flatMap (c1LeafTurnsB N lens)

theorem c1LocTurnsB_eq (N : ℕ) (lens : List ℕ) (ann : List (CToken × ℕ))
    (hN : ∀ q ∈ c1LeafTs ann, lens.getD q.2.1.2.2.1.1 0 ≤ N) :
    c1LocTurnsB N lens ann = c1LocTurns lens ann :=
  List.flatMap_congr fun q hq => c1LeafTurnsB_eq N lens q (hN q hq)


/-! ## The turns as a program -/

section Program

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run natProgram natProgram_run natMulProgram
  natMulProgram_run mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram
  enumProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run leP leP_run addP addP_run subP subP_run
  isNatProgram isNatProgram_run singleProgram singleProgram_run orBP orBP_run)

variable {I : Type} {eI : BitEncoding I} (annP : Program I (List (CToken × ℕ)) eI (listBitEncoding ecEntB))
  (lensP : Program I (List ℕ) eI (listBitEncoding NB)) (N : ℕ)

/-- The encoding of a turn with its coordinate and carrier. -/
abbrev c1TurnB : BitEncoding (ℕ × (ℕ × ℕ)) := prodBitEncoding NB (prodBitEncoding NB NB)

/-- The encoding of a numbered annotated token. -/
abbrev c1LeafB : BitEncoding (ℕ × (CToken × ℕ)) := prodBitEncoding NB ecEntB

/-- **The turns of a numbered leaf token, as a program.** -/
def c1LeafTurnsP : Program ((ℕ × (CToken × ℕ)) × I) (List (ℕ × (ℕ × ℕ))) (prodBitEncoding c1LeafB eI)
    (listBitEncoding c1TurnB) :=
  let qo := (projectFirst NB ecEntB).comp (projectFirst c1LeafB eI)
  let e := (projectSecond NB ecEntB).comp (projectFirst c1LeafB eI)
  let tok := (projectFirst ctokenBits NB).comp e
  let tag := (projectFirst NB _).comp tok
  let idx := (projectFirst NB _).comp ((projectFirst cportBits cportBits).comp
    ((projectSecond NB _).comp ((projectSecond NB _).comp tok)))
  let c := (projectSecond ctokenBits NB).comp e
  let n := getDP idx (lensP.comp (projectSecond c1LeafB eI)) 0
  let sh := fun {A : Type} {eA : BitEncoding A} (p : Program ((ℕ × (CToken × ℕ)) × I) A (prodBitEncoding c1LeafB eI) eA) =>
    p.comp (projectSecond NB (prodBitEncoding c1LeafB eI))
  let k := entProgram (eI := prodBitEncoding c1LeafB eI) NB
  let body : Program (ℕ × ((ℕ × (CToken × ℕ)) × I)) (ℕ × (ℕ × ℕ)) (prodBitEncoding NB (prodBitEncoding c1LeafB eI))
      c1TurnB :=
    (ifProgram (isNatProgram (sh tag) 4)
      (addP (addP (addP (natMulProgram (natProgram 3) k) (natMulProgram (natProgram 6) (sh n))) (natProgram 4)) (sh c))
      (addP (addP (natMulProgram (natProgram 3) k) (natProgram 3)) (sh c))).fanout
    ((sh qo).fanout
      (ifProgram (isNatProgram (sh tag) 4)
        (ifProgram (ltP k (sh n)) k (subP (subP (addP (sh n) (sh n)) (natProgram 1)) k))
        (ifProgram (isNatProgram (sh tag) 5)
          (ifProgram (ltP k (sh n)) (subP (subP (sh n) (natProgram 1)) k) (subP k (sh n)))
          (sh n))))
  ifProgram (isNatProgram tag 2)
    (singleProgram ((addP (addP (natMulProgram (natProgram 6) (subP n (natProgram 1))) (natProgram 6)) c).fanout
      (qo.fanout n)))
    (ifProgram (orBP (isNatProgram tag 4) (isNatProgram tag 5))
      (mapWithProgram (filterWithProgram (constant _ (listBitEncoding NB) (List.range (2 * N)))
        (ltP k (natMulProgram (natProgram 2) (sh n)))) body)
      (constant _ _ []))

theorem c1LeafTurnsP_run (q : ℕ × (CToken × ℕ)) (y : I) :
    (c1LeafTurnsP lensP N).run (q, y) = c1LeafTurnsB N (lensP.run y) q := by
  rcases q with ⟨o, ⟨tg, a, ⟨s, sb⟩, ⟨t', tb⟩⟩, c⟩
  unfold c1LeafTurnsB leafCarAt
  simp only [c1LeafTurnsP, ifProgram_run, isNatProgram_run, singleProgram_run, Program.fanout_run, Program.comp_run,
    projectFirst_run, projectSecond_run, addP_run, subP_run, natMulProgram_run, natProgram_run, getDP_run,
    orBP_run, mapWithProgram_run, filterWithProgram_run, constant_run, entProgram_run, ltP_run]
  by_cases h2 : tg = 2
  · subst h2; simp
  by_cases h4 : tg = 4
  · subst h4; simp
    intro k _ _
    split_ifs <;> rfl
  by_cases h5 : tg = 5
  · subst h5; simp
    intro k _ _
    split_ifs <;> rfl
  · simp [h2, h4, h5]

/-- **The turns of the annotated tokens, as a program.** -/
def c1LocTurnsP : Program I (List (ℕ × (ℕ × ℕ))) eI (listBitEncoding c1TurnB) :=
  flatMapWithProgram (enumProgram (filterWithProgram annP
    (isNatProgram (ifProgram (leP ((projectFirst NB _).comp ((projectFirst ctokenBits NB).comp
      (entProgram (eI := eI) ecEntB))) (natProgram 6)) (natProgram 1) (natProgram 0)) 1)))
    (c1LeafTurnsP lensP N)

theorem c1LocTurnsP_run (y : I) :
    (c1LocTurnsP annP lensP N).run y = c1LocTurnsB N (lensP.run y) (annP.run y) := by
  simp only [c1LocTurnsP, flatMapWithProgram_run, enumProgram_run, filterWithProgram_run, c1LeafTurnsP_run,
    c1LocTurnsB, c1LeafTs]
  congr 2
  refine List.filter_congr fun e _ => ?_
  simp only [isNatProgram_run, ifProgram_run, leP_run, Program.comp_run, projectFirst_run, entProgram_run,
    natProgram_run, isLeafTok]
  by_cases h : e.1.1 ≤ 6 <;> simp [h]

end Program

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **The turn coordinates of the word nodes of `D⁺` that expand are the reader slots `plusLR`.** -/
theorem plusLR_turns (ws : WordProgram) :
    EcLeafT' (plusLR (wordLens ws)) (plusX X R ex) ws (plusWp X R ex ws) := by
  refine ⟨fun l s t E ps h => ?_, fun w E ps h => ?_, fun w E ps h => ?_, fun w => rfl⟩
  · rw [plusWp_eq_readSlots X R ex ws (.table l s t) trivial h]; exact (plusLR_valid X R ex ws).1 l s t E ps h
  · rw [plusWp_eq_readSlots X R ex ws (.cup w) trivial h]; exact (plusLR_valid X R ex ws).2.1 w E ps h
  · rw [plusWp_eq_readSlots X R ex ws (.cap w) trivial h]; exact (plusLR_valid X R ex ws).2.2 w E ps h

/-- **The turns of a compressed expression with an expansion, read off its annotated tokens**: the turn coordinates
zipped with their carriers. -/
theorem c1LocTurns_eq (ws : WordProgram) (c : CExpr (plusRD X R ex).signature)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (E, ps)) :
    c1LocTurns (wordLens ws) (ecAnn (coLW (wordLens ws)) c) =
      (wordCoords ws (plusX X R ex) (plusWp X R ex ws) c).zip (hidCarriers X R ex ws c 0) := by
  set ann := ecAnn (coLW (wordLens ws)) c with hann
  have h1 : wordCoords ws (plusX X R ex) (plusWp X R ex ws) c = ecTurns (plusLR (wordLens ws)) ann :=
    wordCoords_eq_ecTurns' (coLW_valid X R ex ws) (plusLR_turns X R ex ws) c hE
  have h2 : ecTurns (plusLR (wordLens ws)) ann = (c1LeafTs ann).flatMap fun q => ecTurnOf (plusLR (wordLens ws)) q.2 := by
    unfold ecTurns c1LeafTs
    rw [c1_flatMap_mapIdx_snd]
    refine c1_flatMap_filter _ _ (fun e he => ?_) ann
    unfold ecTurnOf
    simp only [isLeafTok, decide_eq_false_iff_not, Nat.not_le] at he
    rw [if_neg (by omega)]
  have htok : c.tokens = ann.map Prod.fst := (map_fst_ecAnn _ c).symm
  have h3 : hidCarriers X R ex ws c 0 =
      (c1LeafTs ann).flatMap fun q => leafCarT (wordLens ws) (q.1, q.2.1, 0, 0) := by
    rw [← hidCarriers_info, htok]
    unfold searchLeaves c1LeafTs
    rw [c1_mapIdx_pair, List.flatMap_map]
    simp only [leafCarT_vars]
    rw [List.filter_map, c1_mapIdx_map, List.flatMap_map]
    rfl
  rw [h1, h2, h3, c1_zip_flatMap _ _ _ fun q _ => c1Turn_length _ _ _]
  rfl

end SymPlGH.Paper.Section14Record
