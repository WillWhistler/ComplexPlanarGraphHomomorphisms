module

public import SymPlGH.Paper.Section14PlusC1EntrySearch
public import SymPlGH.Paper.Section14PlusC1PresRoot
public import SymPlGH.Paper.Section14PlusC1PresLocal
public import SymPlGH.Paper.Section14PlusExpCoordsP
public import SymPlGH.Paper.Section14PlusHidVarTauP
public import SymPlGH.Paper.Section14PlusHidTurnMapD

/-!
# The pair index of a coordinate of the disc with seams of the root (proof of Lemma 14.36)

Every variable of the closed text of the disc with seams of the root lies in the window of the local tensor of an
entry of Rule 1 (`c1Var_window_root`): the variables are numbered entry by entry (`entryVar_cover`), and only the
local tensors carry variables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB TB)
open SymPlGH.Paper.MovingNames
open SymPlGH.Record.Direct.CoreProg (wordLens)

/-! ## The variables entry by entry -/

/-- **Every index below the number of all variables is a variable index of an entry.** -/
theorem entryVar_cover : ∀ (cs : List (List Step × ℕ)), (cs.map Prod.fst).Nodup →
    ∀ {J : ℕ}, J < (cs.map Prod.snd).sum → ∃ e ∈ cs, J ∈ entryVarIds cs e.1
  | [], _, J, hJ => by simp at hJ
  | (p, n) :: rest, hnd, J, hJ => by
      rw [List.map_cons, List.nodup_cons] at hnd
      by_cases hn : J < n
      · refine ⟨(p, n), List.mem_cons_self, ?_⟩
        simp [entryVarIds, entryVarBase, entryVarCount, hn]
      · simp only [List.map_cons, List.sum_cons] at hJ
        obtain ⟨e, he, hJe⟩ := entryVar_cover rest hnd.2 (J := J - n) (by omega)
        have hne : p ≠ e.1 := fun h => hnd.1 (by simpa [h] using List.mem_map_of_mem (f := Prod.fst) he)
        refine ⟨e, List.mem_cons_of_mem _ he, ?_⟩
        simp only [entryVarIds, entryVarBase, entryVarCount, List.mem_range'_1, List.map_cons] at hJe ⊢
        rw [List.idxOf_cons_ne _ hne, List.take_succ_cons, List.sum_cons, List.getD_cons_succ]
        omega

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
  {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐀" => Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐟𝐥" => flatten 𝐂 r.program
local notation "𝐊₀" => plusKinds 𝐂 r.program
local notation "𝐖" => 𝐂.plusProgram r.program

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- **Every variable of the closed text of the disc with seams of the root lies in the window of the local tensor of
an entry of Rule 1.** -/
theorem c1Var_window_root {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root) {c : ℕ} (hc : c ∈ tD.ps) :
    ∃ (t : ℕ) (u : Word) (l : Term Letter 𝐀) (b : Body Letter 𝐀) (p : List Step),
      tD.Δ.family[t]? = some (Disc.local u (some l) b, p) ∧
      ∃ (a b' : List (Fin (𝐔).letters)) (el : Expr (𝐔).signature a b') (qs : List ℕ),
        CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs) ∧
        offAt tD.E p + 1 ≤ c ∧ c < offAt tD.E p + 1 + Expr.arity el := by
  obtain ⟨hv, _, hs⟩ := c1HidTurns_root_facts X H h tD hΔ
  have he : CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 (tD.Δ.term 𝐊₀)) = some (⟨[], [], tD.E⟩, tD.ps) := tD.hE
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
  have hsum : ((entryVarCounts tD.Δ.family).map Prod.snd).sum = tD.ps.length := by
    rw [← CExpr.length_varKinds _ _ _ he, varKinds_disc 𝐂 r.program tD.Δ hv hs, discPrunedFamily_nopr,
      List.length_flatMap, entryVarCounts, List.map_map]
    rfl
  have hnd : ((entryVarCounts tD.Δ.family).map Prod.fst).Nodup := by
    rw [entryVarCounts, List.map_map]
    exact nodup_family tD.Δ
  obtain ⟨e, hem, hJ⟩ := entryVar_cover _ hnd (J := j) (by rw [hsum]; exact j.isLt)
  obtain ⟨⟨d, p⟩, hdm, rfl⟩ := List.mem_map.mp hem
  -- the entry carries a variable, so it is an entry of Rule 1 with a local tensor
  have hcnt := (varPosition_disc 𝐂 r.program hv hs hdm).2
  have hpos : 0 < entryVarCount (entryVarCounts tD.Δ.family) p := by
    simp only [entryVarIds, List.mem_range'_1] at hJ
    omega
  obtain ⟨u, l, b, rfl⟩ : ∃ u l b, d = Disc.local u (some l) b := by
    cases d with
    | «local» u' lam b' => cases lam with
      | none => simp [hcnt, siteVarWeight, discLocals] at hpos
      | some l' => exact ⟨u', l', b', rfl⟩
    | wrap => simp [hcnt, siteVarWeight, discLocals] at hpos
    | bend => simp [hcnt, siteVarWeight, discLocals] at hpos
    | pairing => simp [hcnt, siteVarWeight, discLocals] at hpos
    | bendFront => simp [hcnt, siteVarWeight, discLocals] at hpos
  obtain ⟨t, ht⟩ := List.getElem?_of_mem hdm
  obtain ⟨h₁, -⟩ := varPosition_local 𝐂 r.program hv hs hdm
  obtain ⟨⟨a, b', el⟩, qs, hl, -, -, -⟩ := h₁.expansion he
  have h₀ : VarsAt (.comp (𝐟𝐥 l) (𝐟𝐥 (b.term 𝐊₀))) (𝐟𝐥 (tD.Δ.term 𝐊₀)) p
      (entryVarBase (entryVarCounts tD.Δ.family) p) := (varPosition_disc 𝐂 r.program hv hs hdm).1
  have hw := entryVarIds_local 𝐂 r.program hv hs hdm he j
  rw [h₀.leftOffset he, h₁.arity he hl] at hw
  refine ⟨t, u, l, b, p, ht, a, b', el, qs, hl, ?_⟩
  rw [← hj]
  exact hw.mp hJ

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐰" => runWs X Cp r

open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run inProgram
  inProgram_run entProgram entProgram_run enumProgram enumProgram_run filterWithProgram filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run
  optCaseE optCaseE_run leP leP_run ltP ltP_run subP subP_run addP addP_run)

/-! ## The entry search at given tokens -/

section Search

variable (toksP : Program (Input D) (List (DTok (plusDataAt X 𝐑 𝐞𝐱))) (InputBits D) (dtoksBits _))
  (lensP : Program (Input D) (List ℕ) (InputBits D) LNB)

set_option maxHeartbeats 4800000 in
/-- **The entry search prints the entry of Rule 1 whose local window holds a coordinate**, at any programs of the
tokens of a symbolic disc spelling the disc with seams of the root and of the lengths of the words. -/
theorem c1EntP_run_root {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root) {Δs : SDisc (plusDataAt X 𝐑 𝐞𝐱)}
    (hDR : DRel 𝐂 r.program Δs tD.Δ) (ht : toksP.run x = Disc.stoks 𝐂 r.program Δs)
    (hlens : lensP.run x = wordLens (𝐂.plusProgram r.program))
    {t : ℕ} {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step}
    {a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} {el : Expr (plusRD X 𝐑 𝐞𝐱).signature a b'} {qs : List ℕ}
    (hft : tD.Δ.family[t]? = some (Disc.local u (some l) b, p))
    (hl : CExpr.expandVars 𝐗 𝐰 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs))
    (jD : ℕ) (hlo : offAt tD.E p + 1 ≤ jD) (hhi : jD < offAt tD.E p + 1 + Expr.arity el) :
    (c1EntP lensP toksP).run (x, jD) = (t, jD - 1 - offAt tD.E p) := by
  have hdv : tD.Δ.Valid 𝐊₀ := (c1HidTurns_root_facts X H h tD hΔ).1
  -- the position program at an entry
  have hpos : ∀ (e : ℕ × (List Step × DTok (plusDataAt X 𝐑 𝐞𝐱))),
      (c1PosP lensP toksP).run (e, (x, jD)) =
        ((tD.Δ.term 𝐊₀).sub (e.2.1 ++ [Step.compL])).map fun _ =>
          (offAt tD.E (e.2.1 ++ [Step.compL]), subArity tD.E (e.2.1 ++ [Step.compL])) := by
    intro e
    have := coRootPos_spec X toksP lensP c1XP c1QP (e, (x, jD)) tD hDR
      (by rw [c1XP_run]; exact ht) (by rw [c1XP_run]; exact hlens)
    rw [c1QP_run] at this
    exact this
  -- the window of the entry `t`
  have hmem : (Disc.local u (some l) b, p) ∈ tD.Δ.family := List.mem_of_getElem? hft
  have hsub := Disc.family_sub_term 𝐊₀ tD.Δ _ hmem
  have hp : compressedSub (𝐟𝐥 (Disc.term 𝐊₀ tD.Δ)) p = some (.comp (𝐟𝐥 l) (𝐟𝐥 (Body.term 𝐊₀ b))) :=
    compressedSub_flatten hsub
  have ho : offAt tD.E (p ++ [Step.compL]) = offAt tD.E p + 1 := compressedSub_offAt_left hp tD.hE
  have hsa : subArity tD.E (p ++ [Step.compL]) = Expr.arity el := by
    rw [compressedSub_subArity hp tD.hE, arityC_eq 𝐰 hl]
  have hsl : (tD.Δ.term 𝐊₀).sub (p ++ [Step.compL]) = some l := by
    rw [Term.sub_append _ p _ _ hsub]; simp [Disc.term, Term.sub]
  -- the family of the symbolic disc
  have hrel := family_rel _ _ hDR
  have hlen := hrel.length_eq
  have hnd := nodup_family tD.Δ
  have hfam := coFamP_run (toksP.comp (projectFirst (InputBits D) NB)) 𝐂 r.program Δs (x, jD)
    (by rw [Program.comp_run, projectFirst_run]; exact ht)
  have htl : t < tD.Δ.family.length := (List.getElem?_eq_some_iff.mp hft).1
  -- the test holds at `t` only
  have htest : ∀ k (hk : k < (famToks 𝐂 r.program Δs.family).length),
      (c1TestP lensP toksP).run ((k + 0, (famToks 𝐂 r.program Δs.family)[k]), (x, jD)) = true ↔ k + 0 = t := by
    intro k hk
    have hk' : k < tD.Δ.family.length := by simp [famToks] at hk; omega
    obtain ⟨⟨dk, qk⟩, hdk⟩ : ∃ e, tD.Δ.family[k]? = some e := ⟨_, List.getElem?_eq_getElem hk'⟩
    obtain ⟨⟨dsk, qsk⟩, hdsk, hqk, hRk⟩ := forall₂_getElem?_right hrel hdk
    simp only at hqk hRk
    subst hqk
    have hfk : (famToks 𝐂 r.program Δs.family)[k] = (qsk, (Disc.stoks 𝐂 r.program dsk).headD dtokNil) := by
      simp [famToks, List.getElem?_eq_some_iff.mp hdsk |>.2]
    rw [c1TestP_run, hfk, hpos]
    simp only [Nat.add_zero]
    constructor
    · intro hT
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
      obtain ⟨hT1, hT2⟩ := hT
      obtain ⟨p₁, l₁, b₁, rfl⟩ := (stoks_head_tag 𝐂 r.program dsk).mp hT1
      obtain ⟨u₂, l₂, b₂, rfl⟩ : ∃ u₂ l₂ b₂, dk = .local u₂ (some l₂) b₂ := by
        cases dk with
        | «local» p' lam b'' => cases lam with
          | none => exact absurd hRk (by simp [DiscRel])
          | some l' => exact ⟨_, _, _, rfl⟩
        | wrap => exact absurd hRk (by simp [DiscRel])
        | bend => exact absurd hRk (by simp [DiscRel])
        | pairing => exact absurd hRk (by simp [DiscRel])
        | bendFront => exact absurd hRk (by simp [DiscRel])
      have hmk : (Disc.local u₂ (some l₂) b₂, qsk) ∈ tD.Δ.family := List.mem_of_getElem? hdk
      cases hs : (tD.Δ.term 𝐊₀).sub (qsk ++ [Step.compL]) with
      | none => rw [hs] at hT2; simp [c1Win] at hT2
      | some _ =>
        rw [hs] at hT2
        simp only [Option.map_some, c1Win, Bool.and_eq_true, decide_eq_true_eq] at hT2
        have hq : qsk = p := by
          rcases window_prefix tD.E (qsk ++ [Step.compL]) (p ++ [Step.compL]) jD hT2.1 hT2.2
              (by rw [ho]; omega) (by rw [ho, hsa]; omega) with hpre | hpre
          · exact c1Pos_unique 𝐊₀ hdv hmk hmem hpre
          · exact (c1Pos_unique 𝐊₀ hdv hmem hmk hpre).symm
        subst hq
        have h1 : (tD.Δ.family.map Prod.snd)[k]? = some qsk := by simp [hdk]
        have h2 : (tD.Δ.family.map Prod.snd)[t]? = some qsk := by simp [hft]
        rw [List.getElem?_eq_getElem (by simpa using hk')] at h1
        rw [List.getElem?_eq_getElem (by simpa using htl)] at h2
        exact (hnd.getElem_inj_iff).mp ((Option.some.inj h1).trans (Option.some.inj h2).symm)
    · rintro rfl
      rw [hft] at hdk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hdk)
      have hT1 : ((Disc.stoks 𝐂 r.program dsk).headD dtokNil).1 = 1 := by
        rw [stoks_head_tag]
        cases dsk with
        | «local» p' lam b'' => cases lam with
          | none => exact absurd hRk (by simp [DiscRel])
          | some l' => exact ⟨_, _, _, rfl⟩
        | wrap => exact absurd hRk (by simp [DiscRel])
        | bend => exact absurd hRk (by simp [DiscRel])
        | pairing => exact absurd hRk (by simp [DiscRel])
        | bendFront => exact absurd hRk (by simp [DiscRel])
      rw [hsl]
      simp only [hT1, decide_true, Option.map_some, c1Win, ho, hsa, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      omega
  -- the run
  have hlenF : (famToks 𝐂 r.program Δs.family).length = tD.Δ.family.length := by simp [famToks, hlen]
  have hflt := filter_mapIdx_single (fun e => (c1TestP lensP toksP).run (e, (x, jD))) t
    (famToks 𝐂 r.program Δs.family) 0 htest (Nat.zero_le _) (by rw [hlenF]; omega)
  have hmi : ((famToks 𝐂 r.program Δs.family).mapIdx fun k a => (k + 0, a)) =
      (famToks 𝐂 r.program Δs.family).mapIdx fun k a => (k, a) := rfl
  simp only [c1EntP, getDP_run, natProgram_run, mapWithProgram_run, filterWithProgram_run, enumProgram_run]
  rw [hfam, ← hmi, hflt]
  obtain ⟨⟨dt, qt⟩, hdt⟩ : ∃ e, (famToks 𝐂 r.program Δs.family)[t]? = some e :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlenF]; exact htl)⟩
  obtain ⟨⟨dst, qst⟩, hdst, hqt, -⟩ := forall₂_getElem?_right hrel hft
  have hqt' : dt = p := by
    simp only [famToks, List.getElem?_map, hdst, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdt
    simp only at hqt
    rw [← hdt.1, hqt]
  simp only [Nat.sub_zero, hdt, Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
    List.getD_cons_zero, c1OutP_run, hpos, hqt', hsl, Option.map_some, Option.getD_some, ho]
  congr 1
  omega

/-- The position program at an entry of the family, at given tokens. -/
theorem c1PosP_root {x : Input D} {r : Record} (tD : PlusDiscText X Cp r) {Δs : SDisc (plusDataAt X 𝐑 𝐞𝐱)}
    (hDR : DRel 𝐂 r.program Δs tD.Δ) (ht : toksP.run x = Disc.stoks 𝐂 r.program Δs)
    (hlens : lensP.run x = wordLens (𝐂.plusProgram r.program)) (jD : ℕ)
    (e : ℕ × (List Step × DTok (plusDataAt X 𝐑 𝐞𝐱))) :
    (c1PosP lensP toksP).run (e, (x, jD)) =
      ((tD.Δ.term 𝐊₀).sub (e.2.1 ++ [Step.compL])).map fun _ =>
        (offAt tD.E (e.2.1 ++ [Step.compL]), subArity tD.E (e.2.1 ++ [Step.compL])) := by
  have := coRootPos_spec X toksP lensP c1XP c1QP (e, (x, jD)) tD hDR
    (by rw [c1XP_run]; exact ht) (by rw [c1XP_run]; exact hlens)
  rw [c1QP_run] at this
  exact this

/-- The window of the local tensor of an entry of Rule 1 of the family: the coordinate and the number of labels at the
position of the local tensor. -/
theorem c1LocalWindow_root {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step}
    (hmem : (Disc.local u (some l) b, p) ∈ tD.Δ.family) :
    ∃ (a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)) (el : Expr (plusRD X 𝐑 𝐞𝐱).signature a b') (qs : List ℕ),
      CExpr.expandVars 𝐗 𝐰 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs) ∧
      offAt tD.E (p ++ [Step.compL]) = offAt tD.E p + 1 ∧ subArity tD.E (p ++ [Step.compL]) = Expr.arity el ∧
      (tD.Δ.term 𝐊₀).sub (p ++ [Step.compL]) = some l := by
  obtain ⟨hv, _, hs⟩ := c1HidTurns_root_facts X H h tD hΔ
  have he : CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 (tD.Δ.term 𝐊₀)) = some (⟨[], [], tD.E⟩, tD.ps) := tD.hE
  obtain ⟨h₁, -⟩ := varPosition_local 𝐂 r.program hv hs hmem
  obtain ⟨⟨a, b', el⟩, qs, hl, -, -, -⟩ := h₁.expansion he
  have hsub := Disc.family_sub_term 𝐊₀ tD.Δ _ hmem
  have hp : compressedSub (𝐟𝐥 (Disc.term 𝐊₀ tD.Δ)) p = some (.comp (𝐟𝐥 l) (𝐟𝐥 (Body.term 𝐊₀ b))) :=
    compressedSub_flatten hsub
  refine ⟨a, b', el, qs, hl, compressedSub_offAt_left hp tD.hE, ?_, ?_⟩
  · rw [compressedSub_subArity hp tD.hE, arityC_eq 𝐰 hl]
  · rw [Term.sub_append _ p _ _ hsub]; simp [Disc.term, Term.sub]

/-- Two expansions of one expression have the same number of labels. -/
theorem c1_arity_of_expand_eq {n : ℕ} {S : CouponSignature n} {Xc : CompressedExpansion S} {ws : WordProgram}
    {c : CExpr S} {a b a' b' : List (Fin n)} {e : Expr S a b} {e' : Expr S a' b'} {qs qs' : List ℕ}
    (h : CExpr.expandVars Xc ws c = some (⟨a, b, e⟩, qs)) (h' : CExpr.expandVars Xc ws c = some (⟨a', b', e'⟩, qs')) :
    Expr.arity e = Expr.arity e' := by
  rw [h] at h'
  have := congrArg (Option.map fun z : (Σ u v, Expr S u v) × List ℕ => Expr.arity z.1.2.2) h'
  simpa using this

set_option maxHeartbeats 4800000 in
/-- **An entry passing the test of the search is an entry of Rule 1 whose local window holds the coordinate.** -/
theorem c1TestP_root_sound {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root) {Δs : SDisc (plusDataAt X 𝐑 𝐞𝐱)}
    (hDR : DRel 𝐂 r.program Δs tD.Δ) (ht : toksP.run x = Disc.stoks 𝐂 r.program Δs)
    (hlens : lensP.run x = wordLens (𝐂.plusProgram r.program)) (jD : ℕ) {k : ℕ}
    (hk : k < (famToks 𝐂 r.program Δs.family).length)
    (hT : (c1TestP lensP toksP).run ((k, (famToks 𝐂 r.program Δs.family)[k]), (x, jD)) = true) :
    ∃ (u : Word) (l : Term Letter 𝐀) (b : Body Letter 𝐀) (p : List Step),
      tD.Δ.family[k]? = some (Disc.local u (some l) b, p) ∧
      ∃ (a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)) (el : Expr (plusRD X 𝐑 𝐞𝐱).signature a b') (qs : List ℕ),
        CExpr.expandVars 𝐗 𝐰 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs) ∧
        offAt tD.E p + 1 ≤ jD ∧ jD < offAt tD.E p + 1 + Expr.arity el := by
  have hrel := family_rel _ _ hDR
  have hlen := hrel.length_eq
  have hk' : k < tD.Δ.family.length := by simp [famToks] at hk; omega
  obtain ⟨⟨dk, qk⟩, hdk⟩ : ∃ e, tD.Δ.family[k]? = some e := ⟨_, List.getElem?_eq_getElem hk'⟩
  obtain ⟨⟨dsk, qsk⟩, hdsk, hqk, hRk⟩ := forall₂_getElem?_right hrel hdk
  simp only at hqk hRk
  subst hqk
  have hfk : (famToks 𝐂 r.program Δs.family)[k] = (qsk, (Disc.stoks 𝐂 r.program dsk).headD dtokNil) := by
    simp [famToks, List.getElem?_eq_some_iff.mp hdsk |>.2]
  rw [c1TestP_run, hfk, c1PosP_root X toksP lensP tD hDR ht hlens] at hT
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
  obtain ⟨hT1, hT2⟩ := hT
  obtain ⟨p₁, l₁, b₁, rfl⟩ := (stoks_head_tag 𝐂 r.program dsk).mp hT1
  obtain ⟨u₂, l₂, b₂, rfl⟩ : ∃ u₂ l₂ b₂, dk = .local u₂ (some l₂) b₂ := by
    cases dk with
    | «local» p' lam b'' => cases lam with
      | none => exact absurd hRk (by simp [DiscRel])
      | some l' => exact ⟨_, _, _, rfl⟩
    | wrap => exact absurd hRk (by simp [DiscRel])
    | bend => exact absurd hRk (by simp [DiscRel])
    | pairing => exact absurd hRk (by simp [DiscRel])
    | bendFront => exact absurd hRk (by simp [DiscRel])
  have hmk : (Disc.local u₂ (some l₂) b₂, qsk) ∈ tD.Δ.family := List.mem_of_getElem? hdk
  obtain ⟨a, b', el, qs, hl, ho, hsa, hsl⟩ := c1LocalWindow_root X H h tD hΔ hmk
  rw [hsl] at hT2
  simp only [Option.map_some, c1Win, Bool.and_eq_true, decide_eq_true_eq, ho, hsa] at hT2
  exact ⟨u₂, l₂, b₂, qsk, hdk, a, b', el, qs, hl, by omega, by omega⟩

set_option maxHeartbeats 4800000 in
/-- **An entry of Rule 1 whose local window holds the coordinate passes the test of the search.** -/
theorem c1TestP_root_complete {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root) {Δs : SDisc (plusDataAt X 𝐑 𝐞𝐱)}
    (hDR : DRel 𝐂 r.program Δs tD.Δ) (ht : toksP.run x = Disc.stoks 𝐂 r.program Δs)
    (hlens : lensP.run x = wordLens (𝐂.plusProgram r.program))
    {t : ℕ} {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step}
    {a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} {el : Expr (plusRD X 𝐑 𝐞𝐱).signature a b'} {qs : List ℕ}
    (hft : tD.Δ.family[t]? = some (Disc.local u (some l) b, p))
    (hl : CExpr.expandVars 𝐗 𝐰 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs))
    (jD : ℕ) (hlo : offAt tD.E p + 1 ≤ jD) (hhi : jD < offAt tD.E p + 1 + Expr.arity el) :
    ∃ ht' : t < (famToks 𝐂 r.program Δs.family).length,
      (c1TestP lensP toksP).run ((t, (famToks 𝐂 r.program Δs.family)[t]), (x, jD)) = true := by
  have hrel := family_rel _ _ hDR
  have hlen := hrel.length_eq
  have htl : t < tD.Δ.family.length := (List.getElem?_eq_some_iff.mp hft).1
  have ht' : t < (famToks 𝐂 r.program Δs.family).length := by simp [famToks, hlen, htl]
  refine ⟨ht', ?_⟩
  obtain ⟨⟨dst, qst⟩, hdst, hqt, hRt⟩ := forall₂_getElem?_right hrel hft
  simp only at hqt hRt
  subst hqt
  have hft' : (famToks 𝐂 r.program Δs.family)[t] = (qst, (Disc.stoks 𝐂 r.program dst).headD dtokNil) := by
    simp [famToks, List.getElem?_eq_some_iff.mp hdst |>.2]
  have hmem : (Disc.local u (some l) b, qst) ∈ tD.Δ.family := List.mem_of_getElem? hft
  obtain ⟨a₀, b₀, el₀, qs₀, hl₀, ho, hsa, hsl⟩ := c1LocalWindow_root X H h tD hΔ hmem
  have har := c1_arity_of_expand_eq hl hl₀
  have hT1 : ((Disc.stoks 𝐂 r.program dst).headD dtokNil).1 = 1 := by
    rw [stoks_head_tag]
    cases dst with
    | «local» p' lam b'' => cases lam with
      | none => exact absurd hRt (by simp [DiscRel])
      | some l' => exact ⟨_, _, _, rfl⟩
    | wrap => exact absurd hRt (by simp [DiscRel])
    | bend => exact absurd hRt (by simp [DiscRel])
    | pairing => exact absurd hRt (by simp [DiscRel])
    | bendFront => exact absurd hRt (by simp [DiscRel])
  rw [c1TestP_run, hft', c1PosP_root X toksP lensP tD hDR ht hlens, hsl]
  simp only [hT1, decide_true, Option.map_some, c1Win, ho, hsa, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq]
  omega

/-- The place of a number in an interval of numbers holding it. -/
theorem c1_idxOf_range' {s n J : ℕ} (h : J ∈ List.range' s n) : (List.range' s n).idxOf J = J - s := by
  rw [List.mem_range'_1] at h
  have hl : J - s < (List.range' s n).length := by simp; omega
  have hg : (List.range' s n)[J - s] = J := by rw [List.getElem_range']; omega
  conv_lhs => rw [← hg]
  exact (List.nodup_range' (s := s) (n := n)).idxOf_getElem _ hl

variable (lamC : Program (Input D × ℕ) (CExpr (plusRD X 𝐑 𝐞𝐱).signature) (prodBitEncoding (InputBits D) NB)
    compressBits)
  (csP : Program (Input D) (List (List Step × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding stepsBits NB)))
  (posP : Program (Input D × ℕ) (List Step) (prodBitEncoding (InputBits D) NB) stepsBits)

/-- The index of the entry found by the search. -/
def c1EntIdxP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB :=
  (projectFirst NB NB).comp (c1EntP lensP toksP)

/-- The place of the coordinate in the window of the entry found. -/
def c1EntPlaceP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB :=
  (projectSecond NB NB).comp (c1EntP lensP toksP)

/-- **The test of the entry found**: the entry found by the search passes its test at the coordinate. -/
def c1TestAtP : Program (Input D × ℕ) Bool (prodBitEncoding (InputBits D) NB) BB :=
  (c1TestP lensP toksP).comp (((c1EntIdxP X toksP lensP).fanout
    (getDP (c1EntIdxP X toksP lensP) (coFamP (toksP.comp (projectFirst (InputBits D) NB))) ([], dtokNil))).fanout
    (Program.identity _))

/-- **The local variables of the entry found**: the coordinates of the variables of its local tensor. -/
def c1EntVarsP : Program (Input D × ℕ) (List ℕ) (prodBitEncoding (InputBits D) NB) (listBitEncoding NB) :=
  ecVarsP (c1AnnP X (lamC.comp ((projectFirst (InputBits D) NB).fanout (c1EntIdxP X toksP lensP)))
    (lensP.comp (projectFirst (InputBits D) NB)))

/-- **Is a coordinate a variable of the text**: the entry found passes its test and the place of the coordinate is a
local variable. -/
def c1IsVarP : Program (Input D × ℕ) Bool (prodBitEncoding (InputBits D) NB) BB :=
  andP (c1TestAtP X toksP lensP) (memP (c1EntPlaceP X toksP lensP) (c1EntVarsP X toksP lensP lamC))

/-- **The variable at a coordinate**: the first variable index of the entry found and the place of the coordinate
among its local variables. -/
def c1VarAtP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB :=
  addP (entryVarBaseP (csP.comp (projectFirst (InputBits D) NB))
      (posP.comp ((projectFirst (InputBits D) NB).fanout (c1EntIdxP X toksP lensP))))
    ((firstIndexFramedList natBitEncoding).comp
      ((c1EntPlaceP X toksP lensP).fanout (c1EntVarsP X toksP lensP lamC)))

set_option maxHeartbeats 4800000 in
/-- **At a variable of the closed text of the disc with seams of the root, the test holds and the variable index is
printed.** -/
theorem c1IsVarP_var {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root) {Δs : SDisc (plusDataAt X 𝐑 𝐞𝐱)}
    (hDR : DRel 𝐂 r.program Δs tD.Δ) (ht : toksP.run x = Disc.stoks 𝐂 r.program Δs)
    (hlens : lensP.run x = wordLens (𝐂.plusProgram r.program))
    (hlam : ∀ {t : ℕ} {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step},
      tD.Δ.family[t]? = some (Disc.local u (some l) b, p) → lamC.run (x, t) = 𝐟𝐥 l)
    (hcs : csP.run x = entryVarCounts tD.Δ.family)
    (hpos : ∀ {t : ℕ} {e : Disc Letter 𝐀 × List Step}, tD.Δ.family[t]? = some e → posP.run (x, t) = e.2)
    {c : ℕ} (hc : c ∈ tD.ps) :
    (c1IsVarP X toksP lensP lamC).run (x, c) = true ∧
      (c1VarAtP X toksP lensP lamC csP posP).run (x, c) = tD.ps.idxOf c := by
  obtain ⟨hv, _, hs⟩ := c1HidTurns_root_facts X H h tD hΔ
  have he : CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 (tD.Δ.term 𝐊₀)) = some (⟨[], [], tD.E⟩, tD.ps) := tD.hE
  obtain ⟨t, u, l, b, p, hft, a, b', el, qs, hl, hlo, hhi⟩ := c1Var_window_root X H h tD hΔ hc
  have hent := c1EntP_run_root X H toksP lensP h tD hΔ hDR ht hlens hft hl c hlo hhi
  have hidx : (c1EntIdxP X toksP lensP).run (x, c) = t := by
    simp only [c1EntIdxP, Program.comp_run, hent, projectFirst_run]
  have hplace : (c1EntPlaceP X toksP lensP).run (x, c) = c - 1 - offAt tD.E p := by
    simp only [c1EntPlaceP, Program.comp_run, hent, projectSecond_run]
  have hfam := coFamP_run (toksP.comp (projectFirst (InputBits D) NB)) 𝐂 r.program Δs (x, c)
    (by rw [Program.comp_run, projectFirst_run]; exact ht)
  obtain ⟨htl, htest⟩ := c1TestP_root_complete X H toksP lensP h tD hΔ hDR ht hlens hft hl c hlo hhi
  have htestAt : (c1TestAtP X toksP lensP).run (x, c) = true := by
    simp only [c1TestAtP, Program.comp_run, Program.fanout_run, getDP_run, hidx, hfam, Program.identity_run,
      List.getD_eq_getElem _ _ htl]
    exact htest
  have hmem : (Disc.local u (some l) b, p) ∈ tD.Δ.family := List.mem_of_getElem? hft
  have hqs : (c1EntVarsP X toksP lensP lamC).run (x, c) = qs := by
    simp only [c1EntVarsP, ecVarsP_run, c1AnnP_run, Program.comp_run, Program.fanout_run, projectFirst_run, hidx,
      hlam hft, hlens]
    exact (vars_eq_ecVars (coLW_valid X 𝐑 𝐞𝐱 𝐖) (𝐟𝐥 l) hl).symm
  obtain ⟨hw1, hw2, -⟩ := c1Win_root X H h tD hΔ hmem hl
  obtain ⟨J, hJ⟩ := List.mem_iff_get.mp hc
  have hk : c - 1 - offAt tD.E p < Expr.arity el := by omega
  have hck : c - 1 - offAt tD.E p + 1 + offAt tD.E p = c := by omega
  have hkq : c - 1 - offAt tD.E p ∈ qs := (hw1 _ hk).mpr ⟨J, by rw [hJ, hck]⟩
  refine ⟨?_, ?_⟩
  · simp only [c1IsVarP, andP_run, htestAt, memP_run, hplace, hqs, hkq, decide_true, Bool.true_and]
  · have hJi := hw2 J _ hk (by rw [hJ, hck])
    -- the variable index lies in the interval of the entry
    obtain ⟨h₁, hcnt⟩ := varPosition_local 𝐂 r.program hv hs hmem
    have h₀ : VarsAt (.comp (𝐟𝐥 l) (𝐟𝐥 (b.term 𝐊₀))) (𝐟𝐥 (tD.Δ.term 𝐊₀)) p
        (entryVarBase (entryVarCounts tD.Δ.family) p) := (varPosition_disc 𝐂 r.program hv hs hmem).1
    have hwin := entryVarIds_local 𝐂 r.program hv hs hmem he J
    rw [h₀.leftOffset he, h₁.arity he hl] at hwin
    have hJin : (J : ℕ) ∈ entryVarIds (entryVarCounts tD.Δ.family) p := hwin.mpr (by rw [hJ]; omega)
    have hids : entryVarIds (entryVarCounts tD.Δ.family) p =
        List.range' (entryVarBase (entryVarCounts tD.Δ.family) p) qs.length := by
      rw [entryVarIds, hcnt, CExpr.length_varKinds _ _ _ hl]
    rw [hids] at hJin hJi
    rw [c1_idxOf_range' hJin] at hJi
    have hJ' : tD.ps.idxOf c = J := by
      rw [← hJ, List.get_eq_getElem]
      have hnd : tD.ps.Nodup := (CExpr.expandVars_spec _ _ _ tD.hE).1.imp ne_of_lt
      exact hnd.idxOf_getElem _ _
    have hbase : (entryVarBase (entryVarCounts tD.Δ.family) p) ≤ J := (List.mem_range'_1.mp hJin).1
    simp only [c1VarAtP, addP_run, entryVarBaseP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
      hcs, hidx, hpos hft, firstIndexFramedList_run, hplace, hqs]
    rw [hJ', ← hJi]
    omega

set_option maxHeartbeats 4800000 in
/-- **Off the variables of the closed text of the disc with seams of the root, the test fails.** -/
theorem c1IsVarP_nonvar {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root) {Δs : SDisc (plusDataAt X 𝐑 𝐞𝐱)}
    (hDR : DRel 𝐂 r.program Δs tD.Δ) (ht : toksP.run x = Disc.stoks 𝐂 r.program Δs)
    (hlens : lensP.run x = wordLens (𝐂.plusProgram r.program))
    (hlam : ∀ {t : ℕ} {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step},
      tD.Δ.family[t]? = some (Disc.local u (some l) b, p) → lamC.run (x, t) = 𝐟𝐥 l)
    {c : ℕ} (hc : c ∉ tD.ps) :
    (c1IsVarP X toksP lensP lamC).run (x, c) = false := by
  have hfam := coFamP_run (toksP.comp (projectFirst (InputBits D) NB)) 𝐂 r.program Δs (x, c)
    (by rw [Program.comp_run, projectFirst_run]; exact ht)
  by_cases hwin : ∃ (t : ℕ) (u : Word) (l : Term Letter 𝐀) (b : Body Letter 𝐀) (p : List Step),
      tD.Δ.family[t]? = some (Disc.local u (some l) b, p) ∧
      ∃ (a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)) (el : Expr (plusRD X 𝐑 𝐞𝐱).signature a b') (qs : List ℕ),
        CExpr.expandVars 𝐗 𝐰 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs) ∧
        offAt tD.E p + 1 ≤ c ∧ c < offAt tD.E p + 1 + Expr.arity el
  · obtain ⟨t, u, l, b, p, hft, a, b', el, qs, hl, hlo, hhi⟩ := hwin
    have hent := c1EntP_run_root X H toksP lensP h tD hΔ hDR ht hlens hft hl c hlo hhi
    have hidx : (c1EntIdxP X toksP lensP).run (x, c) = t := by
      simp only [c1EntIdxP, Program.comp_run, hent, projectFirst_run]
    have hplace : (c1EntPlaceP X toksP lensP).run (x, c) = c - 1 - offAt tD.E p := by
      simp only [c1EntPlaceP, Program.comp_run, hent, projectSecond_run]
    have hmem : (Disc.local u (some l) b, p) ∈ tD.Δ.family := List.mem_of_getElem? hft
    have hqs : (c1EntVarsP X toksP lensP lamC).run (x, c) = qs := by
      simp only [c1EntVarsP, ecVarsP_run, c1AnnP_run, Program.comp_run, Program.fanout_run, projectFirst_run, hidx,
        hlam hft, hlens]
      exact (vars_eq_ecVars (coLW_valid X 𝐑 𝐞𝐱 𝐖) (𝐟𝐥 l) hl).symm
    obtain ⟨hw1, -, -⟩ := c1Win_root X H h tD hΔ hmem hl
    have hk : c - 1 - offAt tD.E p < Expr.arity el := by omega
    have hck : c - 1 - offAt tD.E p + 1 + offAt tD.E p = c := by omega
    have hkq : c - 1 - offAt tD.E p ∉ qs := fun hq => by
      obtain ⟨J, hJ⟩ := (hw1 _ hk).mp hq
      rw [hck] at hJ
      exact hc (hJ ▸ List.get_mem _ _)
    simp only [c1IsVarP, andP_run, memP_run, hplace, hqs, hkq, decide_false, Bool.and_false]
  · have htestAt : (c1TestAtP X toksP lensP).run (x, c) = false := by
      simp only [c1TestAtP, Program.comp_run, Program.fanout_run, getDP_run, hfam, Program.identity_run]
      generalize (c1EntIdxP X toksP lensP).run (x, c) = k
      by_cases hk : k < (famToks 𝐂 r.program Δs.family).length
      · rw [List.getD_eq_getElem _ _ hk]
        cases hT : (c1TestP lensP toksP).run ((k, (famToks 𝐂 r.program Δs.family)[k]), (x, c))
        · rfl
        · exact absurd ⟨k, c1TestP_root_sound X H toksP lensP h tD hΔ hDR ht hlens c hk hT⟩ hwin
      · rw [List.getD_eq_default _ _ (by omega), c1TestP_run]
        simp [dtokNil]
    simp only [c1IsVarP, andP_run, htestAt, Bool.false_and]

variable (kD : Program (Input D) (List CToken) (InputBits D) TB)
  (fP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB)

/-- **The pair index of a coordinate of the disc with seams of the root**, as a program: at a variable of the text the
odd index of the variable of the expansion read there (`plusVarTauP`), elsewhere twice the turn index printed by `fP`
(`plusTurnTauP`). -/
def c1PairIdxDP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB :=
  ifProgram (c1IsVarP X toksP lensP lamC)
    ((plusVarTauP X H.concrete kD).comp ((projectFirst (InputBits D) NB).fanout (c1VarAtP X toksP lensP lamC csP posP)))
    (plusTurnTauP fP)

set_option maxHeartbeats 4800000 in
/-- **The program prints the pair index of every variable and every turn coordinate of the disc with seams of the
root** (`plusTurnTau` at the turn indices printed by `fP`): at the variable `w` of the disc read off the variable `v` of
the expansion, `2 v + 1`; at a turn coordinate off the variables, twice the turn index printed there. -/
theorem c1PairIdxDP_spec {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {tT : PlusClosedText X Cp r} (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    {Δs : SDisc (plusDataAt X 𝐑 𝐞𝐱)}
    (hDR : DRel 𝐂 r.program Δs tD.Δ) (ht : toksP.run x = Disc.stoks 𝐂 r.program Δs)
    (hlens : lensP.run x = wordLens (𝐂.plusProgram r.program))
    (hlam : ∀ {t : ℕ} {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step},
      tD.Δ.family[t]? = some (Disc.local u (some l) b, p) → lamC.run (x, t) = 𝐟𝐥 l)
    (hcs : csP.run x = entryVarCounts tD.Δ.family)
    (hpos : ∀ {t : ℕ} {e : Disc Letter 𝐀 × List Step}, tD.Δ.family[t]? = some e → posP.run (x, t) = e.2)
    (B : PlusTextBridge tT.hE tD.hE) (keysD : List PlusVarKey) (hD : kD.run x = keysD.map keyTok)
    (hκ : ∀ w, B.κ w = keyVarMap (psT := tT.ps)
      (Record.textKeys 𝐂 (recordKit X Cp.tagPeriod) (rotTextKeys 𝐂 r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r)
      keysD w)
    (hlen : (Record.textKeys 𝐂 (recordKit X Cp.tagPeriod)
      (rotTextKeys 𝐂 r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r).length = tT.ps.length) :
    (∀ (w : Fin tD.ps.length) {v : Fin tT.ps.length}, B.κ w = some v →
        (c1PairIdxDP X H toksP lensP lamC csP posP kD fP).run (x, tD.ps.get w) = 2 * (v : ℕ) + 1 ∧
        plusTurnTau X B (fun j => fP.run (x, j)) (tD.ps.get w) =
          some ((c1PairIdxDP X H toksP lensP lamC csP posP kD fP).run (x, tD.ps.get w))) ∧
      ∀ {c : ℕ}, c ∉ tD.ps → c ∈ wordCoords 𝐰 𝐗 (plusWp X 𝐑 𝐞𝐱 𝐰) (𝐟𝐥 (Disc.term 𝐊₀ tD.Δ)) →
        (c1PairIdxDP X H toksP lensP lamC csP posP kD fP).run (x, c) = 2 * fP.run (x, c) ∧
        plusTurnTau X B (fun j => fP.run (x, j)) c =
          some ((c1PairIdxDP X H toksP lensP lamC csP posP kD fP).run (x, c)) := by
  refine ⟨fun w v hv => ?_, fun {c} hc hw => ?_⟩
  · have hmem : tD.ps.get w ∈ tD.ps := List.get_mem _ _
    obtain ⟨hvar, hidx⟩ := c1IsVarP_var X H toksP lensP lamC csP posP h tD hΔ hDR ht hlens hlam hcs hpos hmem
    have hnd : tD.ps.Nodup := (CExpr.expandVars_spec _ _ _ tD.hE).1.imp ne_of_lt
    have hw : tD.ps.idxOf (tD.ps.get w) = (w : ℕ) := by
      rw [List.get_eq_getElem]; exact hnd.idxOf_getElem _ _
    have hrun : (c1PairIdxDP X H toksP lensP lamC csP posP kD fP).run (x, tD.ps.get w) =
        (plusVarTauP X H.concrete kD).run (x, (w : ℕ)) := by
      simp only [c1PairIdxDP, ifProgram_run, hvar, ite_true, Program.comp_run, Program.fanout_run, projectFirst_run,
        hidx, hw]
    rw [hrun]
    exact plusVarTauP_eq X H.concrete kD h B keysD hD hκ hlen _ w hv
  · have hnv := c1IsVarP_nonvar X H toksP lensP lamC h tD hΔ hDR ht hlens hlam hc
    have hrun : (c1PairIdxDP X H toksP lensP lamC csP posP kD fP).run (x, c) = 2 * fP.run (x, c) := by
      simp only [c1PairIdxDP, ifProgram_run, hnv, Bool.false_eq_true, ite_false, plusTurnTauP_run]
    refine ⟨hrun, ?_⟩
    rw [hrun]
    unfold plusTurnTau
    rw [plusHidTau_turn B _ hw]
    rfl

end Search

end SymPlGH.Paper.Section14Record
