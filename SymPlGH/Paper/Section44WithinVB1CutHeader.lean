module

public import SymPlGH.Paper.Section44WithinVB1Cut
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeIds
public import SymPlGH.Decision.Compile.Bal.OddCol.ColInputs
public import SymPlGH.Decision.Compile.Bal.OddCol.SumSlots
public import SymPlGH.Decision.Compile.Bal.Graded.SupplyT

/-!
# Rule (VB1) at the completion of the cut table: the header and the generators of the whole category

Section 41.4, *Within the bounds*, (VB1), at the completion of the proof of Theorem 44.4: the first further identity
of the completion is the header of the layout of the column part, and the other further identities are required
identities, at most as many as these (`vb1Q_header`); the generators of the whole category are those of the
skeleton, whose slots are slots of the shape, at the flat codes of generators of the plain calculus when those of the
skeleton are (`vb1Q_catGens`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.PrintedRows

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Bounded SymPlGH.Decision.Compile.Bal.OddCol

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### Lists -/

/-- The slots `b, …, b + n - 1` are among the slots below `M` when `b + n ≤ M`. -/
theorem map_range_shift_sublist {β : Type*} (f : ℕ → β) {b n M : ℕ} (h : b + n ≤ M) :
    List.Sublist ((List.range n).map fun j => f (b + j)) ((List.range M).map f) := by
  have e1 : ((List.range n).map fun j => f (b + j)) = (List.range' b n).map f := by
    rw [List.range'_eq_map_range, List.map_map]
    rfl
  have e2 : List.range M = List.range' 0 b ++ (List.range' b n ++ List.range' (b + n) (M - b - n)) := by
    have h1 : List.range' b n ++ List.range' (b + n) (M - b - n) = List.range' b (n + (M - b - n)) :=
      List.range'_append_1
    have h2 : List.range' 0 b ++ List.range' (0 + b) (n + (M - b - n)) = List.range' 0 (b + (n + (M - b - n))) :=
      List.range'_append_1
    rw [Nat.zero_add] at h2
    rw [h1, h2, List.range_eq_range']
    congr 1
    omega
  rw [e1, e2, List.map_append, List.map_append]
  exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))

/-- **The identities of the decoding slots after the base are identities of slots of the shape**, when the base and
the number of decoding slots fit below `M`. -/
theorem decIdsAll_sublist (S : Shape) (g : GPart) (lay : Cols.ColsLayout) {base n M : ℕ} (h : base + n ≤ M) :
    List.Sublist (decIdsAll S g lay base n)
      ((decEntsLay S g lay).flatMap fun e => slotIdsOf M e.2.2.1 ++ slotIdsOf M e.2.2.2) := by
  unfold decIdsAll
  refine flatMap_sublist_of_forall fun e _ => ?_
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact (map_range_shift_sublist (fun k => ([(0, k, 0)], e.2.2.1)) h).append
    (map_range_shift_sublist (fun k => ([(0, k, 0)], e.2.2.2)) h)

/-- The pattern of the further identities of a completion among the required identities: the identities of the
branch move after the size identities, and three lists are replaced by larger ones. -/
theorem subperm_vb1Pattern {α : Type*} (a1 a2 a3 a4 d5 d6 d7 g8 g9 g10 g11 sl t7 t9 t12 : List α)
    (h7 : List.Sublist d7 t7) (h9 : List.Sublist g9 t9) (h12 : List.Sublist sl t12) :
    List.Subperm (a1 ++ (a2 ++ (a3 ++ (a4 ++ (d5 ++ (d6 ++ (d7 ++ (g8 ++ (g9 ++ (g10 ++ (g11 ++ sl)))))))))))
      (a1 ++ (a3 ++ (a4 ++ (a2 ++ (d5 ++ (d6 ++ (t7 ++ (g8 ++ (t9 ++ (g10 ++ (g11 ++ t12))))))))))) := by
  have hp : List.Perm (a2 ++ (a3 ++ (a4 ++ (d5 ++ (d6 ++ (d7 ++ (g8 ++ (g9 ++ (g10 ++ (g11 ++ sl))))))))))
      (a3 ++ (a4 ++ (a2 ++ (d5 ++ (d6 ++ (d7 ++ (g8 ++ (g9 ++ (g10 ++ (g11 ++ sl)))))))))) := by
    have := List.perm_append_comm_assoc a2 (a3 ++ a4) (d5 ++ (d6 ++ (d7 ++ (g8 ++ (g9 ++ (g10 ++ (g11 ++ sl)))))))
    simpa only [List.append_assoc] using this
  refine (hp.append_left a1).subperm.trans (List.Sublist.subperm ?_)
  refine (List.Sublist.refl a1).append ((List.Sublist.refl a3).append ((List.Sublist.refl a4).append
    ((List.Sublist.refl a2).append ((List.Sublist.refl d5).append ((List.Sublist.refl d6).append (h7.append
    ((List.Sublist.refl g8).append (h9.append ((List.Sublist.refl g10).append
    ((List.Sublist.refl g11).append h12))))))))))

/-- Extending a shape keeps the generators of its plain calculus. -/
theorem sharpItems_extend (s : Shape) (tl : List DSlot) (ex : List (List MTok × List MTok)) :
    (s.extend tl ex).sharpItems = s.sharpItems := by
  have h : ∀ c, (s.extend tl ex).rcode ((s.extend tl ex).odec c) = s.rcode (s.odec c) := by
    intro c
    have hn : (s.extend tl ex).nrem = s.nrem := rfl
    unfold Shape.odec Shape.rcode
    split_ifs <;> first | rfl | omega
  unfold Shape.sharpItems
  simp only [h]
  rfl

section ExtendEx

variable (t : Shape) (tl : List DSlot) (e₁ e₂ : List (List MTok × List MTok)) (g : GPart) (lay : Cols.ColsLayout)

/-- The letter table of a completion does not read its further identities. -/
theorem ltabOf_extend_ex : ltabOf (t.extend tl e₁).fillUniv g = ltabOf (t.extend tl e₂).fillUniv g := rfl

/-- The answer tests of a completion do not read its further identities. -/
theorem ansTestsAll_extend_ex :
    ansTestsAll (t.extend tl e₁).fillUniv g lay = ansTestsAll (t.extend tl e₂).fillUniv g lay := rfl

/-- The decoding entries of a completion do not read its further identities. -/
theorem decEntsLay_extend_ex :
    decEntsLay (t.extend tl e₁).fillUniv g lay = decEntsLay (t.extend tl e₂).fillUniv g lay := by
  have h := decEntsLay_withMEQ g (t.extend tl e₂).fillUniv e₁ (t.extend tl e₁).fillUniv.queries lay
  exact h

/-- The identities required by a grading part at a completion do not read its further identities. -/
theorem reqIds_extend_ex : reqIds (t.extend tl e₁).fillUniv g = reqIds (t.extend tl e₂).fillUniv g := rfl

/-- The listed maps of a grading part at a completion do not read its further identities. -/
theorem slotsG_extend_ex : slotsG (t.extend tl e₁).fillUniv g = slotsG (t.extend tl e₂).fillUniv g := rfl

/-- Extending a shape keeps its generators of the whole category. -/
theorem catGens_extend (ex : List (List MTok × List MTok)) : (t.extend tl ex).catGens = t.catGens := rfl

end ExtendEx

/-! ### The completion -/

section Completion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length)
  (RT : I.RealTable)
  (T : GradTab (tcSymReal Od G₀ e) R D z
    (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))) Gs)
  (hci : T.CutIns)
  (hk : 0 < F.k) (N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ} (s₀ : Shape) (A₀ : ℕ → FM)
  (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀)

local notation "GP" => GradTab.gpartOf T hz F.k N₀ []
local notation "TL" => tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "EX" => exOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "LAY" => colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀
local notation "CP" => colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀
local notation "DP" => decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF

include hk in
/-- **The grading part of a graded table has a bridge**: the projections of the bridges sum to the identity of the
unit, which is not zero since the reference is not zero. -/
theorem brg_gpartOf_ne_nil : (GP).brg ≠ [] := by
  have hne : Nonempty T.br.I := by
    by_contra hI
    rw [not_nonempty_iff] at hI
    have h := T.br.e_sum
    rw [@Finset.univ_eq_empty _ T.br.fin hI, Finset.sum_empty] at h
    have h2 := congrArg (fun f => BimCat.mat (BalObj.hom f)) h
    have h3 := congrFun (congrFun h2 ⟨0, hk⟩) ⟨0, hk⟩
    change (0 : ℂ) = (1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⟨0, hk⟩ ⟨0, hk⟩ at h3
    simp at h3
  obtain ⟨i⟩ := hne
  have hn : 0 < T.nI := Fin.pos_iff_nonempty.2 ⟨T.eI.symm i⟩
  show (List.range T.nI).map _ ≠ []
  simp
  omega

/-- Without grading letters the grading part has no listed maps. -/
theorem slotsG_gpartOf_nil (S : Shape) (h : (GP).lets.length = 0) : slotsG S (GP) = [] := by
  have hn : T.gc.Φ.n = 0 := by
    have : T.lets.length = 0 := by simpa [GradTab.gpartOf, GPart.lets] using h
    simpa [GradTab.lets] using this
  have hf : T.fac = [] := List.eq_nil_of_length_eq_zero (by simp [GradTab.fac, FactorsC.fac, hn])
  have hr : (GP).rules = [] := by
    show (allRules T.fac).map _ = []
    rw [hf]
    rfl
  simp [slotsG, h, hr]

/-- **Rule (VB1), the header** at the completion of the cut table: the first further identity is the header of the
layout of the column part, and the others are required identities, at most as many as these. -/
theorem vb1Q_header : ∃ rest, (s₀.extend (TL) (EX)).extra = headerPair (Encodable.encode (LAY)) :: rest ∧
    ListIn (reqIdsAll c w (s₀.extend (TL) (EX)) (GP) (LAY)) (reqIdsAll c w (s₀.extend (TL) (EX)) (GP) (LAY)).length
      rest := by
  have hsub := exOf_sublist Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
  have hEX : (EX) = headerPair (Encodable.encode (LAY)) :: (colEx I.cc (s₀.withOuter (GP).outer) (LAY) ++
      (gexOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF ++ coverIds s₀ A₀)) := rfl
  unfold exSup exAtC at hsub
  rw [hEX, List.cons_append, List.cons_sublist_cons] at hsub
  refine ⟨_, hEX, ?_⟩
  suffices hsp : List.Subperm (colEx I.cc (s₀.withOuter (GP).outer) (LAY) ++
      ((decExC (s₀.extend (TL) []).fillUniv (GP) (LAY) ++
        decIdsAll (s₀.extend (TL) []).fillUniv (GP) (LAY) (s₀.mats.length + (CP).length) (DP).length ++
        gradExC (s₀.extend (TL) []).fillUniv (GP)) ++ s₀.slotEqIds))
      (reqIdsAll c w (s₀.extend (TL) (EX)) (GP) (LAY)) by
    have h := hsub.subperm.trans hsp
    exact ⟨h.length_le, fun x hx => h.subset hx⟩
  have hbrg : (GP).brg ≠ [] := brg_gpartOf_ne_nil Od G₀ e R D z Gs gc inp I UB hz T hk N₀
  have hpull : oddPullW c w = oddPull I.cc := by unfold oddPullW; rw [I.cc_eq]; rfl
  have hmore : ∀ (t : Shape) (l : Cols.ColsLayout), oddMoreW c w t l = oddMore I.cc t l := by
    intro t l; unfold oddMoreW; rw [I.cc_eq]; rfl
  -- the codes of the layout
  have hlen : (GP).outer.length = (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
      (gOb Od e R D Gs gc inp (brObs Od UB))).length := by
    have := congrArg List.length (T.outer_sizes_gpartOf hz F.k N₀ ([] : List MemC))
    simpa using this
  have hdl : (s₀.withOuter (GP).outer).dims.length = (bimDims (tcSymReal Od G₀ e) R D z).length +
      (GP).outer.length := by
    rw [Shape.withOuter_dims, hF.dims]; simp
  have hc_l : ∀ b, (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).cL b ≠ 0 ∧
      (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).cL b ≤
        (s₀.withOuter (GP).outer).dims.length := by
    intro b
    rw [ofOuter_cL, hdl, hlen]
    cases b <;> simp
  have hcodes : ∀ a ∈ (LAY).2.1, ∀ c' ∈ a.2, c' ≠ 0 ∧ c' ≤ (s₀.withOuter (GP).outer).dims.length := by
    intro a ha c' hc
    obtain ⟨i, hi, rfl⟩ := mem_layColsC ha
    rw [List.getD_eq_getElem _ _ hi] at hc
    rcases CarrierLetters.col_mem RT _ (List.getElem_mem hi) with h0 | ⟨r, _, h0⟩
    · rw [h0] at hc; exact absurd hc List.not_mem_nil
    · rw [h0] at hc
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hc
      exact hc_l b
  have hX : ∀ c' ∈ (LAY).toRows.2.2.1, c' ≠ 0 ∧ c' ≤ (s₀.withOuter (GP).outer).dims.length := by
    rw [toRows_colLay]; intro c' hc; rw [List.eq_of_mem_replicate hc]; exact hc_l false
  have hfr : SameFrame (s₀.withOuter (GP).outer) (colShape (s₀.extend (TL) (EX)).fillUniv (GP) (LAY)) :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [hfr.colEx I.cc hcodes hX]
  -- the slots
  have hM : s₀.mats.length + (CP).length + (DP).length ≤ (s₀.extend (TL) (EX)).fillUniv.mats.length := by
    show _ ≤ (s₀.mats ++ (TL).map DSlot.entry).length
    simp only [List.length_append, List.length_map, tlOf, padSlots]
    omega
  have h12 : List.Sublist s₀.slotEqIds (s₀.extend (TL) (EX)).fillUniv.slotEqIds := by
    unfold Shape.slotEqIds
    rw [sharpItems_extend_fillUniv, catGens_extend_fillUniv]
  have h7 := decIdsAll_sublist (s₀.extend (TL) []).fillUniv (GP) (LAY) hM
  have hlt := ltabOf_extend_ex s₀ (TL) [] (EX) (GP)
  have hans := ansTestsAll_extend_ex s₀ (TL) [] (EX) (GP) (LAY)
  have hdec := decEntsLay_extend_ex s₀ (TL) [] (EX) (GP) (LAY)
  have hreq := reqIds_extend_ex s₀ (TL) [] (EX) (GP)
  have hsl := slotsG_extend_ex s₀ (TL) [] (EX) (GP)
  rw [hdec] at h7
  unfold reqIdsAll reqIdsBrg reqIdsGraded colEx decExC gradExC
  simp only [hbrg, ↓reduceIte, hpull, hmore, List.append_assoc]
  rw [hlt, hans, hreq, hsl]
  by_cases hl : (GP).lets.length = 0
  · simp only [hl, ↓reduceIte]
    rw [slotsG_gpartOf_nil (T := T) (hz := hz) (N₀ := N₀) (h := hl) ..]
    exact subperm_vb1Pattern _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h7 (List.nil_sublist _) h12
  · simp only [hl, ↓reduceIte]
    exact subperm_vb1Pattern _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h7 (List.Sublist.refl _) h12

/-- **Rule (VB1), the generators of the whole category** at the completion of the cut table: they are those of the
skeleton, their slots are slots of the shape, and when those of the skeleton are, at most as many, at the flat codes
of generators of the plain calculus, so are they. -/
theorem vb1Q_catGens (hcatSh : s₀.catGens.length ≤ s₀.sharpItems.length ∧
      ∀ e ∈ s₀.catGens, ∃ x ∈ s₀.sharpItems, e.1 = x.1 ∧ e.2.1 = x.2.1) :
    (s₀.extend (TL) (EX)).catGens.length ≤ (s₀.extend (TL) (EX)).sharpItems.length + (origGens (LAY)).length ∧
      ∀ e ∈ (s₀.extend (TL) (EX)).catGens, e.2.2 < (s₀.extend (TL) (EX)).mats.length ∧
        ((∃ x ∈ (s₀.extend (TL) (EX)).sharpItems, e.1 = x.1 ∧ e.2.1 = x.2.1) ∨
          ∃ o ∈ origGens (LAY), olc e.1 = olc o.1 ∧ olc e.2.1 = olc o.2.1 ∧ e.2.2 = o.2.2) := by
  rw [catGens_extend, sharpItems_extend, Shape.mats_extend]
  refine ⟨hcatSh.1.trans (Nat.le_add_right _ _), fun e he => ⟨?_, Or.inl (hcatSh.2 e he)⟩⟩
  have hlen : s₀.catGens.length = Gs.length := by simpa using congrArg List.length hF.cat
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
  have h := (hF.catRead j (hlen ▸ hj)).1
  rw [List.getD_eq_getElem _ _ hj] at h
  rw [List.length_append]
  omega

end Completion

end SymPlGH.Paper.PrintedRows
