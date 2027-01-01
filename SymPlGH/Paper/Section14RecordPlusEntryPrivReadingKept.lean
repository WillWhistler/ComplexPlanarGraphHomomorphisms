module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksNodes
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitLegs
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesAlg
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesRefine
public import SymPlGH.Paper.Section14RecordPlusEntryAddedReadersRecord
public import SymPlGH.Paper.Section14RecordPlusRunsChainSearch

/-!
# Every reader of `D⁺` is kept by the sites (Section 14.10; Lemma 14.37)

Every variable of a reader or of a selection of `D⁺` (`varLetters`) is the source of a private variable of the
evaluation expression under the sites of the comparison (`siteFrom`): `keptReads_siteFrom`. So the start of every
run, a letter carrying a variable, has a private copy, and the private reading reads at it the public value.

A pair of expressions **keeps its readers** on sites (`KeepsAt`) when the sites have one forced entry per public
variable and every variable of a reader or a selection is a source. Equal subterms, chains of legs read by one
reader layer (`chainSrc`), and concatenations keep their readers. At a detached tree the variables stand in its local
tensors (`kinds_unitsOnly`); the readers on the source of its inclusion are kept by the bank start, those on the
targets of its listed readouts by the decoders of its island core, and no other leg carries a reader: the legs of its
equality tensors and the colour legs carry colour letters, which start no run (`keepsAt_islandSitesB_detached`).
Node by node (`pairNodeSites_keeps`, `jointFrom_keeps`) the sites of the comparison keep the readers at the root.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Keeping the readers -/

section Keeps

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-- **Sites keeping the readers** of an expression: one forced entry per public variable, and every variable of a
reader or a selection a source. -/
def KeepsAt (c : CExpr S) (s : List (Option ℕ) × List (Option (Fin d))) : Prop :=
  s.2.length = nVars c ∧ ∀ i (a : Fin n), (CExpr.varKinds c)[i]? = some (some a) → some i ∈ s.1

theorem keepsAt_cat {c x y : CExpr S} {sx sy : List (Option ℕ) × List (Option (Fin d))} (hx : KeepsAt x sx)
    (hy : KeepsAt y sy) (h : CExpr.varKinds c = CExpr.varKinds x ++ CExpr.varKinds y) :
    KeepsAt c (catSites sx sy) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨by simp [catSites, hx1, hy1, nVars, h], fun i a hi => ?_⟩
  rw [h] at hi
  simp only [catSites, List.mem_append]
  by_cases hlt : i < (CExpr.varKinds x).length
  · rw [List.getElem?_append_left hlt] at hi
    exact Or.inl (hx2 i a hi)
  · rw [List.getElem?_append_right (by omega)] at hi
    right
    have := hy2 _ a hi
    refine List.mem_map.mpr ⟨_, this, ?_⟩
    simp only [Option.map_some, hx1, nVars]
    congr 1
    omega

theorem keepsAt_congr {c c' : CExpr S} {s : List (Option ℕ) × List (Option (Fin d))}
    (h : CExpr.varKinds c' = CExpr.varKinds c) (hc : KeepsAt c s) : KeepsAt c' s := by
  obtain ⟨h1, h2⟩ := hc
  exact ⟨by simp [nVars, h, h1], fun i a hi => h2 i a (by rw [← h]; exact hi)⟩

theorem keepsAt_nil {c : CExpr S} (h : CExpr.varKinds c = []) : KeepsAt (d := d) c ([], []) :=
  ⟨by simp [nVars, h], fun i a hi => by rw [h] at hi; simp at hi⟩

theorem keepsAt_reflN (c : CExpr S) : KeepsAt c (reflN (d := d) (CExpr.varKinds c).length) := by
  refine ⟨by simp [reflN, nVars], fun i a hi => ?_⟩
  have hlt : i < (CExpr.varKinds c).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hi
    cases hi
  simp [reflN, hlt]

/-! ## Chains of legs -/

/-- **A chain of legs read by one reader layer keeps its readers** (`chainSrc`), every leg a reader, a selection of
one letter or an identity. -/
theorem keepsAt_chain : ∀ c : CExpr S, LegChainOne c →
    KeepsAt c ((chainSrc c, chainForced c) : List (Option ℕ) × List (Option (Fin d)))
  | .identity _, _ => ⟨rfl, fun i a hi => by simp [CExpr.varKinds] at hi⟩
  | .tensor l rest, ⟨⟨hp, hn⟩, hr⟩ => by
      have ih := keepsAt_chain rest hr
      cases l with
      | read b =>
          have e : CExpr.varKinds (CExpr.tensor (.read b) rest) = [some b] ++ CExpr.varKinds rest := rfl
          have hs : ((chainSrc (CExpr.tensor (.read b) rest), chainForced (CExpr.tensor (.read b) rest)) :
              List (Option ℕ) × List (Option (Fin d))) =
              catSites ([some 0], [none]) (chainSrc rest, chainForced rest) := by
            simp [chainSrc, chainForced, catSites, isReadLeg]
          rw [hs]
          refine keepsAt_cat (x := .read b) ⟨rfl, fun i a hi => ?_⟩ ih e
          cases i <;> simp [CExpr.varKinds] at hi ⊢
      | select ls =>
          have hl : ls.length = 1 := by simpa [nVars, CExpr.varKinds, isReadLeg] using hn
          have e : CExpr.varKinds (CExpr.tensor (.select ls) rest) = CExpr.varKinds (CExpr.select (S := S) ls) ++
              CExpr.varKinds rest := rfl
          have hs : ((chainSrc (CExpr.tensor (.select ls) rest), chainForced (CExpr.tensor (.select ls) rest)) :
              List (Option ℕ) × List (Option (Fin d))) =
              catSites ([some 0], [none]) (chainSrc rest, chainForced rest) := by
            simp [chainSrc, chainForced, catSites, isReadLeg]
          rw [hs]
          refine keepsAt_cat (x := .select ls) ⟨by simp [nVars, CExpr.varKinds, hl], fun i a hi => ?_⟩ ih e
          match ls, hl with
          | [x], _ => cases i <;> simp [CExpr.varKinds] at hi ⊢
      | identity p =>
          have e : CExpr.varKinds (CExpr.tensor (.identity p) rest) = CExpr.varKinds rest := by
            simp [CExpr.varKinds]
          have hs : ((chainSrc (CExpr.tensor (.identity p) rest), chainForced (CExpr.tensor (.identity p) rest)) :
              List (Option ℕ) × List (Option (Fin d))) = (none :: chainSrc rest, chainForced rest) := by
            simp [chainSrc, chainForced, isReadLeg]
          rw [hs]
          obtain ⟨h1, h2⟩ := ih
          exact ⟨by rw [h1]; simp [nVars, e], fun i a hi => List.mem_cons_of_mem _ (h2 i a (by rw [← e]; exact hi))⟩
      | _ => simp [legPiece] at hp
  | .occ _, h | .read _, h | .select _, h | .table _ _ _, h | .cup _, h | .cap _, h | .comp _ _, h =>
      by simp [LegChainOne] at h

/-! ## Local tensors -/

/-- The variables of a local tensor with its legs: a reader on every flagged source leg, its occurrence, a reader on
every flagged target leg. -/
def unitBits (u : WrapUnit S) : List Bool :=
  List.replicate (u.2.1.count true) true ++ [false] ++ List.replicate (u.2.2.count true) true

theorem length_unitBits (u : WrapUnit S) : (unitBits u).length = u.nVars := by
  simp [unitBits, WrapUnit.nVars]
  omega

theorem kinds_legChainOne : ∀ c : CExpr S, LegChainOne c →
    (CExpr.varKinds c).map Option.isSome = List.replicate ((chainFlags c).count true) true
  | .identity _, _ => rfl
  | .tensor l rest, ⟨⟨hp, hn⟩, hr⟩ => by
      have ih := kinds_legChainOne rest hr
      cases l with
      | read b =>
          simp only [CExpr.varKinds, List.map_append, ih, chainFlags, isReadLeg, List.count_cons]
          simp
          rw [← List.replicate_succ, List.replicate_succ']
      | select ls =>
          have hl : ls.length = 1 := by simpa [nVars, CExpr.varKinds, isReadLeg] using hn
          match ls, hl with
          | [x], _ =>
              simp only [CExpr.varKinds, List.map_append, ih, chainFlags, isReadLeg, List.count_cons]
              simp
              rw [← List.replicate_succ, List.replicate_succ']
      | identity p =>
          simp only [CExpr.varKinds, List.map_append, ih, chainFlags, isReadLeg, List.count_cons]
          simp
      | _ => simp [legPiece] at hp
  | .occ _, h | .read _, h | .select _, h | .table _ _ _, h | .cup _, h | .cap _, h | .comp _ _, h =>
      by simp [LegChainOne] at h

/-- **The variables of an expression whose variables stand in local tensors** are those of its local tensors, in
order: `true` at a reader or a selection. -/
theorem kinds_unitsOnly : ∀ c : CExpr S, UnitsOnly c →
    (CExpr.varKinds c).map Option.isSome = (wrapUnits c).flatMap unitBits := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro h
      by_cases hg : ∃ k g', g = .comp (.occ k) g'
      · obtain ⟨k, g', rfl⟩ := hg
        obtain ⟨h1, h2, h3, h4⟩ := h
        have hw : wrapUnits (CExpr.comp f (.comp (.occ k) g')) = [(k, chainFlags f, chainFlags g')] := by
          simp [wrapUnits, h1, h2]
        rw [hw]
        simp only [CExpr.varKinds, List.map_append, kinds_legChainOne f h3, kinds_legChainOne g' h4]
        simp [unitBits]
      · have hg' : ∀ k g', g ≠ .comp (.occ k) g' := fun k g' e => hg ⟨k, g', e⟩
        obtain ⟨h1, h2⟩ := (unitsOnly_comp_of_not hg').mp h
        rw [wrapUnits_comp_of_not hg']
        simp only [CExpr.varKinds, List.map_append, ihf h1, ihg h2, List.flatMap_append]
  | tensor f g ihf ihg =>
      intro h
      obtain ⟨h1, h2⟩ := h
      simp only [CExpr.varKinds, List.map_append, ihf h1, ihg h2, wrapUnits, List.flatMap_append]
  | occ k => intro h; simp [UnitsOnly, nVars, CExpr.varKinds] at h
  | read a => intro h; simp [UnitsOnly, nVars, CExpr.varKinds] at h
  | select ls =>
      intro h
      have h' : ls.length = 0 := by simpa [UnitsOnly, nVars, CExpr.varKinds] using h
      simp [List.eq_nil_of_length_eq_zero h', CExpr.varKinds, wrapUnits]
  | table l s t => intro _; rfl
  | identity p => intro _; rfl
  | cup p => intro _; rfl
  | cap p => intro _; rfl

/-! ## The island sites -/

theorem exists_take_count : ∀ (F : List Bool) (j : ℕ), j < F.count true →
    ∃ o, o < F.length ∧ F.getD o false = true ∧ (F.take o).count true = j
  | [], j, h => by simp at h
  | b :: F, j, h => by
      cases b with
      | true =>
          cases j with
          | zero => exact ⟨0, by simp, rfl, by simp⟩
          | succ j =>
              obtain ⟨o, h1, h2, h3⟩ := exists_take_count F j (by simp [List.count_cons] at h; omega)
              exact ⟨o + 1, by simp; omega, by simpa using h2, by simp [List.count_cons, h3]⟩
      | false =>
          obtain ⟨o, h1, h2, h3⟩ := exists_take_count F j (by simpa [List.count_cons] using h)
          exact ⟨o + 1, by simp; omega, by simpa using h2, by simp [List.count_cons, h3]⟩

variable (fc : Fin S.coupons → Bool)

/-- **The decoders keep the readers on the targets of the listed readouts**, read in order, when the forced local
tensors carry no reader and the listed readouts none on their source. -/
theorem keep_readouts : ∀ {U : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)}, ReadsAlignedLen fc U D →
    (∀ u ∈ U, fc u.1 = true → u.2.1.count true = 0 ∧ u.2.2.count true = 0) →
    (∀ u ∈ U, fc u.1 = false → u.2.1.count true = 0) →
    ∀ (off i : ℕ), (U.flatMap unitBits)[i]? = some true →
      some (off + i) ∈ (D.zip (readoutUnits fc off U)).flatMap fun p => decoderSrc (some p.2) p.1.2 := by
  intro U D h
  induction h with
  | nil => intro _ _ off i hi; simp at hi
  | @forced u U D hu _ ih =>
      intro hF hR off i hi
      obtain ⟨c1, c2⟩ := hF u List.mem_cons_self hu
      have hb : unitBits u = [false] := by simp [unitBits, c1, c2]
      have hn : u.nVars = 1 := by simp [WrapUnit.nVars, c1, c2]
      rw [List.flatMap_cons, hb] at hi
      simp only [readoutUnits, hu, if_true, List.nil_append, hn]
      cases i with
      | zero => simp at hi
      | succ i =>
          simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at hi
          have := ih (fun x hx => hF x (List.mem_cons_of_mem _ hx)) (fun x hx => hR x (List.mem_cons_of_mem _ hx))
            (off + 1) i hi
          rw [show off + (i + 1) = off + 1 + i by omega]
          exact this
  | @readout k a g U D dk m hk hm _ ih =>
      intro hF hR off i hi
      have ha : a.count true = 0 := hR (k, a, g) List.mem_cons_self hk
      have hb : unitBits (k, a, g) = false :: List.replicate (g.count true) true := by simp [unitBits, ha]
      have hn : WrapUnit.nVars (k, a, g) = 1 + g.count true := by simp [WrapUnit.nVars, ha]
      rw [List.flatMap_cons, hb] at hi
      simp only [readoutUnits, hk, Bool.false_eq_true, if_false, List.singleton_append, hn, List.zip_cons_cons,
        List.flatMap_cons, List.mem_append]
      cases i with
      | zero => simp at hi
      | succ i =>
          simp only [List.cons_append, List.getElem?_cons_succ] at hi
          by_cases hlt : i < g.count true
          · left
            obtain ⟨o, ho1, ho2, ho3⟩ := exists_take_count g i hlt
            simp only [decoderSrc, List.mem_cons, List.mem_map, List.mem_range]
            right
            refine ⟨o, by simpa [hm] using ho1, ?_⟩
            simp only [outPos, ho2, if_true, ha, ho3]
            congr 1
            omega
          · right
            rw [List.getElem?_append_right (by simp; omega)] at hi
            simp only [List.length_replicate] at hi
            have := ih (fun x hx => hF x (List.mem_cons_of_mem _ hx)) (fun x hx => hR x (List.mem_cons_of_mem _ hx))
              (off + (1 + g.count true)) (i - g.count true) hi
            rw [show off + (i + 1) = off + (1 + g.count true) + (i - g.count true) by omega]
            exact this

theorem mem_zipIdx_flatMap_of_zip {D : List (Fin S.coupons × ℕ)} {R : List (ℕ × WrapUnit S)} {x : Option ℕ}
    (h : x ∈ (D.zip R).flatMap fun p => decoderSrc (some p.2) p.1.2) :
    x ∈ D.zipIdx.flatMap fun dm => decoderSrc R[dm.2]? dm.1.2 := by
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  have hjD : j < D.length := by simp at hj; omega
  have hjR : j < R.length := by simp at hj; omega
  refine List.mem_flatMap.mpr ⟨(D[j], j), ?_, ?_⟩
  · rw [List.mem_iff_getElem]
    exact ⟨j, by simpa using hjD, by simp⟩
  · simp only [List.getElem_zip] at hx
    rw [List.getElem?_eq_getElem hjR]
    exact hx

variable {fc} in
/-- **The island sites with the bank start keep the readers** of the local tensors: the inclusion first, forced, with
no reader on its targets; the other forced local tensors with no reader; the listed readouts with no reader on their
source, facing the decoders in order. -/
theorem islandSitesB_keeps (c₁ : Fin d) {c c' : CExpr S} {u₀ : WrapUnit S} {U : List (WrapUnit S)}
    (hw : wrapUnits c = u₀ :: U) (h0 : fc u₀.1 = true) (h0t : u₀.2.2.count true = 0)
    (hF : ∀ u ∈ U, fc u.1 = true → u.2.1.count true = 0 ∧ u.2.2.count true = 0)
    (hR : ∀ u ∈ U, fc u.1 = false → u.2.1.count true = 0) (hal : ReadsAlignedLen fc U (decoderUnits c')) :
    ∀ i, ((wrapUnits c).flatMap unitBits)[i]? = some true → some i ∈ (islandSitesB fc c₁ c c').1 := by
  intro i hi
  rw [hw, List.flatMap_cons] at hi
  simp only [islandSitesB, islandSites_eq_U, islandSitesU, hw, List.mem_append]
  have hb0 : unitBits u₀ = List.replicate (u₀.2.1.count true) true ++ [false] := by simp [unitBits, h0t]
  rw [hb0] at hi
  by_cases hlt : i < u₀.2.1.count true
  · left
    obtain ⟨o, ho1, ho2, ho3⟩ := exists_take_count u₀.2.1 i hlt
    simp only [bankSrc, h0, if_true, List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨o, ⟨ho1, ho2⟩, by rw [ho3]⟩
  · right
    by_cases heq : i = u₀.2.1.count true
    · subst heq
      simp at hi
    · rw [List.getElem?_append_right (by simp; omega)] at hi
      simp only [List.length_append, List.length_replicate, List.length_singleton] at hi
      have hk := keep_readouts fc hal hF hR (u₀.nVars) (i - (u₀.2.1.count true + 1)) hi
      have hro : readoutUnits fc 0 (u₀ :: U) = readoutUnits fc u₀.nVars U := by
        simp [readoutUnits, h0]
      rw [hro]
      have hn : u₀.nVars = u₀.2.1.count true + 1 := by simp [WrapUnit.nVars, h0t]
      rw [show u₀.nVars + (i - (u₀.2.1.count true + 1)) = i by omega] at hk
      exact mem_zipIdx_flatMap_of_zip hk

variable {fc} in
/-- **The island sites keep the readers of an expression whose variables stand in its local tensors.** -/
theorem keepsAt_islandSitesB (c₁ : Fin d) {c c' : CExpr S} (hU : UnitsOnly c) {u₀ : WrapUnit S}
    {U : List (WrapUnit S)} (hw : wrapUnits c = u₀ :: U) (h0 : fc u₀.1 = true) (h0t : u₀.2.2.count true = 0)
    (hF : ∀ u ∈ U, fc u.1 = true → u.2.1.count true = 0 ∧ u.2.2.count true = 0)
    (hR : ∀ u ∈ U, fc u.1 = false → u.2.1.count true = 0) (hal : ReadsAlignedLen fc U (decoderUnits c')) :
    KeepsAt c (islandSitesB fc c₁ c c') := by
  have hk := kinds_unitsOnly c hU
  have hlen : nVars c = ((wrapUnits c).map WrapUnit.nVars).sum := by
    have := congrArg List.length hk
    simp only [List.length_map, List.length_flatMap, length_unitBits] at this
    exact this
  refine ⟨?_, fun i a hi => ?_⟩
  · simp only [islandSitesB, islandSites_eq_U, islandSitesU, length_unitsForced_eq, hlen]
  · apply islandSitesB_keeps c₁ hw h0 h0t hF hR hal i
    rw [← hk, List.getElem?_map, hi]
    rfl

end Keeps

/-! ## A detached tree -/

section Detached

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- The leg pieces of `D⁺`. -/
local notation "𝐥𝐠" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

theorem isReadLeg_colour_of_legWords {i j o : ℕ} {u v : Word} (hw : Record.legWords Cat K r i j = some (u, v))
    {s c : Bool} (ho : (u ++ v)[o]? = some (Cat.colourLetter s c)) (hsel : Record.fwdOut Cat K r i j o = false)
    (hbwd : Record.bwdOut Cat K r i j o = false) : isReadLeg (𝐥𝐠 i j o (Cat.colourLetter s c)) = false := by
  rw [stdLegS_colour_of_legWords Cat K r (startsAux_runStarts Cat K r) hw ho hsel hbwd]
  rfl

theorem fwdNode_detached_one {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w) :
    Record.fwdNode r i 1 = false := by
  unfold Record.fwdNode
  rw [hi]
  simp only [List.any_eq_false, beq_iff_eq]
  intro jp hjp h1
  have := (le_of_mem_readoutLegs [] t 2).1 jp hjp
  omega

theorem fwdNode_detached_last {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w) (s : Bool) :
    Record.fwdNode r i (RTree.localWords Cat s t 2).2 = false := by
  obtain ⟨-, hb, -⟩ := localWords_spec (Cat := Cat) s t 2
  unfold Record.fwdNode
  rw [hi]
  simp only [List.any_eq_false, beq_iff_eq]
  intro jp hjp hje
  obtain ⟨k, hk⟩ := mem_localWords_of_readoutLegs Cat [] s t 2 jp hjp
  have := (hb _ hk).2
  simp only at this
  omega

theorem fwdOut_of_fwdNode {i j o : ℕ} (h : Record.fwdNode r i j = false) : Record.fwdOut Cat K r i j o = false := by
  unfold Record.fwdOut; rw [h, Bool.false_and]

theorem bwdOut_of_fwdNode {i j o : ℕ} (h : Record.fwdNode r i j = false) : Record.bwdOut Cat K r i j o = false := by
  unfold Record.bwdOut; rw [h, Bool.false_and]

variable {d : ℕ} (fc : Fin P.R.signature.coupons → Bool) (c₁ : Fin d)

/-- **The island sites keep the readers of a detached tree**: the readers on the source of its inclusion by the bank
start, those on the targets of its listed readouts by the decoders of its island core; its equality tensors and the
colour legs carry no reader. -/
theorem keepsAt_islandSitesB_detached
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (hfc : ∀ (m : Letter) (k : Fin P.R.signature.coupons), m.2 = false → Cat.inclusion (Cat.side m) m = some k →
      fc k = true)
    (hfcE : ∀ s k, (Cat.eqOne s = some k ∨ Cat.eqDup s = some k ∨ Cat.eqTwo s = some k) → fc k = true)
    (hfcR : ∀ s k kk, Cat.readout s k = some kk → fc kk = false)
    (hwire : ∀ s k, Cat.wl (Cat.readoutWire s k) ≠ [Cat.colourLetter s false, Cat.colourLetter s false])
    {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w)
    (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature)) {c c' : CExpr P.R.signature}
    (hc : Cat.nodePlus r.program 𝐥𝐠 K legs env i (.detached t w) = some c)
    (hal : ReadsAlignedLen fc (wrapUnits c).tail (decoderUnits c')) :
    KeepsAt c (islandSitesB fc c₁ c c') := by
  have hlp : ∀ j o a, legPiece (𝐥𝐠 i j o a) = true := fun j o a => legPiece_stdLegS Cat r.program _ _ i j o a
  have hlo : ∀ j o a, LegOne (𝐥𝐠 i j o a) := fun j o a => legOne_stdLegS Cat r.program _ _ i j o a
  have hU := unitsOnly_nodePlus Cat r.program hlo K legs env hc
  obtain ⟨m, ki, k₁, k₂, tm, hm, hki, hk₁, hk₂, htm, hw⟩ := wrapUnits_detached Cat r.program K hlp legs env hc
  rw [hw] at hal
  simp only [List.tail_cons] at hal
  refine keepsAt_islandSitesB c₁ hU hw (hfc m ki (hK t r.program w m hm) hki) ?_ ?_ ?_ hal
  · -- the colour targets of the inclusion
    have h1 := stdLegS_detached_colour Cat K r hi hm true
    have h0 := stdLegS_detached_colour Cat K r hi hm false
    simp only [↓reduceIte, Nat.add_zero, Bool.false_eq_true] at h1 h0
    simp [unitAtLeg, legFlagsOf, h1, h0, isReadLeg]
  · intro u hu hfu
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | (hu | rfl)
    · -- the equality tensor of one leg
      have hw1 : Record.legWords Cat K r i 1 = some ([], [Cat.colourLetter (Cat.side m) false]) := by
        unfold Record.legWords
        rw [hi]
        simp only [hm]
        rfl
      have hn := fwdNode_detached_one r hi
      have h0 := isReadLeg_colour_of_legWords Cat K r hw1 (s := Cat.side m) (c := false) (o := 0) rfl
        (fwdOut_of_fwdNode Cat K r hn) (bwdOut_of_fwdNode Cat K r hn)
      simp [unitAtLeg, legFlagsOf, h0]
    · -- the local tensors of the tree
      obtain ⟨L, hL, -, hE⟩ := treeMap_unitList Cat r.program hlp hlp _ t 2 tm tm htm htm
      rw [hL] at hu
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
      obtain ⟨hmem, hd | ⟨k, hk, hwords⟩⟩ := hE e he
      · obtain ⟨hd1, hd2⟩ := hd
        have hww := legWords_of_mem_localWords Cat K r hi hm hmem
        rw [hd2] at hww hmem
        have hn := fwdNode_eqDup_detached Cat r hi (hwire (Cat.side m)) hmem
        have hl : ∀ o, o < 3 → isReadLeg (𝐥𝐠 i e.1 o (Cat.colourLetter (Cat.side m) false)) = false := by
          intro o ho
          refine isReadLeg_colour_of_legWords Cat K r hww ?_ (fwdOut_of_fwdNode Cat K r hn)
            (bwdOut_of_fwdNode Cat K r hn)
          interval_cases o <;> rfl
        simp only [unitAtLeg]
        rw [hd2]
        simp [legFlagsOf, hl 0 (by omega), hl 1 (by omega), hl 2 (by omega)]
      · simp only [unitAtLeg] at hfu
        rw [hfcR _ k _ hk] at hfu
        cases hfu
    · -- the equality tensor of two legs
      have hs := treeMap_snd Cat r.program (Cat.side m) t 2 tm htm
      have hw2 : Record.legWords Cat K r i tm.2 =
          some ([Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false], []) := by
        rw [hs]
        obtain ⟨hle, -, -⟩ := localWords_spec (Cat := Cat) (Cat.side m) t 2
        unfold Record.legWords
        rw [hi]
        simp only [hm]
        have h0 : (RTree.localWords Cat (Cat.side m) t 2).2 ≠ 0 := by omega
        have h1 : (RTree.localWords Cat (Cat.side m) t 2).2 ≠ 1 := by omega
        simp only [h0, h1, ite_false, ite_true]
      have hn : Record.fwdNode r i tm.2 = false := by rw [hs]; exact fwdNode_detached_last Cat r hi _
      have h0 := isReadLeg_colour_of_legWords Cat K r hw2 (s := Cat.side m) (c := true) (o := 0) rfl
        (fwdOut_of_fwdNode Cat K r hn) (bwdOut_of_fwdNode Cat K r hn)
      have h1 := isReadLeg_colour_of_legWords Cat K r hw2 (s := Cat.side m) (c := false) (o := 1) rfl
        (fwdOut_of_fwdNode Cat K r hn) (bwdOut_of_fwdNode Cat K r hn)
      simp [unitAtLeg, legFlagsOf, h0, h1]
  · intro u hu hfu
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | (hu | rfl)
    · simp [unitAtLeg, legFlagsOf]
    · obtain ⟨L, hL, -, hE⟩ := treeMap_unitList Cat r.program hlp hlp _ t 2 tm tm htm htm
      rw [hL] at hu
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
      obtain ⟨hmem, ⟨hd1, -⟩ | ⟨k, hk, hwords⟩⟩ := hE e he
      · simp only [unitAtLeg] at hfu
        rw [hfcE _ _ (Or.inr (Or.inl hd1))] at hfu
        cases hfu
      · have hww := legWords_of_mem_localWords Cat K r hi hm hmem
        rw [hwords] at hww
        have hsel : Record.fwdOut Cat K r i e.1 0 = false := by
          unfold Record.fwdOut
          rw [hww]
          simp [fwdOutLeg]
        have hbwd : Record.bwdOut Cat K r i e.1 0 = false := by
          unfold Record.bwdOut
          rw [hww]
          simp
        have h0 := isReadLeg_colour_of_legWords Cat K r hww (s := Cat.side m) (c := false) (o := 0) rfl hsel hbwd
        simp only [unitAtLeg]
        rw [hwords]
        simp [legFlagsOf, h0]
    · simp only [unitAtLeg] at hfu
      rw [hfcE _ _ (Or.inr (Or.inr hk₂))] at hfu
      cases hfu

end Detached

/-! ## Node by node -/

section Nodes

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {d : ℕ}

/-- **The sites of the comparison at one node keep its readers** when those of the earlier nodes do, every leg piece
carries one variable at most, and the island sites of a detached tree keep its readers. -/
theorem pairNodeSites_keeps (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (ws : WordProgram)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (legs : ℕ → Option (List Item × List Item)) (envProgram : ℕ → Option (CExpr P.R.signature))
    (envS : ℕ → Option (List (Option ℕ) × List (Option (Fin d))))
    (hinv : ∀ j c sx, envProgram j = some c → envS j = some sx → KeepsAt c sx)
    (privE : Option (CExpr P.R.signature)) (i : ℕ) (e : ENode) (hlo : ∀ j o a, LegOne (leg i j o a))
    (hdet : ∀ t w, e = .detached t w → ∀ c c'', Cat.nodePlus ws leg K legs envProgram i e = some c → privE = some c'' →
      KeepsAt c (isl c c''))
    {c : CExpr P.R.signature} {sx : List (Option ℕ) × List (Option (Fin d))}
    (hc : Cat.nodePlus ws leg K legs envProgram i e = some c)
    (hs : pairNodeSites Cat leg ws isl legs envS (some c) privE i e = some sx) :
    KeepsAt c sx := by
  have hfixed : ∀ (k : Fin P.R.signature.coupons) (u v : Word),
      KeepsAt (Cat.wrapOcc ws (leg i 0) k u v) (fixedPairSites (d := d) Cat leg ws i u v) := by
    intro k u v
    unfold fixedPairSites
    refine keepsAt_cat (keepsAt_reflN _) (keepsAt_cat (keepsAt_reflN (CExpr.occ k))
      (keepsAt_chain _ (legChainOne_readsAt Cat ws (leg i 0) (hlo 0) _ v)) rfl) rfl
  cases e with
  | fixed t sl gl =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hc
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
      simp only [pairNodeSites, hk, Option.map_some, Option.some.injEq] at hs
      subst hs
      exact hfixed k _ _
  | fixedMap t sl gl =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hc
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
      simp only [pairNodeSites, hk, Option.map_some, Option.some.injEq] at hs
      subst hs
      exact hfixed k _ _
  | detached t w =>
      cases privE with
      | none => simp [pairNodeSites] at hs
      | some c'' =>
          simp only [pairNodeSites, Option.bind_some, Option.map_some, Option.some.injEq] at hs
          subst hs
          exact hdet t w rfl c c'' hc rfl
  | cup p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hc
      subst hc
      simp only [pairNodeSites, Option.some.injEq] at hs
      subst hs
      exact keepsAt_nil (by simp [CExpr.varKinds])
  | ident p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hc
      subst hc
      simp only [pairNodeSites, Option.some.injEq] at hs
      subst hs
      exact keepsAt_nil (by simp [CExpr.varKinds])
  | transport p w inv =>
      simp only [pairNodeSites, Option.some.injEq] at hs
      subst hs
      have h1 : (CExpr.varKinds c).length = 1 := by
        simp only [PlusCatalogue.nodePlus] at hc
        split at hc
        · split_ifs at hc <;> cases hc <;> simp [CExpr.varKinds]
        · split_ifs at hc <;> cases hc <;> simp [CExpr.varKinds]
        · cases hc
      have := keepsAt_reflN (d := d) c
      rw [h1] at this
      exact this
  | juxt a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact keepsAt_cat (hinv a x xs hx hxs) (hinv b y ys hy hys) rfl
  | mtensor a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact keepsAt_cat (hinv a x xs hx hxs) (hinv b y ys hy hys) rfl
  | apply m a =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact keepsAt_cat (hinv a x xs hx hxs) (hinv m y ys hy hys) rfl
  | mcomp a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact keepsAt_cat (hinv a x xs hx hxs) (hinv b y ys hy hys) rfl
  | scalar _ a =>
      simp only [PlusCatalogue.nodePlus] at hc
      simp only [pairNodeSites] at hs
      exact hinv a c sx hc hs
  | placeCup p a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      simp only [pairNodeSites] at hs
      exact keepsAt_congr (by simp [CExpr.varKinds]) (hinv a x sx hx hs)
  | close a n p =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, dd, hdd, rfl⟩ := hc
      simp only [pairNodeSites] at hs
      exact keepsAt_congr (by simp [CExpr.varKinds]) (hinv a x sx hx hs)
  | rotate a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      simp only [pairNodeSites] at hs
      exact keepsAt_congr (by simp [CExpr.varKinds]) (hinv a x sx hx hs)
  | bend a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      simp only [pairNodeSites] at hs
      exact keepsAt_congr (by simp [CExpr.varKinds]) (hinv a x sx hx hs)
  | rotMap tR tL j k =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨xR, hR, xL, hL, xJ, hJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt,
        rfl⟩ := hc
      simp only [pairNodeSites, hlR, hlL, hlJ, hcJ, hcR, hc_l, hcLt, hcRt, Option.bind_some, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hs
      obtain ⟨xLs, hxLs, xRs, hxRs, xJs, hxJs, rfl⟩ := hs
      have side : ∀ (t : ℕ) (wires tgt : List Item) {y : CExpr P.R.signature}
          {xs : List (Option ℕ) × List (Option (Fin d))}, envProgram t = some y →
          rotSideSites Cat ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) wires tgt (envS t) = some xs →
          KeepsAt (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) wires tgt y) xs := by
        intro t wires tgt y xs hy h1
        rw [sideE_eq_getD]
        unfold rotSideSites at h1
        cases hsc : Cat.sideConst ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) wires tgt with
        | none =>
            rw [hsc] at h1
            simp only [Option.getD_none]
            exact hinv t y xs hy h1
        | some c0 =>
            rw [hsc, Option.some.injEq] at h1
            subst h1
            simp only [Option.getD_some]
            exact keepsAt_reflN c0
      have hhL := side tL _ _ hL hxLs
      have hhR := side tR _ _ hR hxRs
      have hhJ := hinv j xJ xJs hJ hxJs
      refine keepsAt_cat (keepsAt_cat (c := .tensor _ _) hhL hhR rfl) hhJ ?_
      simp [CExpr.varKinds]

variable (Ev : EvalData (P := P))

/-- **The sites of the comparison along the expressions of a record keep the readers** of every node, when every node
satisfies the hypotheses of `pairNodeSites_keeps`. -/
theorem jointFrom_keeps (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (legs : ℕ → Option (List Item × List Item)) (hlo : ∀ i j o a, LegOne (leg i j o a))
    (hdet : ∀ i t w env c c'', r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program leg K legs env i (.detached t w) = some c →
      evalIsland Cat Ev K leg r i t w = some c'' → KeepsAt c (isl c c'')) :
    ∀ (es : List ENode) (i : ℕ) acc, es = r.exprs.drop i → acc.1.length = acc.2.2.length →
      (∀ j c sx, acc.1.getD j none = some c → acc.2.2.getD j none = some sx → KeepsAt c sx) →
      ∀ j c sx, (jointFrom Cat Ev K leg isl r legs i acc es).1.getD j none = some c →
        (jointFrom Cat Ev K leg isl r legs i acc es).2.2.getD j none = some sx → KeepsAt c sx
  | [], _, _, _, _, hinv => hinv
  | e :: rest, i, acc, hl, hn1, hinv => by
      have he : r.exprs.getD i (.cup 0) = e := by
        have h0 : (r.exprs.drop i)[0]? = some e := by rw [← hl]; rfl
        rw [List.getElem?_drop, Nat.add_zero] at h0
        simp [List.getD_eq_getElem?_getD, h0]
      have hrest : rest = r.exprs.drop (i + 1) := by rw [← List.drop_drop, ← hl]; rfl
      simp only [jointFrom]
      refine jointFrom_keeps r leg isl legs hlo hdet rest (i + 1) _ hrest (by simp [hn1]) ?_
      intro j c sx hc hs
      simp only at hc hs
      rw [getD_append_last] at hc hs
      by_cases hj : j < acc.1.length
      · rw [if_pos hj] at hc
        rw [if_pos (by omega)] at hs
        exact hinv j c sx hc hs
      · by_cases hj2 : j = acc.1.length
        · rw [if_neg hj, if_pos hj2] at hc
          rw [if_neg (by omega), if_pos (by omega)] at hs
          rw [hc] at hs
          refine pairNodeSites_keeps Cat K leg r.program isl legs _ _ hinv _ i e (hlo i) ?_ hc hs
          intro t w htw c₁ c₃ h₁ h₃
          subst htw
          simp only [evalNode] at h₃
          exact hdet i t w _ c₁ c₃ he h₁ h₃
        · rw [if_neg hj, if_neg hj2] at hc
          cases hc

/-- **The sites of the comparison of `D⁺` with its evaluation keep the readers of `D⁺`** at the root of a record,
when the island sites keep the readers of every detached tree. -/
theorem keepsAt_siteFrom (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (X : CompressedExpansion P.R.signature) (wsP : WordProgram) (L : ℕ → Prop)
    (legs : ℕ → Option (List Item × List Item)) (hlo : ∀ i j o a, LegOne (leg i j o a))
    (hdet : ∀ i t w env c c'', r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program leg K legs env i (.detached t w) = some c →
      evalIsland Cat Ev K leg r i t w = some c'' → KeepsAt c (isl c c''))
    {c c' : CExpr P.R.signature}
    (hc : (Cat.plusFrom r.program leg K legs 0 [] r.exprs).getD r.rootNode none = some c)
    (hc' : (evalFrom Cat Ev K leg r legs 0 [] r.exprs).getD r.rootNode none = some c')
    (hE : (CExpr.expandVars X wsP c).isSome) :
    KeepsAt c (siteFrom X wsP L isl c c') := by
  have h1 := siteFrom_root Cat Ev K leg isl X wsP L r legs hc hc' hE
  refine jointFrom_keeps Cat K Ev r leg isl legs hlo hdet r.exprs 0 ([], [], []) (by simp) rfl
    (fun j c sx h => by simp at h) r.rootNode c _ ?_ h1
  rw [jointFrom_fst]; exact hc

end Nodes

/-! ## The readers of `D⁺` -/

section Plus

variable {n : ℕ} {S : CouponSignature n}

/-- **A variable of a reader or of a selection has a letter of the datum as its kind.** -/
theorem varKinds_of_mem_varLetters : ∀ (c : CExpr S) (vb o : ℕ) (x : ℕ × ℕ) (v : ℕ), (x, v) ∈ varLetters c vb o →
    vb ≤ v ∧ ∃ a, (CExpr.varKinds c)[v - vb]? = some (some a)
  | .comp f g, vb, o, x, v, h | .tensor f g, vb, o, x, v, h => by
      simp only [varLetters, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨h1, a, ha⟩ := varKinds_of_mem_varLetters f vb o x v h
        have hlt : v - vb < (CExpr.varKinds f).length := by
          by_contra hc
          rw [List.getElem?_eq_none (by omega)] at ha
          cases ha
        refine ⟨h1, a, ?_⟩
        simp only [CExpr.varKinds]
        rw [List.getElem?_append_left hlt]
        exact ha
      · obtain ⟨h1, a, ha⟩ := varKinds_of_mem_varLetters g _ _ x v h
        refine ⟨by omega, a, ?_⟩
        simp only [CExpr.varKinds]
        rw [List.getElem?_append_right (by simp only [nVars] at h1; omega)]
        rw [show v - vb - (CExpr.varKinds f).length = v - (vb + nVars f) by simp only [nVars]; omega]
        exact ha
  | .read a, vb, o, x, v, h => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨le_rfl, a, by simp [CExpr.varKinds]⟩
  | .select ls, vb, o, x, v, h => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, hj, -, rfl⟩ := h
      exact ⟨by omega, ls[j], by simp [CExpr.varKinds, hj]⟩
  | .occ _, _, _, _, _, h | .table _ _ _, _, _, _, _, h | .identity _, _, _, _, _, h | .cup _, _, _, _, _, h
  | .cap _, _, _, _, _, h => by simp [varLetters] at h

variable {d : ℕ}

/-- **Sites keeping the readers have every variable of a reader or a selection as a source.** -/
theorem KeepsAt.mem_of_varLetters {c : CExpr S} {s : List (Option ℕ) × List (Option (Fin d))} (h : KeepsAt c s)
    {x : ℕ × ℕ} {v : ℕ} (hx : (x, v) ∈ varLetters c 0 0) : some v ∈ s.1 := by
  obtain ⟨-, a, ha⟩ := varKinds_of_mem_varLetters c 0 0 x v hx
  rw [Nat.sub_zero] at ha
  exact h.2 v a ha

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) (r : Record)

/-- The leg pieces of `D⁺`. -/
local notation "𝐥𝐠" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **The local tensors of the rest of a detached tree face the decoders of its island core**, from the same fact
for the rest after the inclusion. -/
theorem readsAlignedLen_detached_runs (fc : Fin P.R.signature.coupons → Bool)
    (hlen : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr P.R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program 𝐥𝐠 K (r.exprLegs K) env i (.detached t w) = some (.comp incl rest) →
      evalIsland Cat Ev K 𝐥𝐠 r i t w =
        some (.tensor (.identity (Cat.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      ReadsAlignedLen fc (wrapUnits rest) (decoderUnits core))
    {i : ℕ} {t : RTree} {w : ℕ} {env : ℕ → Option (CExpr P.R.signature)} {c c' : CExpr P.R.signature}
    (hi : r.exprs.getD i (.cup 0) = .detached t w) (hc : Cat.nodePlus r.program 𝐥𝐠 K (r.exprLegs K) env i
      (.detached t w) = some c) (hc' : evalIsland Cat Ev K 𝐥𝐠 r i t w = some c') :
    ReadsAlignedLen fc (wrapUnits c).tail (decoderUnits c') := by
  have hcp' := hc
  simp only [PlusCatalogue.nodePlus] at hcp'
  split at hcp'
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hcp'
    obtain ⟨incl, hincl, one, -, tm, -, two, -, l, -, rfl⟩ := hcp'
    have hc'' := hc'
    simp only [evalIsland, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc''
    obtain ⟨sg, -, c, hcore, rfl⟩ := hc''
    simp only [islandCore, Option.map_eq_some_iff] at hcore
    obtain ⟨e, -, rfl⟩ := hcore
    have hl := hlen env i t w _ _ _ _ _ hi hc hc'
    have hlp : ∀ o a, legPiece (𝐥𝐠 i 0 o a) = true := fun o a => legPiece_stdLegS Cat r.program _ _ i 0 o a
    simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at hincl
    obtain ⟨ki, -, rfl⟩ := hincl
    rw [wrapUnits_wrapOcc_comp Cat r.program _ hlp, List.tail_cons]
    rw [decoderUnits_island Cat r.program (𝐥𝐠 i 0) hlp]
    exact hl
  · cases hcp'

variable {d : ℕ} (fc : Fin P.R.signature.coupons → Bool) (c₁ : Fin d)

/-- **The sites of the comparison of `D⁺` with its evaluation keep the readers of `D⁺`** (the island sites with the
bank start at the forced coupons `fc`): every variable of a reader or a selection of `D⁺` is the source of a private
variable, when the inclusions of bank wires read forwards and the equality tensors are forced, no listed readout is
forced, no readout wire has the string of the two legs of an equality tensor of three legs, and the decoders of every
island core face the listed readouts of its tree. -/
theorem keptReads_siteFrom (X : CompressedExpansion P.R.signature) (wsP : WordProgram) (L : ℕ → Prop)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (hfc : ∀ (m : Letter) (k : Fin P.R.signature.coupons), m.2 = false → Cat.inclusion (Cat.side m) m = some k →
      fc k = true)
    (hfcE : ∀ s k, (Cat.eqOne s = some k ∨ Cat.eqDup s = some k ∨ Cat.eqTwo s = some k) → fc k = true)
    (hfcR : ∀ s k kk, Cat.readout s k = some kk → fc kk = false)
    (hwire : ∀ s k, Cat.wl (Cat.readoutWire s k) ≠ [Cat.colourLetter s false, Cat.colourLetter s false])
    (hlen : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr P.R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program 𝐥𝐠 K (r.exprLegs K) env i (.detached t w) = some (.comp incl rest) →
      evalIsland Cat Ev K 𝐥𝐠 r i t w =
        some (.tensor (.identity (Cat.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      ReadsAlignedLen fc (wrapUnits rest) (decoderUnits core))
    (hc : ((Cat.plusFrom r.program 𝐥𝐠 K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom Cat Ev K 𝐥𝐠 r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars X wsP (Record.plusD Cat K r)).isSome) :
    KeepsAt (Record.plusD Cat K r) (siteFrom X wsP L (islandSitesB fc c₁) (Record.plusD Cat K r)
      (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2) := by
  refine keepsAt_siteFrom Cat K Ev r 𝐥𝐠 (islandSitesB fc c₁) X wsP L (r.exprLegs K)
    (fun i j o a => legOne_stdLegS Cat r.program _ _ i j o a) ?_ (plusFrom_root_of_isSome Cat K r _ hc)
    (evalFrom_root_of_isSome Cat Ev K r _ hc') hE
  intro i t w env c c'' hi h1 h2
  exact keepsAt_islandSitesB_detached Cat K r fc c₁ hK hfc hfcE hfcR hwire hi (r.exprLegs K) env h1
    (readsAlignedLen_detached_runs Cat Ev K r fc hlen hi h1 h2)

/-- **Every variable of a reader or a selection of `D⁺` has a private copy** under the sites of the comparison. -/
theorem some_mem_siteFrom_of_varLetters (X : CompressedExpansion P.R.signature) (wsP : WordProgram) (L : ℕ → Prop)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (hfc : ∀ (m : Letter) (k : Fin P.R.signature.coupons), m.2 = false → Cat.inclusion (Cat.side m) m = some k →
      fc k = true)
    (hfcE : ∀ s k, (Cat.eqOne s = some k ∨ Cat.eqDup s = some k ∨ Cat.eqTwo s = some k) → fc k = true)
    (hfcR : ∀ s k kk, Cat.readout s k = some kk → fc kk = false)
    (hwire : ∀ s k, Cat.wl (Cat.readoutWire s k) ≠ [Cat.colourLetter s false, Cat.colourLetter s false])
    (hlen : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr P.R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program 𝐥𝐠 K (r.exprLegs K) env i (.detached t w) = some (.comp incl rest) →
      evalIsland Cat Ev K 𝐥𝐠 r i t w =
        some (.tensor (.identity (Cat.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      ReadsAlignedLen fc (wrapUnits rest) (decoderUnits core))
    (hc : ((Cat.plusFrom r.program 𝐥𝐠 K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom Cat Ev K 𝐥𝐠 r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars X wsP (Record.plusD Cat K r)).isSome) {x : ℕ × ℕ} {v : ℕ}
    (hx : (x, v) ∈ varLetters (Record.plusD Cat K r) 0 0) :
    some v ∈ (siteFrom X wsP L (islandSitesB fc c₁) (Record.plusD Cat K r)
      (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).1 :=
  (keptReads_siteFrom Cat Ev K r fc c₁ X wsP L hK hfc hfcE hfcR hwire hlen hc hc' hE).mem_of_varLetters hx

/-- **The label of a start carrying a variable has a private copy** under the sites of the comparison: the start of
every run of `D⁺` at a reader or a selection. -/
theorem some_startLabel_mem_siteFrom (X : CompressedExpansion P.R.signature) (wsP : WordProgram) (L : ℕ → Prop)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (hfc : ∀ (m : Letter) (k : Fin P.R.signature.coupons), m.2 = false → Cat.inclusion (Cat.side m) m = some k →
      fc k = true)
    (hfcE : ∀ s k, (Cat.eqOne s = some k ∨ Cat.eqDup s = some k ∨ Cat.eqTwo s = some k) → fc k = true)
    (hfcR : ∀ s k kk, Cat.readout s k = some kk → fc kk = false)
    (hwire : ∀ s k, Cat.wl (Cat.readoutWire s k) ≠ [Cat.colourLetter s false, Cat.colourLetter s false])
    (hlen : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr P.R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program 𝐥𝐠 K (r.exprLegs K) env i (.detached t w) = some (.comp incl rest) →
      evalIsland Cat Ev K 𝐥𝐠 r i t w =
        some (.tensor (.identity (Cat.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      ReadsAlignedLen fc (wrapUnits rest) (decoderUnits core))
    (hc : ((Cat.plusFrom r.program 𝐥𝐠 K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom Cat Ev K 𝐥𝐠 r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars X wsP (Record.plusD Cat K r)).isSome) {x : ℕ × ℕ}
    (hx : Record.isVarLetter Cat K r x = true) :
    some (Record.startLabel Cat K r x) ∈ (siteFrom X wsP L (islandSitesB fc c₁) (Record.plusD Cat K r)
      (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).1 := by
  unfold Record.isVarLetter at hx
  obtain ⟨p, hp, hpx⟩ := List.any_eq_true.mp hx
  have hf : ((varLetters (Record.plusD Cat K r) 0 0).find? fun p => p.1 == x).isSome := by
    rw [List.find?_isSome]
    exact ⟨p, hp, hpx⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hf
  have hqm := List.mem_of_find?_eq_some hq
  have hqx : q.1 = x := by simpa using List.find?_some hq
  have hl : Record.startLabel Cat K r x = q.2 := by
    unfold Record.startLabel
    rw [hq]
    rfl
  rw [hl]
  exact some_mem_siteFrom_of_varLetters Cat Ev K r fc c₁ X wsP L hK hfc hfcE hfcR hwire hlen hc hc' hE
    (x := q.1) (by simpa using hqm)

end Plus

end SymPlGH.Paper.Section14Record
