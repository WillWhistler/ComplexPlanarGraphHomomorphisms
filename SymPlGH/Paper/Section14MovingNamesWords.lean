module

public import SymPlGH.Paper.Section14DecorationsWords
public import SymPlGH.Paper.Section14RecordPlusEntryValuesRibbonsD
public import SymPlGH.Paper.Section14RecordPlusEntryValuesLetterSteps
public import SymPlGH.Evaluation.Odd.Record.Row.RowPositions
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeOut
public import SymPlGH.Even.Direct.TD.TDWalkPairs
public import SymPlGH.Even.Direct.TD.TDKappa
public import SymPlGH.Evaluation.Odd.Record.LiftedTopWords
public import SymPlGH.Even.Direct.Route.RouteKeyFibres
public import SymPlGH.Evaluation.Odd.Record.TurnValues

/-!
# The values of Lemma 14.47 as words in the lists of the leaves (Section 14.10, Lemma 14.54 (ML3))

Lemma 14.54 (ML3) says in particular that the bijections `a_o`, `b₁`, `b₂`, `b` of Lemma 14.47 are products of the
lists of the leaves and of their inverses, in a fixed order. This file proves the generic parts.

* `RibbonDiagram.aOcc_mem`, `bSlot_mem`, `wLeaf_mem`, `r_mem`: the products of Lemma 14.47 lie in every subgroup that
  contains the transitions (and, for `wLeaf`, the transition from the start).
* `piecesTotal_mem`, `ribbonValF_mem`: the value of a ribbon lies in every subgroup containing the values of its pieces
  and of its joints.
* `Slice`, `slice_compInfo`: a subterm of the root read at its right lift, with the variables of the root at an offset;
  the second arm of every composite of a subterm is one.
* `twSlotList_topCL_word`: **the top label of a subterm with its twist is the value at the leaves of the root of a
  fixed word** (the root word of the subterm, Lemma 14.22).
* `movesPair_word`, `bandPair_word`: **the pair of a band is the value at the leaves of the root of a fixed word**
  (Lemma 14.47: the list of a band is the product of the top labels of the arms that the letter enters).
* `liftPair_cross_eq_one`: the change of lift across a table `Y a → a' Y` with `σ a = σ a' = 1` is trivial for a
  letter passing it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MovingNames

open SymPlGH.Paper.Decorations SymPlGH.Paper.Decorations.RibbonDiagram

/-! ## The products of Lemma 14.47 lie in a subgroup containing the transitions -/

section RibbonMem

variable {D : RibbonDiagram} {M : Type*} [Group M] (S : Subgroup M) (lv : ℕ → M)

theorem startV_mem {I T : ℕ → M} (hI : ∀ k, I k ∈ S) (hT : ∀ k, T k ∈ S) : ∀ k, startV I T k ∈ S
  | 0 => S.one_mem
  | k + 1 => S.mul_mem (hT k) (S.mul_mem (hI k) (startV_mem hI hT k))

theorem innerV_mem {rr : ℕ → M} (h : ∀ P, rr P ∈ S) (s : PathSeg) : innerV rr s ∈ S := by
  cases s with
  | own o => exact S.one_mem
  | portion P c rv =>
      cases rv
      · exact h P
      · exact S.inv_mem (h P)

theorem corr_mem {rr : ℕ → M} (h : ∀ P, rr P ∈ S) (s : PathSeg) : corr rr s ∈ S := by
  cases s with
  | own o => exact S.one_mem
  | portion P c rv =>
      cases rv
      · exact S.one_mem
      · exact S.inv_mem (h P)

variable (htr : ∀ Y k, D.trV lv Y k ∈ S)
include htr

section Node

variable {Y : ℕ} (hP : ∀ P, Y < P → P < D.nNodes → D.r lv P ∈ S)
include hP

omit htr in
theorem rG_mem (P : ℕ) : D.rG lv Y P ∈ S := by
  unfold rG
  split_ifs with h
  · exact hP P h.1 h.2
  · exact S.one_mem

omit htr in
theorem IV_mem (k : ℕ) : D.IV lv Y k ∈ S := innerV_mem S (rG_mem S lv hP) _

theorem AV_mem (k : ℕ) : D.AV lv Y k ∈ S := startV_mem S (IV_mem S lv hP) (htr Y) k

theorem EV_mem (k : ℕ) : D.EV lv Y k ∈ S := S.mul_mem (IV_mem S lv hP k) (AV_mem S lv htr hP k)

theorem CV_mem (k : ℕ) : D.CV lv Y k ∈ S :=
  S.mul_mem (corr_mem S (rG_mem S lv hP) _) (AV_mem S lv htr hP k)

end Node

theorem r_mem_aux (m : ℕ) : ∀ Y, D.nNodes - Y = m → D.r lv Y ∈ S := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro Y hm
  have hP : ∀ P, Y < P → P < D.nNodes → D.r lv P ∈ S := fun P h1 h2 => ih (D.nNodes - P) (by omega) P rfl
  rw [r_eq]
  split_ifs
  · exact S.one_mem
  · exact EV_mem S lv htr hP _

/-- **The product along a path lies in every subgroup containing the transitions.** -/
theorem r_mem (Y : ℕ) : D.r lv Y ∈ S := r_mem_aux S lv htr _ Y rfl

/-- **The bijection of an occurrence lies in every subgroup containing the transitions** (Lemma 14.47). -/
theorem aOcc_mem (s : List (ℕ × ℕ)) : ∀ Y o, D.aOcc lv Y s o ∈ S := by
  induction s with
  | nil => intro Y o; exact AV_mem S lv htr (fun P _ _ => r_mem S lv htr P) _
  | cons pc s ih =>
    intro Y o
    obtain ⟨P, c⟩ := pc
    exact S.mul_mem (ih P o) (CV_mem S lv htr (fun P _ _ => r_mem S lv htr P) _)

/-- **The bijection of a slot lies in every subgroup containing the transitions** (Lemma 14.47). -/
theorem bSlot_mem (Y c ch : ℕ) : D.bSlot lv Y c ch ∈ S := by
  unfold bSlot
  split_ifs
  · exact S.one_mem
  · exact CV_mem S lv htr (fun P _ _ => r_mem S lv htr P) _
  · exact S.one_mem

/-- **The bijection of a leaf of the program lies in every subgroup containing the transitions and the transition
from its start** (Lemma 14.47). -/
theorem wLeaf_mem (Y : ℕ) (hst : D.stTrV lv Y ∈ S) : D.wLeaf lv Y ∈ S := by
  unfold wLeaf
  split_ifs
  · exact S.one_mem
  · exact S.mul_mem (S.inv_mem (r_mem S lv htr Y)) hst
  · exact hst

end RibbonMem


/-! ## The value of a ribbon lies in a subgroup containing its joints -/

section PiecesMem

open SymPlGH.Paper.Section14Record

variable {M : Type} [Group M] (S : Subgroup M) (step : ℕ → OccBlock → OccBlock → M) (X : ℕ) (pv : Piece → M)
  (ends : Piece → OccBlock × OccBlock)

theorem piecesVals_mem : ∀ (ps : List Piece) (acc : M) (prev : Option OccBlock), acc ∈ S → (∀ p ∈ ps, pv p ∈ S) →
    (∀ B p, prev = some B → ps.head? = some p → step X B (ends p).1 ∈ S) →
    (∀ k (hk : k + 1 < ps.length), step X (ends ps[k]).2 (ends ps[k + 1]).1 ∈ S) →
    ∀ v ∈ piecesVals step X pv ends acc prev ps, v.1 ∈ S ∧ v.2 ∈ S
  | [], _, _, _, _, _, _ => by simp [piecesVals]
  | p :: ps, acc, prev, hacc, hpv, hprev, hch => by
      obtain ⟨a, ha, he⟩ : ∃ a ∈ S, piecesVals step X pv ends acc prev (p :: ps) =
          (a, pv p * a) :: piecesVals step X pv ends (pv p * a) (some (ends p).2) ps := by
        cases prev with
        | none => exact ⟨acc, hacc, rfl⟩
        | some B => exact ⟨_, S.mul_mem (hprev B p rfl rfl) hacc, rfl⟩
      have hp : pv p ∈ S := hpv p List.mem_cons_self
      intro v hv
      rw [he, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨ha, S.mul_mem hp ha⟩
      · refine piecesVals_mem ps _ _ (S.mul_mem hp ha) (fun q hq => hpv q (List.mem_cons_of_mem _ hq))
          (fun B q hB hq => ?_) (fun k hk => ?_) v hv
        · cases hB
          cases ps with
          | nil => simp at hq
          | cons q' ps =>
              simp only [List.head?_cons, Option.some.injEq] at hq
              subst hq
              exact hch 0 (by simp)
        · have := hch (k + 1) (by simp; omega)
          simpa using this

theorem piecesTotal_mem (ps : List Piece) (hpv : ∀ p ∈ ps, pv p ∈ S)
    (hch : ∀ k (hk : k + 1 < ps.length), step X (ends ps[k]).2 (ends ps[k + 1]).1 ∈ S) :
    piecesTotal step X pv ends ps ∈ S := by
  unfold piecesTotal
  cases h : (piecesVals step X pv ends 1 none ps).getLast? with
  | none => exact S.one_mem
  | some v =>
      exact (piecesVals_mem S step X pv ends ps 1 none S.one_mem hpv (fun _ _ h => by cases h) hch v
        (List.mem_of_getLast? h)).2

end PiecesMem

section RibbonValMem

open SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) {M : Type} [Group M] (S : Subgroup M)
  (step : ℕ → OccBlock → OccBlock → M)

/-- **The value of a ribbon lies in every subgroup containing the values of the joints of the ribbons** of the
flattened nodes of positive length. -/
theorem ribbonValF_mem
    (hJ : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      ∀ k (hk : k + 1 < C.1.length), step X (Record.pieceEndsD Cat K r X C.1[k]).2
        (Record.pieceEndsD Cat K r X C.1[k + 1]).1 ∈ S) :
    ∀ fuel X, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.ribbonValF Cat K step r fuel X ∈ S
  | 0, _, _, _ => S.one_mem
  | fuel + 1, X, hX, hL => by
      simp only [Record.ribbonValF]
      cases hC : Record.chainOfF Cat K r X with
      | none => exact S.one_mem
      | some C =>
          refine piecesTotal_mem S step X _ _ _ (fun p hp => ?_) (fun k hk => ?_)
          · cases hsrc : p.src with
            | root B => exact S.one_mem
            | slot i c =>
                have hp' : p ∈ ((Record.chainOfF Cat K r X).map Prod.fst).getD [] := by rw [hC]; exact hp
                obtain ⟨h1, h2, -, h4⟩ := slot_of_mem_pieces Cat K r hp' hsrc
                obtain ⟨s, hs, hsX⟩ := Option.map_eq_some_iff.mp h4
                have hlen := slotOf_len Cat K r hs (by rw [hsX]; exact h1)
                rw [hsX] at hlen
                have hi := ribbonValF_mem hJ fuel i h2 (by omega)
                simp only
                split
                · exact S.inv_mem hi
                · exact hi
          · have := hJ X C hX hL hC k (by simpa using hk)
            simpa [Record.pieceEndsD] using this

end RibbonValMem

section RibbonValMap

open SymPlGH.Paper.Section14Record

variable {M M' : Type} [Group M] [Group M'] (φ : M →* M') (step : ℕ → OccBlock → OccBlock → M) (X : ℕ)
  (pv : Piece → M) (ends : Piece → OccBlock × OccBlock)

theorem piecesVals_map : ∀ (ps : List Piece) (acc : M) (prev : Option OccBlock),
    piecesVals (fun X B B' => φ (step X B B')) X (fun p => φ (pv p)) ends (φ acc) prev ps =
      (piecesVals step X pv ends acc prev ps).map (Prod.map φ φ)
  | [], _, _ => rfl
  | p :: ps, acc, prev => by
      cases prev with
      | none =>
          simp only [piecesVals, List.map_cons, Prod.map, ← map_mul]
          rw [piecesVals_map ps]
      | some B =>
          simp only [piecesVals, List.map_cons, Prod.map, ← map_mul]
          rw [piecesVals_map ps]

theorem piecesTotal_map (ps : List Piece) :
    piecesTotal (fun X B B' => φ (step X B B')) X (fun p => φ (pv p)) ends ps = φ (piecesTotal step X pv ends ps) := by
  unfold piecesTotal
  rw [← map_one φ, piecesVals_map, List.getLast?_map]
  cases (piecesVals step X pv ends 1 none ps).getLast? <;> simp

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The value of a ribbon commutes with homomorphisms.** -/
theorem ribbonValF_map : ∀ fuel X, Record.ribbonValF Cat K (fun X B B' => φ (step X B B')) r fuel X =
    φ (Record.ribbonValF Cat K step r fuel X)
  | 0, _ => (map_one φ).symm
  | fuel + 1, X => by
      simp only [Record.ribbonValF]
      rw [← piecesTotal_map]
      congr 1
      funext p
      cases p.src with
      | root B => exact (map_one φ).symm
      | slot i c =>
          simp only
          rw [ribbonValF_map fuel i]
          split <;> simp [map_inv]

end RibbonValMap

/-! ## The pairs of the bands as words in the leaves of the root -/

section Band

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (c₀ : CExpr R₀.signature)

/-- **The stored list of the leaf of a variable of the root** on the global slots: `α_g A_t`, its list decoded from
the tuple and the twist of its occurrence at its right lift (`liftLeaf`). -/
def leafSlot (τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))) (y : List (Fin d)) (j : ℕ) : Equiv.Perm (Σ s, Fin (RT.slots s)) :=
  twSlotList τ (liftLeaf T code (EvenProg.outPC T X ws) c₀ y j).1 (liftLeaf T code (EvenProg.outPC T X ws) c₀ y j).2

/-- **A subterm of the root at a right lift with its variables at an offset**: it expands, and its occurrence lifts
at the right lift are those of the root at the lift `1` from the offset. -/
def Slice (ρ : H) (g : CExpr R₀.signature) (vb : ℕ) : Prop :=
  (∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ), CExpr.expandVars X ws g = some (E, ps)) ∧
    ∀ i, i < nVars g →
      (CExpr.occLifts (EvenProg.outPC T X ws) ρ g)[i]? = (CExpr.occLifts (EvenProg.outPC T X ws) 1 c₀)[vb + i]?

variable {T X ws c₀}

theorem slice_root (h : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ), CExpr.expandVars X ws c₀ = some (E, ps)) :
    Slice T X ws c₀ 1 c₀ 0 :=
  ⟨h, fun i _ => by rw [Nat.zero_add]⟩

theorem slice_comp_left {ρ : H} {f g : CExpr R₀.signature} {vb : ℕ} (h : Slice T X ws c₀ ρ (.comp f g) vb) :
    Slice T X ws c₀ ρ f vb := by
  obtain ⟨⟨E, ps, hE⟩, hs⟩ := h
  obtain ⟨Ef, pf, -, -, hf, -, -⟩ := EvenProg.expandVars_comp_some hE
  refine ⟨⟨Ef, pf, hf⟩, fun i hi => ?_⟩
  have hlt : i < nVars (CExpr.comp f g) := by
    simp only [nVars, CExpr.varKinds, List.length_append]; exact Nat.lt_add_right _ hi
  rw [← hs i hlt]
  change _ = (CExpr.occLifts (EvenProg.outPC T X ws) ρ f ++ CExpr.occLifts (EvenProg.outPC T X ws) ρ g)[i]?
  rw [List.getElem?_append_left (by rw [CExpr.length_occLifts]; exact hi)]

theorem slice_comp_right {ρ : H} {f g : CExpr R₀.signature} {vb : ℕ} (h : Slice T X ws c₀ ρ (.comp f g) vb) :
    Slice T X ws c₀ ρ g (vb + nVars f) := by
  obtain ⟨⟨E, ps, hE⟩, hs⟩ := h
  obtain ⟨-, -, Eg, pg, -, hg, -⟩ := EvenProg.expandVars_comp_some hE
  refine ⟨⟨Eg, pg, hg⟩, fun i hi => ?_⟩
  have hlt : nVars f + i < nVars (CExpr.comp f g) := by
    simp only [nVars, CExpr.varKinds, List.length_append]; exact Nat.add_lt_add_left hi _
  rw [Nat.add_assoc, ← hs _ hlt]
  change _ = (CExpr.occLifts (EvenProg.outPC T X ws) ρ f ++ CExpr.occLifts (EvenProg.outPC T X ws) ρ g)[nVars f + i]?
  rw [List.getElem?_append_right (by rw [CExpr.length_occLifts]; exact Nat.le_add_right _ _),
    CExpr.length_occLifts, Nat.add_sub_cancel_left]

theorem slice_tensor_left {ρ : H} {f g : CExpr R₀.signature} {vb : ℕ} (h : Slice T X ws c₀ ρ (.tensor f g) vb) :
    Slice T X ws c₀ (permLift (EvenProg.outPC T X ws g) ρ) f vb := by
  obtain ⟨⟨E, ps, hE⟩, hs⟩ := h
  obtain ⟨Ef, pf, -, -, hf, -⟩ := EvenProg.expandVars_tensor_some hE
  refine ⟨⟨Ef, pf, hf⟩, fun i hi => ?_⟩
  have hlt : i < nVars (CExpr.tensor f g) := by
    simp only [nVars, CExpr.varKinds, List.length_append]; exact Nat.lt_add_right _ hi
  rw [← hs i hlt]
  change _ = (CExpr.occLifts (EvenProg.outPC T X ws) ((EvenProg.outPC T X ws g)⁻¹ * ρ) f ++
    CExpr.occLifts (EvenProg.outPC T X ws) ρ g)[i]?
  rw [List.getElem?_append_left (by rw [CExpr.length_occLifts]; exact hi)]
  rfl

theorem slice_tensor_right {ρ : H} {f g : CExpr R₀.signature} {vb : ℕ} (h : Slice T X ws c₀ ρ (.tensor f g) vb) :
    Slice T X ws c₀ ρ g (vb + nVars f) := by
  obtain ⟨⟨E, ps, hE⟩, hs⟩ := h
  obtain ⟨-, -, Eg, pg, -, hg⟩ := EvenProg.expandVars_tensor_some hE
  refine ⟨⟨Eg, pg, hg⟩, fun i hi => ?_⟩
  have hlt : nVars f + i < nVars (CExpr.tensor f g) := by
    simp only [nVars, CExpr.varKinds, List.length_append]; exact Nat.add_lt_add_left hi _
  rw [Nat.add_assoc, ← hs _ hlt]
  change _ = (CExpr.occLifts (EvenProg.outPC T X ws) ((EvenProg.outPC T X ws g)⁻¹ * ρ) f ++
    CExpr.occLifts (EvenProg.outPC T X ws) ρ g)[nVars f + i]?
  rw [List.getElem?_append_right (by rw [CExpr.length_occLifts]; exact Nat.le_add_right _ _),
    CExpr.length_occLifts, Nat.add_sub_cancel_left]

/-- **The second arm of every composite of a subterm of the root is a subterm of the root** at the right lift of the
composite, its variables after those of the first arm. -/
theorem slice_compInfo : ∀ (c : CExpr R₀.signature) (ρ : H) (vb o : ℕ), Slice T X ws c₀ ρ c vb →
    ∀ e ∈ compInfo (outP := EvenProg.outPC T X ws) ρ c vb o, Slice T X ws c₀ e.1 e.2.2.1 (e.2.2.2.1 + nVars e.2.1)
  | .comp f g, ρ, vb, o, h, e, he => by
      simp only [compInfo, List.mem_cons, List.mem_append] at he
      rcases he with rfl | he | he
      · exact slice_comp_right h
      · exact slice_compInfo f ρ vb o (slice_comp_left h) e he
      · exact slice_compInfo g ρ _ _ (slice_comp_right h) e he
  | .tensor f g, ρ, vb, o, h, e, he => by
      simp only [compInfo, List.mem_append] at he
      rcases he with he | he
      · exact slice_compInfo f _ vb o (slice_tensor_left h) e he
      · exact slice_compInfo g ρ _ _ (slice_tensor_right h) e he
  | .occ _, _, _, _, _, e, he => by simp [compInfo] at he
  | .read _, _, _, _, _, e, he => by simp [compInfo] at he
  | .select _, _, _, _, _, e, he => by simp [compInfo] at he
  | .identity _, _, _, _, _, e, he => by simp [compInfo] at he
  | .cup _, _, _, _, _, e, he => by simp [compInfo] at he
  | .cap _, _, _, _, _, e, he => by simp [compInfo] at he
  | .table _ _ _, _, _, _, _, e, he => by simp [compInfo] at he

variable (hleafU : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) →
  ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    wordPerm T.σ E.1 = wordPerm T.σ E.2.1)
include hleafU

include hτ in
/-- **The top label of a subterm of the root with its twist is the value at the leaves of the root of its root word**
(Lemma 14.22). -/
theorem twSlotList_topCL_word {ρ : H} {g : CExpr R₀.signature} {vb : ℕ} (h : Slice T X ws c₀ ρ g vb)
    (y : List (Fin d)) :
    twSlotList τ (topCL code act (EvenProg.inPC T X ws) (EvenProg.outPC T X ws) g ((y.drop vb).take (nVars g)) ρ)
        (permTwist (EvenProg.inPC T X ws g) (EvenProg.outPC T X ws g) ρ) =
      FreeGroup.lift (leafSlot T code X ws c₀ τ y) (CExpr.rootListAt g FreeGroup.of vb) := by
  obtain ⟨⟨E, ps, hE⟩, hs⟩ := h
  rw [← CExpr.rootListAt_eq_lift]
  refine twSlotList_topCL_eq_rootListAt code act (EvenProg.inPC T X ws) (EvenProg.outPC T X ws) τ hτ.act hτ.mul
    (fun c _ _ hc => inPC_expandVars T X ws c hc) (fun c _ _ hc => outPC_expandVars T X ws c hc) hleafU
    (liftLeaf T code (EvenProg.outPC T X ws) c₀ y) g hE ρ _ vb (fun i k ρ' hi => ?_)
  have hlt : i < nVars g := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    rwa [CExpr.length_occLifts] at this
  unfold liftLeaf
  rw [← hs i hlt, hi, List.getElem?_take_of_lt hlt, List.getElem?_drop]

/-- **The pair of the moves of an input letter of a subterm of the root is the value at the leaves of the root of a
fixed word** (Lemma 14.47): the product of the top labels, with their twists, of the right arms of the tensor
products whose left arms the letter enters. -/
theorem movesPair_word : ∀ (g : CExpr R₀.signature) (ρ : H) (vb j : ℕ), Slice T X ws c₀ ρ g vb →
    ∃ V : FreeGroup ℕ, ∀ y : List (Fin d),
      listHom hτ.act hτ.mul (movesPair hτ (wordPerm T.σ ((inLettersC X ws g).take j) *
          permLift (EvenProg.inPC T X ws g) ρ)
        (srcMovesL T code act (EvenProg.inPC T X ws) (EvenProg.outPC T X ws) X ws ρ g vb y j)) =
        FreeGroup.lift (leafSlot T code X ws c₀ τ y) V
  | .comp f g, ρ, vb, j, h => movesPair_word f ρ vb j (slice_comp_left h)
  | .tensor f g, ρ, vb, j, h => by
      by_cases hj : j < inLen ws f
      · obtain ⟨V, hV⟩ := movesPair_word f _ vb j (slice_tensor_left h)
        refine ⟨V * CExpr.rootListAt g FreeGroup.of (vb + nVars f), fun y => ?_⟩
        have hlf : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
        have htw : (wordPerm T.σ ((inLettersC X ws f).take j) * permLift (EvenProg.inPC T X ws f)
            (permLift (EvenProg.outPC T X ws g) ρ))⁻¹ *
            (wordPerm T.σ ((inLettersC X ws (.tensor f g)).take j) * permLift (EvenProg.inPC T X ws (.tensor f g)) ρ) =
            permTwist (EvenProg.inPC T X ws g) (EvenProg.outPC T X ws g) ρ := by
          change (wordPerm T.σ ((inLettersC X ws f).take j) * permLift (wordPerm T.σ (inLettersC X ws f))
            (permLift (wordPerm T.σ (outLettersC X ws g)) ρ))⁻¹ *
            (wordPerm T.σ ((inLettersC X ws f ++ inLettersC X ws g).take j) *
              permLift (wordPerm T.σ (inLettersC X ws f ++ inLettersC X ws g)) ρ) =
            permTwist (wordPerm T.σ (inLettersC X ws g)) (wordPerm T.σ (outLettersC X ws g)) ρ
          rw [List.take_append_of_le_length (by omega), wordPerm_append]
          unfold permTwist permLift
          group
        simp only [srcMovesL, hj, ite_true, movesPair, map_mul, hV y, map_mul]
        congr 1
        rw [listHom_apply, htw, ← twSlotList_eq]
        exact twSlotList_topCL_word hτ code hleafU (slice_tensor_right h) y
      · obtain ⟨V, hV⟩ := movesPair_word g ρ (vb + nVars f) (j - inLen ws f) (slice_tensor_right h)
        refine ⟨V, fun y => ?_⟩
        have hlf : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
        have hl : wordPerm T.σ ((inLettersC X ws (.tensor f g)).take j) * permLift (EvenProg.inPC T X ws (.tensor f g)) ρ =
            wordPerm T.σ ((inLettersC X ws g).take (j - inLen ws f)) * permLift (EvenProg.inPC T X ws g) ρ := by
          change wordPerm T.σ ((inLettersC X ws f ++ inLettersC X ws g).take j) *
              permLift (wordPerm T.σ (inLettersC X ws f ++ inLettersC X ws g)) ρ =
            wordPerm T.σ ((inLettersC X ws g).take (j - inLen ws f)) * permLift (wordPerm T.σ (inLettersC X ws g)) ρ
          rw [List.take_append, List.take_of_length_le (by omega), hlf, wordPerm_append, wordPerm_append]
          unfold permLift
          group
        simp only [srcMovesL, hj, ite_false]
        rw [hl]
        exact hV y
  | .occ _, _, _, _, _ => ⟨1, fun y => by simp [srcMovesL, movesPair]⟩
  | .read _, _, _, _, _ => ⟨1, fun y => by simp [srcMovesL, movesPair]⟩
  | .select _, _, _, _, _ => ⟨1, fun y => by simp [srcMovesL, movesPair]⟩
  | .identity _, _, _, _, _ => ⟨1, fun y => by simp [srcMovesL, movesPair]⟩
  | .cup _, _, _, _, _ => ⟨1, fun y => by simp [srcMovesL, movesPair]⟩
  | .cap _, _, _, _, _ => ⟨1, fun y => by simp [srcMovesL, movesPair]⟩
  | .table _ _ _, _, _, _, _ => ⟨1, fun y => by simp [srcMovesL, movesPair]⟩

/-- **The pair of a band at a composite of the root is the value at the leaves of the root of a fixed word.** -/
theorem bandPair_word (hE : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ), CExpr.expandVars X ws c₀ = some (E, ps))
    {i : ℕ} (hi : i < (compInfo (outP := EvenProg.outPC T X ws) 1 c₀ 0 0).length) (k : ℕ) :
    ∃ V : FreeGroup ℕ, ∀ y : List (Fin d),
      listHom hτ.act hτ.mul (bandPair hτ code (inProgram := EvenProg.inPC T X ws) (outP := EvenProg.outPC T X ws)
        (X := X) (ws := ws) 1 c₀ y i k) = FreeGroup.lift (leafSlot T code X ws c₀ τ y) V := by
  set e := (compInfo (outP := EvenProg.outPC T X ws) 1 c₀ 0 0)[i] with he
  have hs := slice_compInfo c₀ 1 0 0 (slice_root hE) e (List.getElem_mem hi)
  obtain ⟨V, hV⟩ := movesPair_word hτ code hleafU e.2.2.1 e.1 _ k hs
  refine ⟨V, fun y => ?_⟩
  unfold bandPair
  rw [List.getD_eq_getElem _ _ hi]
  exact hV y

end Band

/-! ## Words in the leaves of the root as free words of the lists of the layout -/

section Layout

attribute [local instance] Classical.propDecidable

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Summation (Decodes)

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H] [R'.PrincipalReaders]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature) (ws : WordProgram)
  {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) {d : ℕ} (code : R'.Perms ↪ Fin d)
  {laws : R'.Laws} (M : MoritaLines R' laws) {q : ℕ} (hq : R'.slotWidth ≤ q) (Φ : Finset R'.sorts)
  (τ : H → Equiv.Perm (Σ s, Fin (R'.slots s))) (hτ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
  (π : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → Equiv.Perm R'.sorts)
  (hτπ : ∀ f x, (τ (occTwist T X ws (EvenProg.outPC T X ws) hE M f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ)
  (G : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → Set R'.Perms)
  (hΦ : ∀ r, R'.letterSort (T.rdLetter e (CExpr.selectOf X ws hE) r) ∈ Φ) (words : List GroupWordNode)

include hτ in
/-- **A word in the leaves of the root is, at every point of the domain of the text, the free word of the lists of the
layout that it renumbers** (Lemma 14.22): at a point `z` decoding into the tuple `cz`, the value at the leaves of the
root of `V` carries the global slot of every frame slot `x` to the global slot of the image of `x` under the value of
`reindexFree occOf V` at the lists that `z` reads. -/
theorem sortFrameSlot_layout_word (h1 : τ 1 = 1) (V : FreeGroup ℕ) {cz : Fin ps.length → Fin d}
    {z : Fin (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) → Fin q}
    (hdec : Decodes (T.textWidth laws hq e (CExpr.selectOf X ws hE))
      (fun j => (RecordCodeLegs.ofSlots R' hq laws).kindBlocks code
        (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex) cz z)
    (hz : T.TextDomain laws hq e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws (EvenProg.outPC T X ws) hE M) π hτπ hπ G
      hΦ words z)
    (x : (R'.sortFrame hq Φ).Slot) :
    R'.sortFrameSlot hq Φ (FreeGroup.lift ((T.textLayout laws hq e (CExpr.selectOf X ws hE) Φ τ
        (occTwist T X ws (EvenProg.outPC T X ws) hE M) π hτπ hπ G hΦ words).leafOf
          ((T.textLayout laws hq e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws (EvenProg.outPC T X ws) hE M) π hτπ hπ
            G hΦ words).decodedLists z)) (reindexFree (T.occOf e (CExpr.selectOf X ws hE)) V) x) =
      FreeGroup.lift (leafSlot T code X ws c τ (List.ofFn cz)) V (R'.sortFrameSlot hq Φ x) := by
  obtain ⟨lists, pos, g, hR, hlists, hocc, hoff⟩ := textLeaves_liftLeaf T X ws (EvenProg.outPC T X ws)
    (fun g _ _ hg => outPC_expandVars T X ws g hg) hE code M hq Φ τ hτ π hτπ hπ G hΦ words hdec hz
  rw [(TwistLayout.decoded_eq_of_reads (R'.sortFrame_label_injective hq Φ) pos hR).1]
  exact T.sortFrameSlot_textLayout_free laws hq e (CExpr.selectOf X ws hE) Φ τ
    (occTwist T X ws (EvenProg.outPC T X ws) hE M) π hτπ hπ G hΦ words h1
    (liftLeaf T code (EvenProg.outPC T X ws) c (List.ofFn cz)) g hlists hocc hoff V x

end Layout

end SymPlGH.Paper.MovingNames
