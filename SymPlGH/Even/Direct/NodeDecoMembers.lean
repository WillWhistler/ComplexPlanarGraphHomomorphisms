module

public import SymPlGH.Even.Direct.NodeTurnsRank

/-!
# The members of the creators of an owner from the decorations of the decorated program

Lemmas 14.34 and 14.37. The decorated program decorates every
letter of a stored word by a term relative to its node, in the variables of the node expression and the frames of the
entering runs of the node; a stored segment has one such member (`mem`). Read on the target segments of the creators
of an owner recipe, the members are the members of its read cups and tables (`cwAt`, keyed by word node) and of the
outputs of its occurrences (`cvAt`, keyed by variable). When the members threaded through the recipe are the members of
the segments at the input of every read cap off the rails, the dual half off the cuts, and of every table
(`DecoThreadIn`), and at every read cap a segment off the rails and off the cuts and its dual carry the same member
(`CapsDual`), the read caps read equal members on their two legs there and the tables read the members of their input
segments: the conditions at the atoms of the recipe hold (`atomsOK_deco`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Creators

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm)

/-- **The members of the read cups and tables of a recipe**, keyed by word node: the members of the segments of their
target words (the word half of a read cup); a table sits after the readers of its read inputs. -/
def cwAt : Recipe → ℕ → ℕ → List AccTerm
  | .coupon l s t, offW, k =>
      if NT.listOne l = true ∧ k = offW + inWords NT ws l (ra s) (ra t) then (segs (ra t)).map mem else []
  | .identity _, _, _ => []
  | .cup w, offW, k => if k = offW then (segs (ra w)).map mem else []
  | .cap _, _, _ => []
  | .comp f g, offW, k => if k < offW + wordCount (recipeC NT ws ra cutsAt f) then cwAt f offW k
      else cwAt g (offW + wordCount (recipeC NT ws ra cutsAt f)) k
  | .tensor f g, offW, k => if k < offW + wordCount (recipeC NT ws ra cutsAt f) then cwAt f offW k
      else cwAt g (offW + wordCount (recipeC NT ws ra cutsAt f)) k

/-- **The members of the outputs of the occurrences of a recipe**, keyed by the first variable of the occurrence: the
members of the segments of its target word. -/
def cvAt : Recipe → ℕ → ℕ → List AccTerm
  | .coupon l _ t, offV, k => if NT.listOne l = false ∧ k = offV then (segs (ra t)).map mem else []
  | .identity _, _, _ => []
  | .cup _, _, _ => []
  | .cap _, _, _ => []
  | .comp f g, offV, k => if k < offV + nVars (recipeC NT ws ra cutsAt f) then cvAt f offV k
      else cvAt g (offV + nVars (recipeC NT ws ra cutsAt f)) k
  | .tensor f g, offV, k => if k < offV + nVars (recipeC NT ws ra cutsAt f) then cvAt f offV k
      else cvAt g (offV + nVars (recipeC NT ws ra cutsAt f)) k

/-- The creators `cw`, `cv` agree with `cwAt`, `cvAt` of a recipe on its word nodes and its variables. -/
def CreatorsAt (cw cv : ℕ → List AccTerm) (r : Recipe) (offW offV : ℕ) : Prop :=
  (∀ k, offW ≤ k → k < offW + wordCount (recipeC NT ws ra cutsAt r) →
      cw k = cwAt NT ws ra cutsAt segs mem r offW k) ∧
    ∀ k, offV ≤ k → k < offV + nVars (recipeC NT ws ra cutsAt r) →
      cv k = cvAt NT ws ra cutsAt segs mem r offV k

variable {NT ws ra cutsAt segs mem}

/-- The compiled recipe of a composite has the words of its two factors. -/
theorem wordCount_recipeC_comp (f g : Recipe) :
    wordCount (recipeC NT ws ra cutsAt (.comp f g)) =
      wordCount (recipeC NT ws ra cutsAt f) + wordCount (recipeC NT ws ra cutsAt g) := rfl

/-- The compiled recipe of a tensor has the words of its two factors. -/
theorem wordCount_recipeC_tensor (f g : Recipe) :
    wordCount (recipeC NT ws ra cutsAt (.tensor f g)) =
      wordCount (recipeC NT ws ra cutsAt f) + wordCount (recipeC NT ws ra cutsAt g) := rfl

/-- The compiled recipe of a composite has the variables of its two factors. -/
theorem nVars_recipeC_comp (f g : Recipe) :
    nVars (recipeC NT ws ra cutsAt (.comp f g)) =
      nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g) := by
  show nVars (CExpr.comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)) = _
  simp [nVars, CExpr.varKinds]

/-- The compiled recipe of a tensor has the variables of its two factors. -/
theorem nVars_recipeC_tensor (f g : Recipe) :
    nVars (recipeC NT ws ra cutsAt (.tensor f g)) =
      nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g) := by
  show nVars (CExpr.tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)) = _
  simp [nVars, CExpr.varKinds]

/-- The creators of a composite give those of its two factors. -/
theorem creatorsAt_comp {cw cv : ℕ → List AccTerm} {f g : Recipe} {offW offV : ℕ}
    (h : CreatorsAt NT ws ra cutsAt segs mem cw cv (.comp f g) offW offV) :
    CreatorsAt NT ws ra cutsAt segs mem cw cv f offW offV ∧
      CreatorsAt NT ws ra cutsAt segs mem cw cv g (offW + wordCount (recipeC NT ws ra cutsAt f))
        (offV + nVars (recipeC NT ws ra cutsAt f)) := by
  obtain ⟨hw, hv⟩ := h
  rw [wordCount_recipeC_comp] at hw
  rw [nVars_recipeC_comp] at hv
  refine ⟨⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩, ⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩⟩
  · rw [hw k h1 (by omega)]
    simp [cwAt, h2]
  · rw [hv k h1 (by omega)]
    simp [cvAt, h2]
  · have hk : ¬ k < offW + wordCount (recipeC NT ws ra cutsAt f) := by omega
    rw [hw k (by omega) (by omega)]
    simp [cwAt, hk]
  · have hk : ¬ k < offV + nVars (recipeC NT ws ra cutsAt f) := by omega
    rw [hv k (by omega) (by omega)]
    simp [cvAt, hk]

/-- The creators of a tensor give those of its two factors. -/
theorem creatorsAt_tensor {cw cv : ℕ → List AccTerm} {f g : Recipe} {offW offV : ℕ}
    (h : CreatorsAt NT ws ra cutsAt segs mem cw cv (.tensor f g) offW offV) :
    CreatorsAt NT ws ra cutsAt segs mem cw cv f offW offV ∧
      CreatorsAt NT ws ra cutsAt segs mem cw cv g (offW + wordCount (recipeC NT ws ra cutsAt f))
        (offV + nVars (recipeC NT ws ra cutsAt f)) := by
  obtain ⟨hw, hv⟩ := h
  rw [wordCount_recipeC_tensor] at hw
  rw [nVars_recipeC_tensor] at hv
  refine ⟨⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩, ⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩⟩
  · rw [hw k h1 (by omega)]
    simp [cwAt, h2]
  · rw [hv k h1 (by omega)]
    simp [cvAt, h2]
  · have hk : ¬ k < offW + wordCount (recipeC NT ws ra cutsAt f) := by omega
    rw [hw k (by omega) (by omega)]
    simp [cwAt, hk]
  · have hk : ¬ k < offV + nVars (recipeC NT ws ra cutsAt f) := by omega
    rw [hv k (by omega) (by omega)]
    simp [cvAt, hk]

variable (NT ws ra cutsAt segs mem)

/-- The creators of a recipe from its offsets `0`, `0`. -/
theorem creatorsAt_self (r : Recipe) :
    CreatorsAt NT ws ra cutsAt segs mem (cwAt NT ws ra cutsAt segs mem r 0)
      (cvAt NT ws ra cutsAt segs mem r 0) r 0 0 :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end Creators

/-! ## The atoms of a recipe read the decorations -/

section Atoms

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm)
  (cw cv : ℕ → List AccTerm) (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop) (rail : Letter → Bool)

/-- **The threaded members at the consumers of a recipe are the decorations** (Lemmas 14.34, 14.36 and 14.37): the
members arriving at every table are, in value, the members of the segments of its input word, and those arriving at a
read cap on the word half, at every segment off the rails, the members of its segments; on the dual half, at every such
segment but a cut, the members of the dual segments. -/
def DecoThreadIn : Recipe → ℕ → ℕ → List AccTerm → Prop
  | .coupon l s _, _, _, ms => NT.listOne l = true → ∀ ⦃G : Type⦄ [Group G] (leaf fr : ℕ → G),
      ms.map (AccTerm.eval leaf fr) = ((segs (ra s)).map mem).map (AccTerm.eval leaf fr)
  | .identity _, _, _, _ => True
  | .cup _, _, _, _ => True
  | .cap w, _, _, ms => ∀ ⦃G : Type⦄ [Group G] (leaf fr : ℕ → G), ∀ i < (segs (ra w)).length,
      (∀ x ∈ portWordAt ws (((segs (ra w)).getD i (0, false, false, 0)).1,
        !((segs (ra w)).getD i (0, false, false, 0)).2.1), rail x = false) →
      (ms.getD ((segs (ra w)).length + i) .one).eval leaf fr =
          (mem ((segs (ra w)).getD i (0, false, false, 0))).eval leaf fr ∧
        (i ∉ (cutsAt w).map Prod.fst → (ms.getD ((segs (ra w)).length - 1 - i) .one).eval leaf fr =
          (mem (((segs (ra w)).getD i (0, false, false, 0)).1, !((segs (ra w)).getD i (0, false, false, 0)).2.1,
            !((segs (ra w)).getD i (0, false, false, 0)).2.2.1, ((segs (ra w)).getD i (0, false, false, 0)).2.2.2)).eval
              leaf fr)
  | .comp f g, offW, offV, ms => DecoThreadIn f offW offV ms ∧
      DecoThreadIn g (offW + wordCount (recipeC NT ws ra cutsAt f))
        (offV + nVars (recipeC NT ws ra cutsAt f))
        (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
  | .tensor f g, offW, offV, ms => DecoThreadIn f offW offV (armIn NT ws ra cutsAt segs f g offV ms) ∧
      DecoThreadIn g (offW + wordCount (recipeC NT ws ra cutsAt f))
        (offV + nVars (recipeC NT ws ra cutsAt f))
        (ms.drop (f.segSrc segs ra).length)

/-- **The tables of a recipe carry the decorations** (Lemma 14.34): at every list-1 coupon of the recipe, with
input members of the values of the decorations of its input segments, the table rule holds with the decorations of its
target segments as output members. -/
def TablesDeco : Recipe → Prop
  | .coupon l s t => NT.listOne l = true → ∀ msIn : List AccTerm,
      (∀ leaf fr : ℕ → R.Perms, msIn.map (AccTerm.eval leaf fr) = ((segs (ra s)).map mem).map (AccTerm.eval leaf fr)) →
      TableOK l (ra s) (ra t) msIn ((segs (ra t)).map mem) (tabV l (ra s) (ra t) msIn ((segs (ra t)).map mem))
  | .identity _ => True
  | .cup _ => True
  | .cap _ => True
  | .comp f g => TablesDeco f ∧ TablesDeco g
  | .tensor f g => TablesDeco f ∧ TablesDeco g

/-- **A strand passing a read cap keeps its member** (Lemma 14.34): at every read cap of a recipe, every segment of its
word off the rails and off the cuts and the dual segment carry members of the same value. At a cut the strand closes a
circle, and its member returns changed. -/
def CapsDual : Recipe → Prop
  | .coupon _ _ _ => True
  | .identity _ => True
  | .cup _ => True
  | .cap w => ∀ i < (segs (ra w)).length, i ∉ (cutsAt w).map Prod.fst →
      (∀ x ∈ portWordAt ws (((segs (ra w)).getD i (0, false, false, 0)).1,
        !((segs (ra w)).getD i (0, false, false, 0)).2.1), rail x = false) → ∀ ⦃G : Type⦄ [Group G] (leaf fr : ℕ → G),
      (mem (((segs (ra w)).getD i (0, false, false, 0)).1, !((segs (ra w)).getD i (0, false, false, 0)).2.1,
          !((segs (ra w)).getD i (0, false, false, 0)).2.2.1, ((segs (ra w)).getD i (0, false, false, 0)).2.2.2)).eval
          leaf fr =
        (mem ((segs (ra w)).getD i (0, false, false, 0))).eval leaf fr
  | .comp f g => CapsDual f ∧ CapsDual g
  | .tensor f g => CapsDual f ∧ CapsDual g

variable (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)

/-- **The atoms of a recipe hold at the decorations** (Lemmas 14.34 and 14.37): with the creators
read off the decorations of
their target segments, the creators have one member per segment, every read cap reads equal members on its two legs
(a strand passing it keeps its member), and every table reads the members of its input segments. -/
theorem atomsOK_deco :
    ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), WordsOK NT ws ra cutsAt segs P X carries r →
      CreatorsAt NT ws ra cutsAt segs mem cw cv r offW offV →
      DecoThreadIn NT ws ra cutsAt segs mem cw cv rail r offW offV ms →
      TablesDeco NT ra segs mem tabV TableOK r → CapsDual ws ra cutsAt segs mem rail r →
      AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW offV ms
  | .coupon l s t, offW, offV, ms, hW, hC, hT, htab, _ => by
      obtain ⟨hcw, hcv⟩ := hC
      cases hL : NT.listOne l
      · obtain ⟨k, hk, -⟩ := hW.2.2.1 hL
        have hn : 0 < nVars (recipeC NT ws ra cutsAt (.coupon l s t)) := by
          cases hd : decoderLeg NT ws l (ra t) k with
          | none =>
              have hc : recipeC NT ws ra cutsAt (.coupon l s t) = occExpr k := by
                simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
              rw [hc]
              simp only [occExpr, nVars, CExpr.varKinds, List.length_append, List.length_map, List.length_cons,
                List.length_nil]
              omega
          | some r =>
              have hc : recipeC NT ws ra cutsAt (.coupon l s t) = decoderExpr k r := by
                simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
              rw [hc]
              simp only [decoderExpr, nVars, CExpr.varKinds, List.length_append, List.length_map, List.length_cons,
                List.length_nil]
              omega
        have e := hcv offV le_rfl (by omega)
        simp only [cvAt, hL, and_self, ite_true] at e
        simp [AtomsOK, hL, e]
      · have hn := one_le_wordCount_tableExpr (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t)
        have hw : wordCount (recipeC NT ws ra cutsAt (.coupon l s t)) =
            inWords NT ws l (ra s) (ra t) + wordCount (tableExpr NT ws l (ra s) (ra t)) :=
          wordCount_couponExpr_listOne hL
        have e := hcw (offW + inWords NT ws l (ra s) (ra t)) (by omega) (by omega)
        simp only [cwAt, hL, and_self, ite_true] at e
        simp only [AtomsOK, hL, ite_true, e, List.length_map, true_and]
        exact htab hL ms fun leaf fr => hT hL leaf fr
  | .identity _, _, _, _, _, _, _, _, _ => trivial
  | .cup w, offW, offV, ms, _, hC, _, _, _ => by
      have e := hC.1 offW le_rfl (by simp [recipeC, translateRecipeCut, wordCount])
      simp only [cwAt, ite_true] at e
      simp [AtomsOK, e]
  | .cap w, _, _, ms, _, _, hT, _, hcap => by
      intro leaf fr i hi hcut hrail
      obtain ⟨h1, h2⟩ := hT leaf fr i hi hrail
      rw [h2 hcut, h1]
      exact hcap i hi hcut hrail leaf fr
  | .comp f g, offW, offV, ms, hW, hC, hT, htab, hcap => by
      obtain ⟨hCf, hCg⟩ := creatorsAt_comp hC
      exact ⟨atomsOK_deco f offW offV ms hW.1 hCf hT.1 htab.1 hcap.1,
        atomsOK_deco g _ _ _ hW.2.1 hCg hT.2 htab.2 hcap.2⟩
  | .tensor f g, offW, offV, ms, hW, hC, hT, htab, hcap => by
      obtain ⟨hCf, hCg⟩ := creatorsAt_tensor hC
      exact ⟨atomsOK_deco f offW offV _ hW.1 hCf hT.1 htab.1 hcap.1,
        atomsOK_deco g _ _ _ hW.2 hCg hT.2 htab.2 hcap.2⟩

end Atoms

/-! ## The runs of a row from the decorations of its segments -/

section Runs

variable (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm)
  (rd : ℕ × Bool → List Bool)

/-- **The runs of a row read the decorations** when the members of its segments, in order, are the decorations. -/
theorem splitRuns_eval {G : Type} [Group G] (leaf fr : ℕ → G) : ∀ (row : List (ℕ × Bool)) (ms : List AccTerm),
    ms.map (AccTerm.eval leaf fr) = ((row.flatMap segsQ).map mem).map (AccTerm.eval leaf fr) →
    (splitRuns segsQ row ms).map (List.map (AccTerm.eval leaf fr)) =
      (row.map fun q => (segsQ q).map mem).map (List.map (AccTerm.eval leaf fr))
  | [], _, _ => rfl
  | q :: row, ms, h => by
      rw [List.flatMap_cons, List.map_append, List.map_append] at h
      have hA : (((segsQ q).map mem).map (AccTerm.eval leaf fr)).length = (segsQ q).length := by simp
      have ht : (ms.take (segsQ q).length).map (AccTerm.eval leaf fr) =
          ((segsQ q).map mem).map (AccTerm.eval leaf fr) := by
        rw [List.map_take, h, List.take_left' hA]
      have hd : (ms.drop (segsQ q).length).map (AccTerm.eval leaf fr) =
          ((row.flatMap segsQ).map mem).map (AccTerm.eval leaf fr) := by
        rw [List.map_drop, h, List.drop_left' hA]
      simp only [splitRuns, List.map_cons, ht]
      rw [splitRuns_eval leaf fr row _ hd]

/-- **Replacing the entering runs by their frames keeps agreement at the leaving runs**: two lists of runs with the same
values at their leaving runs have the same values after their entering runs are replaced by their frames. -/
theorem enterFrames_eval_congr {G : Type} [Group G] (leaf fr : ℕ → G) : ∀ (base : ℕ) (row : List (ℕ × Bool))
    (mss mss' : List (List AccTerm)),
    List.Forall₂ (fun q m => m.length = (segsQ q).length) row mss →
    List.Forall₂ (fun q m => m.length = (segsQ q).length) row mss' →
    (∀ k q i s, row[k]? = some q → (segsQ q)[i]? = some s → s.2.2.1 = true →
      ((mss.getD k []).getD i .one).eval leaf fr = ((mss'.getD k []).getD i .one).eval leaf fr) →
    (enterFrames segsQ rd base row mss).map (List.map (AccTerm.eval leaf fr)) =
      (enterFrames segsQ rd base row mss').map (List.map (AccTerm.eval leaf fr))
  | _, [], [], [], .nil, .nil, _ => rfl
  | base, q :: row, ms :: mss, ms' :: mss', .cons h t, .cons h' t', H => by
      simp only [enterFrames, List.map_cons, List.cons.injEq]
      refine ⟨?_, enterFrames_eval_congr leaf fr _ row mss mss' t t' fun k q' i s hq hs hd =>
        H (k + 1) q' i s (by simpa using hq) hs hd⟩
      apply List.ext_getElem (by simp [h, h'])
      intro i h1 h2
      have hi : i < (segsQ q).length := by simpa [h] using h1
      simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_zip]
      split_ifs with hs
      · have := H 0 q i (segsQ q)[i] rfl (List.getElem?_eq_getElem hi) hs
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < ms.length by omega),
          List.getElem?_eq_getElem (show i < ms'.length by omega)] using this
      · rfl
      · rfl

/-- **Runs whose entering members are their frames, or the unit at the read runs, are unchanged by `enterFrames`**, in
value. -/
theorem enterFrames_eval_self {G : Type} [Group G] (leaf fr : ℕ → G) : ∀ (base : ℕ) (row : List (ℕ × Bool))
    (mss : List (List AccTerm)), List.Forall₂ (fun q m => m.length = (segsQ q).length) row mss →
    (∀ k q i s, row[k]? = some q → (segsQ q)[i]? = some s → s.2.2.1 = false → (rd q).getD i false = false →
      ((mss.getD k []).getD i .one).eval leaf fr = fr (base + ((row.take k).map fun q => (segsQ q).length).sum + i)) →
    (∀ k q i s, row[k]? = some q → (segsQ q)[i]? = some s → s.2.2.1 = false → (rd q).getD i false = true →
      ((mss.getD k []).getD i .one).eval leaf fr = 1) →
    (enterFrames segsQ rd base row mss).map (List.map (AccTerm.eval leaf fr)) =
      mss.map (List.map (AccTerm.eval leaf fr))
  | _, [], [], .nil, _, _ => rfl
  | base, q :: row, ms :: mss, .cons h t, H, H1 => by
      simp only [enterFrames, List.map_cons, List.cons.injEq]
      refine ⟨?_, enterFrames_eval_self leaf fr _ row mss t (fun k q' i s hq hs hd hr => ?_)
        fun k q' i s hq hs hd hr => H1 (k + 1) q' i s (by simpa using hq) hs hd hr⟩
      · apply List.ext_getElem (by simp [h])
        intro i h1 h2
        have hi : i < (segsQ q).length := by simpa [h] using h1
        have hms : ((ms :: mss).getD 0 []).getD i .one = ms[i]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < ms.length by omega)]
        simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_zip]
        split_ifs with hs hr
        · rfl
        · have := H1 0 q i (segsQ q)[i] rfl (List.getElem?_eq_getElem hi) (by simpa using hs) hr
          rw [hms] at this
          exact this.symm
        · have := H 0 q i (segsQ q)[i] rfl (List.getElem?_eq_getElem hi) (by simpa using hs) (by simpa using hr)
          rw [hms] at this
          simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero] at this
          exact this.symm
      · have := H (k + 1) q' i s (by simpa using hq) hs hd hr
        simp only [List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons] at this
        rw [this]
        congr 1
        omega

/-- Two lists of runs with the same values have the same value at every run. -/
theorem eval_getD_getD {G : Type} [Group G] (leaf fr : ℕ → G) {mss mss' : List (List AccTerm)}
    (h : mss.map (List.map (AccTerm.eval leaf fr)) = mss'.map (List.map (AccTerm.eval leaf fr))) (k i : ℕ) :
    ((mss.getD k []).getD i .one).eval leaf fr = ((mss'.getD k []).getD i .one).eval leaf fr := by
  have e1 := congrArg (fun L => L[k]?) h
  simp only [List.getElem?_map] at e1
  simp only [List.getD_eq_getElem?_getD]
  cases hk : mss[k]? with
  | none =>
      cases hk' : mss'[k]? with
      | none => rfl
      | some m' => rw [hk, hk'] at e1; simp at e1
  | some m =>
      cases hk' : mss'[k]? with
      | none => rw [hk, hk'] at e1; simp at e1
      | some m' =>
          rw [hk, hk'] at e1
          simp only [Option.map_some, Option.some.injEq] at e1
          have e2 := congrArg (fun L => L[i]?) e1
          simp only [List.getElem?_map] at e2
          simp only [Option.getD_some]
          cases hi : m[i]? with
          | none =>
              cases hi' : m'[i]? with
              | none => rfl
              | some b => rw [hi, hi'] at e2; simp at e2
          | some a =>
              cases hi' : m'[i]? with
              | none => rw [hi, hi'] at e2; simp at e2
              | some b => rw [hi, hi'] at e2; simpa using e2

end Runs

/-! ## The runs of a node from the decorations of its ports -/

section DecoRuns

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (addr : ℕ → ℕ)
  (mem : ℕ × Bool × Bool × ℕ → AccTerm) (rd : ℕ × Bool → List Bool)

/-- **The decorations of the runs of a row**: at every port, the decoration of each of its segments. -/
def runsDeco (row : List (ℕ × Bool)) : List (List AccTerm) :=
  row.map fun q => (portSegsAt segs addr q).map mem

/-- The decorated runs have one member per segment of each port. -/
theorem forall₂_runsDeco : ∀ row : List (ℕ × Bool),
    List.Forall₂ (fun q m => m.length = (portSegsAt segs addr q).length) row (runsDeco segs addr mem row)
  | [] => .nil
  | _ :: row => .cons (by simp) (forall₂_runsDeco row)

/-- The decorated run at a segment is its member. -/
theorem runsDeco_getD {row : List (ℕ × Bool)} {k : ℕ} {q : ℕ × Bool} {i : ℕ} {s : ℕ × Bool × Bool × ℕ}
    (hq : row[k]? = some q) (hs : (portSegsAt segs addr q)[i]? = some s) :
    ((runsDeco segs addr mem row).getD k []).getD i .one = mem s := by
  simp [runsDeco, List.getD_eq_getElem?_getD, hq, hs]

/-- **The entering runs of an owner evaluate to their frames, or to the unit at the read runs** (Lemma 14.34)
when the members threaded through its recipe are the decorations of the segments of its ports and the decoration of an
entering segment is its frame, or the unit at a read run. -/
theorem ownerMembers_eval_deco {G : Type} [Group G] (recipe : Recipe) (row : List (ℕ × Bool))
    (hthread : ∀ leaf fr : ℕ → G,
      (memOut NT ws ra cutsAt segs cw cv recipe 0 0 []).map (AccTerm.eval leaf fr) =
      ((row.flatMap (portSegsAt segs addr)).map mem).map (AccTerm.eval leaf fr))
    (henter : ∀ k q i s, row[k]? = some q → (portSegsAt segs addr q)[i]? = some s → s.2.2.1 = false →
      (rd q).getD i false = false →
        mem s = .frame (((row.take k).map fun q => (portSegsAt segs addr q).length).sum + i))
    (hread : ∀ (k : ℕ) (q : ℕ × Bool) (i : ℕ) s, row[k]? = some q → (portSegsAt segs addr q)[i]? = some s →
      s.2.2.1 = false → (rd q).getD i false = true → mem s = .one)
    (leaf fr : ℕ → G) :
    (ownerMembers NT ws ra cutsAt segs cw cv addr rd recipe row).map (List.map (AccTerm.eval leaf fr)) =
      (splitRuns (portSegsAt segs addr) row (memOut NT ws ra cutsAt segs cw cv recipe 0 0 [])).map
        (List.map (AccTerm.eval leaf fr)) := by
  have hsplit := splitRuns_eval (portSegsAt segs addr) mem leaf fr row _ (hthread leaf fr)
  have hlenM : (memOut NT ws ra cutsAt segs cw cv recipe 0 0 []).length =
      (row.flatMap (portSegsAt segs addr)).length := by
    simpa using congrArg List.length (hthread leaf fr)
  refine enterFrames_eval_self (portSegsAt segs addr) rd leaf fr 0 row _
    (forall₂_splitRuns (portSegsAt segs addr) row _ hlenM) (fun k q i s hq hs hd hr => ?_)
    fun k q i s hq hs hd hr => ?_
  · rw [eval_getD_getD leaf fr hsplit k i]
    have h := runsDeco_getD segs addr mem hq hs
    unfold runsDeco at h
    rw [h, henter k q i s hq hs hd hr, Nat.zero_add]
    rfl
  · rw [eval_getD_getD leaf fr hsplit k i]
    have h := runsDeco_getD segs addr mem hq hs
    unfold runsDeco at h
    rw [h, hread k q i s hq hs hd hr]
    rfl

/-- The runs of an owner, in value, are the decorations of its ports with the entering runs replaced by their frames,
or by the unit at the read runs. -/
theorem ownerMembers_eval_runsDeco {G : Type} [Group G] (recipe : Recipe) (row : List (ℕ × Bool))
    (hthread : ∀ leaf fr : ℕ → G,
      (memOut NT ws ra cutsAt segs cw cv recipe 0 0 []).map (AccTerm.eval leaf fr) =
      ((row.flatMap (portSegsAt segs addr)).map mem).map (AccTerm.eval leaf fr)) (leaf fr : ℕ → G) :
    (ownerMembers NT ws ra cutsAt segs cw cv addr rd recipe row).map (List.map (AccTerm.eval leaf fr)) =
      (enterFrames (portSegsAt segs addr) rd 0 row (runsDeco segs addr mem row)).map
        (List.map (AccTerm.eval leaf fr)) := by
  have hsplit := splitRuns_eval (portSegsAt segs addr) mem leaf fr row _ (hthread leaf fr)
  have hlenM : (memOut NT ws ra cutsAt segs cw cv recipe 0 0 []).length =
      (row.flatMap (portSegsAt segs addr)).length := by
    simpa using congrArg List.length (hthread leaf fr)
  exact enterFrames_eval_congr (portSegsAt segs addr) rd leaf fr 0 row _ _
    (forall₂_splitRuns (portSegsAt segs addr) row _ hlenM) (forall₂_runsDeco segs addr mem row)
    fun k _ i _ _ _ _ => eval_getD_getD leaf fr hsplit k i

/-- The runs of a coupon node, in value, are the decorations of its ports with the entering runs replaced by their
frames, or by the unit at the read runs, when its leaving decorations are the unit. -/
theorem couponMembers_eval_runsDeco {G : Type} [Group G] (row : List (ℕ × Bool))
    (hleave : ∀ (k : ℕ) (q : ℕ × Bool) (i : ℕ) s, row[k]? = some q → (portSegsAt segs addr q)[i]? = some s →
      s.2.2.1 = true → ∀ leaf fr : ℕ → G, (mem s).eval leaf fr = 1) (leaf fr : ℕ → G) :
    (couponMembers segs addr rd row).map (List.map (AccTerm.eval leaf fr)) =
      (enterFrames (portSegsAt segs addr) rd 0 row (runsDeco segs addr mem row)).map
        (List.map (AccTerm.eval leaf fr)) := by
  refine enterFrames_eval_congr (portSegsAt segs addr) rd leaf fr 0 row _ _
    (forall₂_replicate_ports segs addr row) (forall₂_runsDeco segs addr mem row) fun k q i s hq hs hd => ?_
  rw [getD_replicate_one, runsDeco_getD segs addr mem hq hs, hleave k q i s hq hs hd leaf fr]
  rfl

end DecoRuns

end SymPlGH.Record.Direct
