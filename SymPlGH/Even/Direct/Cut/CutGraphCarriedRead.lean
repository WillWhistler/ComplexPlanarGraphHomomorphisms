module

public import SymPlGH.Even.Direct.Cut.CutGraphBaseNode

/-!
# The carried positions of an owner read the values

See Section 12.

By induction on the recipe of an owner, the members of its carried positions (`passCarried`) are the members their
member reads take off the values (`passCarriedReads`), entry by entry (`carriedRead`): at an occurrence the members
arriving at its source letters and the members of its creator at its target letters; at a table of list `1` the members
arriving at its read source letters and the members of its creator at its fresh target letters; at a cap the members
arriving at the two halves at every cut letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## Lists -/

/-- The filtered indexed entries of a list are related to their indices. -/
theorem forall₂_zipIdx_filter {α : Type} {Rel : α × ℕ → ℕ → Prop} (f : ℕ → Bool) :
    ∀ (L : List α) (i : ℕ), (∀ j (h : j < L.length), f (i + j) = true → Rel (L[j], i + j) (i + j)) →
      List.Forall₂ Rel ((L.zipIdx i).filter fun q => f q.2) ((List.range' i L.length).filter f)
  | [], _, _ => .nil
  | a :: L, i, h => by
      have ih := forall₂_zipIdx_filter f L (i + 1) fun j hj hf => by
        have := h (j + 1) (by simp; omega) (by rwa [show i + (j + 1) = i + 1 + j by omega])
        simpa [show i + (j + 1) = i + 1 + j by omega] using this
      rw [List.zipIdx_cons, List.length_cons, List.range'_succ, List.filter_cons, List.filter_cons]
      by_cases hf : f i = true
      · simp only [hf, ↓reduceIte]
        have h0 := h 0 (by simp) (by simpa using hf)
        rw [List.getElem_cons_zero, Nat.add_zero] at h0
        exact .cons h0 ih
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact ih

/-- Indexed maps transport a pointwise relation. -/
theorem forall₂_mapIdx {α β γ δ : Type} {Rel : α → β → Prop} {Rel' : γ → δ → Prop} (g : ℕ → α → γ) (h : β → δ)
    (hR : ∀ k a b, Rel a b → Rel' (g k a) (h b)) :
    ∀ {A : List α} {B : List β}, List.Forall₂ Rel A B → List.Forall₂ Rel' (A.mapIdx g) (B.map h)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hab t => by
      rw [List.mapIdx_cons, List.map_cons]
      exact .cons (hR 0 _ _ hab) (forall₂_mapIdx (fun i => g (i + 1)) h (fun k a b hr => hR (k + 1) a b hr) t)

section Words

variable {L : ExactFieldPresentation} {R : RecordDatum L} (P : DecoProgram)

/-- The letter references of unit-length segments zip the segments with the members. -/
theorem letterRefs_unit : ∀ {l : List (ℕ × Bool × Bool × ℕ)} {ms : List AccTerm}, (∀ s ∈ l, P.len s.1 = 1) →
    letterRefs P l ms = List.zipWith (fun s m => (m, (s.1, 0, s.2.1))) l ms
  | [], _, _ => by simp [letterRefs]
  | _ :: _, [], _ => by simp [letterRefs]
  | s :: l, m :: ms, h => by
      have ih := letterRefs_unit (l := l) (ms := ms) fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
      unfold letterRefs at ih ⊢
      rw [List.zipWith_cons_cons, List.flatten_cons, ih, h s List.mem_cons_self, List.zipWith_cons_cons]
      rfl

end Words

/-! ## The carried positions of a recipe -/

section Carried

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState) {G : Type} [Group G]
  (leaf : ℕ → G) (w : CEnd → CutValG G)
  (mem : ℕ × Bool × Bool × ℕ → AccTerm) (cw cv : ℕ → List AccTerm) (val : (ℕ × ℕ) × Bool → AccTerm)
  (leaf' fr' : ℕ → G) (addrs : List ℕ)

/-- **A carried position has the member its member read takes off the values.** -/
def CarRead (c : AccTerm × (ℕ × ℕ × Bool) × ℕ) (m : MemberRead) : Prop :=
  c.1.eval leaf' fr' = memberEval leaf w m

/-- The layer reads of unit-length segments, in closed form. -/
theorem layerReads_unit (a : ℕ) (b : Bool) : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (i : ℕ),
    (∀ s ∈ l, (Dd.prog p).len s.1 = 1) →
    ((l.zipIdx i).map fun sj => (List.range ((Dd.prog p).len sj.1.1)).map
        fun _ => MemberRead.at (.own (a, sj.2) b) .one).flatten =
      (List.range' i l.length).map fun j => MemberRead.at (.own (a, j) b) .one
  | [], _, _ => rfl
  | s :: l, i, h => by
      rw [List.zipIdx_cons, List.map_cons, List.flatten_cons, h s List.mem_cons_self,
        layerReads_unit a b l (i + 1) fun s' hs' => h s' (List.mem_cons_of_mem _ hs'), List.length_cons,
        List.range'_succ, List.map_cons]
      rfl

/-- **A layer of a word, one letter per segment, under members of the values at the ends `b` of its letters.** -/
theorem carriedAt_layer (hW : WordVals Dd p w val leaf' fr' addrs) {a : ℕ} (ha : a ∈ addrs) (b : Bool)
    (base n : ℕ) (hn : n ≤ (Dd.segsAt p (Dd.raOf p a)).length) {ms : List AccTerm} (hml : n ≤ ms.length)
    (hm : ∀ j (h : j < n), (ms[j]'(by omega)).eval leaf' fr' = (w (.own (a, j) b)).2.2) :
    List.Forall₂ (CarRead leaf w leaf' fr') (carriedAt (Dd.prog p) base ((Dd.segsAt p (Dd.raOf p a)).take n) ms)
      (layerReads Dd p a (Dd.raOf p a) b n) := by
  have hunit : ∀ s ∈ (Dd.segsAt p (Dd.raOf p a)).take n, (Dd.prog p).len s.1 = 1 := by
    intro s hs
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    simp only [List.length_take] at hj
    have := hW.letters a ha j (by omega) true
    rw [List.getElem_take, ← length_decoWordAt (Dd.prog p) _ (Dd.segsAt p (Dd.raOf p a))[j].2.1, this]
    rfl
  have htl : ((Dd.segsAt p (Dd.raOf p a)).take n).length = n := by simp; omega
  unfold layerReads carriedAt
  rw [layerReads_unit Dd p a b _ 0 hunit, letterRefs_unit (Dd.prog p) hunit, htl]
  refine forall₂_mapIdx (Rel := fun (e : AccTerm × ℕ × ℕ × Bool) (j : ℕ) =>
      e.1.eval leaf' fr' = memberEval leaf w (.at (.own (a, j) b) .one))
    (fun j e => (e.1, e.2, base + j)) (fun j => MemberRead.at (.own (a, j) b) .one) (fun k e j h => h)
    (forall₂_of_getElem ?_ fun j h1 h2 => ?_)
  · simp only [List.length_zipWith, List.length_range', htl, Nat.min_eq_left hml]
  · have hj : j < n := by simp only [List.length_range'] at h2; exact h2
    simp only [List.getElem_zipWith, List.getElem_range', Nat.zero_add, Nat.one_mul]
    rw [hm j hj]
    simp [memberEval, AccTerm.eval]

/-- A pointwise relation lifts to the flat map over the indexed list. -/
theorem forall₂_flatMap_zipIdx {α β γ : Type} {Rel : β → γ → Prop} (F : α × ℕ → List β) (G : α → List γ) :
    ∀ (cs : List α) (i : ℕ), (∀ c ∈ cs, ∀ k, List.Forall₂ Rel (F (c, k)) (G c)) →
      List.Forall₂ Rel ((cs.zipIdx i).flatMap F) (cs.flatMap G)
  | [], _, _ => .nil
  | c :: cs, i, h => by
      rw [List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons]
      exact List.rel_append (h c List.mem_cons_self i)
        (forall₂_flatMap_zipIdx F G cs (i + 1) fun c' hc' k => h c' (List.mem_cons_of_mem _ hc') k)

/-- **The carried positions of a recipe have the members their member reads take off the values**
(Section 12), entry by entry. -/
theorem carriedRead (hW : WordVals Dd p w val leaf' fr' addrs)
    (hcuts : ∀ a ∈ addrs, ∀ c ∈ Dd.cutsAt p a, c.1 < (Dd.segsAt p (Dd.raOf p a)).length) :
    ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), r.Typed p.1.1 →
      (∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length) →
      CreatorsAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem cw cv r offW offV →
      FlowLaws NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem p.1.1 val r offV →
      FlowIn NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p.1.1 val r offV ms →
      (∀ a ∈ r.addresses, a ∈ addrs) →
      List.Forall₂ (CarRead leaf w leaf' fr')
        (passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p) r offW offV ms)
        (passCarriedReads NT Dd p r)
  | .coupon l s t, offW, offV, ms, _, hlen, hC, hF, hin, ha => by
      have hta : t ∈ addrs := ha t (by simp [Expr.addresses])
      have hsa : s ∈ addrs := ha s (by simp [Expr.addresses])
      have hmt : ∀ k (hk : k < (Dd.segsAt p (Dd.raOf p t)).length),
          (mem (Dd.segsAt p (Dd.raOf p t))[k]).eval leaf' fr' = (w (.own (t, k) true)).2.2 := by
        intro k hk
        have := hF.2 k hk _ leaf' fr'
        rw [List.getD_eq_getElem _ _ hk] at this
        rw [this, hW.vals t hta k hk true]
      simp only [passCarried, passCarriedReads]
      by_cases hL : NT.listOne l = true
      · -- the read source letters, then the fresh target letters, of a table of list `1`
        simp only [hL, ↓reduceIte]
        have hcw : cw (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)) =
            (Dd.segsAt p (Dd.raOf p t)).map mem := by
          have hn := one_le_wordCount_tableExpr (NT := NT) (ws := Dd.words p) (l := l) (s := Dd.raOf p s)
            (t := Dd.raOf p t)
          have hw : wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (.coupon l s t)) =
              inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) +
                wordCount (tableExpr NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)) :=
            wordCount_couponExpr_listOne hL
          have e := hC.1 (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)) (by omega) (by omega)
          simpa [cwAt, hL] using e
        refine List.rel_append ?_ ?_
        · -- the read source letters, under the members arriving at them
          unfold inCarried
          cases hri : inReadOf NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) with
          | none => exact .nil
          | some _ =>
              obtain ⟨hml, hmv⟩ := hin
              have hns : (Dd.segsAt p (Dd.raOf p s)).length = (p.1.1.word s).length :=
                hlen s (by simp [Expr.addresses])
              have hml' : ms.length = (Dd.segsAt p (Dd.raOf p s)).length := by
                simp [Expr.srcPos, Expr.length_posWord] at hml
                omega
              dsimp only
              unfold freshCarried
              rw [List.range_eq_range']
              refine forall₂_mapIdx (Rel := fun (q : ((ℕ × Bool × Bool × ℕ) × AccTerm) × ℕ) (j : ℕ) =>
                  q.1.2.eval leaf' fr' = memberEval leaf w (.at (.own (s, j) false) .one))
                _ (fun j => MemberRead.at (.own (s, j) false) .one) (fun k q j h => h) ?_
              have hzl : ((Dd.segsAt p (Dd.raOf p s)).zip ms).length = (Dd.segsAt p (Dd.raOf p s)).length := by
                simp [hml']
              rw [← hzl]
              refine forall₂_zipIdx_filter _ _ 0 fun j hj _ => ?_
              simp only [List.getElem_zip, Nat.zero_add]
              rw [hzl] at hj
              have hmj : (ms[j]'(by omega)).eval leaf' fr' = (w (.own (s, j) false)).2.2 := by
                have := hmv j (by simp [Expr.srcPos, Expr.length_posWord]; omega) _ leaf' fr'
                rw [List.getD_eq_getElem _ _ (by omega)] at this
                rw [this]
                have hs : (Expr.srcEnds p.1.1 (.coupon l s t)).getD j ((0, 0), false) = ((s, j), false) := by
                  simp [Expr.srcEnds, Expr.srcPos, Expr.posWord, show j < (p.1.1.word s).length by omega]
                rw [hs]
                simp only [srcMult, AccTerm.eval, inv_one, one_mul]
                exact hW.vals s hsa j hj false
              rw [hmj]
              simp [memberEval, AccTerm.eval]
        · -- the fresh target letters, under the members of the creator
          rw [hcw]
          unfold freshCarried
          rw [List.range_eq_range']
          refine forall₂_mapIdx (Rel := fun (q : ((ℕ × Bool × Bool × ℕ) × AccTerm) × ℕ) (j : ℕ) =>
              q.1.2.eval leaf' fr' = memberEval leaf w (.at (.own (t, j) true) .one))
            _ (fun j => MemberRead.at (.own (t, j) true) .one) (fun k q j h => h) ?_
          have hzl : ((Dd.segsAt p (Dd.raOf p t)).zip ((Dd.segsAt p (Dd.raOf p t)).map mem)).length =
              (Dd.segsAt p (Dd.raOf p t)).length := by simp
          rw [← hzl]
          refine forall₂_zipIdx_filter _ _ 0 fun j hj _ => ?_
          simp only [List.getElem_zip, List.getElem_map, Nat.zero_add]
          rw [hzl] at hj
          rw [hmt j hj]
          simp [memberEval, AccTerm.eval]
      · simp only [hL, Bool.false_eq_true, ↓reduceIte]
        rcases hk : NT.occOf l ((Dd.words p).word (Dd.raOf p s)) ((Dd.words p).word (Dd.raOf p t)) with _ | k
        · exact .nil
        · -- an occurrence: its source letters and its target letters
          obtain ⟨hml, hmv⟩ := hin
          have hns : (Dd.segsAt p (Dd.raOf p s)).length = (p.1.1.word s).length := hlen s (by simp [Expr.addresses])
          have hml' : ms.length = (Dd.segsAt p (Dd.raOf p s)).length := by
            simp [Expr.srcPos, Expr.length_posWord] at hml
            omega
          have hsrc : List.Forall₂ (CarRead leaf w leaf' fr')
              (carriedAt (Dd.prog p) offV (Dd.segsAt p (Dd.raOf p s)) ms)
              (layerReads Dd p s (Dd.raOf p s) false (Dd.segsAt p (Dd.raOf p s)).length) := by
            have h := carriedAt_layer Dd p leaf w val leaf' fr' addrs hW hsa false offV
              (Dd.segsAt p (Dd.raOf p s)).length le_rfl (ms := ms) (by omega) (fun j hj => by
                have := hmv j (by simp [Expr.srcPos, Expr.length_posWord]; omega) _ leaf' fr'
                rw [List.getD_eq_getElem _ _ (by omega)] at this
                rw [this]
                have hs : (Expr.srcEnds p.1.1 (.coupon l s t)).getD j ((0, 0), false) = ((s, j), false) := by
                  simp [Expr.srcEnds, Expr.srcPos, Expr.posWord, show j < (p.1.1.word s).length by omega]
                rw [hs]
                simp only [srcMult, AccTerm.eval, inv_one, one_mul]
                exact hW.vals s hsa j hj false)
            rwa [List.take_length] at h
          -- the members of the creator of the occurrence are those of the target segments
          have hn : 0 < nVars (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (.coupon l s t)) := by
            cases hd : decoderLeg NT (Dd.words p) l (Dd.raOf p t) k with
            | none =>
                have hc : recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (.coupon l s t) = occExpr k := by
                  simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
                rw [hc]
                simp only [occExpr, nVars, CExpr.varKinds, List.length_append, List.length_map, List.length_cons,
                  List.length_nil]
                omega
            | some r =>
                have hc : recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (.coupon l s t) = decoderExpr k r := by
                  simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
                rw [hc]
                simp only [decoderExpr, nVars, CExpr.varKinds, List.length_append, List.length_map,
                  List.length_cons, List.length_nil]
                omega
          have hcv : cv offV = (Dd.segsAt p (Dd.raOf p t)).map mem := by
            have e := hC.2 offV le_rfl (by omega)
            simpa [cvAt, hL] using e
          rw [hcv]
          refine List.rel_append hsrc ?_
          cases decoderLeg NT (Dd.words p) l (Dd.raOf p t) k with
          | some _ =>
              have h := carriedAt_layer Dd p leaf w val leaf' fr' addrs hW hta true
                (offV + (R.signature.input k).length + 1) ((Dd.segsAt p (Dd.raOf p t)).length - 1) (by omega)
                (ms := (Dd.segsAt p (Dd.raOf p t)).map mem) (by simp) (fun j hj => by
                  rw [List.getElem_map]
                  exact hmt j (by omega))
              rwa [← List.dropLast_eq_take] at h
          | none =>
              have h := carriedAt_layer Dd p leaf w val leaf' fr' addrs hW hta true
                (offV + (R.signature.input k).length + 1) (Dd.segsAt p (Dd.raOf p t)).length le_rfl
                (ms := (Dd.segsAt p (Dd.raOf p t)).map mem) (by simp) (fun j hj => by
                  rw [List.getElem_map]
                  exact hmt j hj)
              rwa [List.take_length] at h
  | .identity _, _, _, _, _, _, _, _, _, _ => by simp only [passCarried, passCarriedReads]; exact .nil
  | .cup _, _, _, _, _, _, _, _, _, _ => by simp only [passCarried, passCarriedReads]; exact .nil
  | .cap a, offW, offV, ms, _, hlen, _, _, hin, ha => by
      have haa : a ∈ addrs := ha a (by simp [Expr.addresses])
      have hn : (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length := hlen a (by simp [Expr.addresses])
      obtain ⟨hml, hmv⟩ := hin
      have hml' : ms.length = 2 * (Dd.segsAt p (Dd.raOf p a)).length := by
        simp [Expr.srcPos, Expr.length_posWord] at hml
        omega
      have hsrc : ∀ k (hk : k < ms.length), (ms[k]).eval leaf' fr' =
          (val ((Expr.srcEnds p.1.1 (.cap a)).getD k ((0, 0), false))).eval leaf' fr' := by
        intro k hk
        have := hmv k (by simp [Expr.srcPos, Expr.length_posWord]; omega) _ leaf' fr'
        rw [List.getD_eq_getElem _ _ hk] at this
        rw [this]
        simp [srcMult, AccTerm.eval]
      simp only [passCarried, passCarriedReads]
      refine forall₂_flatMap_zipIdx _ _ _ 0 fun c hc k => ?_
      have hc1 : c.1 < (Dd.segsAt p (Dd.raOf p a)).length := hcuts a haa c hc
      refine .cons ?_ (.cons ?_ .nil)
      · show ((ms.drop (Dd.segsAt p (Dd.raOf p a)).length).getD c.1 .one).eval leaf' fr' =
          memberEval leaf w (.at (.own (a, c.1) false) .one)
        rw [List.getD_eq_getElem?_getD, List.getElem?_drop,
          List.getElem?_eq_getElem (show (Dd.segsAt p (Dd.raOf p a)).length + c.1 < ms.length by omega),
          Option.getD_some, hsrc _ (by omega), srcEnds_cap_getD p.1.1 (by omega), hn]
        simp only [show ¬ ((p.1.1.word a).length + c.1 < (p.1.1.word a).length) by omega, ↓reduceIte,
          Nat.add_sub_cancel_left]
        rw [hW.vals a haa c.1 hc1 false]
        simp [memberEval, AccTerm.eval]
      · show ((ms.take (Dd.segsAt p (Dd.raOf p a)).length).getD ((Dd.segsAt p (Dd.raOf p a)).length - 1 - c.1)
            .one).eval leaf' fr' = memberEval leaf w (.at (.own (a, c.1) true) .one)
        rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
          List.getElem?_eq_getElem (show (Dd.segsAt p (Dd.raOf p a)).length - 1 - c.1 < ms.length by omega),
          Option.getD_some, hsrc _ (by omega), srcEnds_cap_getD p.1.1 (by omega), hn]
        simp only [show (p.1.1.word a).length - 1 - c.1 < (p.1.1.word a).length by omega, ↓reduceIte,
          show (p.1.1.word a).length - 1 - ((p.1.1.word a).length - 1 - c.1) = c.1 by omega]
        rw [hW.vals a haa c.1 hc1 true]
        simp [memberEval, AccTerm.eval]
  | .comp f g, offW, offV, ms, hTy, hlen, hC, hF, hin, ha => by
      obtain ⟨hinf, hing⟩ := flowIn_comp NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem cw cv p.1.1 val
        hTy hlen hC hF hin
      obtain ⟨hTf, hTg, -⟩ := hTy
      obtain ⟨hFf, hFg, -⟩ := hF
      obtain ⟨hCf, hCg⟩ := creatorsAt_comp hC
      simp only [passCarried, passCarriedReads]
      exact List.rel_append
        (carriedRead hW hcuts f offW offV ms hTf (fun a h => hlen a (List.mem_append_left _ h)) hCf hFf hinf
          (fun a h => ha a (List.mem_append_left _ h)))
        (carriedRead hW hcuts g _ _ _ hTg (fun a h => hlen a (List.mem_append_right _ h)) hCg hFg hing
          (fun a h => ha a (List.mem_append_right _ h)))
  | .tensor f g, offW, offV, ms, hTy, hlen, hC, hF, hin, ha => by
      obtain ⟨hinf, hing⟩ := flowIn_tensor NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p.1.1 val
        hlen hin
      obtain ⟨hTf, hTg⟩ := hTy
      obtain ⟨hFf, hFg⟩ := hF
      obtain ⟨hCf, hCg⟩ := creatorsAt_tensor hC
      simp only [passCarried, passCarriedReads]
      exact List.rel_append
        (carriedRead hW hcuts f offW offV _ hTf (fun a h => hlen a (List.mem_append_left _ h)) hCf hFf hinf
          (fun a h => ha a (List.mem_append_left _ h)))
        (carriedRead hW hcuts g _ _ _ hTg (fun a h => hlen a (List.mem_append_right _ h)) hCg hFg hing
          (fun a h => ha a (List.mem_append_right _ h)))

end Carried

end CutGraph

end SymPlGH.Record.Direct
