module

public import SymPlGH.Even.Direct.Elim.ElimFrameRoute
public import SymPlGH.Even.Direct.Elim.ElimOwnerVars
public import SymPlGH.Even.Direct.Elim.ElimEntryCoupon
public import SymPlGH.Even.Direct.Elim.ElimEntryReads
public import SymPlGH.Even.Direct.Elim.Notation
public import SymPlGH.Even.Direct.Elim.ElimOwnerDeco

/-!
# The carried entries of the initial nodes on the variables of the nodes

Lemmas 14.34, 14.36 and 14.37, on the carried positions of the nodes of the elimination.

The member of a carried entry of a node is a member of one of its runs, of the creators of its recipe, a member its
recipe threads, or the unit: so it reads only the variables the members of the runs and the creators read
(`varsBelow_passCarried`, `varsBelow_readsCarried`). The members of the runs of a coupon node are frames or the unit,
those of an owner are threaded through its recipe from the decorations; so at a decorated replay every carried entry of
an initial node reads a variable of the node and its member reads only variables of the node, for a coupon node of
empty input on the word of its row (`vars_decoCoupon`) and for an owner whose decorations read only the variables of
its recipe (`vars_decoOwner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

open SymPlGH.Record.Direct.AccTerm (VarsBelow)

/-- A shift of the frames keeps the variables of a term. -/
private alias varsBelow_shiftFrame' := SymPlGH.Record.Direct.AccTerm.varsBelow_shiftFrame

/-- A member of a list, or the unit, reads only the variables every member reads. -/
theorem varsBelow_getD_one {n : ℕ} (l : List AccTerm) (h : ∀ m ∈ l, VarsBelow n m) (i : ℕ) :
    VarsBelow n (l.getD i .one) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => trivial
  | some m => exact h m (List.mem_of_getElem? hi)

section Members

variable {L : ExactFieldPresentation} {R : RecordDatum L} (P : DecoProgram) {n : ℕ}

/-- **The decorated letters of a segment list carry the members of its segments.** -/
theorem varsBelow_letterRefs : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm),
    (∀ m ∈ ms, VarsBelow n m) → ∀ e ∈ letterRefs P l ms, VarsBelow n e.1
  | [], _, _, e, he => by simp [letterRefs] at he
  | _ :: _, [], _, e, he => by simp [letterRefs] at he
  | s :: l, m :: ms, hms, e, he => by
      rw [letterRefs_cons, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
        exact hms m List.mem_cons_self
      · exact varsBelow_letterRefs l ms (fun m' hm' => hms m' (List.mem_cons_of_mem _ hm')) e he

/-- The carried entries of members with bounded variables have bounded variables. -/
theorem varsBelow_carriedAt (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm)
    (hms : ∀ m ∈ ms, VarsBelow n m) : ∀ e ∈ carriedAt P base l ms, VarsBelow n e.1 := by
  intro e he
  rw [carriedAt, List.mem_mapIdx] at he
  obtain ⟨j, hj, rfl⟩ := he
  exact varsBelow_letterRefs P l ms hms _ (List.getElem_mem hj)

/-- The fresh carried entries of members with bounded variables have bounded variables. -/
theorem varsBelow_freshCarried (base : ℕ) (segsT : List (ℕ × Bool × Bool × ℕ)) (msT : List AccTerm)
    (fresh : ℕ → Bool) (hms : ∀ m ∈ msT, VarsBelow n m) :
    ∀ e ∈ freshCarried P base segsT msT fresh, VarsBelow n e.1 := by
  intro e he
  rw [freshCarried, List.mem_mapIdx] at he
  obtain ⟨j, hj, rfl⟩ := he
  have h1 := (List.mem_filter.mp (List.getElem_mem hj)).1
  exact hms _ (List.of_mem_zip (List.fst_mem_of_mem_zipIdx h1)).2

/-- The input carried entries of members with bounded variables have bounded variables. -/
theorem varsBelow_inCarried (NT : NodeTables R.signature) (ws : WordProgram) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
    (l s t base : ℕ) (msS : List AccTerm) (hms : ∀ m ∈ msS, VarsBelow n m) :
    ∀ e ∈ inCarried NT ws P segs l s t base msS, VarsBelow n e.1 := by
  intro e he
  unfold inCarried at he
  split at he
  · exact varsBelow_freshCarried P _ _ _ _ hms e he
  · simp at he

/-- A read reference of members with bounded variables has bounded variables. -/
theorem varsBelow_readRef (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (k : ℕ)
    (hms : ∀ m ∈ ms, VarsBelow n m) : VarsBelow n (readRef P l ms k).1 := by
  unfold readRef
  rw [List.getD_eq_getElem?_getD]
  cases h : (letterRefs P l ms)[k]? with
  | none => trivial
  | some e => exact varsBelow_letterRefs P l ms hms e (List.mem_of_getElem? h)

variable (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ))

/-- The layer carried entries of members with bounded variables have bounded variables. -/
theorem varsBelow_layerCarried (q0 : ℕ × Bool) (k : ℕ) : ∀ (base : ℕ) (row : List (ℕ × Bool))
    (mss : List (List AccTerm)), (∀ ms ∈ mss, ∀ m ∈ ms, VarsBelow n m) →
      ∀ e ∈ layerCarried P segsQ q0 k base row mss, VarsBelow n e.1
  | _, [], _, _, e, he => by simp [layerCarried] at he
  | _, _ :: _, [], _, e, he => by simp [layerCarried] at he
  | base, q :: row, ms :: mss, h, e, he => by
      simp only [layerCarried, List.mem_append] at he
      rcases he with he | he
      · split_ifs at he
        · rw [List.mem_singleton] at he
          subst he
          exact varsBelow_readRef P _ ms k (h ms List.mem_cons_self)
        · simp at he
      · exact varsBelow_layerCarried q0 k _ row mss (fun ms' h' => h ms' (List.mem_cons_of_mem _ h')) e he

/-- **The reads of a node carry members of its runs.** -/
theorem varsBelow_readsCarried (ws : WordProgram) (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ)
    (addr : ℕ → ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)) (h : ∀ ms ∈ mss, ∀ m ∈ ms, VarsBelow n m) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      ∀ e ∈ readsCarried P segsQ ws letter endOf e0 addr row mss pieces c, VarsBelow n e.1
  | [], _, e, he => by simp [readsCarried] at he
  | st :: rest, c, e, he => by
      simp only [readsCarried] at he
      split_ifs at he
      · rcases List.mem_append.mp he with he | he
        · exact varsBelow_layerCarried P segsQ _ _ _ row mss h e he
        · exact varsBelow_readsCarried ws letter endOf e0 addr row mss h rest _ e he
      · exact varsBelow_readsCarried ws letter endOf e0 addr row mss h rest c e he

/-- **The entering runs of a row are frames or the unit**: the members of the runs read only the variables the members
they are made from read. -/
theorem varsBelow_enterFrames (rd : ℕ × Bool → List Bool) : ∀ (base : ℕ) (row : List (ℕ × Bool))
    (mss : List (List AccTerm)), (∀ ms ∈ mss, ∀ m ∈ ms, VarsBelow n m) →
      ∀ ms ∈ enterFrames segsQ rd base row mss, ∀ m ∈ ms, VarsBelow n m
  | _, [], _, _, ms, h, _, _ => by simp [enterFrames] at h
  | _, _ :: _, [], _, ms, h, _, _ => by simp [enterFrames] at h
  | base, q :: row, ms0 :: mss, hm, ms, h, m, hmem => by
      simp only [enterFrames, List.mem_cons] at h
      rcases h with rfl | h
      · rw [List.mem_mapIdx] at hmem
        obtain ⟨i, hi, rfl⟩ := hmem
        have hz := List.of_mem_zip (List.getElem_mem hi)
        split_ifs
        · exact hm ms0 List.mem_cons_self _ hz.2
        · trivial
        · trivial
      · exact varsBelow_enterFrames rd _ row mss (fun ms' h' => hm ms' (List.mem_cons_of_mem _ h')) ms h m hmem

/-- The runs of a row split off a member list carry its members. -/
private theorem mem_splitRuns' : ∀ (row : List (ℕ × Bool)) (ms : List AccTerm),
    ∀ ms' ∈ splitRuns segsQ row ms, ∀ m ∈ ms', m ∈ ms
  | [], _, _, h, _, _ => by simp [splitRuns] at h
  | q :: row, ms, ms', h, m, hm => by
      simp only [splitRuns, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_of_mem_take hm
      · exact List.mem_of_mem_drop (mem_splitRuns' row _ ms' h m hm)

end Members

section RecipeVars

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (P : DecoProgram)

/-- **The carried entries of a recipe read only the variables** below `n` read by its source members and its creators,
when its variables past the offset lie below `n` (Section 12). -/
theorem varsBelow_passCarried {n : ℕ} (hcw : ∀ k, ∀ m ∈ cw k, VarsBelow n m)
    (hcv : ∀ k, ∀ m ∈ cv k, VarsBelow n m) :
    ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), offV + nVars (recipeC NT ws ra cutsAt r) ≤ n →
      (∀ m ∈ ms, VarsBelow n m) → ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P r offW offV ms, VarsBelow n e.1
  | .coupon l s t, offW, offV, ms, _, hms, e, he => by
      simp only [passCarried] at he
      split_ifs at he
      · rcases List.mem_append.mp he with he | he
        · exact varsBelow_inCarried P NT ws segs l (ra s) (ra t) offV ms hms e he
        · exact varsBelow_freshCarried P _ _ _ _ (hcw _) e he
      · split at he
        · rcases List.mem_append.mp he with he | he
          · exact varsBelow_carriedAt P _ _ ms hms e he
          · split at he
            · exact varsBelow_carriedAt P _ _ _ (hcv _) e he
            · exact varsBelow_carriedAt P _ _ _ (hcv _) e he
        · simp at he
  | .identity _, _, _, _, _, _, e, he => by simp [passCarried] at he
  | .cup _, _, _, _, _, _, e, he => by simp [passCarried] at he
  | .cap w, _, offV, ms, _, hms, e, he => by
      simp only [passCarried, List.mem_flatMap] at he
      obtain ⟨ci, -, he⟩ := he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact varsBelow_getD_one _ (fun m hm => hms m (List.mem_of_mem_drop hm)) _
      · exact varsBelow_getD_one _ (fun m hm => hms m (List.mem_of_mem_take hm)) _
  | .comp f g, offW, offV, ms, hn, hms, e, he => by
      rw [nVars_recipeC_comp] at hn
      simp only [passCarried, List.mem_append] at he
      rcases he with he | he
      · exact varsBelow_passCarried hcw hcv f offW offV ms (by omega) hms e he
      · exact varsBelow_passCarried hcw hcv g _ _ _ (by omega)
          (varsBelow_memOut NT ws ra cutsAt segs cw cv hcw hcv f offW offV ms (by omega) hms) e he
  | .tensor f g, offW, offV, ms, hn, hms, e, he => by
      rw [nVars_recipeC_tensor] at hn
      simp only [passCarried, List.mem_append] at he
      rcases he with he | he
      · refine varsBelow_passCarried hcw hcv f offW offV _ (by omega) (fun m' hm' => ?_) e he
        simp only [armIn, List.mem_map] at hm'
        obtain ⟨m₀, hm₀, rfl⟩ := hm'
        exact ⟨AccTerm.VarsBelow.mono (by simp only [nVars] at hn ⊢; omega) _ (AccTerm.varsBelow_rootTerm _ _),
          hms m₀ (List.mem_of_mem_take hm₀)⟩
      · exact varsBelow_passCarried hcw hcv g _ _ _ (by omega) (fun m' hm' => hms m' (List.mem_of_mem_drop hm')) e he

end RecipeVars

section Row

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {P : DecoProgram} {segs : ℕ → List (ℕ × Bool)} {addr : ℕ → ℕ} (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **The letters of the segments of a row number the letters of the row.** -/
theorem sum_len_row (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
    (hsegs : ∀ q, portSegsW segs q = segPairs (portSegsAt segsAt addr q)) :
    ∀ row : List (ℕ × Bool), ((row.flatMap (portSegsAt segsAt addr)).map fun s => P.len s.1).sum =
      (rowWordLetters X ws addr row).length
  | [] => by simp [rowWordLetters_eq_flatMap]
  | q :: row => by
      rw [List.flatMap_cons, List.map_append, List.sum_append, sum_len_row hseg hsegs row,
        sum_len_eq_segsLetters (R := R₀) P X.letterOf, ← hsegs, hseg]
      simp only [rowWordLetters_eq_flatMap, List.flatMap_cons, List.length_append]

end Row

section DecoNodes

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (Tb : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R₀.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (rdF : MacroState → ℕ × Bool → List Bool)

open scoped Notation.NW

/-- The carried entries of a node with its frames placed after `b` are those of the node with their members shifted. -/
theorem vars_substW_of {x : NodeW R₀} (b : ℕ)
    (h : ∀ e ∈ x.2.2.2, e.2.2 < nVars x.1 ∧ e.1.VarsBelow (nVars x.1)) :
    ∀ e ∈ (substW (AccTerm.shiftFrame b) x).2.2.2,
      e.2.2 < nVars (substW (AccTerm.shiftFrame b) x).1 ∧
        e.1.VarsBelow (nVars (substW (AccTerm.shiftFrame b) x).1) := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  exact ⟨(h e₀ he₀).1, varsBelow_shiftFrame' b _ (h e₀ he₀).2⟩

/-- **The carried entries of a coupon node of a decorated replay lie on the variables of the node**
(Lemma 14.34), its frames placed after `b`: not of list one, an occurrence of empty input on the word of its row, its
entries are those of its output layer and its reads, their members frames or the unit. -/
theorem vars_decoCoupon (p : MacroState)
    (hseg : ∀ q, segsLetters X.letterOf (compressDeco Dd.progOf Dd.addrOf p) (portSegsW (Dd.segsOf p) q) =
      portWordLetters X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) q)
    (hsegs : ∀ q, portSegsW (Dd.segsOf p) q = segPairs (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q))
    (v : MacroVertex) (l : ℕ) (hl : v.1 = .inl l) (h1 : NT.listOne l = false) (k : Fin R₀.signature.coupons)
    (hk : NT.occNode l (rowWord (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) v.2) = some k)
    (hout : R₀.signature.output k = rowWordLetters X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) v.2)
    (b : ℕ) :
    ∀ e ∈ (substW (AccTerm.shiftFrame b) (NW p v)).2.2.2,
      e.2.2 < nVars (substW (AccTerm.shiftFrame b) (NW p v)).1 ∧
        e.1.VarsBelow (nVars (substW (AccTerm.shiftFrame b) (NW p v)).1) := by
  refine vars_substW_of b ?_
  obtain ⟨kind, row⟩ := v
  simp only at hl
  subst hl
  have hexpr : nodeExprC NT Tb p.1.1 (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (Dd.raOf p)
      (decoCapOf NT Dd p) (.inl l, row) = occExpr k := by
    simp [nodeExprC, nodeExpr, h1, hk]
  have hMO : nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p (.inl l, row) =
      couponMembers (Dd.segsAt p) (Dd.addrOf p) (Dd.resetFlags NT p) row := rfl
  have hlens := forall₂_couponMembers (Dd.segsAt p) (Dd.addrOf p) (Dd.resetFlags NT p) row
  have hmem : ∀ {m : ℕ}, ∀ ms ∈ couponMembers (Dd.segsAt p) (Dd.addrOf p) (Dd.resetFlags NT p) row, ∀ a ∈ ms,
      VarsBelow m a := fun {m} =>
    varsBelow_enterFrames (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (Dd.resetFlags NT p) 0 row _ fun ms hms a ha => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hms
      rw [List.eq_of_mem_replicate ha]
      trivial
  have hl : (row.flatMap (portSegsAt (Dd.segsAt p) (Dd.addrOf p))).length =
      (couponMembers (Dd.segsAt p) (Dd.addrOf p) (Dd.resetFlags NT p) row).flatten.length := by
    rw [List.length_flatMap, List.length_flatten]
    congr 1
    refine List.ext_getElem (by simp [hlens.length_eq]) fun i h1 h2 => ?_
    simp only [List.getElem_map]
    exact (hlens.get (by simpa using h1) (by simpa [hlens.length_eq] using h1)).symm
  have hrefs : (letterRefs (compressDeco Dd.progOf Dd.addrOf p) (row.flatMap (portSegsAt (Dd.segsAt p) (Dd.addrOf p)))
      (couponMembers (Dd.segsAt p) (Dd.addrOf p) (Dd.resetFlags NT p) row).flatten).length =
      (R₀.signature.output k).length := by
    rw [length_letterRefs_sum _ _ _ hl, sum_len_row (Dd.segsAt p) hseg hsegs row, hout]
  have nv : nVars (occExpr (S := R₀.signature) k) =
      (R₀.signature.input k).length + (1 + (R₀.signature.output k).length) := by
    simp [occExpr, nVars, CExpr.varKinds]
    omega
  have hle := nVars_le_withReads (readLetterOf X Dd.progOf Dd.addrOf p)
    (readEnd (compressDeco Dd.progOf Dd.addrOf p)) (Dd.progOf p).length (Dd.addrOf p) row
    (startPieces Dd.progOf Dd.addrOf p) (occExpr (S := R₀.signature) k)
  intro e he
  simp only [nodeW, nodeCarriedOf, hMO, List.mem_append] at he ⊢
  rw [show nodeExprReadsC X NT Tb Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (.inl l, row) =
    withReads (readLetterOf X Dd.progOf Dd.addrOf p) (readEnd (compressDeco Dd.progOf Dd.addrOf p))
      (Dd.progOf p).length (Dd.addrOf p) row (startPieces Dd.progOf Dd.addrOf p) (occExpr k) by
    simp only [nodeExprReadsC, hexpr]; rfl]
  rcases he with he | he
  · refine ⟨?_, varsBelow_carriedAt _ 1 _ _ (fun a ha => ?_) e he⟩
    · have := carriedAt_vars (compressDeco Dd.progOf Dd.addrOf p) 1 _ _ e he
      rw [hrefs] at this
      omega
    · obtain ⟨ms, hms, ha⟩ := List.mem_flatten.mp ha
      exact hmem ms hms a ha
  · rw [show nodeExprC NT Tb p.1.1 (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (Dd.raOf p)
      (cutCapsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p) (.inl l, row) = occExpr k from hexpr] at he
    exact ⟨readsCarried_vars (compressDeco Dd.progOf Dd.addrOf p) (portSegsAt (Dd.segsAt p) (Dd.addrOf p))
      (compressWords Dd.progOf Dd.addrOf p) _ _ _ _ row _ _ _ e he,
      varsBelow_readsCarried _ _ _ _ _ _ _ row _ hmem _ _ e he⟩

/-- **The carried entries of an owner node of a decorated replay lie on the variables of the node**
(Section 12), its frames placed after `b`: its recipe typed by segments from the empty word, its decorations reading
only the variables of its recipe. -/
theorem vars_decoOwner (p : MacroState) {carries : Fin R₀.signature.coupons → Bool}
    {tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)} {rail' : Letter → Bool}
    {TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop}
    (hws : ∀ a, ((compressDeco Dd.progOf Dd.addrOf p).word a).map Prod.fst =
      (compressWords Dd.progOf Dd.addrOf p).word a)
    (v : MacroVertex) (r : Recipe) (hr : v.1 = .inr r)
    (hW : WordsOK NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (compressDeco Dd.progOf Dd.addrOf p) X carries r)
    (hA : AtomsOK NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) tabV rail' TableOK r 0 0 [])
    (hsrc : r.segSrc (Dd.segsAt p) (Dd.raOf p) = [])
    (hmem : ∀ s, (Dd.memOf p v s).VarsBelow
      (nVars (recipeC NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) r)))
    (b : ℕ) :
    ∀ e ∈ (substW (AccTerm.shiftFrame b) (NW p v)).2.2.2,
      e.2.2 < nVars (substW (AccTerm.shiftFrame b) (NW p v)).1 ∧
        e.1.VarsBelow (nVars (substW (AccTerm.shiftFrame b) (NW p v)).1) := by
  refine vars_substW_of b ?_
  obtain ⟨kind, row⟩ := v
  simp only at hr
  subst hr
  have hle := nVars_le_withReads (readLetterOf X Dd.progOf Dd.addrOf p)
    (readEnd (compressDeco Dd.progOf Dd.addrOf p)) (Dd.progOf p).length (Dd.addrOf p) row
    (startPieces Dd.progOf Dd.addrOf p)
    (recipeC NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) r)
  have hcw : ∀ k, ∀ m ∈ cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (.inr r, row) k,
      VarsBelow (nVars (recipeC NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) r)) m :=
    fun k => varsBelow_cwAt NT _ _ _ _ hmem r 0 k
  have hcv : ∀ k, ∀ m ∈ cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (.inr r, row) k,
      VarsBelow (nVars (recipeC NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) r)) m :=
    fun k => varsBelow_cvAt NT _ _ _ _ hmem r 0 k
  have hMO : ∀ ms ∈ nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p (.inr r, row),
      ∀ m ∈ ms, VarsBelow (nVars (recipeC NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) r)) m :=
    varsBelow_enterFrames _ _ 0 row _ fun ms hms m hm =>
      varsBelow_memOut NT _ _ _ _ _ _ hcw hcv r 0 0 [] (by omega) (by simp) m
        (mem_splitRuns' _ row _ ms hms m hm)
  intro e he
  simp only [nodeW, nodeCarriedOf, List.mem_append] at he ⊢
  rw [show nodeExprReadsC X NT Tb Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (.inr r, row) =
    withReads (readLetterOf X Dd.progOf Dd.addrOf p) (readEnd (compressDeco Dd.progOf Dd.addrOf p))
      (Dd.progOf p).length (Dd.addrOf p) row (startPieces Dd.progOf Dd.addrOf p)
      (recipeC NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) r) from rfl]
  rcases he with he | he
  · have hb := passCarried_vars NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      _ _ tabV rail' (compressDeco Dd.progOf Dd.addrOf p) X carries TableOK hws r 0 0 [] hW hA
      (by rw [hsrc]; rfl) e he
    exact ⟨by omega, AccTerm.VarsBelow.mono hle _ (varsBelow_passCarried NT _ _ _ _ _ _ _ hcw hcv r 0 0 []
      (by omega) (by simp) e he)⟩
  · exact ⟨readsCarried_vars (compressDeco Dd.progOf Dd.addrOf p) (portSegsAt (Dd.segsAt p) (Dd.addrOf p))
      (compressWords Dd.progOf Dd.addrOf p) _ _ _ _ row _ _ _ e he,
      AccTerm.VarsBelow.mono hle _ (varsBelow_readsCarried _ _ _ _ _ _ _ row _ hMO _ _ e he)⟩

end DecoNodes

end SymPlGH.Record.Direct
