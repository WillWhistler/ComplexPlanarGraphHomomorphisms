module

public import SymPlGH.Even.Direct.OwnerStartEnds
public import SymPlGH.Even.Direct.Cut.CutGraph
public import SymPlGH.Util.SharedFacts

/-!
# The starts of an owner read off the ends of its carried positions

Lemma 14.34 (every strand `τ` of the expansion (Lemma 14.23) has a chosen start, at
an end or at a cut of a circle, with a variable `x_τ`), Lemmas 14.24 and 14.34.

Every carried position of an owner recipe reads the member at one end of a letter (`passCarriedReads`): an output
letter of an occurrence and a fresh output of a table at its second end, a read input of a table at its first end, the
reader of a cut at the first end of its letter and its return at the second. On segments of one letter each the starts
of the owner (`startMarks` of `passCarriedR` at the start variables `recipeStartF`) are its carried positions selected
by a test on these ends (`marksByReads`), when the test selects an output letter or a fresh output exactly when its
segment leaves its coupon, a read input exactly when its segment leaves its table, every reader of a cut and no return
(`startMarks_passCarriedR_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CutGraph (MemberRead CEnd)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Lists read in step -/

/-- **A selection read off a second list in step** is the selection of the first list when the two agree entrywise. -/
theorem filterMap_zip_eq {α β γ : Type} (f : α → Option γ) (g : α × β → Option γ) :
    ∀ (E : List α) (M : List β), E.length = M.length → (∀ em ∈ E.zip M, g em = f em.1) →
      (E.zip M).filterMap g = E.filterMap f
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | e :: E, m :: M, hl, h => by
      have h0 := h (e, m) List.mem_cons_self
      have ih := filterMap_zip_eq f g E M (by simpa using hl) fun em hem => h em (List.mem_cons_of_mem _ hem)
      simp only [List.zip_cons_cons, List.filterMap_cons, h0, ih]

/-- Two lists given entry by entry over one list zip entry by entry. -/
alias zip_map_self := SymPlGH.Shared.zip_map_self

/-! ## The starts selected by the member reads -/

section Select

variable (P : DecoProgram) (own : MemberRead → Bool)

/-- **The carried positions selected by a test on their member reads**, with the labels of their decorated letters. -/
def marksByReads (E : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (M : List MemberRead) : List ((ℕ × ℕ) × ℕ) :=
  (E.zip M).filterMap fun em => if own em.2 then some (carriedLabel P em.1, em.1.2.2) else none

/-- Reading marks is additive over concatenation. -/
theorem marksByReads_append {E E' : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)} {M M' : List MemberRead}
    (hl : E.length = M.length) :
    marksByReads P own (E ++ E') (M ++ M') = marksByReads P own E M ++ marksByReads P own E' M' := by
  unfold marksByReads
  rw [List.zip_append hl, List.filterMap_append]

/-- **The start marks are the positions selected by their member reads** when the test on the member read of every
position is its start flag. -/
theorem startMarks_eq_marksByReads {E : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)} {M : List MemberRead}
    {isStart : ℕ → Bool} (hl : E.length = M.length) (h : ∀ em ∈ E.zip M, own em.2 = isStart em.1.2.2) :
    startMarks P E isStart = marksByReads P own E M := by
  unfold startMarks marksByReads
  refine (filterMap_zip_eq _ _ E M hl fun em hem => ?_).symm
  rw [h em hem]

/-- **Positions in pairs, the first of each pair selected and a start, the second not**: the starts of the first
positions are the pairs selected by their member reads. -/
theorem startMarks_pairs {γ : Type} (A B : γ → AccTerm × (ℕ × ℕ × Bool) × ℕ) (fr tr : γ → MemberRead)
    (isStart : ℕ → Bool) : ∀ l : List γ, (∀ c ∈ l, own (fr c) = true) → (∀ c ∈ l, own (tr c) = false) →
      (∀ c ∈ l, isStart (A c).2.2 = true) →
      startMarks P (l.map A) isStart =
        marksByReads P own (l.flatMap fun c => [A c, B c]) (l.flatMap fun c => [fr c, tr c])
  | [], _, _, _ => rfl
  | c :: l, hfr, htr, hA => by
      have h1 := hfr c List.mem_cons_self
      have h2 := htr c List.mem_cons_self
      have h3 := hA c List.mem_cons_self
      have ih := startMarks_pairs A B fr tr isStart l (fun c' hc' => hfr c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' => htr c' (List.mem_cons_of_mem _ hc')) (fun c' hc' => hA c' (List.mem_cons_of_mem _ hc'))
      unfold startMarks marksByReads at ih ⊢
      simp only [List.map_cons, List.flatMap_cons, List.filterMap_cons, h3, ↓reduceIte, List.cons_append,
        List.nil_append, List.zip_cons_cons, h1, h2, Bool.false_eq_true, ih]

end Select

/-! ## The positions and reads of the layers on segments of one letter -/

section Layers

variable (P : DecoProgram)

/-- **A reader layer on segments of one letter**, entry by entry: the member and the segment at every place. -/
theorem carriedAt_one (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm)
    (hone : ∀ σ ∈ l, P.len σ.1 = 1) (hms : l.length ≤ ms.length) :
    carriedAt P base l ms = (List.range l.length).map fun j =>
      (ms.getD j .one, ((l.getD j (0, false, false, 0)).1, 0, (l.getD j (0, false, false, 0)).2.1), base + j) := by
  rw [carriedAt, letterRefs_one P l ms hone]
  apply List.ext_getElem
  · simp only [List.length_mapIdx, List.length_map, List.length_zip, List.length_range]
    omega
  · intro j h1 h2
    have hj : j < l.length := by simpa using h2
    have hjm : j < ms.length := by omega
    simp [List.getElem_zip, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjm]

/-- **The readers of the flagged segments**, entry by entry: the `i`-th flagged place `j` with its member and segment,
at the variable `base + i`. -/
theorem freshCarried_flags (base : ℕ) (segsT : List (ℕ × Bool × Bool × ℕ)) (msT : List AccTerm) (fresh : ℕ → Bool)
    (hl : msT.length = segsT.length) :
    freshCarried P base segsT msT fresh = ((List.range segsT.length).filter fresh).mapIdx fun i j =>
      (msT.getD j .one, ((segsT.getD j (0, false, false, 0)).1, 0, (segsT.getD j (0, false, false, 0)).2.1),
        base + i) := by
  have e : (segsT.zip msT).zipIdx = (List.range segsT.length).map fun j =>
      ((segsT.getD j (0, false, false, 0), msT.getD j .one), j) := by
    apply List.ext_getElem
    · simp [hl]
    · intro j h1 h2
      have hj : j < segsT.length := by simpa using h2
      have hjm : j < msT.length := by omega
      simp [List.getElem_zip, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjm]
  unfold freshCarried
  rw [e, List.filter_map]
  have hf : List.filter ((fun p => fresh p.2) ∘ fun j => ((segsT.getD j (0, false, false, 0), msT.getD j AccTerm.one),
      j)) (List.range segsT.length) = List.filter fresh (List.range segsT.length) := rfl
  rw [hf]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

end Layers

section Reads

variable (Dd : ReplayDeco) (p : MacroState)

/-- **The member reads of a reader layer on segments of one letter**: one end per segment. -/
theorem layerReads_one (w a : ℕ) (b : Bool) (n : ℕ) (hone : ∀ σ ∈ Dd.segsAt p a, (Dd.prog p).len σ.1 = 1) :
    CutGraph.layerReads Dd p w a b n =
      (List.range (min n (Dd.segsAt p a).length)).map fun j => MemberRead.at (.own (w, j) b) .one := by
  unfold CutGraph.layerReads
  have e : ((Dd.segsAt p a).take n).zipIdx.map (fun sj =>
      (List.range ((Dd.prog p).len sj.1.1)).map fun _ => MemberRead.at (.own (w, sj.2) b) .one) =
      ((Dd.segsAt p a).take n).zipIdx.map fun sj => [MemberRead.at (.own (w, sj.2) b) .one] := by
    refine List.map_congr_left fun sj hsj => ?_
    have hσ : sj.1 ∈ (Dd.segsAt p a).take n := List.fst_mem_of_mem_zipIdx hsj
    rw [hone sj.1 (List.mem_of_mem_take hσ)]
    rfl
  rw [e]
  have hfl : ∀ Z : List ((ℕ × Bool × Bool × ℕ) × ℕ),
      (Z.map fun sj => [MemberRead.at (.own (w, sj.2) b) .one]).flatten =
        Z.map fun sj => MemberRead.at (.own (w, sj.2) b) .one := by
    intro Z
    induction Z with
    | nil => rfl
    | cons z Z ih => simp only [List.map_cons, List.flatten_cons, ih, List.singleton_append]
  rw [hfl]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp

end Reads

/-! ## The starts of a recipe selected by the ends of its carried positions -/

section Owner

variable (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState) (X : CompressedExpansion R.signature)
  (carries : Fin R.signature.coupons → Bool) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (own : MemberRead → Bool)

/-- The target segments of an occurrence carrying positions: all but the leg at a decoder. -/
def occCarriedSegs (l t : ℕ) (k : Fin R.signature.coupons) : List (ℕ × Bool × Bool × ℕ) :=
  match decoderLeg NT (Dd.words p) l (Dd.raOf p t) k with
  | some _ => (Dd.segsAt p (Dd.raOf p t)).dropLast
  | none => Dd.segsAt p (Dd.raOf p t)

/-- **The conditions on the test at the ends of the carried positions of a recipe**: at an occurrence, an output
letter is selected exactly when its segment leaves the occurrence; at a table, a fresh output exactly when its segment
leaves the table, a read input exactly when its segment leaves the table; every reader of a cut is selected and no
return. -/
structure EndsSelect (r : Recipe) : Prop where
  occ : ∀ c ∈ recipeTriples r, NT.listOne c.1 = false → ∀ k,
    NT.occOf c.1 ((Dd.words p).word (Dd.raOf p c.2.1)) ((Dd.words p).word (Dd.raOf p c.2.2)) = some k →
    ∀ j σ, (occCarriedSegs NT Dd p c.1 c.2.2 k)[j]? = some σ → own (.at (.own (c.2.2, j) true) .one) = σ.2.2.1
  fresh : ∀ c ∈ recipeTriples r, NT.listOne c.1 = true → ∀ j σ, (Dd.segsAt p (Dd.raOf p c.2.2))[j]? = some σ →
    segFresh NT (Dd.segsAt p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2) j = true →
    own (.at (.own (c.2.2, j) true) .one) = σ.2.2.1
  input : ∀ c ∈ recipeTriples r, NT.listOne c.1 = true →
    (inReadOf NT (Dd.words p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2)).isSome →
    ∀ j σ, (Dd.segsAt p (Dd.raOf p c.2.1))[j]? = some σ →
    segInFresh NT (Dd.segsAt p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2) j = true →
    own (.at (.own (c.2.1, j) false) .one) = !σ.2.2.1
  cut : ∀ w ∈ r.addresses, ∀ c ∈ Dd.cutsAt p w,
    own (.at (.own (w, c.1) false) .one) = true ∧ own (.at (.own (w, c.1) true) .one) = false

/-- Ends selected by a recipe are selected by a recipe with fewer triples and addresses. -/
theorem EndsSelect.left {f g : Recipe} (h : ∀ c ∈ recipeTriples f, c ∈ recipeTriples g)
    (ha : ∀ a ∈ f.addresses, a ∈ g.addresses) (H : EndsSelect NT Dd p own g) : EndsSelect NT Dd p own f :=
  ⟨fun c hc => H.occ c (h c hc), fun c hc => H.fresh c (h c hc), fun c hc => H.input c (h c hc),
    fun w hw => H.cut w (ha w hw)⟩

/-- The segments of the source of an occurrence reading the empty word are none, on segments of one letter. -/
theorem segs_nil_of_word_nil {a : ℕ} (hone : ∀ σ ∈ Dd.segsAt p a, (Dd.prog p).len σ.1 = 1)
    (hs : segDecoWord (Dd.prog p) (Dd.segsAt p a) = (Dd.prog p).word a) (he : (Dd.words p).word a = []) :
    Dd.segsAt p a = [] := by
  have hlen : (segDecoWord (Dd.prog p) (Dd.segsAt p a)).length = (Dd.segsAt p a).length :=
    length_segDecoWord_of_single hone
  have h0 : ((Dd.prog p).word a).length = 0 := by
    rw [← List.length_map (f := Prod.fst), word_eraseDecorated]
    exact congrArg List.length he
  rw [hs, h0] at hlen
  exact List.eq_nil_of_length_eq_zero hlen.symm

/-- Lists over the flagged places, one indexed and one not, zip place by place. -/
theorem zip_mapIdx_map {α β : Type} (J : List ℕ) (f : ℕ → ℕ → α) (g : ℕ → β) :
    (J.mapIdx f).zip (J.map g) = J.mapIdx fun i j => (f i j, g j) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_zip]

/-- The letters of the program word are the decoration word. -/
theorem hws_prog (a : ℕ) : ((Dd.prog p).word a).map Prod.fst = (Dd.words p).word a := word_eraseDecorated _ a

/-- **The starts of an occurrence reading the empty word are its carried positions selected by their ends.** -/
theorem startMarks_occ {l s t offW offV : ℕ} {ms : List AccTerm} (hL : NT.listOne l = false)
    (hR : OccInputsEmpty NT (Dd.words p) (Dd.raOf p) (.coupon l s t))
    (hW : WordsOK NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.prog p) X carries (.coupon l s t))
    (hA : AtomsOK NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail TableOK (.coupon l s t)
      offW offV ms)
    (hl : ms.length = ((Expr.coupon l s t).segSrc (Dd.segsAt p) (Dd.raOf p)).length)
    (hone : ∀ a ∈ (Expr.coupon l s t).addresses, ∀ σ ∈ Dd.segsAt p (Dd.raOf p a), (Dd.prog p).len σ.1 = 1)
    (H : EndsSelect NT Dd p own (.coupon l s t)) :
    startMarks (Dd.prog p) (passCarriedR NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p)
        (.coupon l s t) offW offV ms) (recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (.coupon l s t) offV) =
      marksByReads (Dd.prog p) own (passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv
        (Dd.prog p) (.coupon l s t) offW offV ms) (CutGraph.passCarriedReads NT Dd p (.coupon l s t)) ∧
      (passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p) (.coupon l s t) offW offV
        ms).length = (CutGraph.passCarriedReads NT Dd p (.coupon l s t)).length := by
  have hc0 : (l, s, t) ∈ recipeTriples (.coupon l s t) := by simp [recipeTriples]
  have hone_s : ∀ σ ∈ Dd.segsAt p (Dd.raOf p s), (Dd.prog p).len σ.1 = 1 := hone s (by simp [Expr.addresses])
  have hone_t : ∀ σ ∈ Dd.segsAt p (Dd.raOf p t), (Dd.prog p).len σ.1 = 1 := hone t (by simp [Expr.addresses])
  have hws1 : ∀ σ ∈ Dd.segsAt p (Dd.raOf p t), ((Dd.words p).word σ.1).length = 1 := fun σ hσ => by
    rw [← hws_prog Dd p σ.1, List.length_map]
    exact hone_t σ hσ
  have hsub : passCarriedR NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p)
      (.coupon l s t) offW offV ms = passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv
        (Dd.prog p) (.coupon l s t) offW offV ms := rfl
  rw [hsub]
  have hvars := passCarried_vars NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p) X
    carries TableOK (hws_prog Dd p) (.coupon l s t) offW offV ms hW hA hl
  cases hk : NT.occOf l ((Dd.words p).word (Dd.raOf p s)) ((Dd.words p).word (Dd.raOf p t)) with
  | none =>
      have h1 : passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p)
          (.coupon l s t) offW offV ms = [] := by simp [passCarried, hL, hk]
      have h2 : CutGraph.passCarriedReads NT Dd p (.coupon l s t) = [] := by
        simp [CutGraph.passCarriedReads, hL, hk]
      rw [h1, h2]
      exact ⟨rfl, rfl⟩
  | some k =>
      have he0 : (Dd.words p).word (Dd.raOf p s) = [] := hR (l, s, t) hc0 hL
      obtain ⟨hs, -, hocc, -⟩ := hW
      obtain ⟨k', hk', hin, -⟩ := hocc hL
      rw [hk] at hk'
      obtain rfl := Option.some.inj hk'
      have hs0 : Dd.segsAt p (Dd.raOf p s) = [] := segs_nil_of_word_nil Dd p hone_s hs he0
      have hin0 : (R.signature.input k).length = 0 := by rw [hin, he0]; rfl
      have hcv : (cv offV).length = (Dd.segsAt p (Dd.raOf p t)).length := by
        have := hA
        simp only [AtomsOK, hL, Bool.false_eq_true, ↓reduceIte] at this
        exact this
      set T' := occCarriedSegs NT Dd p l t k with hT'
      have hT'sub : ∀ σ ∈ T', σ ∈ Dd.segsAt p (Dd.raOf p t) := by
        intro σ hσ
        rw [hT', occCarriedSegs] at hσ
        split at hσ
        · exact (List.dropLast_prefix _).subset hσ
        · exact hσ
      have hT'len : T'.length ≤ (cv offV).length := by
        rw [hcv, hT', occCarriedSegs]
        split
        · simp
        · exact le_rfl
      have hT'get : ∀ (j : ℕ) (σ : ℕ × Bool × Bool × ℕ), T'[j]? = some σ →
          (Dd.segsAt p (Dd.raOf p t))[j]? = some σ := by
        intro j σ h
        rw [hT', occCarriedSegs] at h
        split at h
        · exact getElem?_of_dropLast h
        · exact h
      have hE : passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p)
          (.coupon l s t) offW offV ms =
          carriedAt (Dd.prog p) (offV + (R.signature.input k).length + 1) T' (cv offV) := by
        have h0 : carriedAt (Dd.prog p) offV [] ms = [] := by simp [carriedAt, letterRefs]
        simp only [passCarried, hL, Bool.false_eq_true, ↓reduceIte, hk, hs0, h0, List.nil_append, hT',
          occCarriedSegs]
        cases decoderLeg NT (Dd.words p) l (Dd.raOf p t) k <;> rfl
      have hM : CutGraph.passCarriedReads NT Dd p (.coupon l s t) =
          (List.range T'.length).map fun j => MemberRead.at (.own (t, j) true) .one := by
        simp only [CutGraph.passCarriedReads, hL, Bool.false_eq_true, ↓reduceIte, hk, hs0, List.length_nil]
        rw [layerReads_one Dd p s _ false 0 hone_s]
        simp only [Nat.zero_min, List.range_zero, List.map_nil, List.nil_append, hT', occCarriedSegs]
        cases decoderLeg NT (Dd.words p) l (Dd.raOf p t) k with
        | some _ =>
            simp only
            rw [layerReads_one Dd p t _ true _ hone_t, List.length_dropLast, Nat.min_eq_left (Nat.sub_le _ _)]
        | none =>
            simp only
            rw [layerReads_one Dd p t _ true _ hone_t, Nat.min_self]
      rw [hE, carriedAt_one (Dd.prog p) _ T' (cv offV) (fun σ hσ => hone_t σ (hT'sub σ hσ)) hT'len] at hvars ⊢
      rw [hM]
      have hlen : ((List.range T'.length).map fun j =>
          ((cv offV).getD j .one, ((T'.getD j (0, false, false, 0)).1, 0, (T'.getD j (0, false, false, 0)).2.1),
            offV + (R.signature.input k).length + 1 + j)).length =
          ((List.range T'.length).map fun j => MemberRead.at (.own (t, j) true) .one).length := by simp
      refine ⟨startMarks_eq_marksByReads (Dd.prog p) own hlen fun em hem => ?_, hlen⟩
      rw [zip_map_self] at hem
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hem
      have hjT : j < T'.length := List.mem_range.mp hj
      have hσ : T'[j]? = some (T'.getD j (0, false, false, 0)) := by
        rw [List.getD_eq_getElem _ _ hjT, List.getElem?_eq_getElem hjT]
      have hown := H.occ (l, s, t) hc0 hL k hk j _ hσ
      simp only at hown ⊢
      rw [hown]
      have hv := (hvars _ (List.mem_map.mpr ⟨j, hj, rfl⟩)).2
      simp only [recipeC, translateRecipeCut] at hv
      simp only [recipeStartF, hL, Bool.false_eq_true, ↓reduceIte, hk]
      rw [show offV + (R.signature.input k).length + 1 + j - (offV + (R.signature.input k).length + 1) = j by omega,
        segDirAt_one (Dd.words p) hws1 (hT'get j _ hσ)]
      have hle : offV + (R.signature.input k).length + 1 ≤ offV + (R.signature.input k).length + 1 + j := by omega
      simp [hle, hv]

/-- A place among the flagged places of a range. -/
theorem lt_of_mem_filter_range {n j : ℕ} {f : ℕ → Bool} (h : j ∈ (List.range n).filter f) : j < n ∧ f j = true := by
  rw [List.mem_filter, List.mem_range] at h
  exact h

/-- The `i`-th flagged place of a range is a flagged place. -/
theorem getElem_filter_range_mem {n : ℕ} {f : ℕ → Bool} {i : ℕ} (hi : i < ((List.range n).filter f).length) :
    ((List.range n).filter f)[i] < n ∧ f ((List.range n).filter f)[i] = true :=
  lt_of_mem_filter_range (List.getElem_mem hi)


/-- **The readers of the flagged segments selected by their ends**: when the test at the end of the `i`-th flagged
place is the start flag of the variable `base + i`. -/
theorem flagged_select (P : DecoProgram) (base : ℕ) (segsX : List (ℕ × Bool × Bool × ℕ)) (msX : List AccTerm)
    (f : ℕ → Bool) (mk : ℕ → MemberRead) (isStart : ℕ → Bool) (hl : msX.length = segsX.length)
    (h : ∀ i (hi : i < ((List.range segsX.length).filter f).length),
      own (mk ((List.range segsX.length).filter f)[i]) = isStart (base + i)) :
    (freshCarried P base segsX msX f).length = (((List.range segsX.length).filter f).map mk).length ∧
      ∀ em ∈ (freshCarried P base segsX msX f).zip (((List.range segsX.length).filter f).map mk),
        own em.2 = isStart em.1.2.2 := by
  rw [freshCarried_flags P base segsX msX f hl]
  refine ⟨by simp, ?_⟩
  rw [zip_mapIdx_map]
  intro em hem
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hem
  exact h i hi

/-- The variable of the `i`-th reader of the flagged segments is `base + i`. -/
theorem freshCarried_getElem_var (P : DecoProgram) (base : ℕ) (segsX : List (ℕ × Bool × Bool × ℕ))
    (msX : List AccTerm) (f : ℕ → Bool) (hl : msX.length = segsX.length) {i : ℕ}
    (hi : i < (freshCarried P base segsX msX f).length) : ((freshCarried P base segsX msX f)[i]).2.2 = base + i := by
  simp only [freshCarried_flags P base segsX msX f hl, List.getElem_mapIdx]

/-- The fresh carried entries have one entry per selected segment. -/
theorem length_freshCarried_flags (P : DecoProgram) (base : ℕ) (segsX : List (ℕ × Bool × Bool × ℕ))
    (msX : List AccTerm) (f : ℕ → Bool) (hl : msX.length = segsX.length) :
    (freshCarried P base segsX msX f).length = ((List.range segsX.length).filter f).length := by
  rw [freshCarried_flags P base segsX msX f hl, List.length_mapIdx]

/-- **The starts of a table are its carried positions selected by their ends.** -/
theorem startMarks_table {l s t offW offV : ℕ} {ms : List AccTerm} (hL : NT.listOne l = true)
    (hW : WordsOK NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.prog p) X carries (.coupon l s t))
    (hA : AtomsOK NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail TableOK (.coupon l s t)
      offW offV ms)
    (hl : ms.length = ((Expr.coupon l s t).segSrc (Dd.segsAt p) (Dd.raOf p)).length)
    (H : EndsSelect NT Dd p own (.coupon l s t)) :
    startMarks (Dd.prog p) (passCarriedR NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p)
        (.coupon l s t) offW offV ms) (recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (.coupon l s t) offV) =
      marksByReads (Dd.prog p) own (passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv
        (Dd.prog p) (.coupon l s t) offW offV ms) (CutGraph.passCarriedReads NT Dd p (.coupon l s t)) ∧
      (passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p) (.coupon l s t) offW offV
        ms).length = (CutGraph.passCarriedReads NT Dd p (.coupon l s t)).length := by
  have hc0 : (l, s, t) ∈ recipeTriples (.coupon l s t) := by simp [recipeTriples]
  have hsub : passCarriedR NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p)
      (.coupon l s t) offW offV ms = passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv
        (Dd.prog p) (.coupon l s t) offW offV ms := rfl
  rw [hsub]
  have hl' : ms.length = (Dd.segsAt p (Dd.raOf p s)).length := by simpa [Expr.segSrc] using hl
  have hfa := hW.2.2.2 hL
  have hcw : (cw (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t))).length =
      (Dd.segsAt p (Dd.raOf p t)).length := by
    have := hA
    simp only [AtomsOK, hL, ↓reduceIte] at this
    exact this.1
  have hvIn := inVars_eq_length hfa offV ms hl'
  have hvars := passCarried_vars NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p) X
    carries TableOK (hws_prog Dd p) (.coupon l s t) offW offV ms hW hA hl
  have hEfull : passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p)
      (.coupon l s t) offW offV ms =
      inCarried NT (Dd.words p) (Dd.prog p) (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t) offV ms ++
        freshCarried (Dd.prog p) (offV + inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t))
          (Dd.segsAt p (Dd.raOf p t)) (cw (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)))
          (segFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t)) := by
    simp only [passCarried, hL, ↓reduceIte]
  -- the fresh outputs
  obtain ⟨hfrl, hfr⟩ := flagged_select own (Dd.prog p) (offV + inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t))
    (Dd.segsAt p (Dd.raOf p t)) (cw (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)))
    (segFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t)) (fun j => MemberRead.at (.own (t, j) true) .one)
    (recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (.coupon l s t) offV) hcw (by
      intro i hi
      obtain ⟨hjlt, hflag⟩ := getElem_filter_range_mem hi
      have hσ : (Dd.segsAt p (Dd.raOf p t))[((List.range (Dd.segsAt p (Dd.raOf p t)).length).filter
          (segFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t)))[i]]? =
          some ((Dd.segsAt p (Dd.raOf p t)).getD ((List.range (Dd.segsAt p (Dd.raOf p t)).length).filter
            (segFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t)))[i] (0, false, false, 0)) := by
        rw [List.getD_eq_getElem _ _ hjlt, List.getElem?_eq_getElem hjlt]
      rw [H.fresh (l, s, t) hc0 hL _ _ hσ hflag]
      have hiF : i < (freshCarried (Dd.prog p) (offV + inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t))
          (Dd.segsAt p (Dd.raOf p t)) (cw (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)))
          (segFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t))).length := by
        rw [length_freshCarried_flags _ _ _ _ _ hcw]
        exact hi
      have hmem := List.getElem_mem hiF
      have hvar := freshCarried_getElem_var (Dd.prog p) _ _ _ _ hcw hiF
      have hiv := (hvars _ (by rw [hEfull]; exact List.mem_append_right _ hmem)).2
      rw [hvar] at hiv
      have hget : ((List.range (Dd.segsAt p (Dd.raOf p t)).length).filter
          (segFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t)))[i]? =
          some ((List.range (Dd.segsAt p (Dd.raOf p t)).length).filter
            (segFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t)))[i] := List.getElem?_eq_getElem hi
      simp only [recipeC, translateRecipeCut] at hiv
      simp only [recipeStartF, hL, ↓reduceIte, freshStartAt,
        show offV + inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) + i -
          (offV + inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)) = i by omega, hget]
      have h1 : ¬ (offV + inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) + i <
          offV + inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)) := by omega
      simp [h1, hiv])
  cases hi : inReadOf NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) with
  | none =>
      have hE : passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p)
          (.coupon l s t) offW offV ms = freshCarried (Dd.prog p)
            (offV + inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)) (Dd.segsAt p (Dd.raOf p t))
            (cw (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)))
            (segFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t)) := by
        rw [hEfull]
        simp only [inCarried, hi, List.nil_append]
      have hM : CutGraph.passCarriedReads NT Dd p (.coupon l s t) =
          ((List.range (Dd.segsAt p (Dd.raOf p t)).length).filter
            (segFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t))).map
            fun j => MemberRead.at (.own (t, j) true) .one := by
        simp only [CutGraph.passCarriedReads, hL, ↓reduceIte, hi, List.nil_append]
      rw [hE, hM]
      exact ⟨startMarks_eq_marksByReads (Dd.prog p) own hfrl hfr, hfrl⟩
  | some ri =>
      have hIVlen : inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) =
          ((List.range (Dd.segsAt p (Dd.raOf p s)).length).filter
            (segInFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t))).length := by
        rw [hvIn]
        simp only [inCarried, hi]
        exact length_freshCarried_flags _ _ _ _ _ hl'
      obtain ⟨hinl, hin⟩ := flagged_select own (Dd.prog p) offV (Dd.segsAt p (Dd.raOf p s)) ms
        (segInFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t)) (fun j => MemberRead.at (.own (s, j) false) .one)
        (recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (.coupon l s t) offV) hl' (by
          intro i hi'
          obtain ⟨hjlt, hflag⟩ := getElem_filter_range_mem hi'
          have hσ : (Dd.segsAt p (Dd.raOf p s))[((List.range (Dd.segsAt p (Dd.raOf p s)).length).filter
              (segInFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t)))[i]]? =
              some ((Dd.segsAt p (Dd.raOf p s)).getD ((List.range (Dd.segsAt p (Dd.raOf p s)).length).filter
                (segInFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t)))[i] (0, false, false, 0)) := by
            rw [List.getD_eq_getElem _ _ hjlt, List.getElem?_eq_getElem hjlt]
          rw [H.input (l, s, t) hc0 hL (by simp [hi]) _ _ hσ hflag]
          have hget : ((List.range (Dd.segsAt p (Dd.raOf p s)).length).filter
              (segInFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t)))[i]? =
              some ((List.range (Dd.segsAt p (Dd.raOf p s)).length).filter
                (segInFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t)))[i] := List.getElem?_eq_getElem hi'
          have hiv : i < inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) := by rw [hIVlen]; exact hi'
          simp only [recipeStartF, hL, ↓reduceIte, inStartAt, show offV + i - offV = i by omega, hget]
          have h1 : ¬ (offV + inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) ≤ offV + i) := by omega
          simp [h1, hiv])
      have hE : passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p)
          (.coupon l s t) offW offV ms = freshCarried (Dd.prog p) offV (Dd.segsAt p (Dd.raOf p s)) ms
            (segInFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t)) ++
          freshCarried (Dd.prog p) (offV + inVars NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t))
            (Dd.segsAt p (Dd.raOf p t)) (cw (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)))
            (segFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t)) := by
        rw [hEfull]
        simp only [inCarried, hi]
      have hM : CutGraph.passCarriedReads NT Dd p (.coupon l s t) =
          ((List.range (Dd.segsAt p (Dd.raOf p s)).length).filter
            (segInFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t))).map
            (fun j => MemberRead.at (.own (s, j) false) .one) ++
          ((List.range (Dd.segsAt p (Dd.raOf p t)).length).filter
            (segFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t))).map
            fun j => MemberRead.at (.own (t, j) true) .one := by
        simp only [CutGraph.passCarriedReads, hL, ↓reduceIte, hi]
      rw [hE, hM]
      have hl2 := congrArg₂ (· + ·) hinl hfrl
      simp only [← List.length_append] at hl2
      refine ⟨startMarks_eq_marksByReads (Dd.prog p) own hl2 fun em hem => ?_, hl2⟩
      rw [List.zip_append hinl, List.mem_append] at hem
      rcases hem with hem | hem
      · exact hin em hem
      · exact hfr em hem
/-- A list read in blocks of one is the list of their entries. -/
theorem flatMap_single {α β : Type} (x : α → β) : ∀ l : List α, (l.flatMap fun c => [x c]) = l.map x
  | [] => rfl
  | c :: l => by simp only [List.flatMap_cons, List.map_cons, flatMap_single x l, List.singleton_append]


/-- A list read off its numbered entries. -/
theorem flatMap_zipIdx_fst {α β : Type} (f : α → List β) (l : List α) :
    l.flatMap f = l.zipIdx.flatMap fun ci => f ci.1 := by
  conv_lhs => rw [← List.zipIdx_map_fst 0 l]
  rw [List.flatMap_map]

/-- **The starts of a cap are the readers of its cuts**, selected by their ends. -/
theorem startMarks_cap {w offW offV : ℕ} {ms : List AccTerm} (H : EndsSelect NT Dd p own (.cap w)) :
    startMarks (Dd.prog p) (passCarriedR NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p)
        (.cap w) offW offV ms) (recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (.cap w) offV) =
      marksByReads (Dd.prog p) own (passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv
        (Dd.prog p) (.cap w) offW offV ms) (CutGraph.passCarriedReads NT Dd p (.cap w)) ∧
      (passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p) (.cap w) offW offV
        ms).length = (CutGraph.passCarriedReads NT Dd p (.cap w)).length := by
  have hfst : ∀ ci ∈ (Dd.cutsAt p w).zipIdx, ci.1 ∈ Dd.cutsAt p w ∧ ci.2 < (Dd.cutsAt p w).length := by
    intro ci hci
    have h := List.mem_zipIdx_iff_getElem?.mp hci
    exact ⟨List.mem_of_getElem? h, (List.getElem?_eq_some_iff.mp h).1⟩
  have hM : CutGraph.passCarriedReads NT Dd p (.cap w) = (Dd.cutsAt p w).zipIdx.flatMap fun ci =>
      [MemberRead.at (.own (w, ci.1.1) false) .one, MemberRead.at (.own (w, ci.1.1) true) .one] := by
    simp only [CutGraph.passCarriedReads]
    exact flatMap_zipIdx_fst _ _
  simp only [passCarriedR, passCarried]
  rw [hM]
  refine ⟨startMarks_pairs (Dd.prog p) own _ _ _ _ _ _ (fun ci hci => (H.cut w (by simp [Expr.addresses]) ci.1
    (hfst ci hci).1).1) (fun ci hci => (H.cut w (by simp [Expr.addresses]) ci.1 (hfst ci hci).1).2)
    (fun ci hci => by simp [recipeStartF, (hfst ci hci).2]), ?_⟩
  simp only [List.length_flatMap, List.length_cons, List.length_nil]

/-- The start marks of a list of positions split along an append. -/
theorem startMarks_append' (P : DecoProgram) (E E' : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (isStart : ℕ → Bool) :
    startMarks P (E ++ E') isStart = startMarks P E isStart ++ startMarks P E' isStart := by
  unfold startMarks
  rw [List.filterMap_append]

/-- The start marks read only the start flags of the variables of their positions. -/
theorem startMarks_congr (P : DecoProgram) (E : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) {f g : ℕ → Bool}
    (h : ∀ e ∈ E, f e.2.2 = g e.2.2) : startMarks P E f = startMarks P E g := by
  unfold startMarks
  refine List.filterMap_congr rfl fun e he => ?_
  rw [h e he]

/-- **The starts of an owner recipe are its carried positions selected by their ends** (Lemmas 14.24 and 14.34): in a
recipe whose occurrences read the empty word, typed by segments of one letter each, its creators and
tables reading the members of their segments, when the test selects an output letter and a fresh output exactly when
its segment leaves its coupon, a read input exactly when its segment leaves its table, every reader of a cut and no
return; the carried positions and their member reads are in step. -/
theorem startMarks_passCarriedR_eq : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    OccInputsEmpty NT (Dd.words p) (Dd.raOf p) r →
    WordsOK NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.prog p) X carries r →
    AtomsOK NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail TableOK r offW offV ms →
    ms.length = (r.segSrc (Dd.segsAt p) (Dd.raOf p)).length →
    (∀ a ∈ r.addresses, ∀ σ ∈ Dd.segsAt p (Dd.raOf p a), (Dd.prog p).len σ.1 = 1) →
    EndsSelect NT Dd p own r →
    startMarks (Dd.prog p) (passCarriedR NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p) r
        offW offV ms) (recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) r offV) =
      marksByReads (Dd.prog p) own (passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv
        (Dd.prog p) r offW offV ms) (CutGraph.passCarriedReads NT Dd p r) ∧
      (passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv (Dd.prog p) r offW offV ms).length =
        (CutGraph.passCarriedReads NT Dd p r).length
  | .coupon l s t, offW, offV, ms, hR, hW, hA, hl, hone, H => by
      cases hL : NT.listOne l
      · exact startMarks_occ NT Dd p X carries cw cv tabV rail TableOK own hL hR hW hA hl hone H
      · exact startMarks_table NT Dd p X carries cw cv tabV rail TableOK own hL hW hA hl H
  | .identity _, _, _, _, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | .cup _, _, _, _, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | .cap _, _, _, _, _, _, _, _, _, H => startMarks_cap NT Dd p cw cv own H
  | .comp f g, offW, offV, ms, hR, hW, hA, hl, hone, H => by
      have hlg : (memOut NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv f offW offV ms).length =
          (g.segSrc (Dd.segsAt p) (Dd.raOf p)).length := by
        rw [length_memOut NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p) X
          carries TableOK f offW offV ms hW.1 hA.1 hl, length_eq_of_key hW.2.2]
      obtain ⟨ihf, hlf⟩ := startMarks_passCarriedR_eq f offW offV ms (occInputsEmpty_comp_left hR) hW.1 hA.1 hl
        (fun a ha => hone a (List.mem_append_left _ ha))
        (H.left NT Dd p own (fun c hc => List.mem_append_left _ hc) (fun a ha => List.mem_append_left _ ha))
      obtain ⟨ihg, hlg'⟩ := startMarks_passCarriedR_eq g _ _ _ (occInputsEmpty_comp_right hR) hW.2.1 hA.2 hlg
        (fun a ha => hone a (List.mem_append_right _ ha))
        (H.left NT Dd p own (fun c hc => List.mem_append_right _ hc) (fun a ha => List.mem_append_right _ ha))
      have hst : recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (.comp f g) offV = fun v =>
          recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) f offV v ||
            recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) g
              (offV + nVars (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) v := by
        funext v
        rfl
      have hvf := passCarried_vars NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p)
        X carries TableOK (hws_prog Dd p) f offW offV ms hW.1 hA.1 hl
      have hvg := passCarried_vars NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p)
        X carries TableOK (hws_prog Dd p) g _ _ _ hW.2.1 hA.2 hlg
      refine ⟨?_, ?_⟩
      · simp only [passCarriedR, passCarried, CutGraph.passCarriedReads]
        rw [hst, startMarks_append', marksByReads_append _ _ hlf, ← ihf, ← ihg]
        congr 1
        · refine startMarks_congr _ _ fun e he => ?_
          have hb := hvf e (passCarriedR_sub NT _ _ _ _ cw cv _ f _ _ _ e he)
          cases hg : recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) g
              (offV + nVars (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) e.2.2
          · simp
          · have := (recipeStartF_range NT _ _ _ _ g _ _ hg).1
            omega
        · refine startMarks_congr _ _ fun e he => ?_
          have hb := hvg e (passCarriedR_sub NT _ _ _ _ cw cv _ g _ _ _ e he)
          cases hf : recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) f offV e.2.2
          · simp
          · have := (recipeStartF_range NT _ _ _ _ f _ _ hf).2
            omega
      · simp only [passCarried, CutGraph.passCarriedReads, List.length_append, hlf, hlg']
  | .tensor f g, offW, offV, ms, hR, hW, hA, hl, hone, H => by
      have hl' : ms.length = (f.segSrc (Dd.segsAt p) (Dd.raOf p)).length +
          (g.segSrc (Dd.segsAt p) (Dd.raOf p)).length := by
        simpa [Expr.segSrc] using hl
      have hlf0 : (armIn NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) f g offV ms).length =
          (f.segSrc (Dd.segsAt p) (Dd.raOf p)).length := by
        simp [armIn]
        omega
      have hlg0 : (ms.drop (f.segSrc (Dd.segsAt p) (Dd.raOf p)).length).length =
          (g.segSrc (Dd.segsAt p) (Dd.raOf p)).length := by
        rw [List.length_drop]
        omega
      obtain ⟨ihf, hlf⟩ := startMarks_passCarriedR_eq f offW offV _ (fun c hc => hR c (List.mem_append_left _ hc))
        hW.1 hA.1 hlf0 (fun a ha => hone a (List.mem_append_left _ ha))
        (H.left NT Dd p own (fun c hc => List.mem_append_left _ hc) (fun a ha => List.mem_append_left _ ha))
      obtain ⟨ihg, hlg'⟩ := startMarks_passCarriedR_eq g _ _ _ (fun c hc => hR c (List.mem_append_right _ hc))
        hW.2 hA.2 hlg0 (fun a ha => hone a (List.mem_append_right _ ha))
        (H.left NT Dd p own (fun c hc => List.mem_append_right _ hc) (fun a ha => List.mem_append_right _ ha))
      have hst : recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (.tensor f g) offV = fun v =>
          recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) f offV v ||
            recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) g
              (offV + nVars (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) v := by
        funext v
        rfl
      have hvf := passCarried_vars NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p)
        X carries TableOK (hws_prog Dd p) f offW offV _ hW.1 hA.1 hlf0
      have hvg := passCarried_vars NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv tabV rail (Dd.prog p)
        X carries TableOK (hws_prog Dd p) g _ _ _ hW.2 hA.2 hlg0
      refine ⟨?_, ?_⟩
      · simp only [passCarriedR, passCarried, CutGraph.passCarriedReads]
        rw [hst, startMarks_append', marksByReads_append _ _ hlf, ← ihf, ← ihg]
        congr 1
        · refine startMarks_congr _ _ fun e he => ?_
          have hb := hvf e (passCarriedR_sub NT _ _ _ _ cw cv _ f _ _ _ e he)
          cases hg : recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) g
              (offV + nVars (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) e.2.2
          · simp
          · have := (recipeStartF_range NT _ _ _ _ g _ _ hg).1
            omega
        · refine startMarks_congr _ _ fun e he => ?_
          have hb := hvg e (passCarriedR_sub NT _ _ _ _ cw cv _ g _ _ _ e he)
          cases hf : recipeStartF NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) f offV e.2.2
          · simp
          · have := (recipeStartF_range NT _ _ _ _ f _ _ hf).2
            omega
      · simp only [passCarried, CutGraph.passCarriedReads, List.length_append, hlf, hlg']

end Owner

end SymPlGH.Record.Direct
