module

public import SymPlGH.Even.Direct.Replay.ReplayOracleLift

/-!
# The paired runs agree at a cap

Lemmas 14.34 and 14.36 (a strand is carried from its start). At a cap the
entering run of every pair (`P · frame j`) takes the member of the other run. When the frames are ranked along the
strands (every frame of the other run, and of `P`, ranked below `j`) and the entering frames are distinct, the
substitutions of the cap make the two runs of every pair evaluate alike (`capSubst_agree`). The agreement holds
with the members in any group (`capAgreeRG_of_ranked`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace AccTerm

/-- The frames occurring in a term. -/
def frames : AccTerm → List ℕ
  | var _ => []
  | frame j => [j]
  | one => []
  | mul a b => frames a ++ frames b
  | inv a => frames a

variable {G : Type} [Group G]

/-- The value of a term depends only on the frames it uses. -/
theorem eval_congr_frames (leaf : ℕ → G) {fr fr' : ℕ → G} :
    ∀ c : AccTerm, (∀ j ∈ frames c, fr j = fr' j) → c.eval leaf fr = c.eval leaf fr'
  | var _, _ => rfl
  | frame j, h => h j (by simp [frames])
  | one, _ => rfl
  | mul a b, h => by
      simp only [eval]
      rw [eval_congr_frames leaf a fun j hj => h j (by simp [frames, hj]),
        eval_congr_frames leaf b fun j hj => h j (by simp [frames, hj])]
  | inv a, h => by
      simp only [eval]
      rw [eval_congr_frames leaf a fun j hj => h j (by simp [frames, hj])]

/-- The frames of a substituted term come from the term or from the substituted term. -/
theorem frames_subst (j : ℕ) (M : AccTerm) :
    ∀ c : AccTerm, ∀ k ∈ frames (subst j M c), (k ∈ frames c ∧ k ≠ j) ∨ (j ∈ frames c ∧ k ∈ frames M)
  | var _, k, h => by simp [subst, frames] at h
  | frame i, k, h => by
      by_cases hi : i = j
      · subst hi; simp only [subst, ↓reduceIte] at h; exact Or.inr ⟨by simp [frames], h⟩
      · simp only [subst, hi, ↓reduceIte, frames, List.mem_singleton] at h
        subst h; exact Or.inl ⟨by simp [frames], hi⟩
  | one, k, h => by simp [subst, frames] at h
  | mul a b, k, h => by
      simp only [subst, frames, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases frames_subst j M a k h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Or.inl h1, h2⟩
        · exact Or.inr ⟨Or.inl h1, h2⟩
      · rcases frames_subst j M b k h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Or.inr h1, h2⟩
        · exact Or.inr ⟨Or.inr h1, h2⟩
  | inv a, k, h => by
      simp only [subst, frames] at h ⊢
      exact frames_subst j M a k h

/-- Substituting at a frame that is not used leaves the term unchanged. -/
theorem subst_of_not_mem (j : ℕ) (M : AccTerm) : ∀ c : AccTerm, j ∉ frames c → subst j M c = c
  | var _, _ => rfl
  | frame i, h => by
      have : i ≠ j := fun e => h (by simp [frames, e])
      simp [subst, this]
  | one, _ => rfl
  | mul a b, h => by
      simp only [frames, List.mem_append, not_or] at h
      simp only [subst, subst_of_not_mem j M a h.1, subst_of_not_mem j M b h.2]
  | inv a, h => by
      simp only [frames] at h
      simp only [subst, subst_of_not_mem j M a h]

end AccTerm

/-- A term with a frame evaluates as its prefix times that frame. -/
theorem frameOf_spec : ∀ (a P : AccTerm) (j : ℕ), frameOf a = some (P, j) →
    (∀ {G : Type} [Group G] (leaf fr : ℕ → G), a.eval leaf fr = P.eval leaf fr * fr j) ∧
      AccTerm.frames a = AccTerm.frames P ++ [j]
  | .frame i, P, j, h => by
      simp only [frameOf, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun leaf fr => by simp [AccTerm.eval], rfl⟩
  | .mul Q a, P, j, h => by
      simp only [frameOf, Option.map_eq_some_iff] at h
      obtain ⟨⟨P', j'⟩, h', e⟩ := h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨ev, fa⟩ := frameOf_spec a P' j' h'
      refine ⟨fun leaf fr => ?_, ?_⟩
      · simp only [AccTerm.eval, ev, mul_assoc]
      · simp only [AccTerm.frames, fa, List.append_assoc]
  | .var _, _, _, h => by simp [frameOf] at h
  | .one, _, _, h => by simp [frameOf] at h
  | .inv _, _, _, h => by simp [frameOf] at h

/-- Substitution at another frame commutes with taking the frame. -/
theorem frameOf_subst (i : ℕ) (M : AccTerm) : ∀ (a P : AccTerm) (j : ℕ), frameOf a = some (P, j) → j ≠ i →
    frameOf (AccTerm.subst i M a) = some (AccTerm.subst i M P, j)
  | .frame k, P, j, h, hj => by
      simp only [frameOf, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [AccTerm.subst, hj, frameOf]
  | .mul Q a, P, j, h, hj => by
      simp only [frameOf, Option.map_eq_some_iff] at h
      obtain ⟨⟨P', j'⟩, h', e⟩ := h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp [AccTerm.subst, frameOf, frameOf_subst i M a P' j' h' hj]
  | .var _, _, _, h, _ => by simp [frameOf] at h
  | .one, _, _, h, _ => by simp [frameOf] at h
  | .inv _, _, _, h, _ => by simp [frameOf] at h

/-- The pairs of a cap are ranked: the entering run of every pair is `P · frame j`, and the frames of `P` and of the
other run are ranked below `j`. -/
def PairsRanked (rank : ℕ → ℕ) (ps : List (AccTerm × AccTerm)) : Prop :=
  ∀ q ∈ ps, ∃ P j, frameOf q.1 = some (P, j) ∧ ∀ m ∈ AccTerm.frames P ++ AccTerm.frames q.2, rank m < rank j

/-- **The paired runs agree after the substitutions of a cap** when the pairs are ranked and their entering frames
are distinct. -/
theorem capSubst_agree (rank : ℕ → ℕ) {G : Type} [Group G] (leaf : ℕ → G) :
    ∀ (n : ℕ) (ps : List (AccTerm × AccTerm)), ps.length ≤ n → PairsRanked rank ps →
      (ps.map fun q => (frameOf q.1).map Prod.snd).Nodup →
      ∀ q ∈ ps, ∀ fr : ℕ → G, (capSubst ps q.1).eval leaf fr = (capSubst ps q.2).eval leaf fr
  | _, [], _, _, _, q, hq, _ => absurd hq List.not_mem_nil
  | 0, _ :: _, h, _, _, _, _, _ => absurd h (by simp)
  | n + 1, (a, b) :: rest, hl, hR, hnd, q, hq, fr => by
      obtain ⟨P, j, hfa, hr⟩ := hR (a, b) List.mem_cons_self
      have hs : pairSubst a b = AccTerm.subst j (.mul (.inv P) b) := by simp [pairSubst, hfa]
      rw [capSubst_cons, Function.comp_apply, Function.comp_apply]
      set rest' := rest.map fun r => (pairSubst a b r.1, pairSubst a b r.2) with hrest'
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨fr', hfr'⟩ := capSubst_eval leaf n rest' (by simp [hrest'] at hl ⊢; omega) fr
        rw [hfr', hfr', hs]
        have hjb : j ∉ AccTerm.frames b := fun h => by
          have := hr j (List.mem_append_right _ h); omega
        have hjP : j ∉ AccTerm.frames P := fun h => by
          have := hr j (List.mem_append_left _ h); omega
        rw [AccTerm.subst_of_not_mem j _ b hjb, AccTerm.eval_subst, (frameOf_spec a P j hfa).1]
        simp only [AccTerm.eval, Function.update_self]
        have hP : AccTerm.eval leaf (Function.update fr' j ((AccTerm.eval leaf fr' P)⁻¹ * AccTerm.eval leaf fr' b)) P =
            AccTerm.eval leaf fr' P :=
          AccTerm.eval_congr_frames leaf P fun k hk => Function.update_of_ne (fun e => hjP (by rw [← e]; exact hk)) _ _
        rw [hP]
        group
      · have hq' : (pairSubst a b q.1, pairSubst a b q.2) ∈ rest' := List.mem_map.mpr ⟨q, hq, rfl⟩
        refine capSubst_agree rank leaf n rest' (by simp [hrest'] at hl ⊢; omega) ?_ ?_ _ hq' fr
        · intro r hr'
          obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr'
          obtain ⟨Pk, jk, hfk, hrk⟩ := hR r0 (List.mem_cons_of_mem _ hr0)
          have hjk : jk ≠ j := fun e => by
            have hnd' := (List.nodup_cons.mp hnd).1
            apply hnd'
            rw [List.mem_map]
            exact ⟨r0, hr0, by simp only [hfk, hfa, e, Option.map_some]⟩
          refine ⟨AccTerm.subst j (.mul (.inv P) b) Pk, jk, by rw [hs]; exact frameOf_subst _ _ _ _ _ hfk hjk,
            fun m hm => ?_⟩
          rw [hs] at hm
          rcases List.mem_append.mp hm with hm | hm <;>
            rcases AccTerm.frames_subst j _ _ m hm with ⟨h1, -⟩ | ⟨h1, h2⟩
          · exact hrk m (List.mem_append_left _ h1)
          · have := hrk j (List.mem_append_left _ h1)
            have := hr m (by simpa [AccTerm.frames] using h2)
            omega
          · exact hrk m (List.mem_append_right _ h1)
          · have := hrk j (List.mem_append_right _ h1)
            have := hr m (by simpa [AccTerm.frames] using h2)
            omega
        · have hnd2 := (List.nodup_cons.mp hnd).2
          have e : (rest'.map fun q => (frameOf q.1).map Prod.snd) = rest.map fun q => (frameOf q.1).map Prod.snd := by
            rw [hrest', List.map_map]
            refine List.map_congr_left fun r hr0 => ?_
            obtain ⟨Pk, jk, hfk, -⟩ := hR r (List.mem_cons_of_mem _ hr0)
            have hjk : jk ≠ j := fun e => by
              apply (List.nodup_cons.mp hnd).1
              rw [List.mem_map]
              exact ⟨r, hr0, by simp only [hfk, hfa, e, Option.map_some]⟩
            simp only [Function.comp_apply, hs, frameOf_subst _ _ _ _ _ hfk hjk, hfk, Option.map_some]
          rw [e]
          exact hnd2

/-- The root term is frame free. -/
theorem frames_rootTerm {n : ℕ} {S : CouponSignature n} : ∀ (c : CExpr S) (base : ℕ),
    AccTerm.frames (rootTerm c base) = []
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl
  | .table _ _ _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .comp f g, base => by simp [rootTerm, AccTerm.frames, frames_rootTerm f, frames_rootTerm g]
  | .tensor f g, base => by simp [rootTerm, AccTerm.frames, frames_rootTerm f, frames_rootTerm g]

/-- **The substitutions of a cap only bring in lower frames**: every frame of the substituted term is ranked at most
some frame of the term. -/
theorem capSubst_frames (rank : ℕ → ℕ) :
    ∀ (n : ℕ) (ps : List (AccTerm × AccTerm)), ps.length ≤ n → PairsRanked rank ps →
      (ps.map fun q => (frameOf q.1).map Prod.snd).Nodup →
      ∀ c, ∀ f ∈ AccTerm.frames (capSubst ps c), ∃ g ∈ AccTerm.frames c, rank f ≤ rank g
  | _, [], _, _, _, c, f, hf => ⟨f, by rwa [capSubst_nil] at hf, le_rfl⟩
  | 0, _ :: _, h, _, _, _, _, _ => absurd h (by simp)
  | n + 1, (a, b) :: rest, hl, hR, hnd, c, f, hf => by
      obtain ⟨P, j, hfa, hr⟩ := hR (a, b) List.mem_cons_self
      have hs : pairSubst a b = AccTerm.subst j (.mul (.inv P) b) := by simp [pairSubst, hfa]
      rw [capSubst_cons, Function.comp_apply] at hf
      set rest' := rest.map fun r => (pairSubst a b r.1, pairSubst a b r.2) with hrest'
      have hR' : PairsRanked rank rest' := by
        intro r hr'
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr'
        obtain ⟨Pk, jk, hfk, hrk⟩ := hR r0 (List.mem_cons_of_mem _ hr0)
        have hjk : jk ≠ j := fun e => by
          apply (List.nodup_cons.mp hnd).1
          rw [List.mem_map]
          exact ⟨r0, hr0, by simp only [hfk, hfa, e, Option.map_some]⟩
        refine ⟨AccTerm.subst j (.mul (.inv P) b) Pk, jk, by rw [hs]; exact frameOf_subst _ _ _ _ _ hfk hjk,
          fun m hm => ?_⟩
        rw [hs] at hm
        rcases List.mem_append.mp hm with hm | hm <;>
          rcases AccTerm.frames_subst j _ _ m hm with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact hrk m (List.mem_append_left _ h1)
        · have := hrk j (List.mem_append_left _ h1)
          have := hr m (by simpa [AccTerm.frames] using h2)
          omega
        · exact hrk m (List.mem_append_right _ h1)
        · have := hrk j (List.mem_append_right _ h1)
          have := hr m (by simpa [AccTerm.frames] using h2)
          omega
      have hnd' : (rest'.map fun q => (frameOf q.1).map Prod.snd).Nodup := by
        have e : (rest'.map fun q => (frameOf q.1).map Prod.snd) = rest.map fun q => (frameOf q.1).map Prod.snd := by
          rw [hrest', List.map_map]
          refine List.map_congr_left fun r hr0 => ?_
          obtain ⟨Pk, jk, hfk, -⟩ := hR r (List.mem_cons_of_mem _ hr0)
          have hjk : jk ≠ j := fun e => by
            apply (List.nodup_cons.mp hnd).1
            rw [List.mem_map]
            exact ⟨r, hr0, by simp only [hfk, hfa, e, Option.map_some]⟩
          simp only [Function.comp_apply, hs, frameOf_subst _ _ _ _ _ hfk hjk, hfk, Option.map_some]
        rw [e]; exact (List.nodup_cons.mp hnd).2
      obtain ⟨g', hg', hfg'⟩ := capSubst_frames rank n rest' (by simp [hrest'] at hl ⊢; omega) hR' hnd' _ f hf
      rw [hs] at hg'
      rcases AccTerm.frames_subst j _ _ g' hg' with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact ⟨g', h1, hfg'⟩
      · have := hr g' (by simpa [AccTerm.frames] using h2)
        exact ⟨j, h1, by omega⟩

/-- The entering frames of the pairs. -/
def enteringFrames (ps : List (AccTerm × AccTerm)) : List (Option ℕ) := ps.map fun q => (frameOf q.1).map Prod.snd

/-- The rest of ranked pairs after a substitution are ranked. -/
theorem pairs_rest (rank : ℕ → ℕ) {a b : AccTerm} {rest : List (AccTerm × AccTerm)}
    (hR : PairsRanked rank ((a, b) :: rest)) (hnd : (enteringFrames ((a, b) :: rest)).Nodup) :
    PairsRanked rank (rest.map fun r => (pairSubst a b r.1, pairSubst a b r.2)) ∧
      enteringFrames (rest.map fun r => (pairSubst a b r.1, pairSubst a b r.2)) = enteringFrames rest := by
  obtain ⟨P, j, hfa, hr⟩ := hR (a, b) List.mem_cons_self
  have hs : pairSubst a b = AccTerm.subst j (.mul (.inv P) b) := by simp [pairSubst, hfa]
  have hnd0 : (frameOf a).map Prod.snd ∉ rest.map fun q => (frameOf q.1).map Prod.snd := by
    have := hnd; simp only [enteringFrames, List.map_cons, List.nodup_cons] at this; exact this.1
  have hne : ∀ r ∈ rest, ∀ Pk jk, frameOf r.1 = some (Pk, jk) → jk ≠ j := fun r hr0 Pk jk hfk e => by
    apply hnd0
    rw [List.mem_map]
    exact ⟨r, hr0, by simp only [hfk, hfa, e, Option.map_some]⟩
  refine ⟨fun r hr' => ?_, ?_⟩
  · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨Pk, jk, hfk, hrk⟩ := hR r0 (List.mem_cons_of_mem _ hr0)
    refine ⟨AccTerm.subst j (.mul (.inv P) b) Pk, jk,
      by rw [hs]; exact frameOf_subst _ _ _ _ _ hfk (hne r0 hr0 Pk jk hfk), fun m hm => ?_⟩
    rw [hs] at hm
    rcases List.mem_append.mp hm with hm | hm <;>
      rcases AccTerm.frames_subst j _ _ m hm with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hrk m (List.mem_append_left _ h1)
    · have := hrk j (List.mem_append_left _ h1)
      have := hr m (by simpa [AccTerm.frames] using h2)
      omega
    · exact hrk m (List.mem_append_right _ h1)
    · have := hrk j (List.mem_append_right _ h1)
      have := hr m (by simpa [AccTerm.frames] using h2)
      omega
  · rw [enteringFrames, enteringFrames, List.map_map]
    refine List.map_congr_left fun r hr0 => ?_
    obtain ⟨Pk, jk, hfk, -⟩ := hR r (List.mem_cons_of_mem _ hr0)
    simp only [Function.comp_apply, hs, frameOf_subst _ _ _ _ _ hfk (hne r hr0 Pk jk hfk), hfk, Option.map_some]

/-- **A term without the entering frames of a cap is kept by its substitutions.** -/
theorem capSubst_of_disjoint (rank : ℕ → ℕ) :
    ∀ (n : ℕ) (ps : List (AccTerm × AccTerm)), ps.length ≤ n → PairsRanked rank ps →
      (enteringFrames ps).Nodup → ∀ c, (∀ j ∈ AccTerm.frames c, some j ∉ enteringFrames ps) → capSubst ps c = c
  | _, [], _, _, _, c, _ => by rw [capSubst_nil]; rfl
  | 0, _ :: _, h, _, _, _, _ => absurd h (by simp)
  | n + 1, (a, b) :: rest, hl, hR, hnd, c, hd => by
      obtain ⟨P, j, hfa, -⟩ := hR (a, b) List.mem_cons_self
      have hs : pairSubst a b = AccTerm.subst j (.mul (.inv P) b) := by simp [pairSubst, hfa]
      obtain ⟨hR', he⟩ := pairs_rest rank hR hnd
      have hjc : j ∉ AccTerm.frames c := fun h => hd j h (by simp [enteringFrames, hfa])
      have hnd1 : (enteringFrames rest).Nodup := by
        have := hnd; simp only [enteringFrames, List.map_cons, List.nodup_cons] at this; exact this.2
      rw [capSubst_cons, Function.comp_apply,
        show pairSubst a b c = c by rw [hs]; exact AccTerm.subst_of_not_mem j _ c hjc]
      refine capSubst_of_disjoint rank n _ (by simp at hl ⊢; omega) hR' (by rw [he]; exact hnd1) c
        fun k hk hk' => hd k hk ?_
      rw [he] at hk'
      simp only [enteringFrames, List.map_cons, List.mem_cons] at hk' ⊢
      exact Or.inr hk'

/-! ## The pairs of a cap with a frame -/

/-- **The pairs of a cap whose entering run carries a frame** (Lemma 14.34); the other pairs, whose entering run starts
its strand at its read, take no substitution. -/
def framePairs (ps : List (AccTerm × AccTerm)) : List (AccTerm × AccTerm) := ps.filter fun q => (frameOf q.1).isSome

/-- Substitution keeps a term without frame without frame. -/
theorem frameOf_subst_none (j : ℕ) (M : AccTerm) :
    ∀ a : AccTerm, frameOf a = none → frameOf (AccTerm.subst j M a) = none
  | .var _, _ => rfl
  | .frame _, h => by simp [frameOf] at h
  | .one, _ => rfl
  | .mul _ a, h => by
      simp only [frameOf, Option.map_eq_none_iff] at h
      simp only [AccTerm.subst, frameOf, Option.map_eq_none_iff]
      exact frameOf_subst_none j M a h
  | .inv _, _ => rfl

/-- A frame pair is a pair whose first term has a frame. -/
theorem mem_framePairs {ps : List (AccTerm × AccTerm)} {q : AccTerm × AccTerm} (h : q ∈ framePairs ps) :
    q ∈ ps ∧ ∃ P j, frameOf q.1 = some (P, j) := by
  obtain ⟨hq, hs⟩ := List.mem_filter.mp h
  obtain ⟨⟨P, j⟩, hpj⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨hq, P, j, hpj⟩

/-- **The substitutions of a cap are those of its pairs with a frame**, when their entering frames are distinct. -/
theorem capSubst_framePairs : ∀ (n : ℕ) (ps : List (AccTerm × AccTerm)), ps.length ≤ n →
    (enteringFrames (framePairs ps)).Nodup → capSubst ps = capSubst (framePairs ps)
  | _, [], _, _ => rfl
  | 0, _ :: _, h, _ => absurd h (by simp)
  | n + 1, (a, b) :: rest, hl, hnd => by
      rcases ha : frameOf a with _ | ⟨P, j⟩
      · have hs : pairSubst a b = id := by simp [pairSubst, ha]
        have hf : framePairs ((a, b) :: rest) = framePairs rest := by simp [framePairs, ha]
        rw [hf] at hnd ⊢
        rw [capSubst_cons, hs, Function.comp_id]
        have hr : (rest.map fun r => (id r.1, id r.2)) = rest := by simp
        rw [hr]
        exact capSubst_framePairs n rest (by simp at hl; omega) hnd
      · have hf : framePairs ((a, b) :: rest) = (a, b) :: framePairs rest := by simp [framePairs, ha]
        rw [hf] at hnd ⊢
        have hs : pairSubst a b = AccTerm.subst j (.mul (.inv P) b) := by simp [pairSubst, ha]
        have hnd' : ((frameOf a).map Prod.snd) ∉ enteringFrames (framePairs rest) ∧
            (enteringFrames (framePairs rest)).Nodup := by
          simpa [enteringFrames] using hnd
        have hne : ∀ r ∈ framePairs rest, ∀ Q k, frameOf r.1 = some (Q, k) → k ≠ j := by
          intro r hr Q k hk e
          apply hnd'.1
          rw [ha, enteringFrames, List.mem_map]
          exact ⟨r, hr, by simp [hk, e]⟩
        have hmap : framePairs (rest.map fun r => (pairSubst a b r.1, pairSubst a b r.2)) =
            (framePairs rest).map fun r => (pairSubst a b r.1, pairSubst a b r.2) := by
          unfold framePairs
          rw [List.filter_map]
          congr 1
          refine List.filter_congr fun r hr => ?_
          simp only [Function.comp_apply, hs]
          rcases hr1 : frameOf r.1 with _ | ⟨Q, k⟩
          · rw [frameOf_subst_none j _ r.1 hr1]
          · have hk : k ≠ j := hne r (List.mem_filter.mpr ⟨hr, by simp [hr1]⟩) Q k hr1
            rw [frameOf_subst j _ r.1 Q k hr1 hk]
            rfl
        have he : enteringFrames ((framePairs rest).map fun r => (pairSubst a b r.1, pairSubst a b r.2)) =
            enteringFrames (framePairs rest) := by
          unfold enteringFrames
          rw [List.map_map]
          refine List.map_congr_left fun r hr => ?_
          obtain ⟨-, Q, k, hk⟩ := mem_framePairs hr
          simp only [Function.comp_apply, hs, frameOf_subst j _ r.1 Q k hk (hne r hr Q k hk), hk, Option.map_some]
        rw [capSubst_cons, capSubst_cons]
        congr 1
        rw [capSubst_framePairs n _ (by simp at hl ⊢; omega) (by rw [hmap, he]; exact hnd'.2), hmap]

/-- The entering frames of the pairs with a frame are those of the pairs that have one. -/
theorem enteringFrames_framePairs : ∀ ps : List (AccTerm × AccTerm),
    enteringFrames (framePairs ps) = (ps.filterMap fun q => (frameOf q.1).map Prod.snd).map some
  | [] => rfl
  | (a, b) :: rest => by
      rcases ha : frameOf a with _ | ⟨P, j⟩
      · have hf : framePairs ((a, b) :: rest) = framePairs rest := by simp [framePairs, ha]
        rw [hf, enteringFrames_framePairs rest, List.filterMap_cons_none (by simp [ha])]
      · have hf : framePairs ((a, b) :: rest) = (a, b) :: framePairs rest := by simp [framePairs, ha]
        rw [hf, List.filterMap_cons_some (f := fun q : AccTerm × AccTerm => (frameOf q.1).map Prod.snd)
          (a := (a, b)) (b := j) (by simp [ha])]
        simp only [enteringFrames, List.map_cons, ha, Option.map_some, List.cons.injEq, true_and]
        exact enteringFrames_framePairs rest

/-- A list is mapped without repetition by a partial map defined at distinct values on its distinct positions. -/
theorem nodup_filterMap_of_getElem {α β : Type} (g : α → Option β) : ∀ l : List α,
    (∀ (i i' : ℕ) (hi : i < l.length) (hi' : i' < l.length) (v : β), i < i' → g l[i] = some v → g l[i'] = some v →
      False) → (l.filterMap g).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
      have ih := nodup_filterMap_of_getElem g l fun i i' hi hi' v hii' h1 h2 =>
        h (i + 1) (i' + 1) (by simp; omega) (by simp; omega) v (by omega) h1 h2
      rcases ha : g a with _ | v
      · rw [List.filterMap_cons_none ha]
        exact ih
      · rw [List.filterMap_cons_some ha]
        refine List.nodup_cons.mpr ⟨fun hv => ?_, ih⟩
        obtain ⟨b, hb, hbv⟩ := List.mem_filterMap.mp hv
        obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hb
        exact h 0 (i' + 1) (by simp) (by simp; omega) v (by omega) ha hbv

/-- **The paired runs with a frame agree after the substitutions of a cap** (Lemma 14.34), when the pairs with a frame
are ranked and their entering frames are distinct. -/
theorem capSubst_agree_framePairs (rank : ℕ → ℕ) {G : Type} [Group G] (leaf : ℕ → G)
    (ps : List (AccTerm × AccTerm)) (hR : PairsRanked rank (framePairs ps))
    (hnd : (enteringFrames (framePairs ps)).Nodup) :
    ∀ q ∈ ps, (frameOf q.1).isSome → ∀ fr : ℕ → G, (capSubst ps q.1).eval leaf fr = (capSubst ps q.2).eval leaf fr := by
  intro q hq hs fr
  rw [capSubst_framePairs _ ps le_rfl hnd]
  exact capSubst_agree rank leaf _ (framePairs ps) le_rfl hR hnd q (List.mem_filter.mpr ⟨hq, hs⟩) fr

/-- **The paired runs of a cap agree or start a strand at its read** (Lemma 14.34), the agreement at every
value of the leaves and of the frames in the group `G`, and every entering run free of frames is a read run, when the
pairs with a frame are ranked with distinct entering frames and the entering run of every pair without a frame is a
read run. -/
theorem capAgreeRG_of_ranked (G : Type) [Group G] {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ}
    {S : CouponSignature n} (ent rd : ℕ × Bool → List Bool) (p' : ℕ × Bool) (x : NodeWG S R) (rank : ℕ → ℕ)
    (hl₁ : (ent (p'.1, !p'.2)).length = (x.2.1.headD []).length)
    (hl₂ : (x.2.1.headD []).length = ((x.2.1.drop 1).headD []).length)
    (hR : PairsRanked rank (framePairs (capPairs ent p' x)))
    (hnd : (enteringFrames (framePairs (capPairs ent p' x))).Nodup)
    (hread : ∀ i < (x.2.1.headD []).length,
      frameOf (if (ent (p'.1, !p'.2)).getD i false then (x.2.1.headD []).getD i .one
        else ((x.2.1.drop 1).headD []).reverse.getD i .one) = none →
      (if (ent (p'.1, !p'.2)).getD i false then (rd (p'.1, !p'.2)).getD i false
        else (rd p').getD (((x.2.1.drop 1).headD []).length - 1 - i) false) = true) :
    CapAgreeRG ent rd G p' x := by
  refine ⟨hl₂, fun i hi => ⟨?_, hread i hi⟩⟩
  set ms0 := x.2.1.headD [] with hms0
  set ms1 := (x.2.1.drop 1).headD [] with hms1
  have hlen : (capPairs ent p' x).length = min (ent (p'.1, !p'.2)).length (min ms0.length ms1.reverse.length) := by
    simp only [capPairs, List.length_map, List.length_zip, ms0, ms1]
  have hi' : i < (capPairs ent p' x).length := by rw [hlen, List.length_reverse]; omega
  have hie : i < (ent (p'.1, !p'.2)).length := by omega
  have hi1 : i < ms1.reverse.length := by rw [List.length_reverse]; omega
  have e : (capPairs ent p' x)[i] = if (ent (p'.1, !p'.2))[i] then (ms0[i], ms1.reverse[i])
      else (ms1.reverse[i], ms0[i]) := by
    simp [capPairs, ms0, ms1, List.getElem_zip]
  have hg0 : ms0.getD i .one = ms0[i] := List.getD_eq_getElem _ _ hi
  have hg1 : ms1.reverse.getD i .one = ms1.reverse[i] := List.getD_eq_getElem _ _ hi1
  have he0 : (ent (p'.1, !p'.2)).getD i false = (ent (p'.1, !p'.2))[i] := List.getD_eq_getElem _ _ hie
  by_cases hs : (frameOf (capPairs ent p' x)[i].1).isSome
  · left
    intro leaf fr
    have hq := capSubst_agree_framePairs rank leaf (capPairs ent p' x) hR hnd _ (List.getElem_mem hi') hs fr
    rw [e] at hq
    rw [hg0, hg1]
    unfold capF
    split_ifs at hq
    · exact hq
    · exact hq.symm
  · right
    refine hread i hi ?_
    rw [e] at hs
    rw [he0, hg0, hg1]
    split_ifs at hs ⊢ <;> simpa using hs

end SymPlGH.Record.Direct
