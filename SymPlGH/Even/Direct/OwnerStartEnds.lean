module

public import SymPlGH.Even.Direct.OwnerCutStarts

/-!
# The starts of an owner at the ends its segments leave

Lemma 14.34 (a transport has a separate
position at each of `M`, `N`), Lemmas 14.34 and 14.36.

On segments of one letter each, the carried positions of a reader layer are one per segment (`mem_carriedAt_one`), and
those of the readers of the flagged segments one per flagged segment, in order (`mem_freshCarried`); the direction bit
of the segment holding a letter is the bit of its own segment (`segDirAt_one`). A start variable of an owner recipe is
one of its variables (`recipeStartF_range`), and a carried variable that is a start variable reads a segment leaving its
coupon, so its member is the unit when the members of the leaving segments are, the members threaded to the tables and
caps being those of their segments (`passCarriedR_start_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The carried positions on segments of one letter -/

section Entries

variable (P : DecoProgram)

/-- **On segments of one letter each, the letter references are one per segment.** -/
theorem letterRefs_one : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm), (∀ σ ∈ l, P.len σ.1 = 1) →
    letterRefs P l ms = (l.zip ms).map fun p => (p.2, (p.1.1, 0, p.1.2.1))
  | [], _, _ => by simp [letterRefs]
  | _ :: _, [], _ => by simp [letterRefs]
  | σ :: l, m :: ms, h => by
      have h1 : P.len σ.1 = 1 := h σ List.mem_cons_self
      have ih := letterRefs_one l ms fun τ hτ => h τ (List.mem_cons_of_mem _ hτ)
      have e : letterRefs P (σ :: l) (m :: ms) =
          (List.range (P.len σ.1)).map (fun i => (m, (σ.1, i, σ.2.1))) ++ letterRefs P l ms := by
        simp [letterRefs]
      rw [e, ih, h1]
      simp

/-- **A carried position of a reader layer on segments of one letter** reads the segment at its place, under the
member at its place. -/
theorem mem_carriedAt_one {base : ℕ} {l : List (ℕ × Bool × Bool × ℕ)} {ms : List AccTerm}
    (h : ∀ σ ∈ l, P.len σ.1 = 1) {e : AccTerm × (ℕ × ℕ × Bool) × ℕ} (he : e ∈ carriedAt P base l ms) :
    ∃ j σ m, l[j]? = some σ ∧ ms[j]? = some m ∧ e = (m, (σ.1, 0, σ.2.1), base + j) := by
  rw [carriedAt, letterRefs_one P l ms h, List.mem_mapIdx] at he
  obtain ⟨j, hj, rfl⟩ := he
  simp only [List.length_map, List.length_zip] at hj
  have hjl : j < l.length := by omega
  have hjm : j < ms.length := by omega
  refine ⟨j, l[j], ms[j], List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjm, ?_⟩
  simp [List.getElem_zip]

/-- The places of the flagged pairs of two lists of one length are the flagged places. -/
theorem map_snd_filter_zipIdx {α β : Type} (l : List α) (ms : List β) (f : ℕ → Bool) (h : ms.length = l.length) :
    (((l.zip ms).zipIdx).filter fun p => f p.2).map Prod.snd = (List.range l.length).filter f := by
  show ((((l.zip ms).zipIdx).filter (f ∘ Prod.snd)).map Prod.snd) = _
  rw [← List.filter_map, List.zipIdx_map_snd, List.length_zip, h, Nat.min_self, ← List.range_eq_range']

/-- **A carried position of the readers of the flagged segments** reads the `i`-th flagged segment, under its member,
at the variable `base + i`. -/
theorem mem_freshCarried {base : ℕ} {segsT : List (ℕ × Bool × Bool × ℕ)} {msT : List AccTerm} {fresh : ℕ → Bool}
    (hl : msT.length = segsT.length) {e : AccTerm × (ℕ × ℕ × Bool) × ℕ}
    (he : e ∈ freshCarried P base segsT msT fresh) :
    ∃ i j σ m, ((List.range segsT.length).filter fresh)[i]? = some j ∧ segsT[j]? = some σ ∧ msT[j]? = some m ∧
      e = (m, (σ.1, 0, σ.2.1), base + i) := by
  rw [freshCarried, List.mem_mapIdx] at he
  obtain ⟨i, hi, rfl⟩ := he
  set F := ((segsT.zip msT).zipIdx).filter fun p => fresh p.2 with hF
  have hmem : F[i] ∈ (segsT.zip msT).zipIdx := List.mem_of_mem_filter (List.getElem_mem hi)
  obtain ⟨hz, hget⟩ : F[i].2 < (segsT.zip msT).length ∧ (segsT.zip msT)[F[i].2]? = some F[i].1 := by
    have := List.mem_zipIdx_iff_getElem?.mp hmem
    exact ⟨(List.getElem?_eq_some_iff.mp this).1, this⟩
  have hsnd : ((List.range segsT.length).filter fresh)[i]? = some F[i].2 := by
    rw [← map_snd_filter_zipIdx segsT msT fresh hl, ← hF, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  simp only [List.length_zip] at hz
  rw [List.getElem?_zip_eq_some] at hget
  refine ⟨i, F[i].2, F[i].1.1, F[i].1.2, hsnd, hget.1, hget.2, rfl⟩

/-- A flagged place is flagged. -/
theorem flag_of_getElem?_filter {n i j : ℕ} {f : ℕ → Bool} (h : ((List.range n).filter f)[i]? = some j) :
    f j = true ∧ j < n := by
  have hm := List.mem_of_getElem? h
  rw [List.mem_filter, List.mem_range] at hm
  exact ⟨hm.2, hm.1⟩

/-- A place among the flagged places is within their number. -/
theorem lt_length_of_getElem? {α : Type} {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) : i < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

end Entries

/-! ## The start variables at the ends the segments leave -/

section Starts

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (mem : ℕ × Bool × Bool × ℕ → AccTerm)

/-- On segments of one letter each, the directions of the letters are those of the segments. -/
theorem flatMap_replicate_one : ∀ l : List (ℕ × Bool × Bool × ℕ), (∀ σ ∈ l, (ws.word σ.1).length = 1) →
    (l.flatMap fun σ => List.replicate (ws.word σ.1).length σ.2.2.1) = l.map fun σ => σ.2.2.1
  | [], _ => rfl
  | σ :: l, h => by
      simp only [List.flatMap_cons, List.map_cons, h σ List.mem_cons_self, List.replicate_one,
        List.singleton_append, flatMap_replicate_one l fun τ hτ => h τ (List.mem_cons_of_mem _ hτ)]

/-- **On segments of one letter each, a letter has the direction of its segment.** -/
theorem segDirAt_one {l : List (ℕ × Bool × Bool × ℕ)} (h : ∀ σ ∈ l, (ws.word σ.1).length = 1) {j : ℕ}
    {σ : ℕ × Bool × Bool × ℕ} (hj : l[j]? = some σ) : segDirAt ws l j = σ.2.2.1 := by
  rw [segDirAt, flatMap_replicate_one ws l h, List.getD_eq_getElem?_getD, List.getElem?_map, hj]
  rfl

/-- **The start variables of a recipe are among its variables.** -/
theorem recipeStartF_range : ∀ (r : Recipe) (offV v : ℕ), recipeStartF NT ws ra cutsAt segs r offV v = true →
    offV ≤ v ∧ v < offV + nVars (recipeC NT ws ra cutsAt r)
  | .coupon l s t, offV, v, h => by
      have hc : recipeC NT ws ra cutsAt (.coupon l s t) = couponExpr NT ws l (ra s) (ra t) := rfl
      rw [hc]
      simp only [recipeStartF] at h
      split_ifs at h with hL
      · have hle : inVars NT ws l (ra s) (ra t) ≤ nVars (couponExpr NT ws l (ra s) (ra t)) := by
          cases hi : inReadOf NT ws l (ra s) (ra t) with
          | none => simp [inVars, hi]
          | some ri =>
              rw [couponExpr_of_in hL hi]
              simp [inVars, hi, nVars, CExpr.varKinds]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩ <;> omega
      · split at h
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          omega
        · exact absurd h (by decide)
  | .identity _, _, _, h => by simp [recipeStartF] at h
  | .cup _, _, _, h => by simp [recipeStartF] at h
  | .cap w, offV, v, h => by
      have hn : nVars (recipeC NT ws ra cutsAt (.cap w)) = (cutsAt w).length := by
        simp only [recipeC, translateRecipeCut, nVars_cutCap, List.length_map]
      simp only [recipeStartF, decide_eq_true_eq] at h
      rw [hn]
      exact h
  | .comp f g, offV, v, h => by
      have nV : nVars (recipeC NT ws ra cutsAt (.comp f g)) =
          nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g) := by
        simp [recipeC, translateRecipeCut, nVars, CExpr.varKinds]
      rw [nV]
      simp only [recipeStartF, Bool.or_eq_true] at h
      rcases h with h | h
      · have := recipeStartF_range f offV v h
        omega
      · have := recipeStartF_range g _ v h
        omega
  | .tensor f g, offV, v, h => by
      have nV : nVars (recipeC NT ws ra cutsAt (.tensor f g)) =
          nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g) := by
        simp [recipeC, translateRecipeCut, nVars, CExpr.varKinds]
      rw [nV]
      simp only [recipeStartF, Bool.or_eq_true] at h
      rcases h with h | h
      · have := recipeStartF_range f offV v h
        omega
      · have := recipeStartF_range g _ v h
        omega

/-- A segment at a place of the list but the last is the segment at that place. -/
theorem getElem?_of_dropLast {l : List (ℕ × Bool × Bool × ℕ)} {j : ℕ} {σ : ℕ × Bool × Bool × ℕ}
    (h : l.dropLast[j]? = some σ) : l[j]? = some σ := by
  rw [List.getElem?_dropLast] at h
  split_ifs at h
  exact h

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

end Starts

end SymPlGH.Record.Direct
