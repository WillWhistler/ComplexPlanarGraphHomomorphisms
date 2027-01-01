module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeCanon
public import SymPlGH.Paper.Section14RecordMoveWLPValue

/-!
# Faces read through the names of their legs (proof of Theorem 14.10)

A face of a record matches a face of a state as soon as their maps agree on every assignment of the names of the
legs (`FaceMatch.of_names`), when the legs of the reading are distinct. A map capped at the ghosts by names, read on
its legs, is the capping of the map read on the names (`ghostCapMap_names`), and so is the old map of the disk
composed in after the merge (`mgCompose_names`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

/-- **A face matches through the names of its legs**: the entries, the darts and the reading as in `FaceMatch`, and
the map agreeing with the content on every assignment of the (distinct) names of the legs of the reading. -/
theorem FaceMatch.of_names {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m}
    {entry : Dt → Dt → List SymPlGH.Decision.Even.Open.Item} {ltr : ℕ → Letter} {f : List ℕ × List (List RItem) × ℕ} {ds : List Dt}
    {R : List ℕ → ℂ} {reading : List SymPlGH.Decision.Even.Open.Item}
    (hent : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) => entry ww.1 ww.2 =
      (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    {j t : ℕ} (hds : ds = (dartsOf e f.1).rotate j)
    (hrd : reading = ((readingLegs r.program nm (Record.faceReading f)).map Sum.inl).rotate t)
    (hnd : (readingLegs r.program nm (Record.faceReading f)).Nodup)
    (hR : ∀ ℓ : ℕ → ℕ, (∀ n ∈ readingLegs r.program nm (Record.faceReading f), ℓ n < K.A.dim (ltr n).1) →
      R (((readingLegs r.program nm (Record.faceReading f)).rotate t).map ℓ) =
        contentMap K r f.2.2 ((readingLegs r.program nm (Record.faceReading f)).map ℓ)) :
    FaceMatch K r nm e entry ltr f ds R reading := by
  refine ⟨hent, j, t, hds, hrd, fun l hl => ?_⟩
  set Lr := readingLegs r.program nm (Record.faceReading f)
  have hlen : l.length = Lr.length := by
    have := List.Forall₂.length_eq hl
    simpa using this.symm
  set ℓ := assign (fun _ => 0) Lr l
  have hl' : Lr.map ℓ = l := SymPlGH.Decision.Even.Open.map_assign _ Lr l hnd hlen
  have hv : ∀ n ∈ Lr, ℓ n < K.A.dim (ltr n).1 := by
    rw [← valid_map_iff K.A.dim ltr ℓ Lr, hl']; exact hl
  have := hR ℓ hv
  rw [List.map_rotate, hl'] at this
  exact this

/-- **The map of a matching face on the names of its legs.** -/
theorem FaceMatch.names {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m}
    {entry : Dt → Dt → List SymPlGH.Decision.Even.Open.Item} {ltr : ℕ → Letter} {f : List ℕ × List (List RItem) × ℕ} {ds : List Dt}
    {R : List ℕ → ℂ} {reading : List SymPlGH.Decision.Even.Open.Item} (h : FaceMatch K r nm e entry ltr f ds R reading) :
    ∃ j t, ds = (dartsOf e f.1).rotate j ∧
      reading = ((readingLegs r.program nm (Record.faceReading f)).map Sum.inl).rotate t ∧
      ∀ ℓ : ℕ → ℕ, (∀ n ∈ readingLegs r.program nm (Record.faceReading f), ℓ n < K.A.dim (ltr n).1) →
        R (((readingLegs r.program nm (Record.faceReading f)).rotate t).map ℓ) =
          contentMap K r f.2.2 ((readingLegs r.program nm (Record.faceReading f)).map ℓ) := by
  obtain ⟨-, j, t, hds, hrd, hR⟩ := h
  refine ⟨j, t, hds, hrd, fun ℓ hℓ => ?_⟩
  rw [List.map_rotate]
  exact hR _ ((valid_map_iff K.A.dim ltr ℓ _).mpr hℓ)

/-! ## Capping and composing on the names -/

/-- **A sum over names whose integrand reads only `S`** depends on its base only on `S` off the summed names. -/
theorem sumVars_base_on_names (rng : ℕ → ℕ) (S : List ℕ) {F : (ℕ → ℕ) → ℂ}
    (hF : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n ∈ S, ℓ₁ n = ℓ₂ n) → F ℓ₁ = F ℓ₂) :
    ∀ (ns : List ℕ) (b₁ b₂ : ℕ → ℕ), (∀ n ∈ S, n ∉ ns → b₁ n = b₂ n) → sumVars rng ns F b₁ = sumVars rng ns F b₂
  | [], b₁, b₂, h => hF b₁ b₂ fun n hn => h n hn List.not_mem_nil
  | m :: ns, b₁, b₂, h => by
      simp only [sumVars]
      refine Finset.sum_congr rfl fun a _ => sumVars_base_on_names rng S hF ns _ _ fun n hn hns => ?_
      by_cases e : n = m
      · subst e; simp
      · rw [Function.update_of_ne e, Function.update_of_ne e]
        exact h n hn (by simp [e, hns])

/-- **A map capped at the ghosts, read on its legs `N'`**, is the capping of the map read on the names, when the
names `N'` are distinct and every name of `N` is in `N'` or is a leg of a ghost reading `N`. -/
theorem ghostCapMap_names (ldim : ℕ → ℕ) (G : List CTree) {N N' : List ℕ} (hN' : N'.Nodup)
    (hsub : ∀ n ∈ N, n ∈ N' ∨ n ∈ (readers G N).flatMap CTree.legs) (R : List ℕ → ℂ) (ℓ : ℕ → ℕ) :
    ghostCapMap ldim G N N' R (N'.map ℓ) = ghostCapV ldim G N (fun ℓ' => R (N.map ℓ')) ℓ := by
  unfold ghostCapMap ghostCapV
  refine sumVars_base_on_names ldim ((readers G N).flatMap CTree.legs ++ N') (fun ℓ₁ ℓ₂ h => ?_) _ _ _
    fun n hn hns => ?_
  · rw [cupProd_congr (readers G N) fun n hn => h n (List.mem_append_left _ hn)]
    congr 1
    refine congrArg R (List.map_congr_left fun n hn => h n ?_)
    rcases hsub n hn with h' | h'
    · exact List.mem_append_right _ h'
    · exact List.mem_append_left _ h'
  · rcases List.mem_append.mp hn with h' | h'
    · exact absurd h' hns
    · exact SymPlGH.Decision.Even.Open.assign_map_self ℓ _ N' hN' n h'

/-- A factor that does not read the summed names moves out of the sum. -/
theorem sumVars_mul_off_names (rng : ℕ → ℕ) (ns : List ℕ) (c F : (ℕ → ℕ) → ℂ)
    (hc : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, n ∉ ns → ℓ₁ n = ℓ₂ n) → c ℓ₁ = c ℓ₂) (base : ℕ → ℕ) :
    sumVars rng ns (fun ℓ => c ℓ * F ℓ) base = c base * sumVars rng ns F base := by
  rw [← sumVars_mul_left]
  exact sumVars_congr_on rng ns _ _ base fun ℓ hv => by rw [hc ℓ base fun n hn => hv.2 n hn]

/-- **Capping commutes with a sum over names off the ghosts**: the capping at `G` (reading `N`) of a sum over the
names `Sg` of `O` times `F` is the sum over `Sg` of `O` times the capping (reading `N₂`) of `F`, when `O` reads only
names off the legs of the readers, the readers of `N` and `N₂` agree and their legs miss `Sg`. -/
theorem ghostCapV_sum_comm (ldim : ℕ → ℕ) (G : List CTree) (Sg : List ℕ) {N N₂ : List ℕ}
    (hrd : readers G N = readers G N₂) (hnd : ((readers G N₂).flatMap CTree.legs ++ Sg).Nodup)
    (O F : (ℕ → ℕ) → ℂ)
    (hO : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, n ∉ (readers G N₂).flatMap CTree.legs → ℓ₁ n = ℓ₂ n) → O ℓ₁ = O ℓ₂)
    (ℓ : ℕ → ℕ) :
    ghostCapV ldim G N (fun ℓ' => sumVars ldim Sg (fun ℓ₁ => O ℓ₁ * F ℓ₁) ℓ') ℓ =
      sumVars ldim Sg (fun ℓ₁ => O ℓ₁ * ghostCapV ldim G N₂ F ℓ₁) ℓ := by
  unfold ghostCapV
  rw [hrd]
  have hdis : ∀ n ∈ (readers G N₂).flatMap CTree.legs, n ∉ Sg := fun n hn hs =>
    (List.nodup_append.mp hnd).2.2 n hn n hs rfl
  have hcup : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, n ∉ Sg → ℓ₁ n = ℓ₂ n) →
      ((readers G N₂).map fun g => g.cupInd ℓ₁).prod = ((readers G N₂).map fun g => g.cupInd ℓ₂).prod :=
    fun ℓ₁ ℓ₂ h => cupProd_congr (readers G N₂) fun n hn => h n (hdis n hn)
  have e₁ : ∀ ℓ', ((readers G N₂).map fun g => g.cupInd ℓ').prod * sumVars ldim Sg (fun ℓ₁ => O ℓ₁ * F ℓ₁) ℓ' =
      sumVars ldim Sg (fun ℓ₁ => ((readers G N₂).map fun g => g.cupInd ℓ₁).prod * (O ℓ₁ * F ℓ₁)) ℓ' := fun ℓ' =>
    (sumVars_mul_off_names ldim Sg _ _ hcup ℓ').symm
  rw [sumVars_congr ldim _ _ _ ℓ e₁, sumVars_disjoint_comm ldim _ Sg hnd]
  refine sumVars_congr ldim Sg _ _ ℓ fun ℓ₁ => ?_
  rw [← sumVars_mul_off_names ldim _ O _ hO ℓ₁]
  exact sumVars_congr ldim _ _ _ ℓ₁ fun ℓ'' => by ring

/-- **The old map of the disk composed in, read on the new legs**, is the sum over the second sides of the stack of
the old map of the disk times the old map, read on the names, when the new legs are distinct and the old legs and
the first side of the root strip are new legs or second sides of the stack. -/
theorem mgCompose_names {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (pl : MergePlan D) (Kt : OpenKit)
    {old new : List ℕ} (hnew : new.Nodup)
    (hold : ∀ n ∈ old, n ∈ new ∨ n ∈ stackSecond pl.ps) (ha : ∀ n ∈ pl.a, n ∈ new ∨ n ∈ stackSecond pl.ps)
    (R : List ℕ → ℂ) (ℓ : ℕ → ℕ) :
    st.mgCompose pl Kt old new R (new.map ℓ) =
      sumVars (fun n => Kt.dim (st.ltr n).1) (stackSecond pl.ps)
        (fun ℓ₁ => pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse * R (old.map ℓ₁)) ℓ := by
  unfold OState.mgCompose
  rw [if_pos (List.length_map _)]
  refine sumVars_base_on_names _ (stackSecond pl.ps ++ new) (fun ℓ₁ ℓ₂ h => ?_) _ _ _ fun n hn hns => ?_
  · have hm : ∀ l : List ℕ, (∀ n ∈ l, n ∈ new ∨ n ∈ stackSecond pl.ps) → l.map ℓ₁ = l.map ℓ₂ := fun l hl =>
      List.map_congr_left fun n hn => h n (by
        rcases hl n hn with h' | h'
        · exact List.mem_append_right _ h'
        · exact List.mem_append_left _ h')
    rw [hm _ fun n hn => .inr hn, hm _ ha, hm _ hold]
  · rcases List.mem_append.mp hn with h' | h'
    · exact absurd h' hns
    · exact SymPlGH.Decision.Even.Open.assign_map_self ℓ _ new hnew n h'

/-- **Capping at ghosts listed in another order** is the same capping, when their legs are distinct. -/
theorem ghostCapV_perm (ldim : ℕ → ℕ) {G G' : List CTree} (hp : G.Perm G') (hnd : (G.flatMap CTree.legs).Nodup)
    (N : List ℕ) (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ) : ghostCapV ldim G N F ℓ = ghostCapV ldim G' N F ℓ := by
  unfold ghostCapV readers
  have hrp : (G.filter fun g => g.legs.any fun n => decide (n ∈ N)).Perm
      (G'.filter fun g => g.legs.any fun n => decide (n ∈ N)) := hp.filter _
  have hnd' : ((G.filter fun g => g.legs.any fun n => decide (n ∈ N)).flatMap CTree.legs).Nodup :=
    hnd.sublist ((List.filter_sublist (l := G)).flatMap _)
  rw [sumVars_perm ldim (hrp.flatMap_right CTree.legs) hnd']
  refine sumVars_congr ldim _ _ _ ℓ fun ℓ' => ?_
  rw [(hrp.map fun g => g.cupInd ℓ').prod_eq]

/-- **A matching face with another listing, reading and map**: the same face of the record matches the face of the
state listed from another dart, with a rotated reading, an entry agreeing on the darts and a map agreeing with the old
one on the names of the legs. -/
theorem FaceMatch.change {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m}
    {entry entry' : Dt → Dt → List SymPlGH.Decision.Even.Open.Item} {ltr : ℕ → Letter}
    {f : List ℕ × List (List RItem) × ℕ} {ds ds' : List Dt} {R R' : List ℕ → ℂ}
    {reading reading' : List SymPlGH.Decision.Even.Open.Item} (h : FaceMatch K r nm e entry ltr f ds R reading)
    (hnd : (readingLegs r.program nm (Record.faceReading f)).Nodup)
    (hent : ∀ x ∈ dartsOf e f.1, ∀ y ∈ dartsOf e f.1, entry' x y = entry x y)
    {j' t' : ℕ} (hds : ds' = (dartsOf e f.1).rotate j')
    (hrd : reading' = ((readingLegs r.program nm (Record.faceReading f)).map Sum.inl).rotate t')
    (hR : ∀ ℓ : ℕ → ℕ, (∀ n ∈ readingLegs r.program nm (Record.faceReading f), ℓ n < K.A.dim (ltr n).1) →
      R' ((itemLegs reading').map ℓ) = R ((itemLegs reading).map ℓ)) :
    FaceMatch K r nm e entry' ltr f ds' R' reading' := by
  have hent₀ := h.1
  obtain ⟨j, t, -, hrd₀, hR₀⟩ := h.names
  refine FaceMatch.of_names ?_ hds hrd hnd fun ℓ hℓ => ?_
  · refine forall₂_mono_mem hent₀ fun ww hww its _ hh => ?_
    have hw := List.of_mem_zip hww
    rw [hent _ hw.1 _ (List.mem_rotate.mp hw.2)]
    exact hh
  · have h₁ := hR ℓ hℓ
    rw [hrd, hrd₀, ← List.map_rotate, ← List.map_rotate, itemLegs_map_inl, itemLegs_map_inl] at h₁
    rw [h₁]
    exact hR₀ ℓ hℓ

/-! ## The legs of the cleaned readings -/

/-- **A leg of a fringe is a leg of the cleaned fringe or of one of its ghosts.** -/
theorem fringeClean_legs_sub : ∀ (fs : List (Bool × CTree)), ∀ n ∈ fs.flatMap (fun f => f.2.legs),
    n ∈ (fringeClean fs).flatMap (fun f => f.2.legs) ∨ n ∈ (fringeGhosts fs).flatMap CTree.legs
  | [], n, hn => by simp at hn
  | f :: fs, n, hn => by
      rw [List.flatMap_cons, List.mem_append] at hn
      have hg := fun m => (CTree.legs_perm_gclean f.2).mem_iff (a := m)
      simp only [fringeClean, fringeGhosts, List.flatMap_append, List.mem_append]
      rcases hn with hn | hn
      · rcases List.mem_append.mp ((hg n).mp hn) with h | h
        · by_cases hgh : f.2.gclean.isGhost = true
          · simp only [hgh, if_true, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            exact .inr (.inr (.inl h))
          · simp only [hgh, Bool.false_eq_true, if_false, List.flatMap_cons, List.mem_append]
            exact .inl (.inl h)
        · exact .inr (.inl h)
      · rcases fringeClean_legs_sub fs n hn with h | h
        · split
          · exact .inl h
          · simp only [List.flatMap_cons, List.mem_append]; exact .inl (.inr h)
        · exact .inr (.inr (.inr h))

/-- **A leg of an entry is a leg of the cleaned entry or a leg of a ghost.** -/
theorem canonBase_entry_sub {D : Type} [Fintype D] [DecidableEq D] (t : OState D) (w w' : D) :
    ∀ n ∈ itemLegs (t.deco.entry w w'),
      n ∈ itemLegs (t.canonBase.deco.entry w w') ∨ n ∈ t.ghostLegsAll := by
  intro n hn
  simp only [Deco.entry, SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl, List.mem_append] at hn ⊢
  rcases hn with hn | hn
  · -- the fringe legs
    show (n ∈ (t.canonBase.fringes (t.S.right w)).flatMap (fun f => f.2.legs) ∨ _) ∨ _
    by_cases hb : t.S.right w ∈ t.blacks.flatten
    · have hf : t.canonBase.fringes (t.S.right w) = fringeClean (t.fringes (t.S.right w)) := if_pos hb
      rw [hf]
      rcases fringeClean_legs_sub _ n hn with h | h
      · exact .inl (.inl h)
      · refine .inr (List.mem_flatMap.mpr ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨t.S.right w, hb, (List.mem_flatMap.mp h).choose_spec.1⟩), (List.mem_flatMap.mp h).choose_spec.2⟩)
    · have hf : t.canonBase.fringes (t.S.right w) = t.fringes (t.S.right w) := if_neg hb
      rw [hf]
      exact .inl (.inl hn)
  · -- the white corner
    by_cases hg : n ∈ t.ghostLegsAll
    · exact .inr hg
    · refine .inl (.inr ?_)
      show n ∈ itemLegs ((t.seg (t.S.right w')).filter (ghostKeep t.ghostLegsAll))
      unfold itemLegs at hn ⊢
      obtain ⟨x, hx, hxn⟩ := List.mem_filterMap.mp hn
      refine List.mem_filterMap.mpr ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, hxn⟩
      cases x with
      | inl m =>
          simp only [Sum.getLeft?_inl, Option.some.injEq] at hxn
          subst hxn
          simp [ghostKeep, hg]
      | inr _ => simp at hxn

/-- **A leg of a reading is a leg of the cleaned reading or a leg of a ghost.** -/
theorem canonBase_reading_sub {D : Type} [Fintype D] [DecidableEq D] (t : OState D) (L : List D) :
    ∀ n ∈ itemLegs (t.deco.reading L),
      n ∈ itemLegs (t.canonBase.deco.reading L) ∨ n ∈ t.ghostLegsAll := by
  have hchain : ∀ (p : D) (L : List D), ∀ n ∈ itemLegs (t.deco.chain p L),
      n ∈ itemLegs (t.canonBase.deco.chain p L) ∨ n ∈ t.ghostLegsAll := by
    intro p L
    induction L generalizing p with
    | nil => intro n hn; simp [Deco.chain, itemLegs] at hn
    | cons w ws ih =>
        intro n hn
        simp only [Deco.chain, SymPlGH.Decision.Even.Open.itemLegs_append, List.mem_append] at hn ⊢
        rcases hn with hn | hn
        · rcases ih w n hn with h | h
          · exact .inl (.inl h)
          · exact .inr h
        · rcases canonBase_entry_sub t w p n hn with h | h
          · exact .inl (.inr h)
          · exact .inr h
  unfold Deco.reading
  cases L.getLast? with
  | none => intro n hn; simp [itemLegs] at hn
  | some g => exact hchain g L

/-- **The names of a reading off the cleaned reading are legs of ghosts reading it.** -/
theorem canonBase_names_sub {D : Type} [Fintype D] [DecidableEq D] (t : OState D) (L : List D) :
    ∀ n ∈ itemLegs (t.deco.reading L), n ∈ itemLegs (t.canonBase.deco.reading L) ∨
      n ∈ (readers t.ghostList (itemLegs (t.deco.reading L))).flatMap CTree.legs := by
  intro n hn
  rcases canonBase_reading_sub t L n hn with h | h
  · exact .inl h
  · obtain ⟨g, hg, hng⟩ := List.mem_flatMap.mp h
    refine .inr (List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨hg, ?_⟩, hng⟩)
    exact List.any_eq_true.mpr ⟨n, hng, by simpa using hn⟩

end SymPlGH.Paper.Section14Record
