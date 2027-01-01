module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormStubRun
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverNorm

/-!
# The normal form with removed crossings keeps the cover of the faces (proof of Lemma 14.23)

A crossing that no reading reads may leave the trees: the occurrences at the sides of the readings are at sides of
other keys, so the record without the crossing keeps the cover of the faces (`faceCover_dropKey`). The removal of a
crossing on a leg that ends nowhere (`TStep.stub`) is of this kind for readings that do not read the removed crossing,
and the readings stay. So along a run of steps with the removals (`NRunD`) whose removed crossings the readings do not
read, the records with the crossings and readout leaves of the states keep the cover of the faces
(`faceCover_foldD`); the keys of the removals lie below the fresh key, so the merged and absorbed items, which carry
fresh keys, are no sides of them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-! ## A crossing that no reading reads -/

theorem Record.readingSlots_key {r : Record} {f j : ℕ} {s : ℕ × ℕ × ℕ}
    (h : (Record.readingSlots Cat r f)[j]? = some s) :
    ∃ g ∈ r.faces, ∃ its ∈ g.2.1, ∃ it ∈ its, it.key = s.1 := by
  have hm := List.mem_of_getElem? h
  unfold Record.readingSlots at hm
  obtain ⟨it, hit, hs⟩ := List.mem_flatMap.mp hm
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hs
  rw [List.getD_eq_getElem?_getD] at hit
  cases hf : r.faces[f]? with
  | none => rw [hf] at hit; simp [Record.faceReading] at hit
  | some F =>
    rw [hf] at hit
    simp only [Option.getD_some, Record.faceReading, List.mem_flatten, List.mem_reverse] at hit
    obtain ⟨its, hits, hin⟩ := hit
    exact ⟨F, List.mem_of_getElem? hf, its, hits, it, hin, rfl⟩

section Drop

variable {r r' : Record} {key : ℕ} (hp : r'.program = r.program) (he : r'.exprs = r.exprs) (hf : r'.faces = r.faces)
  (hc : ∀ x, x ∈ Record.crossingItems r' ↔ x ∈ Record.crossingItems r ∧ x.1 ≠ key)
  (hr : ∀ x, x ∈ Record.readoutItems r' ↔ x ∈ Record.readoutItems r)
  (hi : ∀ κ, κ ≠ key → (Record.crossingInvs r').lookup κ = (Record.crossingInvs r).lookup κ)
  (hk : ∀ g ∈ r.faces, ∀ its ∈ g.2.1, ∀ it ∈ its, it.key ≠ key)
include hp he hf hc hr hi hk

/-- **A crossing that no reading reads leaves the trees**: the record keeps the cover of the faces. -/
theorem faceCover_dropKey (h : FaceCover Cat K r) : FaceCover Cat K r' := by
  have eT : Record.nodeTagged Cat K r' = Record.nodeTagged Cat K r := by
    funext i; unfold Record.nodeTagged Record.exprLegs; rw [hp, he]
  have eL : r'.exprLegs K = r.exprLegs K := by funext i; unfold Record.exprLegs; rw [hp, he]
  have eC : ∀ g, Record.faceContent r' g = Record.faceContent r g := fun g => by
    unfold Record.faceContent; rw [hf]
  have eI : Record.itemLen Cat r' = Record.itemLen Cat r := by funext q; unfold Record.itemLen; rw [hp]
  have eS : ∀ g, Record.readingSlots Cat r' g = Record.readingSlots Cat r g := fun g => by
    unfold Record.readingSlots; rw [hf, eI]
  intro f hf' t ht
  rw [hf] at hf'
  rw [eL, eC] at ht
  obtain ⟨h1, h2, h3⟩ := h f hf' t ht
  rw [eS, eT, eC, hp]
  refine ⟨by rw [hp]; exact h1, h2, fun q hq hpos L w R hW kd hkd => ?_⟩
  rw [hp] at hq hkd
  rw [eI] at hpos ⊢
  simp only [hp]
  rcases h3 q hq hpos L w R hW kd hkd with ⟨κ, c, sd, hs, hS⟩ | ⟨g, X, hX, hT⟩
  · have hne : κ ≠ key := by
      obtain ⟨g, hg, its, hits, it, hit, e⟩ := Record.readingSlots_key (hS 0 hpos)
      exact fun hκ => hk g hg its hits it hit (e.trans hκ)
    refine .inl ⟨κ, c, sd, ?_, hS⟩
    obtain ⟨s1, p', s2, s3⟩ := hs
    have hsd : Record.sideDual r' κ c = Record.sideDual r κ c := by
      unfold Record.sideDual; rw [hi κ hne]
    refine ⟨?_, p', ?_, ?_⟩
    · rcases s1 with ⟨p'', hm, hlt⟩ | ⟨p'', d, hm, hd⟩
      · exact .inl ⟨p'', (hc _).mpr ⟨hm, hne⟩, hlt⟩
      · exact .inr ⟨p'', d, (hr _).mpr hm, hd⟩
    · rcases s2 with hm | ⟨d, hm⟩
      · exact .inl ((hc _).mpr ⟨hm, hne⟩)
      · exact .inr ⟨d, (hr _).mpr hm⟩
    · rw [hp, hsd]; exact s3
  · refine .inr ⟨g, X, ?_, fun p hp' => ?_⟩
    · obtain ⟨hgl, hocc⟩ := hX
      exact ⟨by rw [hf]; exact hgl, by rw [eT, eC, hp]; exact hocc⟩
    · rw [hT p hp']; simp only [Record.wLetter, hp]

end Drop

/-! ## The removals on the records with the states -/

section Stub

/-- **A removal keeps the invariants of the steps**, the nodes from those of the state up to `B` occurring nowhere. -/
theorem stepInvB_stub {R : Record} {lo B : ℕ} {σ : NState} {L : List (List ℕ × List (List RItem) × ℕ)}
    (hab : Record.AbsentAbove (Cat := Cat) (K := K) R L lo B) (hI : Record.StepInvB Cat K R σ L B)
    (key p : ℕ) (inv : Bool) (hle : lo ≤ σ.ws.length) :
    Record.StepInvB Cat K R ((TStep.stub key p inv).applyD σ) (stepFaces (TStep.stub key p inv).step L) B := by
  have hc : ∀ c ∈ ((TStep.stub key p inv).applyD σ).cross, c.1 < σ.b ∧ c.2.1 < σ.ws.length := fun c h =>
    hI.crossLt c (List.mem_filter.mp h).1
  exact
    { pre := hI.pre
      backward := hI.backward
      keysNd := (((List.filter_sublist).map _).append (List.Sublist.refl _)).nodup hI.keysNd
      crossLt := hc
      readLt := hI.readLt
      itemsLt := by
        intro f hf its hits it hit
        obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
        obtain ⟨its₀, hits₀, rfl⟩ := List.mem_map.mp hits
        exact hI.itemsLt f₀ hf₀ its₀ hits₀ it (List.mem_filter.mp hit).1
      absentNew := (hab.ofStep _) _ (fun c h => (hc c h).2) (fun c h => (hI.readLt c h).2) hle }

variable {r R : Record} (E : Record.ExtOK Cat K r R) (hF : Cat.FlatCat) (hRB : Backward R.program)
  {σ : NState} {L : List (List ℕ × List (List RItem) × ℕ)} (hI : Record.StepInv Cat K R σ L)
include E hF hRB hI

/-- **A removal keeps the invariants of the steps.** -/
theorem stepInv_stub (key p : ℕ) (inv : Bool) (hle : r.program.length ≤ σ.ws.length) :
    Record.StepInv Cat K R ((TStep.stub key p inv).applyD σ) (stepFaces (TStep.stub key p inv).step L) :=
  stepInvB_stub (E.absentAbove hF hRB L) hI key p inv hle

end Stub

theorem stepFaces_stub_fresh {key p : ℕ} {inv : Bool} {L : List (List ℕ × List (List RItem) × ℕ)}
    (hk : ∀ g ∈ L, ∀ its ∈ g.2.1, ∀ it ∈ its, it.key ≠ key) : stepFaces (TStep.stub key p inv).step L = L := by
  unfold stepFaces
  conv_rhs => rw [← List.map_id L]
  refine List.map_congr_left fun g hg => ?_
  have e : g.2.1.map (TStep.stub key p inv).step.applyItems = g.2.1 := by
    conv_rhs => rw [← List.map_id g.2.1]
    refine List.map_congr_left fun its hits => List.filter_eq_self.mpr fun it hit => ?_
    simp [hk g hg its hits it hit]
  rw [e]; rfl

theorem lookup_filter_ne {key κ : ℕ} (h : κ ≠ key) : ∀ l : List (ℕ × ℕ × Bool),
    ((l.filter fun c => c.1 ≠ key).map fun c => (c.1, c.2.2)).lookup κ = (l.map fun c => (c.1, c.2.2)).lookup κ
  | [] => rfl
  | c :: cs => by
    by_cases hck : c.1 = key
    · have hne : (κ == key) = false := by rw [beq_eq_false_iff_ne]; exact h
      simp only [List.filter_cons, hck, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.lookup, lookup_filter_ne h cs]
      rw [hne]
    · simp only [List.filter_cons, hck, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons,
        List.lookup, lookup_filter_ne h cs]

/-- **A removal that no reading reads keeps the cover of the faces.** -/
theorem faceCover_stub {R : Record} {σ : NState} {L : List (List ℕ × List (List RItem) × ℕ)} {key p : ℕ}
    {inv : Bool} (hk : ∀ g ∈ L, ∀ its ∈ g.2.1, ∀ it ∈ its, it.key ≠ key)
    (h : FaceCover Cat K (R.withState σ L)) :
    FaceCover Cat K (R.withState ((TStep.stub key p inv).applyD σ) L) := by
  refine faceCover_dropKey (r := R.withState σ L) (key := key) rfl rfl rfl ?_ ?_ ?_ hk h
  · intro x
    simp only [Record.withState_cross, TStep.applyD, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨c, ⟨hc, hne⟩, rfl⟩; exact ⟨⟨c, hc, rfl⟩, hne⟩
    · rintro ⟨⟨c, hc, rfl⟩, hne⟩; exact ⟨c, ⟨hc, hne⟩, rfl⟩
  · intro x; simp only [Record.withState_reads, TStep.applyD]
  · intro κ hκ
    simp only [Record.withState_invs, TStep.applyD]
    exact lookup_filter_ne hκ σ.cross

/-! ## Along the steps -/

theorem NRunD.ws_prefix : ∀ {tr : List TStep} {σ σ' : NState}, NRunD tr σ σ' → ∃ m, σ'.ws = σ.ws ++ m
  | [], _, _, h => ⟨[], by rw [h.2.2.2.1]; simp⟩
  | x :: tr, σ, σ', ⟨hp, h⟩ => by
    obtain ⟨m, hm⟩ := NRunD.ws_prefix h
    cases x with
    | merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws =>
      obtain ⟨hws, -⟩ := hp
      obtain ⟨⟨m', hm'⟩, -⟩ := mergeNodes_append_lt ws p₁ inv₁ p₂ inv₂
      refine ⟨m' ++ m, ?_⟩
      rw [hm]; simp only [TStep.applyD, TStep.apply]; rw [hm', hws, List.append_assoc]
    | absorb key kc kr pc inv z d ws =>
      obtain ⟨hws, -⟩ := hp
      refine ⟨absorbNodes ws pc z inv ++ m, ?_⟩
      rw [hm]; simp only [TStep.applyD, TStep.apply]; rw [hws, List.append_assoc]
    | stub key p inv => exact ⟨m, hm⟩

/-- **The removals of a run are not read**: each lies below the fresh key, and no reading reads it. -/
def StubsUnread (tr : List TStep) (b : ℕ) (L : List (List ℕ × List (List RItem) × ℕ)) : Prop :=
  ∀ key p inv, TStep.stub key p inv ∈ tr → key < b ∧ ∀ g ∈ L, ∀ its ∈ g.2.1, ∀ it ∈ its, it.key ≠ key

section FoldB

variable {R : Record} {lo B : ℕ} (hF : Cat.FlatCat)
include hF

/-- **Along a run of steps with the removals, none read by the readings, the records with the crossings and readout
leaves of the states keep the cover of the faces**, the nodes from those of the states up to `B` occurring nowhere. -/
theorem faceCover_foldDB : ∀ (tr : List TStep) (σ σe : NState) (L : List (List ℕ × List (List RItem) × ℕ)),
    NRunD tr σ σe → (∃ more, R.program = σe.ws ++ more) → σe.ws.length ≤ B →
    Record.AbsentAbove (Cat := Cat) (K := K) R L lo B → Record.StepInvB Cat K R σ L B → lo ≤ σ.ws.length →
    PiecesOK σ.cits L → StubsUnread tr σ.b L → FaceCover Cat K (R.withState σ L) →
    ∃ σ' : NState, σ'.Eqv σe ∧ Record.StepInvB Cat K R σ' (facesAfter (tr.map TStep.step) L) B ∧
      FaceCover Cat K (R.withState σ' (facesAfter (tr.map TStep.step) L))
  | [], σ, _, L, h, _, _, _, hI, _, _, _, hP =>
    ⟨σ, h, by rw [List.map_nil, facesAfter_nil]; exact hI, by rw [List.map_nil, facesAfter_nil]; exact hP⟩
  | x :: tr, σ, σe, L, ⟨hp, h⟩, hRe, hBe, hab, hI, hle, hpc, hu, hP => by
    obtain ⟨m, hm⟩ := NRunD.ws_prefix h
    obtain ⟨m', hm'⟩ := hRe
    have hpre : ∃ more, R.program = (x.applyD σ).ws ++ more := ⟨m ++ m', by rw [hm', hm, List.append_assoc]⟩
    rw [List.map_cons, facesAfter_cons]
    cases x with
    | stub key p inv =>
      obtain ⟨-, hk⟩ := hu key p inv List.mem_cons_self
      have hI' := stepInvB_stub hab hI key p inv hle
      have hL := stepFaces_stub_fresh (p := p) (inv := inv) hk
      have hpc' := piecesOK_step (NormStep.stub key p inv) hpc
      have hu' : StubsUnread tr ((TStep.stub key p inv).applyD σ).b
          (stepFaces (TStep.stub key p inv).step L) := by
        rw [hL]; exact fun k p' i hm => hu k p' i (List.mem_cons_of_mem _ hm)
      have hP' := faceCover_stub (p := p) (inv := inv) hk hP
      rw [← hL] at hP'
      exact faceCover_foldDB tr _ σe _ h ⟨m', hm'⟩ hBe (hab.ofStep _) hI' hle hpc' hu' hP'
    | merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws =>
      have hp' : (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).Pre σ := hp
      have hpre' : ∃ more, R.program = ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ).ws ++ more := hpre
      have hBd : ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).applyD σ).ws.length ≤ B := by
        obtain ⟨m₀, hm₀⟩ := NRunD.ws_prefix h
        have := congrArg List.length hm₀; rw [List.length_append] at this; omega
      have hM := mergeItems_of_stepB hF hI hp' hpre' hBd (mergeSegs_of_pieces hp'.2.2.2.2.2 hpc)
      obtain ⟨hI', hle'⟩ := stepInvB_merge hab hI hp' hpre' hle
      have hu' : StubsUnread tr ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ).b
          (stepFaces (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).step L) := by
        intro k p' i hmem
        obtain ⟨hkb, hk⟩ := hu k p' i (List.mem_cons_of_mem _ hmem)
        refine ⟨by show k < σ.b + 1; omega, fun g hg its hits it hit => ?_⟩
        obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
        obtain ⟨its₀, hits₀, rfl⟩ := List.mem_map.mp hits
        rcases applyItems_merge_key hit with h' | h'
        · exact hk g₀ hg₀ its₀ hits₀ it h'
        · rw [h', hp'.2.1]; omega
      exact faceCover_foldDB tr _ σe _ h ⟨m', hm'⟩ hBe (hab.ofStep _) hI' hle' (piecesOK_step _ hpc) hu'
        (faceCover_merge hM hP)
    | absorb key kc kr pc inv z d ws =>
      have hp' : (TStep.absorb key kc kr pc inv z d ws).Pre σ := hp
      have hpre' : ∃ more, R.program = ((TStep.absorb key kc kr pc inv z d ws).apply σ).ws ++ more := hpre
      have hBd : ((TStep.absorb key kc kr pc inv z d ws).applyD σ).ws.length ≤ B := by
        obtain ⟨m₀, hm₀⟩ := NRunD.ws_prefix h
        have := congrArg List.length hm₀; rw [List.length_append] at this; omega
      have hA := absorbItems_of_stepB hF hI hp' hpre' hBd (absorbSegs_of_pieces hp'.2.2.2.2 hpc)
      obtain ⟨hI', hle'⟩ := stepInvB_absorb hab hI hp' hpre' hle
      have hu' : StubsUnread tr ((TStep.absorb key kc kr pc inv z d ws).apply σ).b
          (stepFaces (TStep.absorb key kc kr pc inv z d ws).step L) := by
        intro k p' i hmem
        obtain ⟨hkb, hk⟩ := hu k p' i (List.mem_cons_of_mem _ hmem)
        refine ⟨by show k < σ.b + 1; omega, fun g hg its hits it hit => ?_⟩
        obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
        obtain ⟨its₀, hits₀, rfl⟩ := List.mem_map.mp hits
        rcases applyItems_absorb_key hit with h' | h'
        · exact hk g₀ hg₀ its₀ hits₀ it h'
        · rw [h', hp'.2.1]; omega
      exact faceCover_foldDB tr _ σe _ h ⟨m', hm'⟩ hBe (hab.ofStep _) hI' hle' (piecesOK_step _ hpc) hu'
        (faceCover_absorb hA hP)

end FoldB

section Fold

variable {r R : Record} (E : Record.ExtOK Cat K r R) (hF : Cat.FlatCat) (hRB : Backward R.program)
include E hF hRB

/-- **Along a run of steps with the removals, none read by the readings, the records with the crossings and readout
leaves of the states keep the cover of the faces.** -/
theorem faceCover_foldD (tr : List TStep) (σ σe : NState) (L : List (List ℕ × List (List RItem) × ℕ))
    (h : NRunD tr σ σe) (hRe : ∃ more, R.program = σe.ws ++ more) (hI : Record.StepInv Cat K R σ L)
    (hle : r.program.length ≤ σ.ws.length) (hpc : PiecesOK σ.cits L) (hu : StubsUnread tr σ.b L)
    (hP : FaceCover Cat K (R.withState σ L)) :
    ∃ σ' : NState, σ'.Eqv σe ∧ Record.StepInv Cat K R σ' (facesAfter (tr.map TStep.step) L) ∧
      FaceCover Cat K (R.withState σ' (facesAfter (tr.map TStep.step) L)) :=
  faceCover_foldDB hF tr σ σe L h hRe (len_le_of_pre hRe) (E.absentAbove hF hRB L) hI hle hpc hu hP

end Fold

end SymPlGH.Paper.Section14Record
