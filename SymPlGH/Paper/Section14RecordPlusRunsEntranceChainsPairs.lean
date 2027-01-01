module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceChainsFold

/-!
# The chains of occurrences of the pairs of sectors and of the faces of the entrance (Lemma 14.40, (R3))

A state closed against a sector on the wire `W_{s,1}` of the sector keeps its occurrences chained (`closeSector_ch`);
the closing seals the leaf of `W_{s,1}` and its dual, outside the first corner of a vertex. A pair of sectors at two
distinct darts keeps every occurrence chained to its target, except those of the sealed nodes of its darts, which lie
on one chain (`pairStep_ch`); so do the contents of the faces (`entranceWithForms_faces_ch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {L : ℕ → Option (List Item × List Item)}

section Instance

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

/-- **A state closed against a sector on the wire `W_{s,1}` of the sector.** -/
theorem closeSector_ch (f₁ : BVForm) {rf : Record × BVForm} {l₀ : List Item} {q m o k : ℕ} (i : ℕ)
    {N₁ S₁ : ℕ → Prop}
    (h₁ : ChIs Cat K L rf.1 f₁.node (l₀ ++ [Item.node q false]) N₁ S₁) (h₂ : SecCh Cat K L rf.1 rf.2.node m o k)
    (hA : Agree K L (closeStep i q (juxtStep banks (bankBase C x wt) ops f₁ rf)).1) (hi : i = l₀.length)
    (hq : q < rf.1.program.length)
    (hP : ProgramOfLeaves rf.1.program) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)
    (hql : ∃ c o', rf.1.program.getD q .empty = .letter c o')
    (hkd : rf.1.program.getD (keepDual m o k) .empty = .dual q)
    (hkw : rf.1.program.word (keepDual m o k) = WordNode.dualWord (rf.1.program.word q))
    (hw : itemsWord rf.1.program [Item.node q false, Item.node (keepDual m o k) false] =
      rf.1.program.word q ++ WordNode.dualWord (rf.1.program.word q))
    (hNk : ∀ a, SecNode m o k a → a < rf.1.program.length) (hkdN : SecNode m o k (keepDual m o k))
    (hJ1 : ∀ q', S₁ q' → ∀ a, SecNode m o k a → ¬ ProgReach rf.1.program a q')
    (hJ2 : ∀ q', SecS rf.1.program m o k q' → ∀ a, N₁ a → ¬ ProgReach rf.1.program a q')
    (hC1 : ∀ q', (S₁ q' ∨ SecS rf.1.program m o k q') →
      (∀ a c, Item.node a c ∈ l₀ ++ secTail m o k → ¬ ProgReach rf.1.program a q') ∧ ¬ ProgReach rf.1.program q q')
    (hC2 : (m = 1 ∨ k ≠ 0) → ∀ q', (ProgReach rf.1.program q q' ∨ ProgReach rf.1.program (keepDual m o k) q') →
      ∀ a c, Item.node a c ∈ l₀ ++ secTail m o k → ¬ ProgReach rf.1.program a q')
    (hCup : ∀ q', S₁ q' → (∀ a c, Item.node a c ∈ l₀ → ¬ ProgReach rf.1.program a q') ∧
      ¬ ProgReach rf.1.program q q' ∧ ¬ ProgReach rf.1.program (keepDual m o k) q') :
    ChIs Cat K L (closeStep i q (juxtStep banks (bankBase C x wt) ops f₁ rf)).1
      (closeStep i q (juxtStep banks (bankBase C x wt) ops f₁ rf)).2.node (l₀ ++ secTail m o k)
      (fun a => N₁ a ∨ SecNode m o k a)
      (fun q' => S₁ q' ∨ SecS rf.1.program m o k q' ∨
        ((m = 1 ∨ k ≠ 0) ∧ (ProgReach rf.1.program q q' ∨ ProgReach rf.1.program (keepDual m o k) q'))) := by
  have hJp : (juxtStep banks (bankBase C x wt) ops f₁ rf).1.program = rf.1.program :=
    (juxtStep_eq banks (bankBase C x wt) ops f₁ rf).1 ▸ Record.pushExprs_program _ _
  have hCp : (closeStep i q (juxtStep banks (bankBase C x wt) ops f₁ rf)).1.program = rf.1.program := by
    rw [← hJp]; exact Record.pushExprs_program _ _
  have hN₁ := h₁.2.1
  rcases h₂ with ⟨h1, h0, hc⟩ | ⟨h1, hn⟩
  · have := closeCup_ch banks (bankBase C x wt) ops f₁ i q h₁ hc hA hi hq hP hFC hFR hkd hkw hw hCup
    rw [show secTail m o k = [Item.node (keepDual m o k) true] by simp [secTail, h1, h0]]
    refine (this.monoN (fun a h => h.elim (fun h => .inl h) (fun h => by rw [h]; exact .inr hkdN)) ?_).mono
      (fun q' h => .inl h)
    rw [hCp]; rintro a (h | h); exacts [hN₁ a h, hNk a h]
  · have hj := juxtStep_ch banks (bankBase C x wt) ops f₁ h₁ hn hP hFR hJ1 (by
      intro q' h; exact hJ2 q' h)
    have e : (l₀ ++ [Item.node q false]) ++ (Item.node (keepDual m o k) false :: secTail m o k) =
        l₀ ++ [Item.node q false, Item.node (keepDual m o k) false] ++ secTail m o k := by simp
    rw [e] at hj
    have := closeStep_ch i q (keepDual m o k) (rf := juxtStep banks (bankBase C x wt) ops f₁ rf) hj hA hi
      (by rw [hJp]; exact hq) (by rw [hJp]; exact hP) hFC hFR (by rw [hJp]; exact hql) (by rw [hJp]; exact hkd)
      (by rw [hJp]; exact hkw) (by rw [hJp]; exact hw)
      (by
        intro q' h
        rw [hJp]
        exact hC1 q' (h.elim .inl (fun h => .inr h)))
      (by intro q' h; rw [hJp] at h ⊢; exact hC2 h1 q' h)
    refine this.mono ?_
    rintro q' ((h | h) | h)
    · exact .inl h
    · exact .inr (.inl h)
    · rw [hJp] at h; exact .inr (.inr ⟨h1, h⟩)

variable (hC : EntranceClassWires C) (hP0 : ProgramOfLeaves (entranceBase C x wt K banks).program)
  (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)

/-! ## The nodes of a dart -/

theorem dartTail_node {d : IDart x} (hd : icol x d = false) {a : ℕ} {b : Bool}
    (h : Item.node a b ∈ dartTail x d) : DartNode x d a := by
  have hk : sectorIndex x d < halfDegree x (dartSite x d) := ef_sectorIndex_lt x d hd
  obtain ⟨t, b', ht, he⟩ := tail_idx hk h
  simp only [Item.node.injEq] at he
  exact ⟨t, tailIdx_sec hk ht, he.1⟩

theorem dartNode_keep {d : IDart x} (hd : icol x d = false) : DartNode x d (dartKeep x d) := by
  have hk : sectorIndex x d < halfDegree x (dartSite x d) := ef_sectorIndex_lt x d hd
  obtain ⟨j, hj, he⟩ := secIdx_keep hk (siteOffset x (dartSite x d))
  exact ⟨j, hj, he⟩

theorem dartNode_keepDual {d : IDart x} (hd : icol x d = false) : DartNode x d (dartKeepDual x d) := by
  have hk : sectorIndex x d < halfDegree x (dartSite x d) := ef_sectorIndex_lt x d hd
  obtain ⟨j, hj, he⟩ := secIdx_keepDual hk (siteOffset x (dartSite x d))
  exact ⟨j, hj, he⟩

theorem dartSeal_other {d d' : IDart x} (hd : icol x d = false) (hd' : icol x d' = false) (hne : d' ≠ d)
    {q a : ℕ} (hs : DartSeal x d q) (ha : DartNode x d' a) :
    ¬ ProgReach (entranceBase C x wt K banks).program a q :=
  fun hr => hne (dartSeal_reach C x wt K banks hd hd' hs ha hr)

theorem dartSeal_tail {d : IDart x} (hd : icol x d = false) {q : ℕ} (hs : DartSeal x d q) :
    ∀ a b, Item.node a b ∈ dartTail x d → ¬ ProgReach (entranceBase C x wt K banks).program a q :=
  seal_tail C x wt banks (dartSite x d) (ef_sectorIndex_lt x d hd) hs

include hC hP0 hFC hFR

theorem dartStep_ch (d : Fin (board D x).dartCount) (hd : icol x d = false) (r : Record)
    (hr : r.program = (entranceBase C x wt K banks).program) (hp : PreF Cat K L (dartStep C x wt ops B banks d r).1) :
    SecCh Cat K L (dartStep C x wt ops B banks d r).1 (dartStep C x wt ops B banks d r).2.node
      (halfDegree x (dartSite x d)) (siteOffset x (dartSite x d)) (sectorIndex x d) :=
  sectorStep_ch (Cat := Cat) (K := K) (L := L) C x wt ops B banks hC hP0 hFC hFR (dartSite x d) (sectorIndex x d)
    (ef_sectorIndex_lt x d hd) r hr hp

/-- **A pair of sectors at two distinct darts.** -/
theorem pairStep_ch (dR dL : Fin (board D x).dartCount) (hR : icol x dR = false) (hL : icol x dL = false)
    (hne : dR ≠ dL) (r : Record) (hr : r.program = (entranceBase C x wt K banks).program)
    (hp : PreF Cat K L (pairStep C x wt ops B banks dR dL r).1) :
    ChIs Cat K L (pairStep C x wt ops B banks dR dL r).1 (pairStep C x wt ops B banks dR dL r).2.node
      (dartTail x dR ++ dartTail x dL) (fun a => DartNode x dR a ∨ DartNode x dL a)
      (fun q => DartSeal x dR q ∨ DartSeal x dL q) := by
  have hlen : (entranceAt C x wt).program.length ≤ r.program.length := by rw [hr]; simp [entranceBase]
  set ws := (entranceBase C x wt K banks).program
  obtain ⟨wR, wRd, ltR, ltRd⟩ := word_dartKeep C x wt (banks := banks) hC dR hR hr
  obtain ⟨wL, wLd, ltL, ltLd⟩ := word_dartKeep C x wt (banks := banks) hC dL hL hr
  have hkR : sectorIndex x dR < halfDegree x (dartSite x dR) := ef_sectorIndex_lt x dR hR
  have hkL : sectorIndex x dL < halfDegree x (dartSite x dL) := ef_sectorIndex_lt x dL hL
  set e0 := boxStep banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r
  set e := rotStep ops (dartKeepDual x dR) 1 e0
  set sR := dartStep C x wt ops B banks dR e.1
  set c₁ := closeStep 1 (dartKeep x dR) (juxtStep banks (bankBase C x wt) ops e.2 sR)
  set r₁ := rotStep ops (dartKeepDual x dL) 1 c₁
  set sL := dartStep C x wt ops B banks dL r₁.1
  have he0 := boxStep_ok K banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r
  have he := rotStep_ok K ops (dartKeepDual x dR) 1 (⟨Extends.refl _, he0.1.2⟩ : StepOK e0.1 e0)
  have hsR := (dartStep_val C x wt K ops B banks dR e.1).1
  have hj₁ := juxtStep_ok K banks (bankBase C x wt) ops e.2 (⟨Extends.refl _, hsR.2⟩ : StepOK sR.1 sR)
    (lt_of_lt_of_le he.1.2 hsR.1.length_le)
  have hc₁ := closeStep_ok K 1 (dartKeep x dR)
    (⟨Extends.refl _, hj₁.1.2⟩ : StepOK _ (juxtStep banks (bankBase C x wt) ops e.2 sR))
  have hr₁ := rotStep_ok K ops (dartKeepDual x dL) 1 (⟨Extends.refl _, hc₁.1.2⟩ : StepOK c₁.1 c₁)
  have hsL := (dartStep_val C x wt K ops B banks dL r₁.1).1
  have hj₂ := juxtStep_ok K banks (bankBase C x wt) ops r₁.2 (⟨Extends.refl _, hsL.2⟩ : StepOK sL.1 sL)
    (lt_of_lt_of_le hr₁.1.2 hsL.1.length_le)
  have hc₂ := closeStep_ok K (dartItems x dR).length (dartKeep x dL)
    (⟨Extends.refl _, hj₂.1.2⟩ : StepOK _ (juxtStep banks (bankBase C x wt) ops r₁.2 sL))
  have hfin : (pairStep C x wt ops B banks dR dL r) =
      closeStep (dartItems x dR).length (dartKeep x dL) (juxtStep banks (bankBase C x wt) ops r₁.2 sL) := rfl
  rw [hfin] at hp ⊢
  have hpj₂ := hp.of_extends hc₂.1.1
  have hpsL := hpj₂.of_extends hj₂.1.1
  have hpr₁ := hpsL.of_extends hsL.1
  have hpc₁ := hpr₁.of_extends hr₁.1.1
  have hpj₁ := hpc₁.of_extends hc₁.1.1
  have hpsR := hpj₁.of_extends hj₁.1.1
  have hpe := hpsR.of_extends hsR.1
  have hpe0 := hpe.of_extends he.1.1
  have pe0 : e0.1.program = r.program := he0.1.1.program
  have pe : e.1.program = r.program := he.1.1.program.trans pe0
  have psR : sR.1.program = r.program := hsR.1.program.trans pe
  have pc₁ : c₁.1.program = r.program := hc₁.1.1.program.trans (hj₁.1.1.program.trans psR)
  have pr₁ : r₁.1.program = r.program := hr₁.1.1.program.trans pc₁
  have psL : sL.1.program = r.program := hsL.1.program.trans pr₁
  have hNw : ∀ d, icol x d = false → ∀ a, DartNode x d a → a < ws.length := by
    intro d hd a ha
    have := dartNode_lt C x wt hd ha
    simp [ws, entranceBase]; omega
  set NE : ℕ → Prop := fun a => a = dartKeep x dR ∨ a = dartKeep x dL
  -- the box of the edge, rotated
  have h0 := boxStep_chC (Cat := Cat) (K := K) (L := L) banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox
    [dartKeep x dR, dartKeep x dL] r (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [wR]; rfl
      · rw [wL]; rfl) hpe0 (N := NE) (by rintro a (rfl | rfl) <;> omega) (by
        intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl) (fun _ => False)
  have h1 := rotStep_ch ops (dartKeepDual x dR) h0 hpe.1 (by rw [pe0, hr]; exact hP0) hFR (fun _ h => h.elim)
  -- the sector of the right shore, closed
  have h2 := dartStep_ch (Cat := Cat) (K := K) (L := L) C x wt ops B banks hC hP0 hFC hFR dR hR e.1
    (by rw [pe]; exact hr) hpsR
  have hNR : ∀ a, DartNode x dR a → a < ws.length := hNw dR hR
  have hNL : ∀ a, DartNode x dL a → a < ws.length := hNw dL hL
  have keepR := dartNode_keep x hR
  have keepL := dartNode_keep x hL
  have h3 := closeSector_ch C x wt ops banks (l₀ := [Item.node (dartKeep x dL) false]) e.2 1
    (by simpa using h1.ext hsR.1) h2 hpc₁.1 rfl (by rw [psR, hr]; exact hNR _ keepR)
    (by rw [psR, hr]; exact hP0) hFC hFR (by rw [psR, hr]; exact baseGetD_keepNode C x wt banks _ hkR)
    (by rw [psR, hr]; exact baseGetD_keepDual C x wt banks _ hkR)
    (by rw [psR]; unfold dartKeep dartKeepDual at *; rw [wR, wRd]; rfl)
    (by rw [psR]; simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word]
        unfold dartKeep dartKeepDual at *; rw [wR, wRd]; rfl)
    (by rw [psR, hr]; exact hNR) (dartNode_keepDual x hR)
    (fun _ (h : False) => h.elim)
    (by
      intro q' hq' a ha
      rw [psR, hr] at hq' ⊢
      have hs := secS_seal C x wt banks _ hkR hq'
      rcases ha with rfl | rfl
      · exact (secS_keep C x wt banks _ hkR hq').1
      · exact dartSeal_other C x wt banks hR hL (Ne.symm hne) hs keepL)
    (by
      intro q' hq'
      rw [psR, hr] at hq' ⊢
      rcases hq' with h | hq'
      · exact h.elim
      have hs := secS_seal C x wt banks _ hkR hq'
      refine ⟨fun a c ha => ?_, (secS_keep C x wt banks _ hkR hq').1⟩
      rcases List.mem_append.mp ha with ha | ha
      · simp only [List.mem_singleton, Item.node.injEq] at ha
        rw [ha.1]; exact dartSeal_other C x wt banks hR hL (Ne.symm hne) hs keepL
      · exact dartSeal_tail C x wt banks hR hs a c ha)
    (by
      intro h1' q' hq' a c ha
      rw [psR, hr] at hq' ⊢
      have hs := keep_seal C x wt banks _ hkR h1' hq'
      rcases List.mem_append.mp ha with ha | ha
      · simp only [List.mem_singleton, Item.node.injEq] at ha
        rw [ha.1]; exact dartSeal_other C x wt banks hR hL (Ne.symm hne) hs keepL
      · exact dartSeal_tail C x wt banks hR hs a c ha)
    (fun _ (h : False) => h.elim)
  -- the sealed nodes of the right sector
  have hSR : ∀ q', (False ∨ SecS sR.1.program (halfDegree x (dartSite x dR)) (siteOffset x (dartSite x dR))
      (sectorIndex x dR) q' ∨ ((halfDegree x (dartSite x dR) = 1 ∨ sectorIndex x dR ≠ 0) ∧
        (ProgReach sR.1.program (dartKeep x dR) q' ∨ ProgReach sR.1.program (dartKeepDual x dR) q'))) →
      DartSeal x dR q' := by
    rintro q' (h | h | ⟨h1', h⟩)
    · exact h.elim
    · rw [psR, hr] at h; exact secS_seal C x wt banks _ hkR h
    · rw [psR, hr] at h; exact keep_seal C x wt banks _ hkR h1' h
  have h3' := h3.mono hSR
  -- rotated
  have h4 := rotStep_ch ops (dartKeepDual x dL) h3' hpr₁.1 (by rw [pc₁, hr]; exact hP0) hFR (by
    intro q' hs a c ha
    rw [pc₁, hr]
    rcases List.mem_cons.mp ha with ha | ha
    · simp only [Item.node.injEq] at ha
      rw [ha.1]; exact dartSeal_other C x wt banks hR hL (Ne.symm hne) hs keepL
    · exact dartSeal_tail C x wt banks hR hs a c ha)
  -- the sector of the left shore, closed
  have h5 := dartStep_ch (Cat := Cat) (K := K) (L := L) C x wt ops B banks hC hP0 hFC hFR dL hL r₁.1
    (by rw [pr₁]; exact hr) hpsL
  have h6 := closeSector_ch C x wt ops banks (l₀ := dartTail x dR) r₁.2 (dartItems x dR).length
    (h4.ext hsL.1) h5 hp.1 (length_dartTail x dR hR).symm (by rw [psL, hr]; exact hNL _ keepL)
    (by rw [psL, hr]; exact hP0) hFC hFR (by rw [psL, hr]; exact baseGetD_keepNode C x wt banks _ hkL)
    (by rw [psL, hr]; exact baseGetD_keepDual C x wt banks _ hkL)
    (by rw [psL]; unfold dartKeep dartKeepDual at *; rw [wL, wLd]; rfl)
    (by rw [psL]; simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word]
        unfold dartKeep dartKeepDual at *; rw [wL, wLd]; rfl)
    (by rw [psL, hr]; exact hNL) (dartNode_keepDual x hL)
    (by
      intro q' hs a ha
      rw [psL, hr]
      exact dartSeal_other C x wt banks hR hL (Ne.symm hne) hs ha)
    (by
      intro q' hq' a ha
      rw [psL, hr] at hq' ⊢
      have hs := secS_seal C x wt banks _ hkL hq'
      rcases ha with (rfl | rfl) | ha
      · exact dartSeal_other C x wt banks hL hR hne hs keepR
      · exact (secS_keep C x wt banks _ hkL hq').1
      · exact dartSeal_other C x wt banks hL hR hne hs ha)
    (by
      intro q' hq'
      rw [psL, hr] at hq' ⊢
      rcases hq' with hs | hq'
      · refine ⟨fun a c ha => ?_, dartSeal_other C x wt banks hR hL (Ne.symm hne) hs keepL⟩
        rcases List.mem_append.mp ha with ha | ha
        · exact dartSeal_tail C x wt banks hR hs a c ha
        · exact dartSeal_other C x wt banks hR hL (Ne.symm hne) hs (dartTail_node x hL ha)
      · have hs := secS_seal C x wt banks _ hkL hq'
        refine ⟨fun a c ha => ?_, (secS_keep C x wt banks _ hkL hq').1⟩
        rcases List.mem_append.mp ha with ha | ha
        · exact dartSeal_other C x wt banks hL hR hne hs (dartTail_node x hR ha)
        · exact dartSeal_tail C x wt banks hL hs a c ha)
    (by
      intro h1' q' hq' a c ha
      rw [psL, hr] at hq' ⊢
      have hs := keep_seal C x wt banks _ hkL h1' hq'
      rcases List.mem_append.mp ha with ha | ha
      · exact dartSeal_other C x wt banks hL hR hne hs (dartTail_node x hR ha)
      · exact dartSeal_tail C x wt banks hL hs a c ha)
    (by
      intro q' hs
      rw [psL, hr]
      exact ⟨dartSeal_tail C x wt banks hR hs, dartSeal_other C x wt banks hR hL (Ne.symm hne) hs keepL,
        dartSeal_other C x wt banks hR hL (Ne.symm hne) hs (dartNode_keepDual x hL)⟩)
  refine (h6.monoN (N' := fun a => DartNode x dR a ∨ DartNode x dL a) ?_ ?_).mono ?_
  · rintro a ((((rfl | rfl)) | h) | h)
    · exact .inl keepR
    · exact .inr keepL
    · exact .inl h
    · exact .inr h
  · have pfin : (closeStep (dartItems x dR).length (dartKeep x dL)
        (juxtStep banks (bankBase C x wt) ops r₁.2 sL)).1.program = r.program :=
      hc₂.1.1.program.trans (hj₂.1.1.program.trans psL)
    rw [pfin, hr]
    rintro a (h | h)
    exacts [hNR a h, hNL a h]
  · rintro q' (h | h | ⟨h1', h⟩)
    · exact .inl h
    · rw [psL, hr] at h; exact .inr (secS_seal C x wt banks _ hkL h)
    · rw [psL, hr] at h; exact .inr (keep_seal C x wt banks _ hkL h1' h)

end Instance

end SymPlGH.Paper.Section14Record
