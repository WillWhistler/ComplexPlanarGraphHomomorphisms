module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedStringPorts

/-!
# The runs of the shaded doubled leaf: the ports of the box face against the output list (Lemma
14.39(d))

The box face of `Record.slUncupped` reads `Cr`: for the leaf at `x` the near sides of `I` (the items of its trees of
the right side, the near sides of the crossings of its trees of the left side) and then the far sides of the
crossings of all trees of the left side, the last first; for the leaf at `y` the items of the trees of the left side
and then the far side of the crossing `2b` by the string of `I`. The output list `C_fine` is the contour of `I`
followed by the dual of the contour of the trees of the left side (leaf at `x`), or the other way round (leaf at `y`).
The strings written for the trees of the left side (`leftNodes`) and for `I` (`stringNode`) carry the occurrences of
every node of the program before the move to the entries of their contours (`portEq_stretchNear`,
`portEq_stretchFar`, `portEq_pushAll`), so the ports of `Cr` and of `C_fine` carry those occurrences to each other,
with as many letters (`Record.slCr_portEq`, `Record.slCr_pLen`).

A node written by the move that occurs in the content `X` occurs at an item of the closed tree of the leaf: for the
leaf at `x` in the string of `I`, so it was written before the strings of the trees of the left side; for the leaf
at `y` in a string of a tree of the left side, so it was written after the string of `I`. The nodes of `Cr` are those
of the trees of the stretch and the other written strings, which have no occurrence of such a node
(`Record.slCr_partA`). This discharges the port facts of the regrouped box (`Record.slUncupped_regroup_runLink'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The strings of the trees of the left side -/

theorem leftNodes_append_rg : ∀ (ws : WordProgram) (A B : List (Bool × RTree)),
    leftNodes ws (A ++ B) = ((leftNodes ws A).1 ++ (leftNodes (leftNodes ws A).2 B).1,
      (leftNodes (leftNodes ws A).2 B).2)
  | ws, [], B => by simp [leftNodes]
  | ws, f :: A, B => by
    by_cases h : f.1 = true
    · simp only [List.cons_append, leftNodes, h, ite_true]; exact leftNodes_append_rg ws A B
    · simp only [List.cons_append, leftNodes, h, Bool.false_eq_true, ↓reduceIte]
      rw [leftNodes_append_rg]

theorem leftNodes_backward_rg : ∀ (fs : List (Bool × RTree)) (ws₀ : WordProgram), Backward ws₀ →
    (∀ f ∈ fs, ∀ x ∈ f.2.contour, x.1 < ws₀.length) → Backward (leftNodes ws₀ fs).2
  | [], _, h, _ => by simpa [leftNodes] using h
  | f :: fs, ws₀, h, hlt => by
    have hlt' : ∀ g ∈ fs, ∀ x ∈ g.2.contour, x.1 < ws₀.length := fun g hg => hlt g (List.mem_cons_of_mem _ hg)
    by_cases h1 : f.1 = true
    · simp only [leftNodes, h1, ite_true]; exact leftNodes_backward_rg fs ws₀ h hlt'
    · simp only [leftNodes, h1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨⟨m, hm⟩, hB₁, -, -, -⟩ := pushAll_spec h f.2.contour (hlt f List.mem_cons_self)
      exact leftNodes_backward_rg fs _ hB₁ fun g hg x hx => by
        have := hlt' g hg x hx
        show x.1 < (pushAll ws₀ f.2.contour).2.length
        rw [hm]; simp; omega

theorem leftNodes_lt_rg : ∀ (fs : List (Bool × RTree)) (ws₀ : WordProgram), Backward ws₀ →
    (∀ f ∈ fs, ∀ x ∈ f.2.contour, x.1 < ws₀.length) → ∀ p, some p ∈ (leftNodes ws₀ fs).1 →
    p < (leftNodes ws₀ fs).2.length
  | [], _, _, _, p, hp => by simp [leftNodes] at hp
  | f :: fs, ws₀, h, hlt, p, hp => by
    have hlt' : ∀ g ∈ fs, ∀ x ∈ g.2.contour, x.1 < ws₀.length := fun g hg => hlt g (List.mem_cons_of_mem _ hg)
    by_cases h1 : f.1 = true
    · simp only [leftNodes, h1, ite_true] at hp ⊢; exact leftNodes_lt_rg fs ws₀ h hlt' p hp
    · simp only [leftNodes, h1, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      obtain ⟨⟨m, hm⟩, hB₁, hacc, -, -⟩ := pushAll_spec h f.2.contour (hlt f List.mem_cons_self)
      have hlt'' : ∀ g ∈ fs, ∀ x ∈ g.2.contour, x.1 < (pushAll ws₀ f.2.contour).2.length := fun g hg x hx => by
        have := hlt' g hg x hx; rw [hm]; simp; omega
      obtain ⟨m₂, hm₂⟩ := leftNodes_prefix (pushAll ws₀ f.2.contour).2 fs
      rcases List.mem_cons.mp hp with hp | hp
      · have := hacc p hp.symm
        show p < (leftNodes (pushAll ws₀ f.2.contour).2 fs).2.length
        rw [hm₂]; simp; omega
      · exact leftNodes_lt_rg fs _ hB₁ hlt'' p hp

theorem sbStretchCross_append_rg : ∀ (A B : List (Bool × RTree)) (ks : List ℕ) (ns : List (Option ℕ)),
    sbStretchCross (A ++ B) ks ns = sbStretchCross A ks ns ++
      sbStretchCross B (ks.drop (A.filter fun f => !f.1).length) (ns.drop (A.filter fun f => !f.1).length)
  | [], B, ks, ns => by simp [sbStretchCross]
  | f :: A, B, ks, ns => by
    rw [List.cons_append, sbStretchCross.eq_2 ks ns f (A ++ B), sbStretchCross.eq_2 ks ns f A]
    by_cases h : f.1
    · simp only [h, ↓reduceIte, List.filter_cons, Bool.not_true, Bool.false_eq_true, sbStretchCross_append_rg A B ks ns]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.filter_cons, Bool.not_false, List.length_cons]
      have e1 : ks.drop ((A.filter fun f => !f.1).length + 1) = ks.tail.drop (A.filter fun f => !f.1).length := by
        cases ks <;> simp
      have e2 : ns.drop ((A.filter fun f => !f.1).length + 1) = ns.tail.drop (A.filter fun f => !f.1).length := by
        cases ns <;> simp
      rw [e1, e2]
      cases ns.headD none with
      | none => exact sbStretchCross_append_rg A B ks.tail ns.tail
      | some p => simp only [sbStretchCross_append_rg A B ks.tail ns.tail, List.cons_append]

theorem map_dualList_rg (ws : WordProgram) (l : List (ℕ × Bool)) :
    (dualList l).map (fun x => (Cat.flatAddr ws x.1, x.2)) = dualPorts (l.map fun x => (Cat.flatAddr ws x.1, x.2)) := by
  simp [dualList, dualPorts, List.map_reverse, List.map_map, Function.comp_def]

namespace Record

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

/-! ## The ports of `Cr` and of `C_fine` -/

section Cr

variable (hBr : Backward r.program) (hBR : Backward R.program) (hF : Cat.FlatCat)
  (hRext : ∃ more, R.program = (r.sbParts d).sL.2 ++ more)
  (hStr : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ x ∈ f.2.contour, x.1 < r.program.length)
  (hx : r.graph.slSide d = false →
    (∀ f ∈ (r.sbParts d).I, f.1 = true →
      f.2.ritems.map (fun it => Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d it)) =
        f.2.contour.map fun x => (Cat.flatAddr R.program x.1, x.2)) ∧
    ∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈
        sbStretchCross ((r.sbParts d).J ++ (r.sbParts d).I) (r.sbLeftKeys d) (r.sbParts d).sL.1 →
      Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d ⟨k, some false, p⟩) =
        (Cat.flatAddr R.program p, false) ∧
      Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d ⟨k, some true, p⟩) =
        (Cat.flatAddr R.program p, true))
  (hy : r.graph.slSide d = true →
    (∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = false →
      f.2.ritems.map (fun it => Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d it)) =
        f.2.contour.map fun x => (Cat.flatAddr R.program x.1, x.2)) ∧
    ∀ p, (r.sbParts d).sI.1 = some p → Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program
      (r.slRl d ⟨2 * r.sbKeyBound, some true, p⟩) = (Cat.flatAddr R.program p, true))

include hBr hBR hF hRext hStr hx hy in
/-- **The ports of `Cr` and of `C_fine`** have as many letters and carry the occurrences of a node of the program
before the move to each other (see the head of the file). -/
theorem slCr_ports :
    Cat.pLen R.program ((r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program)) =
      Cat.pLen R.program ((r.slCfine d).map fun x => (Cat.flatAddr R.program x.1, x.2)) ∧
    ∀ q < r.program.length, PortEq Cat R.program (Cat.flatAddr R.program q)
      ((r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program))
      ((r.slCfine d).map fun x => (Cat.flatAddr R.program x.1, x.2)) := by
  set pt : RItem → ℕ × Bool := fun it => Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d it)
    with hpt
  set cp : ℕ × Bool → ℕ × Bool := fun x => (Cat.flatAddr R.program x.1, x.2) with hcp
  set I := (r.sbParts d).I with hI
  set J := (r.sbParts d).J with hJ
  have hsI : (r.sbParts d).sI = pushAll r.program (stretchContour I) := rfl
  have hsL : (r.sbParts d).sL = leftNodes (r.sbParts d).sI.2 (J ++ I) := rfl
  have hcI : ∀ x ∈ stretchContour I, x.1 < r.program.length := by
    intro x hx; obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact hStr f (List.mem_append_right _ hf) x hx
  obtain ⟨⟨mI, hmI⟩, hBsI, haccI, -, -⟩ := pushAll_spec hBr (stretchContour I) hcI
  have hlenI : r.program.length ≤ (r.sbParts d).sI.2.length := by rw [hsI, hmI]; simp
  have hBsI' : Backward (r.sbParts d).sI.2 := by rw [hsI]; exact hBsI
  have hltJI : ∀ f ∈ J ++ I, ∀ x ∈ f.2.contour, x.1 < (r.sbParts d).sI.2.length :=
    fun f hf x hx => lt_of_lt_of_le (hStr f hf x hx) hlenI
  obtain ⟨moreR, hmoreR⟩ := hRext
  rw [hsL] at hmoreR
  have hkl : ((J ++ I).filter fun f => !f.1).length ≤ (r.sbLeftKeys d).length := by
    simp only [sbLeftKeys, List.length_map, List.length_range]
    rw [hsL, (leftNodes_length _ _).2]
  have hcF : (r.slCfine d).map cp = (if r.graph.slSide d then
      (stretchContour (((r.slParts d).J ++ (r.slParts d).I).filter fun f => !f.1)).map cp ++
        dualPorts ((stretchContour (r.slParts d).I).map cp)
      else (stretchContour (r.slParts d).I).map cp ++
        dualPorts ((stretchContour (((r.slParts d).J ++ (r.slParts d).I).filter fun f => !f.1)).map cp)) := by
    unfold slCfine
    split <;> simp only [List.map_append, hcp, map_dualList_rg]
  have hCr : (r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program) =
      (if r.graph.slSide d then r.sbLeftItems d ++ r.sbSide2b d true else r.slNearI d ++ r.slFarL d).map pt := by
    unfold slBoxCr; rw [List.map_map]; rfl
  rw [hcF, hCr]
  have eP : (r.slParts d).I = I := rfl
  have eQ : (r.slParts d).J = J := rfl
  rw [eP, eQ]
  cases hs : r.graph.slSide d with
  | false =>
    obtain ⟨hRI, hLK⟩ := hx hs
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_append]
    -- the near sides of `I`
    set wJ := (leftNodes (r.sbParts d).sI.2 J).2 with hwJ
    have hsplit := leftNodes_append_rg (r.sbParts d).sI.2 J I
    have hLJ : (leftNodes (r.sbParts d).sI.2 J).1.length = r.slLeftJ d := (leftNodes_length _ _).2
    have hnear : r.slNearI d = sbStretchNear I ((r.sbLeftKeys d).drop (r.slLeftJ d)) (leftNodes wJ I).1 := by
      unfold slNearI
      rw [hsL, hsplit, ← hLJ, List.drop_left]
    have hBwJ : Backward wJ := leftNodes_backward_rg J _ hBsI' fun f hf => hltJI f (List.mem_append_left _ hf)
    obtain ⟨mJ, hmJ⟩ := leftNodes_prefix (r.sbParts d).sI.2 J
    have hlenJ : (r.sbParts d).sI.2.length ≤ wJ.length := by rw [hwJ, hmJ]; simp
    have hltI : ∀ f ∈ I, ∀ x ∈ f.2.contour, x.1 < wJ.length :=
      fun f hf x hx => lt_of_lt_of_le (hltJI f (List.mem_append_right _ hf) x hx) hlenJ
    have hextI : ∃ more, R.program = (leftNodes wJ I).2 ++ more := ⟨moreR, by rw [hmoreR, hsplit]⟩
    have hklI : (I.filter fun f => !f.1).length ≤ ((r.sbLeftKeys d).drop (r.slLeftJ d)).length := by
      have hkl' := hkl
      simp only [List.filter_append, List.length_append] at hkl'
      rw [List.length_drop, show r.slLeftJ d = (J.filter fun f => !f.1).length from rfl]
      omega
    have hNI : ∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈
        sbStretchCross I ((r.sbLeftKeys d).drop (r.slLeftJ d)) (leftNodes wJ I).1 →
        pt ⟨k, some false, p⟩ = (Cat.flatAddr R.program p, false) := fun k p hk => by
      refine (hLK k p ?_).1
      rw [hsL, sbStretchCross_append_rg, hsplit]
      refine List.mem_append_right _ ?_
      dsimp only
      have e : List.drop (J.filter fun f => !f.1).length ((leftNodes (r.sbParts d).sI.2 J).1 ++ (leftNodes wJ I).1) =
          (leftNodes wJ I).1 := by
        rw [show (J.filter fun f => !f.1).length = (leftNodes (r.sbParts d).sI.2 J).1.length from hLJ.symm,
          List.drop_left]
      rw [e]
      exact hk
    have hFK : ∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈
        sbStretchCross (J ++ I) (r.sbLeftKeys d) (leftNodes (r.sbParts d).sI.2 (J ++ I)).1 →
        pt ⟨k, some true, p⟩ = (Cat.flatAddr R.program p, true) := fun k p hk => (hLK k p (by rw [hsL]; exact hk)).2
    have hfar : r.slFarL d = sbStretchFar (J ++ I) (r.sbLeftKeys d) (leftNodes (r.sbParts d).sI.2 (J ++ I)).1 := by
      unfold slFarL; rw [hsL]
    rw [hnear, hfar]
    refine ⟨?_, fun q hq => ?_⟩
    · rw [pLen_append, pLen_append, pLen_dualPorts,
        pLen_stretchNear hF hBR pt I _ wJ hBwJ hltI hextI hklI hRI hNI,
        pLen_stretchFar hF hBR pt (J ++ I) _ (r.sbParts d).sI.2 hBsI' hltJI ⟨moreR, hmoreR⟩ hkl hFK]
    · exact (portEq_stretchNear hF hBR pt I _ wJ hBwJ hltI hextI hklI hRI hNI q (by omega)).append
        (portEq_stretchFar hF hBR pt (J ++ I) _ (r.sbParts d).sI.2 hBsI' hltJI ⟨moreR, hmoreR⟩ hkl hFK q (by omega))
  | true =>
    obtain ⟨hLI, h2b⟩ := hy hs
    simp only [↓reduceIte, List.map_append]
    have hleft : (r.sbLeftItems d).map pt = (stretchContour ((J ++ I).filter fun f => !f.1)).map cp := by
      unfold sbLeftItems stretchContour
      rw [List.map_flatMap, List.map_flatMap]
      refine List.flatMap_congr fun f hf => ?_
      obtain ⟨hf1, hf2⟩ := List.mem_filter.mp hf
      exact hLI f hf1 (by simpa using hf2)
    rw [hleft]
    have hextR : ∃ more, R.program = (pushAll r.program (stretchContour I)).2 ++ more := by
      obtain ⟨m, hm⟩ := leftNodes_prefix (r.sbParts d).sI.2 (J ++ I)
      exact ⟨m ++ moreR, by rw [hmoreR, hm, ← hsI, List.append_assoc]⟩
    unfold sbSide2b
    rw [← hsI] at hextR
    cases hP : (r.sbParts d).sI.1 with
    | none =>
      have h0 : stretchContour I = [] := pushAll_none (ws₀ := r.program) (by rw [← hsI]; exact hP)
      rw [h0]
      exact ⟨rfl, fun q _ => PortEq.refl _ _⟩
    | some p =>
      simp only [List.map_cons, List.map_nil]
      have h2b' : pt ⟨2 * r.sbKeyBound, some true, p⟩ = (Cat.flatAddr R.program p, true) := h2b p hP
      rw [h2b']
      have hP' : (pushAll r.program (stretchContour I)).1 = some p := by rw [← hsI]; exact hP
      rw [hsI] at hextR
      refine ⟨?_, fun q hq => ?_⟩
      · rw [pLen_append, pLen_append, pLen_dualPorts, pLen_one]
        congr 1
        have h := plen_pushAll hF hBR hBr (stretchContour I) hcI hextR hP'
        rw [plen_eq Cat R.program] at h ⊢
        exact h
      · have h := (portEq_pushAll hF hBR hBr (stretchContour I) hcI hextR hP' hq).dual
        have e2 : dualPorts [(Cat.flatAddr R.program p, false)] = [(Cat.flatAddr R.program p, true)] := by
          simp [dualPorts]
        rw [e2] at h
        exact (PortEq.refl _ _).append h

include hStr in
theorem slCfine_lt : ∀ x ∈ r.slCfine d, x.1 < r.program.length := by
  have hc : ∀ fs, (∀ f ∈ fs, f ∈ (r.sbParts d).J ++ (r.sbParts d).I) → ∀ x ∈ stretchContour fs, x.1 < r.program.length := by
    intro fs hfs x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact hStr f (hfs f hf) x hx
  have hF' : ∀ f ∈ ((r.sbParts d).J ++ (r.sbParts d).I).filter (fun f => !f.1),
      f ∈ (r.sbParts d).J ++ (r.sbParts d).I := fun f hf => (List.mem_filter.mp hf).1
  have hI' : ∀ f ∈ (r.sbParts d).I, f ∈ (r.sbParts d).J ++ (r.sbParts d).I := fun f hf => List.mem_append_right _ hf
  intro x hx
  unfold slCfine at hx
  split at hx <;> simp only [List.mem_append, dualList, List.mem_map, List.mem_reverse] at hx
  · rcases hx with hx | ⟨y, hy, rfl⟩
    · exact hc _ hF' x hx
    · exact hc _ hI' y hy
  · rcases hx with hx | ⟨y, hy, rfl⟩
    · exact hc _ hI' x hx
    · exact hc _ hF' y hy

include hBr hBR hF hRext hStr hx hy in
/-- **A node written by the move that occurs in the content of the box does not occur at `Cr`** (see the head of the
file). -/
theorem slCr_partA {n₁ : ℕ} (hn₁ : n₁ ≤ R.program.length)
    (hXocc : ∀ q, q < n₁ →
      (∃ B, OccAt (Cat.plusProgram R.program) (Record.tagF Cat K (r.slUncupped ops scale R d N) r.faces.length)
        (Cat.flatAddr R.program q) B) →
      ∃ it ∈ (r.slTu₀ d).ritems, ∃ b, portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q)
        (Cat.flatAddr R.program it.node, b) ≠ [])
    (hTu : ∀ it ∈ (r.slTu₀ d).ritems, it.node < r.program.length ∨
      (r.graph.slSide d = false ∧ (r.sbParts d).sI.1 = some it.node) ∨
      (r.graph.slSide d = true ∧ some it.node ∈ (r.sbParts d).sL.1)) :
    ∀ q, r.program.length ≤ q → q < n₁ →
      (∃ B, OccAt (Cat.plusProgram R.program) (Record.tagF Cat K (r.slUncupped ops scale R d N) r.faces.length)
        (Cat.flatAddr R.program q) B) →
      ∀ w ∈ (r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program),
        portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) w = [] := by
  intro q hqa hq₁ hXq
  have hq : q < R.program.length := by omega
  set pt : RItem → ℕ × Bool := fun it => Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d it)
    with hpt
  set I := (r.sbParts d).I with hI
  set J := (r.sbParts d).J with hJ
  have hsI : (r.sbParts d).sI = pushAll r.program (stretchContour I) := rfl
  have hsL : (r.sbParts d).sL = leftNodes (r.sbParts d).sI.2 (J ++ I) := rfl
  have hcI : ∀ x ∈ stretchContour I, x.1 < r.program.length := by
    intro x hx; obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact hStr f (List.mem_append_right _ hf) x hx
  obtain ⟨⟨mI, hmI⟩, hBsI, haccI, -, -⟩ := pushAll_spec hBr (stretchContour I) hcI
  have hlenI : r.program.length ≤ (r.sbParts d).sI.2.length := by rw [hsI, hmI]; simp
  have hBsI' : Backward (r.sbParts d).sI.2 := by rw [hsI]; exact hBsI
  have hltJI : ∀ f ∈ J ++ I, ∀ x ∈ f.2.contour, x.1 < (r.sbParts d).sI.2.length :=
    fun f hf x hx => lt_of_lt_of_le (hStr f hf x hx) hlenI
  obtain ⟨moreR, hmoreR⟩ := hRext
  have hsLR : (r.sbParts d).sL.2.length ≤ R.program.length := by rw [hmoreR]; simp
  rw [hsL] at hmoreR
  obtain ⟨mL, hmL⟩ := leftNodes_prefix (r.sbParts d).sI.2 (J ++ I)
  have hsIR : (r.sbParts d).sI.2.length ≤ R.program.length := by rw [hmoreR, hmL]; simp
  have hkl : ((J ++ I).filter fun f => !f.1).length ≤ (r.sbLeftKeys d).length := by
    simp only [sbLeftKeys, List.length_map, List.length_range]
    rw [hsL, (leftNodes_length _ _).2]
  have hCr : (r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program) =
      (if r.graph.slSide d then r.sbLeftItems d ++ r.sbSide2b d true else r.slNearI d ++ r.slFarL d).map pt := by
    unfold slBoxCr; rw [List.map_map]; rfl
  rw [hCr]
  have hlow : ∀ x : ℕ, x < q → x < R.program.length →
      ∀ b, portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) (Cat.flatAddr R.program x, b) = [] :=
    fun x hx hxR b => portOccs_of_lt _ ((hF R.program hBR x hxR q hq).2.2 hx)
  obtain ⟨it, hit, b, hne⟩ := hXocc q hq₁ hXq
  rcases hTu it hit with h0 | ⟨hs, hP⟩ | ⟨hs, hP⟩
  · exact absurd (hlow _ (by omega) (by omega) b) hne
  · -- the leaf at `x`: the node is the string of `I`
    have hPlt : it.node < (r.sbParts d).sI.2.length := by rw [hsI]; exact haccI _ (by rw [← hsI]; exact hP)
    have hqI : q < (r.sbParts d).sI.2.length := by
      by_contra hc
      exact hne (hlow _ (by omega) (by omega) b)
    obtain ⟨hRI, hLK⟩ := hx hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte, List.map_append, List.mem_append]
    set wJ := (leftNodes (r.sbParts d).sI.2 J).2 with hwJ
    have hsplit := leftNodes_append_rg (r.sbParts d).sI.2 J I
    have hLJ : (leftNodes (r.sbParts d).sI.2 J).1.length = r.slLeftJ d := (leftNodes_length _ _).2
    have hnear : r.slNearI d = sbStretchNear I ((r.sbLeftKeys d).drop (r.slLeftJ d)) (leftNodes wJ I).1 := by
      unfold slNearI
      rw [hsL, hsplit, ← hLJ, List.drop_left]
    have hBwJ : Backward wJ := leftNodes_backward_rg J _ hBsI' fun f hf => hltJI f (List.mem_append_left _ hf)
    obtain ⟨mJ, hmJ⟩ := leftNodes_prefix (r.sbParts d).sI.2 J
    have hlenJ : (r.sbParts d).sI.2.length ≤ wJ.length := by rw [hwJ, hmJ]; simp
    have hextI : ∃ more, R.program = (leftNodes wJ I).2 ++ more := ⟨moreR, by rw [hmoreR, hsplit]⟩
    have hklI : (I.filter fun f => !f.1).length ≤ ((r.sbLeftKeys d).drop (r.slLeftJ d)).length := by
      have hkl' := hkl
      simp only [List.filter_append, List.length_append] at hkl'
      rw [List.length_drop, show r.slLeftJ d = (J.filter fun f => !f.1).length from rfl]
      omega
    have hNI : ∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈
        sbStretchCross I ((r.sbLeftKeys d).drop (r.slLeftJ d)) (leftNodes wJ I).1 →
        pt ⟨k, some false, p⟩ = (Cat.flatAddr R.program p, false) := fun k p hk => by
      refine (hLK k p ?_).1
      rw [hsL, sbStretchCross_append_rg, hsplit]
      refine List.mem_append_right _ ?_
      dsimp only
      have e : List.drop (J.filter fun f => !f.1).length ((leftNodes (r.sbParts d).sI.2 J).1 ++ (leftNodes wJ I).1) =
          (leftNodes wJ I).1 := by
        rw [show (J.filter fun f => !f.1).length = (leftNodes (r.sbParts d).sI.2 J).1.length from hLJ.symm,
          List.drop_left]
      rw [e]
      exact hk
    have hFK : ∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈
        sbStretchCross (J ++ I) (r.sbLeftKeys d) (leftNodes (r.sbParts d).sI.2 (J ++ I)).1 →
        pt ⟨k, some true, p⟩ = (Cat.flatAddr R.program p, true) := fun k p hk => (hLK k p (by rw [hsL]; exact hk)).2
    have hfar : r.slFarL d = sbStretchFar (J ++ I) (r.sbLeftKeys d) (leftNodes (r.sbParts d).sI.2 (J ++ I)).1 := by
      unfold slFarL; rw [hsL]
    rw [hnear, hfar]
    rintro w (hw | hw)
    · exact stretchNear_noMid hF hBR pt hqa I _ wJ hBwJ (fun f hf => hStr f (List.mem_append_right _ hf)) hextI hklI
        hRI hNI (by omega) w hw
    · exact stretchFar_noMid hF hBR pt hqa (J ++ I) _ (r.sbParts d).sI.2 hBsI' hStr ⟨moreR, hmoreR⟩ hkl hFK hqI w hw
  · -- the leaf at `y`: the node is a string of a tree of the left side
    have hqI : (r.sbParts d).sI.2.length ≤ q := by
      by_contra hc
      rw [hsL] at hP
      exact hne (leftNodes_noMid hF hBR hqa (J ++ I) _ hBsI' hStr ⟨moreR, hmoreR⟩ (by omega) _ hP b)
    obtain ⟨hLI, h2b⟩ := hy hs
    simp only [hs, ↓reduceIte, List.map_append, List.mem_append]
    have hleft : (r.sbLeftItems d).map pt =
        (stretchContour ((J ++ I).filter fun f => !f.1)).map fun x => (Cat.flatAddr R.program x.1, x.2) := by
      unfold sbLeftItems stretchContour
      rw [List.map_flatMap, List.map_flatMap]
      refine List.flatMap_congr fun f hf => ?_
      obtain ⟨hf1, hf2⟩ := List.mem_filter.mp hf
      exact hLI f hf1 (by simpa using hf2)
    rw [hleft]
    rintro w (hw | hw)
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hw
      obtain ⟨f, hf, hx'⟩ := List.mem_flatMap.mp hx'
      have := hStr f (List.mem_filter.mp hf).1 x hx'
      exact hlow _ (by omega) (by omega) _
    · unfold sbSide2b at hw
      cases hP2 : (r.sbParts d).sI.1 with
      | none => rw [hP2] at hw; simp at hw
      | some p =>
        rw [hP2] at hw
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hw
        subst hw
        have h2b' : pt ⟨2 * r.sbKeyBound, some true, p⟩ = (Cat.flatAddr R.program p, true) := h2b p hP2
        have hplt : p < (r.sbParts d).sI.2.length := by rw [hsI]; exact haccI _ (by rw [← hsI]; exact hP2)
        rw [h2b']
        exact hlow _ (by omega) (by omega) _

end Cr

/-! ## The link -/

/-- **The box regrouped along its output list keeps the runs of the diagram** (see the head of the file), from the
strings written by the move. -/
theorem slUncupped_regroup_runLink' {X : CExpr P.R.signature} {tX : List Item} {K₀ : ℕ}
    (hcs : r.slOutList d ≠ [])
    (hc : (r.slCoarse ops scale d N).2.node < (r.slCoarse ops scale d N).1.exprs.length)
    (hext : (r.slBoxR ops scale d N).1.Extends (r.slUncupped ops scale R d N))
    (hT : (r.slUncupped ops scale R d N).WellTyped K)
    (hX : Record.ExpAt Cat K (r.slUncupped ops scale R d N) (r.slCoarse ops scale d N).2.node X tX)
    (tgtLen : ∀ f < (r.slUncupped ops scale R d N).faces.length,
      (runTgt (Cat.plusProgram (r.slUncupped ops scale R d N).program)
        (Record.tagF Cat K (r.slUncupped ops scale R d N) f) 0).length =
        (Record.readingSlots Cat (r.slUncupped ops scale R d N) f).length)
    (tgtLen' : (runTgt (Cat.plusProgram (r.slUncupped ops scale R d N).program)
      (Record.tagF Cat K (r.slRegrouped ops scale R d N) r.faces.length) 0).length =
      (Record.readingSlots Cat (r.slRegrouped ops scale R d N) r.faces.length).length)
    (hK₀c : ∀ p, (K₀, p) ∉ Record.crossingItems (r.slUncupped ops scale R d N))
    (hK₀r : ∀ p d', (K₀, p, d') ∉ Record.readoutItems (r.slUncupped ops scale R d N))
    (hK₀s : ∀ f < (r.slUncupped ops scale R d N).faces.length,
      ∀ t ∈ Record.readingSlots Cat (r.slUncupped ops scale R d N) f, t.1 ≠ K₀)
    (hBr : Backward r.program) (hB : Backward R.program) (hF : Cat.FlatCat)
    (hRprog : ∃ more, R.program = (r.slBoxR ops scale d N).1.program ++ more)
    (hRext : ∃ more, R.program = (r.sbParts d).sL.2 ++ more)
    (hDlt : ∀ x ∈ r.slOutList d, x.1 < (r.slCoarse ops scale d N).1.program.length)
    (hStr : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ x ∈ f.2.contour, x.1 < r.program.length)
    (hItems : ∀ it ∈ r.slBoxCr d ++ r.slVFar ops R d, it.node < R.program.length ∧
      (((it.key, it.node) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∧ it.sideCode < 2) ∨
        (∃ d', (it.key, it.node, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N) ∧ it.sideCode = 2)))
    (hnode : ∀ κ p₁ p₂, ((κ, p₁) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∨
        ∃ d', (κ, p₁, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N)) →
      ((κ, p₂) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∨
        ∃ d', (κ, p₂, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N)) → p₁ = p₂)
    (hkeyed : ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat (r.slUncupped ops scale R d N) r.faces.length)[j]? = some (κ, c, k) → j = b + k)
    (hlowC : ∀ x ∈ Record.crossingItems (r.slUncupped ops scale R d N),
      x.2 < (r.slCoarse ops scale d N).1.program.length)
    (hlowR : ∀ x ∈ Record.readoutItems (r.slUncupped ops scale R d N),
      x.2.1 < (r.slCoarse ops scale d N).1.program.length)
    (habs : ∀ q, (r.slCoarse ops scale d N).1.program.length ≤ q → q < R.program.length →
      ∀ f < (r.slUncupped ops scale R d N).faces.length, ∀ B, ¬ OccAt (Cat.plusProgram R.program)
        (Record.tagF Cat K (r.slUncupped ops scale R d N) f) (Cat.flatAddr R.program q) B)
    (hVfar : (r.slVFar ops R d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program) =
      (r.slV d).reverse.map fun x => (Cat.flatAddr R.program x.1, !x.2))
    (hx : r.graph.slSide d = false →
      (∀ f ∈ (r.sbParts d).I, f.1 = true →
        f.2.ritems.map (fun it => Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d it)) =
          f.2.contour.map fun x => (Cat.flatAddr R.program x.1, x.2)) ∧
      ∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈
          sbStretchCross ((r.sbParts d).J ++ (r.sbParts d).I) (r.sbLeftKeys d) (r.sbParts d).sL.1 →
        Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d ⟨k, some false, p⟩) =
          (Cat.flatAddr R.program p, false) ∧
        Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d ⟨k, some true, p⟩) =
          (Cat.flatAddr R.program p, true))
    (hy : r.graph.slSide d = true →
      (∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = false →
        f.2.ritems.map (fun it => Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d it)) =
          f.2.contour.map fun x => (Cat.flatAddr R.program x.1, x.2)) ∧
      ∀ p, (r.sbParts d).sI.1 = some p → Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program
        (r.slRl d ⟨2 * r.sbKeyBound, some true, p⟩) = (Cat.flatAddr R.program p, true))
    (hXocc : ∀ q, q < (r.slCoarse ops scale d N).1.program.length →
      (∃ B, OccAt (Cat.plusProgram R.program) (Record.tagF Cat K (r.slUncupped ops scale R d N) r.faces.length)
        (Cat.flatAddr R.program q) B) →
      ∃ it ∈ (r.slTu₀ d).ritems, ∃ b, portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q)
        (Cat.flatAddr R.program it.node, b) ≠ [])
    (hTu : ∀ it ∈ (r.slTu₀ d).ritems, it.node < r.program.length ∨
      (r.graph.slSide d = false ∧ (r.sbParts d).sI.1 = some it.node) ∨
      (r.graph.slSide d = true ∧ some it.node ∈ (r.sbParts d).sL.1)) :
    Record.RunLink Cat K (r.slUncupped ops scale R d N) (r.slRegrouped ops scale R d N) := by
  have hP := slCr_ports ops scale r R d N hBr hB hF hRext hStr hx hy
  have hn₀ : (r.slCoarse ops scale d N).1.program.length ≤ R.program.length := by
    obtain ⟨m, hm⟩ := hRprog
    have := slCoarse_le_slBoxR ops scale r d N hcs
    rw [hm]; simp; omega
  exact slUncupped_regroup_runLink ops scale r R d N hcs hc hext hT hX hB hF hRprog hDlt hItems hVfar hP.2
    (slCfine_lt r d hStr) hP.1 tgtLen tgtLen' hK₀c hK₀r hK₀s hnode hkeyed hlowC hlowR habs
    (fun q hqa hq hXq => slCr_partA ops scale r R d N hBr hB hF hRext hStr hx hy hn₀ hXocc hTu q hqa hq hXq)

end Record

end SymPlGH.Paper.Section14Record
