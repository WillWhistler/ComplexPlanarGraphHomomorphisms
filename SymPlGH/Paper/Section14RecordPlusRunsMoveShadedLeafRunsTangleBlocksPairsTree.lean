module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksPairsBox

/-!
# Occurrences at paired places of the target of the expansion of a detached tree are chained (Lemma 14.40, (R3))

The letters **clean of a set of bad letters** (`CleanAt`) are those on no run with an end and on no run through a bad
letter; they form a set kept by the joins. In a tangle whose target is read by runs of leaves and whose joins carry the
occurrences on its clean letters, two occurrences standing with their first letters at paired places of the target are
chained (`pair_of_clean`), when the bad letters are letters `TA k` of places `k` where a property `Good` fails, each
`TA k` lies on the run of the target place `k` and of the letters `TA k'` of its partner (or on a run with an end when
it has none), and at paired places of first letters of occurrences of the target ports the property holds. (Lemma 14.22.)

For the expansion of a detached tree, the letters `TA k` are the letters of the target of the map of the tree, `Good`
says that the occurrences of the ports of the map and of the duals of the items cross (`LiftCrossOK`), and the
crossing at paired first letters is `pairLift_mapTree`: two occurrences of a node standing with their first letters at
paired places of the target of the expansion of a detached tree are chained (`pair_detachedAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

variable (Cat ws) in
/-- **A letter clean of the bad letters `Bad`**: on no run with an end, and on no run through a bad letter. -/
def CleanAt (e : CExpr P.R.signature) (o : ℕ) (Bad : ℕ × ℕ → Prop) (z : ℕ × ℕ) : Prop :=
  NoEnd Cat ws e o z ∧ ∀ y, LinkedAt (Cat.plusProgram ws) e o z y → ¬ Bad y

theorem sClosed_cleanAt (e : CExpr P.R.signature) (o : ℕ) (Bad : ℕ × ℕ → Prop) :
    SClosed Cat ws e o (CleanAt Cat ws e o Bad) := by
  intro x y φ hj
  have hxy : LinkedAt (Cat.plusProgram ws) e o x y := Relation.EqvGen.rel _ _ ⟨φ, hj⟩
  constructor
  · rintro ⟨hx, hc⟩
    exact ⟨(sClosed_noEnd e o x y φ hj).mp hx, fun z hz => hc z (hxy.trans _ _ _ hz)⟩
  · rintro ⟨hy, hc⟩
    exact ⟨(sClosed_noEnd e o x y φ hj).mpr hy, fun z hz => hc z ((Relation.EqvGen.symm _ _ hxy).trans _ _ _ hz)⟩

theorem endFree_cleanAt (e : CExpr P.R.signature) (o : ℕ) (Bad : ℕ × ℕ → Prop) :
    EndFree Cat ws e o (CleanAt Cat ws e o Bad) := fun x z hl hz h => h.1 ⟨z, hz, hl⟩

/-- **The place of the first letter of an occurrence standing at a target read by runs of leaves.** -/
theorem hasFirst_of_tgtRuns {e : CExpr P.R.signature} {C : List (ℕ × Bool)} {Q : ℕ} (hR : TgtRunsAt Cat ws e C)
    (hQ : 0 < Cat.qLen ws Q) {TB : OccBlock} (hB : OccAtO Cat ws e 0 Q TB) {j : ℕ}
    (hx : (tgtL (Cat.plusProgram ws) e 0)[j]? = some (blockLetter (Cat.plusProgram ws) Q TB 0)) :
    HasFirst Cat ws Q C j := by
  obtain ⟨Rs, ht, hp, hl⟩ := hR
  have h := sideTied_runLeafs (Cat := Cat) (ws := ws) (c := e) (o := 0) (Q := Q) Rs hl
  rw [← ht, hp] at h
  obtain ⟨L, w, R, kd, hW, hkd, hj, -⟩ := h.1 TB 0 j hB hQ hx
  exact ⟨L, w, R, kd, hW, hkd, hj.symm⟩

/-- **Two occurrences at paired places of the target, with the clean letters carried** (see the head of the file). -/
theorem pair_of_clean {e : CExpr P.R.signature} {C : List (ℕ × Bool)} {Q m : ℕ} {π : TPt → TPt}
    {part : ℕ → Option ℕ} {TA : ℕ → ℕ × ℕ} {Good : ℕ → Prop} (hQ : 0 < Cat.qLen ws Q)
    (hT : Tangle (Cat.plusProgram ws) e 0 π) (hlen : (runTgt (Cat.plusProgram ws) e 0).length = m)
    (hpart : ∀ k, k < m → (match part k with
      | some k' => π (.t k) = .t k'
      | none => ∃ x, π (.t k) = .e x))
    (hR : TgtRunsAt Cat ws e C)
    (hG : GoodOn Cat ws e 0 Q (CleanAt Cat ws e 0 fun y => ∃ k, k < m ∧ ¬ Good k ∧ y = TA k))
    (hst : ∀ k, k < m → LinkedAt (Cat.plusProgram ws) e 0 (TA k) ((tgtL (Cat.plusProgram ws) e 0).getD k (0, 0)))
    (hmate : ∀ k k', k < m → part k = some k' → LinkedAt (Cat.plusProgram ws) e 0 (TA k) (TA k'))
    (hend : ∀ k, k < m → part k = none → ∃ x ∈ endsAt e 0, LinkedAt (Cat.plusProgram ws) e 0 (TA k) x)
    (hb : ∀ k k', k < m → part k = some k' → k' < m)
    (hlift : ∀ k k', k < m → part k = some k' → HasFirst Cat ws Q C k → HasFirst Cat ws Q C k' → Good k ∧ Good k')
    {TB TB' : OccBlock} (hB : OccAtO Cat ws e 0 Q TB) (hB' : OccAtO Cat ws e 0 Q TB') {j j' : ℕ} (hj : j < m)
    (hp : part j = some j')
    (hx : (tgtL (Cat.plusProgram ws) e 0)[j]? = some (blockLetter (Cat.plusProgram ws) Q TB 0))
    (hx' : (tgtL (Cat.plusProgram ws) e 0)[j']? = some (blockLetter (Cat.plusProgram ws) Q TB' 0)) :
    ChainX Cat ws e 0 Q TB TB' := by
  set Bad : ℕ × ℕ → Prop := fun y => ∃ k, k < m ∧ ¬ Good k ∧ y = TA k with hBad
  have hπ : π (.t j) = .t j' := by have := hpart j hj; rw [hp] at this; exact this
  have hjv : j < (runTgt (Cat.plusProgram ws) e 0).length := by rw [hlen]; exact hj
  have hj'm : j' < m := hb j j' hj hp
  have hzj : TPt.letter (Cat.plusProgram ws) e 0 (.t j) = blockLetter (Cat.plusProgram ws) Q TB 0 := by
    simp only [TPt.letter, List.getD_eq_getElem?_getD, hx, Option.getD_some]
  by_cases hz : CleanAt Cat ws e 0 Bad (blockLetter (Cat.plusProgram ws) Q TB 0)
  · have hl := hT.link (.t j) hjv
    rw [hπ, hzj] at hl
    obtain ⟨B'', hB'', hx'', hc⟩ := (hG.linked (sClosed_cleanAt e 0 Bad) hl hz).1 TB 0 hB hQ rfl
    have hj'l : j' < (tgtL (Cat.plusProgram ws) e 0).length := by rw [length_tgtL, hlen]; exact hj'm
    have hx''' : (tgtL (Cat.plusProgram ws) e 0)[j']? = some (blockLetter (Cat.plusProgram ws) Q B'' 0) := by
      rw [List.getElem?_eq_getElem hj'l, hx'']
      simp only [TPt.letter, List.getD_eq_getElem _ _ hj'l]
    have e' : B'' = TB' := tgt_block_unique hR hQ hB'' hB' hx''' hx'
    subst e'
    exact hc
  · exfalso
    have hne := noEnd_tgt (Cat := Cat) (ws := ws) hT hjv hπ
    rw [hzj] at hne
    have : ¬ ∀ y, LinkedAt (Cat.plusProgram ws) e 0 (blockLetter (Cat.plusProgram ws) Q TB 0) y → ¬ Bad y :=
      fun h => hz ⟨hne, h⟩
    push_neg at this
    obtain ⟨y, hly, k, hk, hgood, rfl⟩ := this
    cases hpk : part k with
    | none =>
      obtain ⟨x, hxe, hlx⟩ := hend k hk hpk
      exact hne ⟨x, hxe, hly.trans _ _ _ hlx⟩
    | some k' =>
      have hk'm := hb k k' hk hpk
      have hkv : k < (runTgt (Cat.plusProgram ws) e 0).length := by rw [hlen]; exact hk
      have hk'v : k' < (runTgt (Cat.plusProgram ws) e 0).length := by rw [hlen]; exact hk'm
      have l1 : LinkedAt (Cat.plusProgram ws) e 0 (TPt.letter (Cat.plusProgram ws) e 0 (.t j))
          (TPt.letter (Cat.plusProgram ws) e 0 (.t k)) := by
        rw [hzj]; exact hly.trans _ _ _ (hst k hk)
      have l2 : LinkedAt (Cat.plusProgram ws) e 0 (TPt.letter (Cat.plusProgram ws) e 0 (.t j))
          (TPt.letter (Cat.plusProgram ws) e 0 (.t k')) := by
        rw [hzj]; exact hly.trans _ _ _ ((hmate k k' hk hpk).trans _ _ _ (hst k' hk'm))
      have c1 := hT.exact (b := .t j) (b' := .t k) hjv hkv l1
      have c2 := hT.exact (b := .t j) (b' := .t k') hjv hk'v l2
      rw [hπ] at c1 c2
      have hkk : k' ≠ k := by
        intro h
        have := hpart k hk; rw [hpk, h] at this
        exact hT.ne (.t k) hkv this
      have hf := hasFirst_of_tgtRuns hR hQ hB hx
      have hf' := hasFirst_of_tgtRuns hR hQ hB' hx'
      have hgk : Good k := by
        rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> simp only [TPt.t.injEq] at h1 h2
        · exact absurd (h1.trans h2.symm).symm hkk
        · subst h1 h2; exact (hlift k k' hk hpk hf hf').1
        · subst h1 h2; exact (hlift k k' hk hpk hf' hf).1
        · exact absurd (h1.trans h2.symm).symm hkk
      exact hgood hgk

/-! ## The runs through the expansion of a detached tree -/

section Runs

variable {W : WordProgram}

theorem linked_zip' {f g : CExpr P.R.signature} {o k : ℕ} (hk : k < (tgtL W f o).length)
    (hk' : k < (srcLs W g (o + leafCount f)).length) :
    LinkedAt W (.comp f g) o ((tgtL W f o).getD k (0, 0)) ((srcLs W g (o + leafCount f)).getD k (0, 0)) := by
  have hk1 : k < (runTgt W f o).length := by rw [← length_tgtL]; exact hk
  have hk2 : k < (runSrc W g (o + leafCount f)).length := by rw [← length_srcLs]; exact hk'
  have e1 : (tgtL W f o).getD k (0, 0) = ((runTgt W f o)[k]).1 := by
    simp [tgtL, List.getD_eq_getElem?_getD, hk1]
  have e2 : (srcLs W g (o + leafCount f)).getD k (0, 0) = ((runSrc W g (o + leafCount f))[k]).1 := by
    simp [srcLs, List.getD_eq_getElem?_getD, hk2]
  rw [e1, e2]
  exact linkedAt_zip (List.getElem?_eq_getElem hk1) (List.getElem?_eq_getElem hk2)

theorem linked_src_tgt {e : CExpr P.R.signature} {o : ℕ} {π : TPt → TPt} (hT : Tangle W e o π) {k k' : ℕ}
    (hk : k < (runSrc W e o).length) (h : π (.s k) = .t k') :
    LinkedAt W e o ((srcLs W e o).getD k (0, 0)) ((tgtL W e o).getD k' (0, 0)) := by
  have := hT.link (.s k) hk
  rw [h] at this
  exact this

theorem linked_tgt_tgt {e : CExpr P.R.signature} {o : ℕ} {π : TPt → TPt} (hT : Tangle W e o π) {k k' : ℕ}
    (hk : k < (runTgt W e o).length) (h : π (.t k) = .t k') :
    LinkedAt W e o ((tgtL W e o).getD k (0, 0)) ((tgtL W e o).getD k' (0, 0)) := by
  have := hT.link (.t k) hk
  rw [h] at this
  exact this

theorem getD_shift_right {l₁ l₂ : List (ℕ × ℕ)} {n k : ℕ} (hn : l₁.length = n) :
    (l₁ ++ l₂).getD (n + k) (0, 0) = l₂.getD k (0, 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  congr 2; omega

theorem getD_shift_zero {l₁ l₂ : List (ℕ × ℕ)} {k : ℕ} (hn : l₁.length = 0) :
    (l₁ ++ l₂).getD k (0, 0) = l₂.getD k (0, 0) := by
  rw [List.length_eq_zero_iff] at hn; subst hn; rfl

theorem getD_shift_left {l₁ l₂ : List (ℕ × ℕ)} {k : ℕ} (hk : k < l₁.length) :
    (l₁ ++ l₂).getD k (0, 0) = l₁.getD k (0, 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

end Runs

section Detached

variable {incl one tm two : CExpr P.R.signature} {s : Bool} {Y : List (ℕ × Bool)} {o m : ℕ}
  {part : ℕ → Option ℕ}

/-- The letter of the target of the map of a tree at a place, in the expansion of the detached tree. -/
abbrev detTA (Cat : PlusCatalogue P) (ws : WordProgram) (incl one tm : CExpr P.R.signature) (s : Bool) (o k : ℕ) :
    ℕ × ℕ :=
  (tgtL (Cat.plusProgram ws) (.tensor (.identity (Cat.colourPort ws s true))
    (.tensor (.comp one tm) (.identity (Cat.colourPort ws s false)))) (o + leafCount incl)).getD (1 + k) (0, 0)

variable (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters) (hY : ∀ w ∈ Y, w.1 < Cat.n1 ws)
  (hm : portsLenT (Cat.plusProgram ws) Y = m)
  (htm : ∀ o', MapSpec Cat ws tm o' m part)
  (htwoS : ∀ o', (srcLs (Cat.plusProgram ws) two o').length = 2)
  (htwoT : ∀ o', (tgtL (Cat.plusProgram ws) two o').length = 0)
include hcol hY hm htm htwoS htwoT

/-- **The letter of the target of the map at a place lies on the run of that place of the target.** -/
theorem detShape_straight {k : ℕ} (hk : k < m) :
    LinkedAt (Cat.plusProgram ws)
      (detShapeE incl one tm two (Cat.crossLeft ws s false Y) (Cat.idPorts ws Y) (Cat.colourPort ws s true)
        (Cat.colourPort ws s false)) o (detTA Cat ws incl one tm s o k)
      ((tgtL (Cat.plusProgram ws) (detShapeE incl one tm two (Cat.crossLeft ws s false Y) (Cat.idPorts ws Y)
        (Cat.colourPort ws s true) (Cat.colourPort ws s false)) o).getD k (0, 0)) := by
  set cT := Cat.colourPort ws s true
  set cF := Cat.colourPort ws s false
  have hcT : (portWordAt (Cat.plusProgram ws) cT).length = 1 := colourPort_length (hcol true)
  have hcF : (portWordAt (Cat.plusProgram ws) cF).length = 1 := colourPort_length (hcol false)
  set L2e : CExpr P.R.signature := .tensor (.identity cT) (.tensor (.comp one tm) (.identity cF)) with hL2e
  set cl := Cat.crossLeft ws s false Y
  set idY := Cat.idPorts ws Y
  set L3e : CExpr P.R.signature := .tensor (.identity cT) cl with hL3e
  set L4e : CExpr P.R.signature := .tensor two idY with hL4e
  set oL := o + leafCount incl
  set oM := oL + leafCount L2e
  set oN := oM + leafCount L3e
  obtain ⟨πc, hTc, hsc, htc, -, -, hπc⟩ := tangle_crossLeft (Cat := Cat) (ws := ws) (hcol false) Y
    (oM + leafCount (CExpr.identity (S := P.R.signature) cT)) hY
  obtain ⟨πi, hTi, hsi, hti, -, hπi⟩ := tangle_idPorts (Cat := Cat) (ws := ws) (oN + leafCount two) Y
  rw [hm] at hsc htc hsi hti hπc hπi
  have hpcT : Cat.pLen ws [cT] = 1 := by simp [PlusCatalogue.pLen, PlusCatalogue.plen, hcT]
  have hidT : ∀ o', (tgtL (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) cT) o').length = 1 := fun o' => by
    rw [length_tgtL_zero_offset, length_tgtL_identity'', hpcT]
  have hidS : ∀ o', (srcLs (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) cT) o').length = 1 := fun o' => by
    rw [length_srcLs_zero_offset, srcLs_identity', length_lts]
    simpa [PlusCatalogue.pLen] using hpcT
  -- through the crossing of the colour
  have a1 : LinkedAt (Cat.plusProgram ws) (.comp L3e L4e) oM
      ((srcLs (Cat.plusProgram ws) L3e oM).getD (1 + k) (0, 0)) ((tgtL (Cat.plusProgram ws) L3e oM).getD (1 + (k + 1)) (0, 0)) := by
    rw [hL3e, srcLs_tensor, tgtL_tensor, getD_shift_right (hidS _), getD_shift_right (hidT _)]
    exact LinkedAt.comp_left (LinkedAt.tensor_right (linked_src_tgt hTc (by omega) (hπc k hk)))
  -- between the third and fourth layers
  have a2 : LinkedAt (Cat.plusProgram ws) (.comp L3e L4e) oM
      ((tgtL (Cat.plusProgram ws) L3e oM).getD (2 + k) (0, 0)) ((srcLs (Cat.plusProgram ws) L4e oN).getD (2 + k) (0, 0)) := by
    refine linked_zip' ?_ ?_
    · rw [hL3e, tgtL_tensor, List.length_append, hidT, length_tgtL, htc]; omega
    · rw [hL4e, srcLs_tensor, List.length_append, htwoS, length_srcLs, hsi]; omega
  -- through the identity on the ports
  have a3 : LinkedAt (Cat.plusProgram ws) (.comp L3e L4e) oM
      ((srcLs (Cat.plusProgram ws) L4e oN).getD (2 + k) (0, 0)) ((tgtL (Cat.plusProgram ws) L4e oN).getD k (0, 0)) := by
    rw [hL4e, srcLs_tensor, tgtL_tensor, getD_shift_right (htwoS _), getD_shift_zero (htwoT _)]
    exact LinkedAt.comp_right (LinkedAt.tensor_right (linked_src_tgt hTi (by omega) (hπi k hk)))
  -- between the second and third layers
  have a0 : LinkedAt (Cat.plusProgram ws) (.comp L2e (.comp L3e L4e)) oL
      ((tgtL (Cat.plusProgram ws) L2e oL).getD (1 + k) (0, 0))
      ((srcLs (Cat.plusProgram ws) (.comp L3e L4e) oM).getD (1 + k) (0, 0)) := by
    refine linked_zip' ?_ ?_
    · rw [hL2e, tgtL_tensor, tgtL_tensor, List.length_append, List.length_append, hidT, tgtL_comp, length_tgtL]
      obtain ⟨π, -, -, hlen, -⟩ := htm (oL + leafCount (CExpr.identity (S := P.R.signature) cT) + leafCount one)
      rw [hlen]; omega
    · show 1 + k < (srcLs (Cat.plusProgram ws) L3e oM).length
      rw [hL3e, srcLs_tensor, List.length_append, hidS, length_srcLs, hsc]; omega
  have e2k : (tgtL (Cat.plusProgram ws) L3e oM).getD (1 + (k + 1)) (0, 0) =
      (tgtL (Cat.plusProgram ws) L3e oM).getD (2 + k) (0, 0) := by congr 1; omega
  have hsrc : (srcLs (Cat.plusProgram ws) (.comp L3e L4e) oM) = srcLs (Cat.plusProgram ws) L3e oM := rfl
  rw [hsrc] at a0
  rw [e2k] at a1
  have hU := LinkedAt.comp_right (f := L2e) (a1.trans _ _ _ (a2.trans _ _ _ a3))
  exact LinkedAt.comp_right (f := incl) (a0.trans _ _ _ hU)

omit hY hm htwoS htwoT in
/-- The letter of the target of the map at a place is that of the map itself. -/
theorem detTA_eq {k : ℕ} (hk : k < m) :
    detTA Cat ws incl one tm s o k = (tgtL (Cat.plusProgram ws) tm (o + leafCount incl + leafCount (CExpr.identity (S := P.R.signature) (Cat.colourPort ws s true)) + leafCount one)).getD k (0, 0) := by
  have hcT : (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).length = 1 := colourPort_length (hcol true)
  have hidT : (tgtL (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) (Cat.colourPort ws s true))
      (o + leafCount incl)).length = 1 := by
    rw [length_tgtL_zero_offset, length_tgtL_identity'']; simp [PlusCatalogue.pLen, PlusCatalogue.plen, hcT]
  obtain ⟨π, -, -, hlen, -⟩ := htm (o + leafCount incl + leafCount (CExpr.identity (S := P.R.signature) (Cat.colourPort ws s true)) + leafCount one)
  unfold detTA
  rw [tgtL_tensor, getD_shift_right hidT, tgtL_tensor, getD_shift_left (by rw [tgtL_comp, length_tgtL, hlen]; exact hk),
    tgtL_comp]

omit hcol hY hm htm htwoS htwoT in
theorem detShape_lift_tm {a b : ℕ × ℕ}
    (h : LinkedAt (Cat.plusProgram ws) tm (o + leafCount incl + leafCount (CExpr.identity (S := P.R.signature) (Cat.colourPort ws s true)) + leafCount one) a b) :
    LinkedAt (Cat.plusProgram ws)
      (detShapeE incl one tm two (Cat.crossLeft ws s false Y) (Cat.idPorts ws Y) (Cat.colourPort ws s true)
        (Cat.colourPort ws s false)) o a b :=
  LinkedAt.comp_right (LinkedAt.comp_left (LinkedAt.tensor_right (LinkedAt.tensor_left (LinkedAt.comp_right h))))

omit hcol hY hm htm htwoS htwoT in
theorem detShape_ends_tm {x : ℕ × ℕ} (h : x ∈ endsAt tm (o + leafCount incl + leafCount (CExpr.identity (S := P.R.signature) (Cat.colourPort ws s true)) + leafCount one)) :
    x ∈ endsAt (detShapeE incl one tm two (Cat.crossLeft ws s false Y) (Cat.idPorts ws Y)
      (Cat.colourPort ws s true) (Cat.colourPort ws s false)) o := by
  unfold detShapeE
  simp only [endsAt_comp, endsAt_tensor, List.mem_append]
  exact .inr (.inl (.inr (.inl (.inr h))))

omit hY hm htwoS htwoT in
/-- **The letters of the target of the map at two paired places lie on one run.** -/
theorem detShape_mate {k k' : ℕ} (hk : k < m) (hp : part k = some k') :
    LinkedAt (Cat.plusProgram ws)
      (detShapeE incl one tm two (Cat.crossLeft ws s false Y) (Cat.idPorts ws Y) (Cat.colourPort ws s true)
        (Cat.colourPort ws s false)) o (detTA Cat ws incl one tm s o k) (detTA Cat ws incl one tm s o k') := by
  obtain ⟨π, hT, -, hlen, -, hpp⟩ := htm (o + leafCount incl + leafCount (CExpr.identity (S := P.R.signature) (Cat.colourPort ws s true)) + leafCount one)
  have h := hpp k hk
  rw [hp] at h
  have hk' : k' < m := by
    have := hT.valid (.t k) (by show k < _; rw [hlen]; exact hk)
    rw [h] at this; rw [← hlen]; exact this
  rw [detTA_eq hcol htm hk, detTA_eq hcol htm hk']
  exact detShape_lift_tm (linked_tgt_tgt hT (by rw [hlen]; exact hk) h)

omit hY hm htwoS htwoT in
/-- **The letter of the target of the map at an unpaired place lies on a run with an end.** -/
theorem detShape_end {k : ℕ} (hk : k < m) (hp : part k = none) :
    ∃ x ∈ endsAt (detShapeE incl one tm two (Cat.crossLeft ws s false Y) (Cat.idPorts ws Y)
      (Cat.colourPort ws s true) (Cat.colourPort ws s false)) o,
      LinkedAt (Cat.plusProgram ws)
        (detShapeE incl one tm two (Cat.crossLeft ws s false Y) (Cat.idPorts ws Y) (Cat.colourPort ws s true)
          (Cat.colourPort ws s false)) o (detTA Cat ws incl one tm s o k) x := by
  obtain ⟨π, hT, -, hlen, -, hpp⟩ := htm (o + leafCount incl + leafCount (CExpr.identity (S := P.R.signature) (Cat.colourPort ws s true)) + leafCount one)
  have h := hpp k hk
  rw [hp] at h
  obtain ⟨x, hx⟩ := h
  have hkv : (TPt.t k).Valid (Cat.plusProgram ws) tm (o + leafCount incl + leafCount (CExpr.identity (S := P.R.signature) (Cat.colourPort ws s true)) + leafCount one) := by
    show k < _; rw [hlen]; exact hk
  have hv := hT.valid (.t k) hkv
  rw [hx] at hv
  have hl := hT.link (.t k) hkv
  rw [hx] at hl
  refine ⟨x, detShape_ends_tm hv, ?_⟩
  rw [detTA_eq hcol htm hk]
  exact detShape_lift_tm hl

end Detached


/-- **Two occurrences at paired places of the target of an expression around the expansion of a detached tree are
chained** (see the head of the file): the expansion sits at the offset `o` of `e`, with the same target, and the joins
of `e` carry the occurrences on every set of letters outside the runs with ends of `e` which leaves out the letters of
the target of the map at the places where the occurrences of the ports do not cross. -/
theorem pair_detShape_core {e : CExpr P.R.signature} {incl one tm two : CExpr P.R.signature} {s : Bool}
    {Y F : List (ℕ × Bool)} {o m Q : ℕ} {part : ℕ → Option ℕ} {π : TPt → TPt}
    (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters) (hY : ∀ w ∈ Y, w.1 < Cat.n1 ws)
    (hm : portsLenT (Cat.plusProgram ws) Y = m) (hmY : Cat.pLen ws Y = m)
    (htm : ∀ o', MapSpec Cat ws tm o' m part)
    (htwoS : ∀ o', (srcLs (Cat.plusProgram ws) two o').length = 2)
    (htwoT : ∀ o', (tgtL (Cat.plusProgram ws) two o').length = 0)
    (hlift : ∀ a b, LinkedAt (Cat.plusProgram ws) (detShapeE incl one tm two (Cat.crossLeft ws s false Y)
      (Cat.idPorts ws Y) (Cat.colourPort ws s true) (Cat.colourPort ws s false)) o a b →
      LinkedAt (Cat.plusProgram ws) e 0 a b)
    (hends : ∀ x ∈ endsAt (detShapeE incl one tm two (Cat.crossLeft ws s false Y)
      (Cat.idPorts ws Y) (Cat.colourPort ws s true) (Cat.colourPort ws s false)) o, x ∈ endsAt e 0)
    (htgt : tgtL (Cat.plusProgram ws) e 0 = tgtL (Cat.plusProgram ws) (detShapeE incl one tm two
      (Cat.crossLeft ws s false Y) (Cat.idPorts ws Y) (Cat.colourPort ws s true) (Cat.colourPort ws s false)) o)
    (hQ : 0 < Cat.qLen ws Q) (hT : Tangle (Cat.plusProgram ws) e 0 π)
    (hlen : (runTgt (Cat.plusProgram ws) e 0).length = m)
    (hpart : ∀ k, k < m → (match part k with
      | some k' => π (.t k) = .t k'
      | none => ∃ x, π (.t k) = .e x))
    (hR : TgtRunsAt Cat ws e Y)
    (hGX : ∀ S : ℕ × ℕ → Prop, EndFree Cat ws e 0 S →
      (∀ k, k < m → ¬ LiftCrossOK Cat ws Q F Y k → ¬ S (detTA Cat ws incl one tm s o k)) → GoodOn Cat ws e 0 Q S)
    (hPL : PairLift Cat ws Q F Y part) (hFm : Cat.pLen ws F = m)
    {TB TB' : OccBlock} (hB : OccAtO Cat ws e 0 Q TB) (hB' : OccAtO Cat ws e 0 Q TB') {j j' : ℕ} (hj : j < m)
    (hp : part j = some j')
    (hx : (tgtL (Cat.plusProgram ws) e 0)[j]? = some (blockLetter (Cat.plusProgram ws) Q TB 0))
    (hx' : (tgtL (Cat.plusProgram ws) e 0)[j']? = some (blockLetter (Cat.plusProgram ws) Q TB' 0)) :
    ChainX Cat ws e 0 Q TB TB' := by
  have hb : ∀ k k', k < m → part k = some k' → k' < m := fun k k' hk h' => by
    obtain ⟨π', hT', -, hlen', -, hpp⟩ := htm 0
    have h := hpp k hk
    rw [h'] at h
    have := hT'.valid (.t k) (by show k < _; rw [hlen']; exact hk)
    rw [h] at this; rw [← hlen']; exact this
  refine pair_of_clean (TA := detTA Cat ws incl one tm s o) (Good := LiftCrossOK Cat ws Q F Y) hQ hT hlen hpart hR
    (hGX _ (endFree_cleanAt e 0 _) fun k hk hbad hS => hS.2 _ (Relation.EqvGen.refl _) ⟨k, hk, hbad, rfl⟩)
    (fun k hk => by
      rw [htgt]
      exact hlift _ _ (detShape_straight hcol hY hm htm htwoS htwoT hk))
    (fun k k' hk h' => hlift _ _ (detShape_mate (Y := Y) (two := two) hcol htm hk h'))
    (fun k hk h' => by
      obtain ⟨x, hx, hl⟩ := detShape_end (Y := Y) (two := two) hcol htm hk h'
      exact ⟨x, hends x hx, hlift _ _ hl⟩)
    hb (fun k k' hk h' hf hf' => hPL k k' (by rw [hFm]; exact hk) h' hf hf') hB hB' hj hp hx hx'

end SymPlGH.Paper.Section14Record
