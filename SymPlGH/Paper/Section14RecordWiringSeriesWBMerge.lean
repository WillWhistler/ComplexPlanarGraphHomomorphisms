module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRunsClose
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergePlusCover
public import SymPlGH.Paper.Section14RecordWiringSeriesWBVisit

/-!
# The merge of the unshaded bigon sends the old occurrences back (Lemma 14.39 (b))

Two faces merged into one by the merged content (`Record.FaceMerge`): an occurrence of an old node in the merged
content comes from an old occurrence (`mergedBack_merge`), an occurrence in another face or at a kept side stands
where it stood, and the closed keys carry no item. So the merge with the dead root closed sends every occurrence of a
node of the program before it back to one of the same letter (`Record.mergeCloseRoot_occBack`), and under the
hypotheses of `WBMergePlusCover` it keeps the occurrences of the old nodes (`WBMergeOcc`,
`wbMergeOcc_mergeCloseRoot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Back

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {r R : Record} {fB fD mF kP kR pP pR n₀ : ℕ} {φ : ℕ → ℕ}
  {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
  {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} {WB WD : List (ℕ × Bool)}

/-- **A side of a key kept by an operation carries the occurrences it carried.** -/
theorem Record.SideAgree.wOcc_side {s s' : Record} {κ : ℕ} (hs : Record.SideAgree s s' κ) {q p c k : ℕ} :
    Record.WOcc Cat K s' q p (.side κ c k) ↔ Record.WOcc Cat K s q p (.side κ c k) := by
  have hl := itemLen_of_program (Cat := Cat) hs.program
  simp only [Record.WOcc, hs.cross, hs.read, hs.dual, hs.program, hl]

/-- **Two faces merged into one send the old occurrences back.** -/
theorem merged_occBack (h : Record.MergeSteps Cat K r R fB fD mF o₁ o₂ o₅ o₃ o₆ kP kR WB WD)
    (ho : Record.MergeOccs Cat K r R fB fD mF o₁ o₂ o₅ o₃ o₆ kP kR pP pR n₀ WB WD)
    {δ : WPos → ℕ × ℕ} {Rel : WPos → WPos → Prop} {G : ℕ → ℕ → ℕ → WPos}
    (hf : Record.FaceMerge Cat K r R fB fD mF φ (mgGone o₃ o₆ kP kR) (mergeBack Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) δ Rel G) :
    ∀ q < n₀, ∀ p x, Record.WOcc Cat K R q p x → ∃ y, Record.WOcc Cat K r q p y := by
  intro q hq p x hx
  have hql : q < r.program.length := lt_of_lt_of_le hq ho.n₀_le
  cases x with
  | content f u =>
    obtain ⟨hf', hu⟩ := hx
    rw [hf.prog] at hu
    by_cases hfm : f = mF
    · subst hfm
      obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff _ _ _ _ _).mp hu
      rw [Cat.word_flatAddr _ _ hql] at hp
      have hp' : p < Record.itemLen Cat r q := hp
      have hn : 0 < Record.itemLen Cat r q := by omega
      obtain ⟨B₀, hB₀, -⟩ := mergedBack_merge h ho φ hq hn hB
      exact ⟨_, wOcc_of_wBlockAt Cat K hql hB₀ hp'⟩
    · rw [hf.tag f hf' hfm] at hu
      exact ⟨.content (φ f) u, hf.face_lt f hf', hu⟩
  | side κ c k =>
    by_cases hg : mgGone o₃ o₆ kP kR κ
    · exfalso
      obtain ⟨-, h1, -⟩ := hx
      obtain ⟨hcr, hrd⟩ := hf.goneNew κ hg
      rcases h1 with ⟨p', hp', -⟩ | ⟨p', d, hp', -⟩
      · exact hcr p' hp'
      · exact hrd p' d hp'
    · exact ⟨.side κ c k, ((hf.kept κ hg).wOcc_side).mp hx⟩

end Back

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The merge with the dead root closed sends the old occurrences back.** -/
theorem Record.mergeCloseRoot_occBack (htr : Cat.TransColour) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hFc : Cat.FlatCat) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) {r₀ : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r₀) (hFs : r₀.FormsSound K Kt) (hsh : MergeContentShape r₀ i vis)
    (ht : MergeTreeShape r₀ i vis) (hSR : StageInv K letters (r₀.mergeCloseRoot ops i vis))
    (hP : PlusInv Cat K r₀ ∧ FaceCover Cat K r₀) :
    Record.OccRow Cat K r₀ (r₀.mergeCloseRoot ops i vis) := by
  have hcov := hP.1.covered
  obtain ⟨o₁, o₂, o₅, o₃, o₆, tB, tD, t₆, hl6, htag, hruns, -, hp6, hT6, hmk, hfresh, hnewch, ⟨Xm, htr6, hXl, hXd⟩,
    hback, ⟨ho₃, hTT, hT5, hsl, hii, hiii⟩, ⟨hlB, hlD, sB, sD, f₁, f₂, f₃, f₅, f₆, hY3, hY6, hnewd⟩, ho₆⟩ :=
    Record.mergeFresh' ops (hWL _) (hOW _) hFc hCat hNew hK hS hFs hcov hsh ht hSR.typed hSR.backward hP.2
  have hext : r₀.Extends (r₀.mergeCloseRoot ops i vis) :=
    (Record.nodeTagged_mergeCloseRoot_close Cat K ops (hWL _) (hOW _) hCat hK hS hFs hcov hsh hSR.typed).1
  set R := r₀.mergeCloseRoot ops i vis with hR
  set r : Record := { r₀ with program := R.program } with hr
  have grow : Record.ProgGrow r₀ r := ⟨hext.program, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r₀ r := ⟨hCat, hNew, hK, hS.growInv, hcov, grow⟩
  set fB := r₀.faceIdx (r₀.graph.mgKz i) with hfB
  set fD := r₀.faceIdx i with hfD
  -- the old contents
  have hmemB : r₀.faces.getD fB ([], [], 0) ∈ r₀.faces := by
    rw [List.getD_eq_getElem _ _ hsh.fB_lt]; exact List.getElem_mem _
  have hmemD : r₀.faces.getD fD ([], [], 0) ∈ r₀.faces := by
    rw [List.getD_eq_getElem _ _ hsh.fD_lt]; exact List.getElem_mem _
  obtain ⟨itsB, hitsB, -⟩ := hS.contentItems _ hmemB
  obtain ⟨itsD, hitsD, -⟩ := hS.contentItems _ hmemD
  have hcB : r₀.contentOf fB < r₀.exprs.length := Record.exprLegs_lt hitsB
  have hcD : r₀.contentOf fD < r₀.exprs.length := Record.exprLegs_lt hitsD
  obtain ⟨hxB, hlgB⟩ := Record.mergeCloseRoot_old_expr ops (hWL _) (hOW _) hCat hNew hK hS hFs hcov hsh hSR.typed hcB
  obtain ⟨hxD, hlgD⟩ := Record.mergeCloseRoot_old_expr ops (hWL _) (hOW _) hCat hNew hK hS hFs hcov hsh hSR.typed hcD
  have hxB' : Record.nodeTagged Cat K R (r₀.contentOf fB) = Record.nodeTagged Cat K r (Record.faceContent r fB) := hxB
  have hxD' : Record.nodeTagged Cat K R (r₀.contentOf fD) = Record.nodeTagged Cat K r (Record.faceContent r fD) := hxD
  rw [hxB', hxD'] at htag hruns hT6 hmk hfresh hnewch htr6 hback hTT hT5 hnewd
  rw [hxB'] at sB
  rw [hxD'] at sD
  set WB := Cat.ports r.program tB with hWB
  set WD := Cat.ports r.program tD with hWD
  have hlBr : r.exprLegs K (Record.faceContent r fB) = some ([], tB) := hlgB.symm.trans hlB
  have hlDr : r.exprLegs K (Record.faceContent r fD) = some ([], tD) := hlgD.symm.trans hlD
  have hlen0 : r₀.program.length ≤ R.program.length := hext.programLength_le
  have hTr : r.WellTyped K := wellTyped_extend ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
    (Record.ProgGrow.extends grow) (fun j h1 h2 => absurd h2 (by show ¬ j < r₀.exprs.length; omega))
  have hcovr : r.Covered Cat K :=
    covered_of_extends hCat hK hS.backward hS.exprsBelow hcov (Record.ProgGrow.extends grow) (fun e he ho => absurd he ho)
  have hr : PlusRunInvW Cat K r := plusRunInvW_extend Cat K E hP.1.runs
  -- the faces
  have hlenF : R.faces.length + 1 = r₀.faces.length := Record.mergeCloseRoot_faces_length ops hsh
  obtain ⟨hmF, hφlt, hφmF, hφinj, hφne, hφonto⟩ := mergeFaceMap_facts (n := R.faces.length) (fB := fB) (fD := fD)
    (by rw [hlenF]; exact hsh.fB_lt) (by rw [hlenF]; exact hsh.fD_lt) hsh.fB_ne
  have hmFe : r₀.mgFaceIdx i = shiftIdx fD fB := rfl
  have hother := fun f (hf : f < R.faces.length) (hff : f ≠ r₀.mgFaceIdx i) =>
    Record.mergeCloseRoot_other_face hdim PL ops M hbl (hWL _) (hOW _) hCat hNew hK hS hFs hcov hsh ht hSR.typed hf hff
  have hφo : ∀ f, f ≠ r₀.mgFaceIdx i → mergeFaceMap fB fD f = skipIdx fD f := by
    intro f hff; unfold mergeFaceMap
    split
    · rename_i h; exact absurd (h.trans hmFe.symm) hff
    · rfl
  -- the two old faces
  have hcrB := E.face_cover hP.2 fB hsh.fB_lt tB hlBr
  have hcrD := E.face_cover hP.2 fD hsh.fD_lt tD hlDr
  have lB : (Record.readingSlots Cat r fB).length =
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0).length := by
    have := hcrB.2.1; rw [List.length_map] at this; omega
  have lD : (Record.readingSlots Cat r fD).length =
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0).length := by
    have := hcrD.2.1; rw [List.length_map] at this; omega
  -- the merged face
  have hfM : r₀.mgFaceIdx i < R.faces.length := hmF
  obtain ⟨hA1, -⟩ := Record.mergeCloseRoot_face_at hK hdim PL ops M hbl hS hFs hsh ht hfM
  have hread : Record.faceReading (R.faces.getD (r₀.mgFaceIdx i) ([], [], 0)) = Xm := by
    rw [List.getD_eq_getElem _ _ hfM]
    by_cases hdead : ∃ ρ, r₀.mgRoot i vis = some ρ ∧ ((r₀.mgTreeX i).dropAt true (r₀.mgKzN i)).leaves = 0
    · obtain ⟨ρ, hρ, hd⟩ := hdead
      obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.mp fun h => (ho₆.mp h) ρ hρ hd
      obtain ⟨ρ', V', hρ', hV', hX⟩ := hXd t' ht'
      rw [hρ] at hρ'
      cases hρ'
      rw [hX]; exact (hA1 rfl).2 ρ V' hρ hd hV'
    · have ho : o₆ = none := ho₆.mpr fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩
      rw [hXl ho]; exact (hA1 rfl).1 fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩
  have hslotsM : Record.readingSlots Cat R (r₀.mgFaceIdx i) = Record.itemSlots Cat r Xm := by
    rw [readingSlots_eq_itemSlots, hread]; rfl
  have hSn : Record.readingSlots Cat R (r₀.mgFaceIdx i) =
      closeOTgt Cat r.program o₆ (Record.mgSlots5 Cat r fB fD o₁ o₂ o₅ o₃) := by
    rw [hslotsM]
    cases h6 : o₆ with
    | none => rw [hXl h6]; exact hsl
    | some t =>
      obtain ⟨ρ, V', hρ, hV, hX⟩ := hXd t h6
      obtain ⟨ρ', V'', hρ', hV', hpl, hpl2⟩ := hiii t h6
      rw [hρ] at hρ'; cases hρ'
      rw [hV] at hV'; cases hV'
      have hroot : rootItems (r₀.mgRoot i vis) = [⟨ρ.1, some false, ρ.2.1⟩] := by rw [hρ]; rfl
      have h5 : Record.mgSlots5 Cat r fB fD o₁ o₂ o₅ o₃ = Record.itemSlots Cat r
          (r₀.mgU i ++ ⟨ρ.1, some false, ρ.2.1⟩ :: ⟨ρ.1, some true, ρ.2.1⟩ :: V') := by
        calc Record.mgSlots5 Cat r fB fD o₁ o₂ o₅ o₃
            = Record.itemSlots Cat r (r₀.mgU i ++ rootItems (r₀.mgRoot i vis) ++ r₀.mgV i vis) := hsl.symm
          _ = _ := by rw [hroot, hV]; simp
      rw [hX]
      show _ = (Record.mgSlots5 Cat r fB fD o₁ o₂ o₅ o₃).take (Cat.pLen r.program t.1) ++
        (Record.mgSlots5 Cat r fB fD o₁ o₂ o₅ o₃).drop (Cat.pLen r.program t.1 + 2 * Cat.plen r.program t.2.1)
      rw [h5]
      exact itemSlots_close r _ _ _ _ hpl hpl2
  -- the regions of the two closings
  have hReg : Record.MergeRegions Cat r fB fD o₁ o₂ o₅ o₃ o₆ (r₀.mgKP i vis) (r₀.mgKR i vis) := by
    refine ⟨fun t h3 => ?_, fun t h6 => ?_⟩
    · obtain ⟨κ, p, X₁, X₂, hs, hTeq, hp1, hp2⟩ := hii t h3
      obtain ⟨κ', p', hκ', he, -⟩ := hsh.far _ hs
      cases he
      have e1 : r₀.mgKP i vis = κ := by unfold Record.mgKP; rw [hκ']; rfl
      rw [e1]
      exact ⟨p, X₁, X₂, Record.mgP_crossing hS hsh hs, hTeq, hp1, hp2⟩
    · obtain ⟨ρ, V', hρ, hV, hp1, hp2⟩ := hiii t h6
      have e1 : r₀.mgKR i vis = ρ.1 := by unfold Record.mgKR; rw [hρ]; rfl
      have hroot : rootItems (r₀.mgRoot i vis) = [⟨ρ.1, some false, ρ.2.1⟩] := by rw [hρ]; rfl
      rw [e1]
      refine ⟨ρ.2.1, r₀.mgU i, V', Record.mgRoot_crossing ht hρ, ?_, hp1, hp2⟩
      calc Record.mgSlots5 Cat r fB fD o₁ o₂ o₅ o₃
          = Record.itemSlots Cat r (r₀.mgU i ++ rootItems (r₀.mgRoot i vis) ++ r₀.mgV i vis) := hsl.symm
        _ = _ := by rw [hroot, hV]; simp
  -- the closed keys
  have hgone := Record.mgGone_iff hsh ht ho₃ ho₆
  have hkept : ∀ κ, ¬ mgGone o₃ o₆ (r₀.mgKP i vis) (r₀.mgKR i vis) κ → Record.SideAgree r R κ := by
    intro κ hg
    have hn := fun h => hg ((hgone κ).mpr h)
    exact Record.mergeCloseRoot_kept hK hdim PL ops M hbl hS hFs hsh ht (fun h => hn (.inl h))
      (fun ρ hρ hd he => hn (.inr ⟨ρ, hρ, hd, he⟩))
  have hgoneNew : ∀ κ, mgGone o₃ o₆ (r₀.mgKP i vis) (r₀.mgKR i vis) κ →
      (∀ p, (κ, p) ∉ Record.crossingItems R) ∧ ∀ p d, (κ, p, d) ∉ Record.readoutItems R := fun κ hg =>
    Record.mergeCloseRoot_gone_items hK hdim PL ops M hbl hS hFs hsh ht ((hgone κ).mp hg)
  obtain ⟨hcP, hcR⟩ := Record.mgGone_crossing hS hsh ht ho₃ ho₆
  have hgoneCr : ∀ κ, mgGone o₃ o₆ (r₀.mgKP i vis) (r₀.mgKR i vis) κ → ∃ p, (κ, p) ∈ Record.crossingItems r := by
    rintro κ (⟨⟨t, h3⟩, rfl⟩ | ⟨⟨t, h6⟩, rfl⟩)
    · exact ⟨_, hcP t h3⟩
    · exact ⟨_, hcR t h6⟩
  -- the steps
  have hMS : Record.MergeSteps Cat K r R fB fD (r₀.mgFaceIdx i) o₁ o₂ o₅ o₃ o₆ (r₀.mgKP i vis) (r₀.mgKR i vis)
      WB WD := by
    refine ⟨rfl, hsh.fB_lt, hsh.fD_lt, hsh.fB_ne, hfM, htag, sB, sD, f₁, f₂, f₃, f₅, f₆, lB, lD, hcrB.1, hcrD.1,
      hSn, hReg, hkept, ?_, ?_⟩
    · rintro fx (rfl | rfl) κ c
      · exact reading_keyed r₀ r _ (reading_keys_nodup K hS hsh.fB_lt) κ c
      · exact reading_keyed r₀ r _ (reading_keys_nodup K hS hsh.fD_lt) κ c
    · rintro fx (rfl | rfl) q hq
      · split
        · exact Record.tgtCover_nodeTagged Cat K (hWL _) (hOW _) hTr hcovr hq _ hlBr
        · rename_i h; exact absurd rfl h
      · split
        · rename_i h; exact absurd h hsh.fB_ne.symm
        · exact Record.tgtCover_nodeTagged Cat K (hWL _) (hOW _) hTr hcovr hq _ hlDr
  -- the new nodes occur in the merged content only
  have hnewB : ∀ q, r₀.program.length ≤ q → q < R.program.length → ∀ B, Record.WBlockAt Cat K R q B →
      ∃ X, B = .content (r₀.mgFaceIdx i) X ∧ OccAt (Cat.plusProgram r.program)
        (Record.nodeTagged Cat K R (Record.faceContent R (r₀.mgFaceIdx i))) (Cat.flatAddr r.program q) X := by
    intro q hq0 hqR B hB
    cases B with
    | content f X =>
      obtain ⟨hf, hX⟩ := hB
      by_cases hff : f = r₀.mgFaceIdx i
      · subst hff; exact ⟨X, rfl, hX⟩
      · obtain ⟨hlt, htg, -⟩ := hother f hf hff
        have hb : Record.WBlockAt Cat K r q (.content (skipIdx fD f) X) := ⟨hlt, by rw [← htg]; exact hX⟩
        exact absurd hb ((E.absent hq0 hqR).2 _)
    | side κ c off rev =>
      by_cases hg : mgGone o₃ o₆ (r₀.mgKP i vis) (r₀.mgKR i vis) κ
      · exfalso
        obtain ⟨g1, g2⟩ := hgoneNew κ hg
        rcases hB.1 with ⟨p, hp, -⟩ | ⟨p, d, hp, -⟩
        · exact g1 p hp
        · exact g2 p d hp
      · exact absurd (((hkept κ hg).wBlockAt q c off rev).mp hB) ((E.absent hq0 hqR).2 _)
  -- the occurrences
  have hpR : r₀.program.length ≤ (r₀.mergeOp i vis ops).program.length := by
    obtain ⟨more, hm⟩ := (mergeOp_extends K ops hS i vis).1
    rw [hm, List.length_append]; omega
  have hp₀lt : ∀ {n : ℕ} {b : Bool} {p p₀ : ℕ}, CloseNode R.program n b p p₀ → p < r₀.program.length →
      p₀ < R.program.length := by
    intro n b p p₀ hcn hp
    rcases hcn with ⟨-, rfl⟩ | ⟨-, -, hd⟩
    · omega
    · exact (List.getElem?_eq_some_iff.mp hd).1
  have hMO : Record.MergeOccs Cat K r R fB fD (r₀.mgFaceIdx i) o₁ o₂ o₅ o₃ o₆ (r₀.mgKP i vis) (r₀.mgKR i vis)
      (r₀.mgPP i vis) (r₀.mgPR i vis) r₀.program.length WB WD := by
    refine ⟨hlen0, fun κ p p' h h' => crossing_node_unique hS.keysNodup h h', fun κ p h => crossing_inv h,
      fun κ p h => lt_of_lt_of_le (Record.ProgGrow.crossNode hS.growInv grow h) hlen0,
      fun κ p p' d h h' => cross_read_disjoint hS.keysNodup h h', hcP, hcR,
      Record.mergeCloseRoot_gone_ne hS hsh ht ho₃ ho₆, ?y3, ?y6, ?hnd, ?fresh, ?track, ?back, ?kept, hTT, hT5,
      ?newAbs⟩
    case y3 =>
      intro t h3 q hq kd
      obtain ⟨it, hs, p₀, ht1, hcn, -⟩ := hY3 t h3
      obtain ⟨κ, p, hκ, rfl, -⟩ := hsh.far it hs
      have e1 : r₀.mgKP i vis = κ := by unfold Record.mgKP; rw [hκ]; rfl
      have e2 : r₀.mgPP i vis = p := by unfold Record.mgPP; rw [hs]; rfl
      obtain ⟨v, hv⟩ := crossing_inv (Record.mgP_crossing hS hsh hs)
      have hiv := itemInv_of_lookup hS.keysNodup hv ⟨κ, some true, p⟩ rfl
      have hpl : p < r₀.program.length := Record.ProgGrow.crossNode hS.growInv grow (Record.mgP_crossing hS hsh hs)
      rw [ht1, e1, e2, (sideDual_near_far (r := r) hv).1]
      have := closeNode_portOccs_iff hFc hSR.backward hcn hq (lt_of_lt_of_le hq hlen0) (hp₀lt hcn hpl) kd
      rw [hiv] at this
      exact this
    case y6 =>
      intro t h6 q hq kd
      obtain ⟨ρ, hρ, p₀, ht1, hcn⟩ := hY6 t h6
      have e1 : r₀.mgKR i vis = ρ.1 := by unfold Record.mgKR; rw [hρ]; rfl
      have e2 : r₀.mgPR i vis = ρ.2.1 := by unfold Record.mgPR; rw [hρ]; rfl
      obtain ⟨v, hv⟩ := crossing_inv (Record.mgRoot_crossing ht hρ)
      have hiv := itemInv_of_lookup hS.keysNodup hv ⟨ρ.1, some true, ρ.2.1⟩ rfl
      have hpl : ρ.2.1 < r₀.program.length := Record.ProgGrow.crossNode hS.growInv grow (Record.mgRoot_crossing ht hρ)
      rw [ht1, e1, e2, (sideDual_near_far (r := r) hv).2]
      have := closeNode_portOccs_iff hFc hSR.backward hcn (lt_of_lt_of_le hq hpR) (lt_of_lt_of_le hq hlen0)
        (hp₀lt hcn hpl) kd
      rw [hiv, Bool.not_not] at this
      exact this
    case hnd =>
      unfold Record.facePairs
      rw [List.map_append, List.map_fst_zip (by rw [List.length_map]; omega),
        List.map_fst_zip (by rw [List.length_map]; omega)]
      refine readings_slots_nodup r₀ r ?_
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨reading_keys_nodup K hS hsh.fB_lt, reading_keys_nodup K hS hsh.fD_lt, ?_⟩
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      exact reading_keys_disjoint K hS hsh.fB_lt hsh.fD_lt hsh.fB_ne hx hy hab
    case fresh =>
      intro q hq hpos
      exact hfresh q hq (by rw [← Record.ProgGrow.itemLen grow hq]; exact hpos)
    case track =>
      have := htr6.slots
      rw [← hp6, ← hslotsM] at this
      exact this
    case back =>
      intro q hq hpos
      have := hback q hq (by rw [← Record.ProgGrow.itemLen grow hq]; exact hpos)
      rw [← hp6] at this
      exact this
    case kept =>
      intro j κ c k hs hg
      rw [readingSlots_eq_itemSlots] at hs
      obtain ⟨it, hit, rfl⟩ := itemSlots_key hs
      obtain ⟨g1, g2⟩ := hgoneNew _ hg
      rcases Record.item_named hSR.itemsOfTrees (mem_allItems_of_faceReading hit) with ⟨p, hp⟩ | ⟨p, d, hp⟩
      · exact g1 p hp
      · exact g2 p d hp
    case newAbs =>
      intro q hq0 hqR hpos B hB
      rw [htag] at hB
      exact hnewd q hq0 hqR hpos B hB
  -- two faces merged into one
  obtain ⟨more, hmore⟩ := hext.program
  obtain ⟨es, hes⟩ := hext.exprs
  have hpr : r.program = r₀.program ++ more := hmore
  have her : r.exprs = r₀.exprs ++ [] := (List.append_nil _).symm
  have hletOld : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → (∃ p x, Record.WOcc Cat K R q p x) →
      q < r₀.program.length := by
    intro q ⟨c, o, hco⟩ ⟨p, x, hx⟩
    by_contra hq0
    have hqR : q < R.program.length := by
      by_contra hn
      rw [List.getD_eq_default _ _ (by show R.program.length ≤ q; omega)] at hco; cases hco
    obtain ⟨hpl, B, hB, -⟩ := block_of_wOcc Cat K hqR hx
    obtain ⟨X, rfl, hX⟩ := hnewB q (by omega) hqR B hB
    have hpos : 0 < Cat.qLen R.program (Cat.flatAddr R.program q) := by
      show 0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length
      rw [← itemLen_eq_qLen hqR]; omega
    obtain ⟨a, ha⟩ := hMO.newAbs q (by omega) hqR hpos X hX
    rw [List.getD_eq_getElem?_getD, show r.program = R.program from rfl, ha] at hco
    cases hco
  have hf := faceMerge_of_parts (φ := mergeFaceMap fB fD) (o₁ := o₁) (o₂ := o₂) (o₅ := o₅) (o₃ := o₃) (o₆ := o₆)
    (kP := r₀.mgKP i vis) (kR := r₀.mgKR i vis) (show R.program = r.program from rfl) hsh.fB_lt hsh.fD_lt hsh.fB_ne
    hfM (fun f hf => by have := hφlt f hf; show _ < r₀.faces.length; omega) hφmF hφinj hφne
    (fun g hg hgD => hφonto g (by show g < R.faces.length + 1; have : g < r₀.faces.length := hg; omega) hgD)
    (fun f hf hff => by rw [hφo f hff]; exact (hother f hf hff).2.1)
    (fun f hf hff => by rw [hφo f hff]; exact (hother f hf hff).2.2)
    hkept hgoneNew
    (fun κ hg p d hrd => by obtain ⟨p', hp'⟩ := hgoneCr κ hg; exact cross_read_disjoint hS.keysNodup hp' hrd)
    (fun f hf j κ c k hg hs => Record.mergeCloseRoot_gone_face (Cat := Cat) hS hsh ht ((hgone κ).mp hg)
      (s := r) rfl hf hs)
    htag hruns hT6 hTT hT5 hmk hSn hReg lB lD hMO.hnd hMO.hcu
    (markers_mgZ6 (Cat := Cat) (ws := r.program) _ _ o₁ o₂ o₅ o₃ o₆)
    (fun fx fx' hfx hfx' e he e' he' hc => by
      have hlt : ∀ g, (g = fB ∨ g = fD) → g < r.faces.length := by
        rintro g (rfl | rfl)
        · exact hsh.fB_lt
        · exact hsh.fD_lt
      exact hr.codes fx fx' e e' he he' (hlt fx hfx) (hlt fx' hfx') hc)
    (mgZ6_marker_letter (fun e he => by rw [marker_port_length htr hcovr _ he]; omega)
      (fun e he => by rw [marker_port_length htr hcovr _ he]; omega))
    (fun f hf e he => by
      have hi := markers_code_lt htr hcovr _ e he
      refine ⟨?_, ?_, ?_⟩
      · rw [markerLeaf_extends hS.backward hS.exprsBelow hmore hes hi,
          markerLeaf_extends hS.backward hS.exprsBelow hpr her hi]
      · rw [markerAux_extends hK hS.backward hS.exprsBelow hmore hes hi,
          markerAux_extends hK hS.backward hS.exprsBelow hpr her hi]
      · rw [runStarts_extends hK hS.backward hS.exprsBelow hmore hes hi,
          runStarts_extends hK hS.backward hS.exprsBelow hpr her hi])
    (fun q hl ho => Record.mergeCloseRoot_shared_old hdim PL ops hrot M hbl (hWL _) (hOW _) hCat hNew hK hS hFs hsh
      ht hSR hcov (hletOld q hl ho))
  refine ⟨?_, fun q hq hsh p x hx => ?_⟩
  · obtain ⟨more, hm⟩ := hext.program
    exact ⟨more, hm.symm⟩
  obtain ⟨y, hy⟩ := merged_occBack hMS hMO hf q hq p x hx
  exact ⟨y, (E.occ hq p y).mp hy⟩

section Spec

variable {Pd : PlusData} (Cat : PlusCatalogue Pd)
  (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)
  (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)

/-- **The merge keeps the occurrences of the old nodes**, under the hypotheses of `WBMergePlusCover`. -/
def WBMergeOcc (VOut : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → E → E → NFTerm → Record → Naming → ℕ → Bool → Prop)
    (mergeR : Bool → Record → ℕ → Record) : Prop :=
  Cat.FlatCat → Cat.FlatRename → Cat.FlatNew →
  KitLaws Kt letters decs → WhiteLaws Kt decs PM K.bank vac K.gen →
  ∀ ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f),
  ops.rotInv = true →
  MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) → K.DetachedLocal →
  (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt) (τ : NFTerm),
    UInv Kt letters decs PM st → st.Clean → st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    WBAt (st.liftAt c) d →
    NFExpansion Kt.dim Kt.q Kt.pass K.bank vac K.gen
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [τ] →
    DenotesE Kt K r nm e (clean (wbVisitOut Kt vac st c d τ)) → StageInv K letters r → r.FormsSound K Kt →
    ExprsTgtShape r.exprs → ∀ vis : Bool, VOut st c d τ r nm (e d).val vis → 0 < r.q →
    r.RotSides → PlusInv Cat K r ∧ FaceCover Cat K r →
      Record.OccRow Cat K r (mergeR vis r (e d).val)

end Spec

section Merge

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

/-- **The merge with the dead root closed keeps the occurrences of the old nodes.** -/
theorem wbMergeOcc_mergeCloseRoot
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot₀ : ops₀.rotInv = true) (htr : Cat.TransColour) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) :
    WBMergeOcc Cat Kt K letters decs PM vac (fun s => s.strip.clean₃ Kt) (wbVisitOutShape Kt vac)
      (fun vis r i => r.mergeCloseRoot ops₀ i vis) := by
  intro hF hCat hNew laws wl ops hrot hmc hK hbl Dt _ _ st r nm e ds c d τ hu hcl hp spot hoi h hexp hD hS hFs hT vis
    hvo hq hrs hP
  obtain ⟨hsh, ht⟩ := wbMerge_shapes laws wl st r nm e ds c d τ hp hoi h hexp hD hS vis hvo
  obtain ⟨-, -, -, hSR, -⟩ := wbMergeSpec_mergeCloseRoot (decs := decs) (PM := PM) ops₀ hrot₀ laws wl ops hrot hmc
    hK hbl st r nm e ds c d τ hu hcl hp spot hoi h hexp hD hS hFs vis hvo hq
  exact Record.mergeCloseRoot_occBack htr hD.1 ⟨laws.magic, laws.mate⟩ ops₀ hrot₀ hmc hbl hWL hOW hF hCat hNew hK hS hFs
    hsh ht hSR hP

end Merge

end SymPlGH.Paper.Section14Record
