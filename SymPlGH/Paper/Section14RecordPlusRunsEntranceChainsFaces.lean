module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceChainsPairs

/-!
# The chains of occurrences of the contents of the faces of the entrance (Lemma 14.40, (R3))

The content of a face of the entrance with forms juxtaposes the pairs of sectors of its walk; the sealed nodes of a
pair lie below no node of another pair (`dartSeal_other`), so the content has every occurrence chained to its
target, except those of the sealed nodes of the darts of its walk, which lie on one chain; its leaves lie on ports
of the nodes of the sectors of its walk (`entranceWithForms_faces_ch`).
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

/-- The nodes of the sectors of a list of darts. -/
def DartsNode (ds : List (IDart x)) (a : ℕ) : Prop := ∃ d ∈ ds, DartNode x d a

/-- The sealed nodes of a list of darts. -/
def DartsSeal (ds : List (IDart x)) (q : ℕ) : Prop := ∃ d ∈ ds, DartSeal x d q

theorem dartsNode_lt {ds : List (IDart x)} (hcol : ∀ d ∈ ds, icol x d = false) {a : ℕ} (h : DartsNode x ds a) :
    a < (entranceBase C x wt K banks).program.length := by
  obtain ⟨d, hd, ha⟩ := h
  have := dartNode_lt C x wt (hcol d hd) ha
  simp [entranceBase]; omega

variable (hC : EntranceClassWires C) (hP0 : ProgramOfLeaves (entranceBase C x wt K banks).program)
  (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)
include hC hP0 hFC hFR

theorem pairsRest_ch : ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm) (acc : List Item)
    (ds : List (IDart x)), (∀ d ∈ ds ++ l, icol x d = false) → (ds ++ l).Nodup →
    rf.1.program = (entranceBase C x wt K banks).program →
    ChIs Cat K L rf.1 rf.2.node acc (DartsNode x ds) (DartsSeal x ds) →
    PreF Cat K L (pairsRest C x wt ops B banks l rf).1 →
    ChIs Cat K L (pairsRest C x wt ops B banks l rf).1 (pairsRest C x wt ops B banks l rf).2.node
      (acc ++ pairsItems x l) (DartsNode x (ds ++ l)) (DartsSeal x (ds ++ l))
  | dR :: dL :: l, rf, acc, ds, hcol, hnd, hr, hn, hp => by
    have hps := pairStep_val C x wt K ops B banks dR dL rf.1
    have hj := juxtStep_ok K banks (bankBase C x wt) ops rf.2
      (⟨Extends.refl _, hps.1.2⟩ : StepOK (pairStep C x wt ops B banks dR dL rf.1).1 (pairStep C x wt ops B banks dR dL rf.1))
      (lt_of_lt_of_le hn.1.1 hps.1.1.length_le)
    have hrest := pairsRest_spec_ext C x wt ops B banks l
      (juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1))
    simp only [pairsRest] at hp ⊢
    have hpj := hp.of_extends hrest
    have hpp := hpj.of_extends hj.1.1
    have hR : icol x dR = false := hcol dR (by simp)
    have hL : icol x dL = false := hcol dL (by simp)
    have hnd' : (ds ++ [dR, dL] ++ l).Nodup := by simpa using hnd
    have hne : dR ≠ dL := by
      intro e; subst e
      have h2 : ([dR, dR] : List (IDart x)).Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd').1).2.1
      exact (List.nodup_cons.mp h2).1 (by simp)
    have hds : ∀ d ∈ ds, d ≠ dR ∧ d ≠ dL := by
      intro d hd
      have := (List.nodup_append.mp (List.nodup_append.mp hnd').1).2.2 d hd
      refine ⟨fun e => this dR (by simp) e, fun e => this dL (by simp) e⟩
    have hpair := pairStep_ch C x wt ops B banks hC hP0 hFC hFR dR dL hR hL hne rf.1 hr hpp
    have hpp' : (pairStep C x wt ops B banks dR dL rf.1).1.program = (entranceBase C x wt K banks).program :=
      hps.1.1.program.trans hr
    have h1 := juxtStep_ch banks (bankBase C x wt) ops rf.2 (hn.ext hps.1.1) hpair
      (by rw [hpp']; exact hP0) hFR
      (by
        rintro q ⟨d, hd, hs⟩ a ha
        rw [hpp']
        have hd' : icol x d = false := hcol d (by simp [hd])
        rcases ha with ha | ha
        · exact dartSeal_other C x wt banks hd' hR (hds d hd).1.symm hs ha
        · exact dartSeal_other C x wt banks hd' hL (hds d hd).2.symm hs ha)
      (by
        rintro q hs a ⟨d, hd, ha⟩
        rw [hpp']
        have hd' : icol x d = false := hcol d (by simp [hd])
        rcases hs with hs | hs
        · exact dartSeal_other C x wt banks hR hd' (hds d hd).1 hs ha
        · exact dartSeal_other C x wt banks hL hd' (hds d hd).2 hs ha)
    have hjp : (juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1)).1.program =
        (entranceBase C x wt K banks).program := hj.1.1.program.trans hpp'
    have e1 : ds ++ [dR, dL] ++ l = ds ++ dR :: dL :: l := by simp
    have hsub : ∀ d, d ∈ ds ++ [dR, dL] → d ∈ ds ++ dR :: dL :: l := by
      intro d hd; rw [← e1]; exact List.mem_append_left _ hd
    have hc2 : ∀ d ∈ ds ++ [dR, dL], icol x d = false := fun d hd => hcol d (hsub d hd)
    have mR : dR ∈ ds ++ [dR, dL] := List.mem_append_right _ (List.mem_cons_self ..)
    have mL : dL ∈ ds ++ [dR, dL] := List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hb : ∀ a, DartsNode x (ds ++ [dR, dL]) a →
        a < (juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1)).1.program.length := by
      rw [hjp]; exact fun a h => dartsNode_lt C x wt banks hc2 h
    have h1' := (h1.monoN (N' := DartsNode x (ds ++ [dR, dL])) (by
        rintro a (⟨d, hd, ha⟩ | ha | ha)
        · exact ⟨d, List.mem_append_left _ hd, ha⟩
        · exact ⟨dR, mR, ha⟩
        · exact ⟨dL, mL, ha⟩) hb).mono (S' := DartsSeal x (ds ++ [dR, dL])) (by
        rintro q (⟨d, hd, hq⟩ | hq | hq)
        · exact ⟨d, List.mem_append_left _ hd, hq⟩
        · exact ⟨dR, mR, hq⟩
        · exact ⟨dL, mL, hq⟩)
    have h2 := pairsRest_ch l _ (acc ++ (dartTail x dR ++ dartTail x dL)) (ds ++ [dR, dL])
      (fun d hd => hcol d (e1 ▸ hd)) hnd' hjp h1' hp
    have e2 : acc ++ (dartTail x dR ++ dartTail x dL) ++ pairsItems x l = acc ++ pairsItems x (dR :: dL :: l) := by
      simp [pairsItems]
    rw [e1, e2] at h2
    exact h2
  | [], rf, acc, ds, _, _, _, hn, _ => by simpa [pairsRest, pairsItems] using hn
  | [d], rf, acc, ds, hcol, _, hr, hn, _ => by
    simp only [pairsRest, pairsItems, List.append_nil]
    have hb : ∀ a, DartsNode x (ds ++ [d]) a → a < rf.1.program.length := by
      rw [hr]; exact fun a h => dartsNode_lt C x wt banks hcol h
    exact (hn.monoN (N' := DartsNode x (ds ++ [d])) (fun a ⟨d', hd, ha⟩ => ⟨d', List.mem_append_left _ hd, ha⟩)
      hb).mono (fun q ⟨d', hd, hq⟩ => ⟨d', List.mem_append_left _ hd, hq⟩)

theorem faceStep_ch (d : Fin (board D x).dartCount) (hcol : ∀ e ∈ faceWalk x d, icol x e = false)
    (hnd : (faceWalk x d).Nodup) (r : Record) (hr : r.program = (entranceBase C x wt K banks).program)
    (hp : PreF Cat K L (faceStep C x wt ops B banks d r).1) :
    ChIs Cat K L (faceStep C x wt ops B banks d r).1 (faceStep C x wt ops B banks d r).2.node (faceContentItems x d)
      (DartsNode x (faceWalk x d).reverse) (DartsSeal x (faceWalk x d).reverse) := by
  have hcol' : ∀ e ∈ (faceWalk x d).reverse, icol x e = false := fun e he => hcol e (List.mem_reverse.mp he)
  have hnd' : (faceWalk x d).reverse.Nodup := List.nodup_reverse.mpr hnd
  have hNlt : ∀ a, DartsNode x (faceWalk x d).reverse a → a < r.program.length := fun a h => by
    rw [hr]; exact dartsNode_lt C x wt banks hcol' h
  unfold faceStep at hp ⊢
  unfold faceContentItems
  cases h : (faceWalk x d).reverse with
  | nil =>
    simp only [h] at hp hNlt ⊢
    exact boxStep_chC (Cat := Cat) (K := K) (L := L) banks _ none none 0 C.edgeBox [] r (by simp) hp hNlt (by simp) _
  | cons dR l =>
    cases l with
    | nil =>
      simp only [h] at hp hNlt ⊢
      exact boxStep_chC (Cat := Cat) (K := K) (L := L) banks _ none none 0 C.edgeBox [] r (by simp) hp hNlt
        (by simp) _
    | cons dL l =>
      simp only [h] at hp hNlt ⊢
      rw [h] at hcol' hnd'
      have hps := pairStep_val C x wt K ops B banks dR dL r
      have hpp := hp.of_extends (pairsRest_spec_ext C x wt ops B banks l _)
      have hne : dR ≠ dL := by
        intro e; subst e
        exact (List.nodup_cons.mp hnd').1 (by simp)
      have h1 := pairStep_ch C x wt ops B banks hC hP0 hFC hFR dR dL (hcol' dR (by simp)) (hcol' dL (by simp))
        hne r hr hpp
      have hc2 : ∀ e ∈ [dR, dL], icol x e = false := fun e he => hcol' e (by simp at he ⊢; tauto)
      have h1' := (h1.monoN (N' := DartsNode x [dR, dL]) (by
          rintro a (ha | ha)
          · exact ⟨dR, by simp, ha⟩
          · exact ⟨dL, by simp, ha⟩)
        (by rw [hps.1.1.program, hr]; exact fun a h => dartsNode_lt C x wt banks hc2 h)).mono
          (S' := DartsSeal x [dR, dL]) (by
          rintro q (hq | hq)
          · exact ⟨dR, by simp, hq⟩
          · exact ⟨dL, by simp, hq⟩)
      have h2 := pairsRest_ch C x wt ops B banks hC hP0 hFC hFR l _ _ [dR, dL] (by simpa using hcol')
        (by simpa using hnd') (by rw [hps.1.1.program, hr]) h1' hp
      simpa [pairsItems] using h2

theorem scalarsStep_ch : ∀ (cs : List ℕ) (rf : Record × BVForm) (items : List Item) (N S : ℕ → Prop),
    ChIs Cat K L rf.1 rf.2.node items N S →
    ChIs Cat K L (scalarsStep cs rf).1 (scalarsStep cs rf).2.node items N S
  | [], rf, items, N, S, h => h
  | c :: cs, rf, items, N, S, h => by
    have := scalarsStep_ch cs (scalarStep c rf) items N S (scalarStep_ch c h)
    simpa [scalarsStep] using this

/-- **The contents of the faces written face after face**, with their occurrences chained. -/
theorem facesStep_ch : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    (∀ d ∈ ds, ∀ e ∈ faceWalk x d, icol x e = false) → (∀ d ∈ ds, (faceWalk x d).Nodup) →
    r.program = (entranceBase C x wt K banks).program →
    PreF Cat K L (facesStep C x wt ops B banks first ds r).1 →
    List.Forall₂ (fun (f : List ℕ × List (List RItem) × ℕ) d =>
      ChIs Cat K L (facesStep C x wt ops B banks first ds r).1 f.2.2 (faceContentItems x d)
        (DartsNode x (faceWalk x d).reverse) (DartsSeal x (faceWalk x d).reverse))
      (facesStep C x wt ops B banks first ds r).2.1 ds
  | _, [], r, _, _, _, _ => by simp [facesStep]
  | first, d :: ds, r, hcol, hnd, hr, hp => by
    have hf := (faceStep_val C x wt K ops B banks d r).1.1
    simp only [facesStep] at hp ⊢
    set rf := if first = true then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
      else faceStep C x wt ops B banks d r with hrf
    have hext : Extends (faceStep C x wt ops B banks d r).1 rf.1 := by
      rw [hrf]; split_ifs
      · exact scalarsStep_ext _ _
      · exact Extends.refl _
    have hrest := facesStep_ext C x wt ops B banks false ds rf.1
    have hpf := (hp.of_extends hrest).of_extends hext
    have h1 := faceStep_ch C x wt ops B banks hC hP0 hFC hFR d (hcol d (by simp)) (hnd d (by simp)) r hr hpf
    have h2 : ChIs Cat K L rf.1 rf.2.node (faceContentItems x d) (DartsNode x (faceWalk x d).reverse)
        (DartsSeal x (faceWalk x d).reverse) := by
      rw [hrf]; split_ifs
      · exact scalarsStep_ch C x wt banks hC hP0 hFC hFR _ _ _ _ _ h1
      · exact h1
    refine .cons (h2.ext hrest) ?_
    exact facesStep_ch false ds rf.1 (fun e he => hcol e (by simp [he])) (fun e he => hnd e (by simp [he]))
      (by rw [hext.program, hf.program, hr]) hp

/-- **The contents of the faces of the entrance with forms have their occurrences chained**: every occurrence of
a node in the content of a face is chained to an occurrence at its target, except those of the sealed nodes of the
darts of its walk, which lie on one chain. -/
theorem entranceWithForms_faces_ch (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks)) :
    List.Forall₂ (fun (f : List ℕ × List (List RItem) × ℕ) d =>
      ChIs Cat K ((entranceWithForms C x wt ops B banks).exprLegs K) (entranceWithForms C x wt ops B banks) f.2.2
        (faceContentItems x d) (DartsNode x (faceWalk x d).reverse) (DartsSeal x (faceWalk x d).reverse))
      (entranceWithForms C x wt ops B banks).faces (faceStarts x) := by
  have hcol : ∀ d ∈ faceStarts x, ∀ e ∈ faceWalk x d, icol x e = false := fun d hd =>
    icol_faceWalk x d (start_props hd).1
  have hnd : ∀ d ∈ faceStarts x, (faceWalk x d).Nodup := fun d hd =>
    (List.nodup_flatMap.mp (nodup_flatten_faceWalks x)).1 d hd
  have hp : PreF Cat K ((entranceWithForms C x wt ops B banks).exprLegs K)
      (facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).1 :=
    ⟨fun i _ => rfl, hcov⟩
  exact facesStep_ch (Cat := Cat) (K := K) C x wt ops B banks hC hP0 hFC hFR true (faceStarts x) _ hcol hnd rfl hp

end Instance

end SymPlGH.Paper.Section14Record
