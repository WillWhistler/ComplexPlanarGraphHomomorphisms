module

public import SymPlGH.Paper.Section14CompositeBodiesEntrance

/-!
# The record of `D₀` has its constructions checked (Lemma 14.15; Section 14.10, Lemma 14.43, 'A port is bounded')

The sectors, the pairs of sectors, the contents of the faces and the fixed scalars of the entrance write the nodes of
the record of `D₀` by steps that write a node with its form (`bNew_sectorStep`, `bNew_pairStep`, `bNew_faceStep`).
So the record of `D₀` with forms has its nodes checked in every record that extends it, and the maps of its stored
forms have the shape (`entranceWithForms_bodies`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {leg : ℕ → ℕ → ℕ → Letter → CExpr Pd.R.signature}
  {Dc Bc Lc c : ℕ}

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)
  (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc)
include hD hB hL

theorem bNew_sectorStep (s : Bool) (key m o k : ℕ) (r : Record) :
    BNew Cat leg K Dc Bc Lc c r (sectorStep C x wt ops B banks s key m o k r) := by
  unfold sectorStep
  split_ifs
  · exact bNew_boxStep _ _ _ _ _ _ _ r
  · exact bNew_cupStep _ r
  · exact (bNew_boxStep _ _ _ _ _ _ _ r).then (pBGrow_rotStep ops _ _ _)
  · exact (bNew_juxt banks (bankBase C x wt) ops hD hB hL ((bNew_boxStep _ _ _ _ _ _ _ r).then (pBGrow_rotStep ops _ _ _))
      (bNew_boxStep _ _ _ _ _ _ _ _)).then (pBGrow_closeStep _ _ _)

theorem bNew_dartStep (d : Fin (board D x).dartCount) (r : Record) :
    BNew Cat leg K Dc Bc Lc c r (dartStep C x wt ops B banks d r) :=
  bNew_sectorStep C x wt ops B banks hD hB hL _ _ _ _ _ r

theorem bNew_pairStep (dR dL : Fin (board D x).dartCount) (r : Record) :
    BNew Cat leg K Dc Bc Lc c r (pairStep C x wt ops B banks dR dL r) := by
  unfold Section14Record.pairStep
  dsimp only
  have he := (bNew_boxStep (Cat := Cat) (leg := leg) (K := K) (Dc := Dc) (Bc := Bc) (Lc := Lc) (c := c) banks
    (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r).then
    (pBGrow_rotStep ops (dartKeepDual x dR) 1 _)
  have hc₁ := (bNew_juxt banks (bankBase C x wt) ops hD hB hL he (bNew_dartStep C x wt ops B banks hD hB hL dR _)).then
    (pBGrow_closeStep 1 (dartKeep x dR) _)
  have hr₁ := hc₁.then (pBGrow_rotStep ops (dartKeepDual x dL) 1 _)
  exact (bNew_juxt banks (bankBase C x wt) ops hD hB hL hr₁ (bNew_dartStep C x wt ops B banks hD hB hL dL _)).then
    (pBGrow_closeStep _ _ _)

theorem pBGrow_pairsRest : ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm),
    PBGrow Cat leg K Dc Bc Lc c rf (pairsRest C x wt ops B banks l rf)
  | dR :: dL :: l, rf => by
      show PBGrow Cat leg K Dc Bc Lc c rf (pairsRest C x wt ops B banks l
        (juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1)))
      exact (pBGrow_juxt banks (bankBase C x wt) ops hD hB hL (bNew_pairStep C x wt ops B banks hD hB hL dR dL rf.1)).trans
        (pBGrow_pairsRest l _)
  | [], rf => by simp only [pairsRest]; exact PBGrow.refl rf
  | [_], rf => by simp only [pairsRest]; exact PBGrow.refl rf

theorem bNew_faceStep (d : Fin (board D x).dartCount) (r : Record) :
    BNew Cat leg K Dc Bc Lc c r (faceStep C x wt ops B banks d r) := by
  unfold faceStep
  split
  · exact (bNew_pairStep C x wt ops B banks hD hB hL _ _ r).then (pBGrow_pairsRest C x wt ops B banks hD hB hL _ _)
  · exact bNew_boxStep _ _ _ _ _ _ _ r

omit hD hB hL in
theorem pBGrow_scalarsStep : ∀ (cs : List ℕ) (rf : Record × BVForm),
    PBGrow Cat leg K Dc Bc Lc c rf (scalarsStep cs rf)
  | [], rf => PBGrow.refl rf
  | c₀ :: cs, rf => by
      show PBGrow Cat leg K Dc Bc Lc c rf (scalarsStep cs (scalarStep c₀ rf))
      exact (pBGrow_scalarStep c₀ rf).trans (pBGrow_scalarsStep cs _)

/-- **The faces of `D₀` with their forms**: the record extends, the forms written have the shape, and the new
critical nodes are checked. -/
theorem facesStep_bodies : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    Record.FormShape Cat c r →
    r.Extends (facesStep C x wt ops B banks first ds r).1 ∧
      Record.FormShape Cat c (facesStep C x wt ops B banks first ds r).1 ∧
      (∀ g ∈ (facesStep C x wt ops B banks first ds r).2.2,
        Record.MapShape Cat c (facesStep C x wt ops B banks first ds r).1 g.map) ∧
      ∀ Rf, (facesStep C x wt ops B banks first ds r).1.Extends Rf →
        BCritOK Cat leg K Dc Bc Lc Rf r (facesStep C x wt ops B banks first ds r).1
  | _, [], r, hF => ⟨extends_refl r, hF, fun g hg => by simp [facesStep] at hg,
      fun _ _ j h1 h2 => absurd h2 (by simp [facesStep]; omega)⟩
  | first, d :: ds, r, hF => by
      have hN : BNew Cat leg K Dc Bc Lc c r (if first then scalarsStep (entranceScalars C x wt)
          (faceStep C x wt ops B banks d r) else faceStep C x wt ops B banks d r) := by
        split
        · exact (bNew_faceStep C x wt ops B banks hD hB hL d r).then (pBGrow_scalarsStep _ _)
        · exact bNew_faceStep C x wt ops B banks hD hB hL d r
      set rf := if first then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
        else faceStep C x wt ops B banks d r
      obtain ⟨he, hF', hg, hc⟩ := facesStep_bodies false ds rf.1 (hN.forms hF)
      have e : (facesStep C x wt ops B banks first (d :: ds) r).1 = (facesStep C x wt ops B banks false ds rf.1).1 :=
        rfl
      have e₂ : (facesStep C x wt ops B banks first (d :: ds) r).2.2 =
          rf.2 :: (facesStep C x wt ops B banks false ds rf.1).2.2 := rfl
      rw [e, e₂]
      refine ⟨extends_trans hN.ext he, hF', fun g hgm => ?_, fun Rf hR => ?_⟩
      · rcases List.mem_cons.mp hgm with rfl | hgm
        · exact hN.map.extend he
        · exact hg g hgm
      · exact bCritOK_trans he.length_le (hN.step Rf (extends_trans he hR) hF) (hc Rf hR)

end Instance

section Through

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

/-- **The record of `D₀` with forms has its constructions checked** in every record that extends it, and the maps of
its stored forms have the shape. -/
theorem entranceWithForms_bodies (hD2 : 2 ≤ Dc) (hW : couponWidth Pd ≤ Lc) (hDW : couponWidth Pd ≤ Dc)
    (hBW : couponWidth Pd + 1 ≤ Bc) (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) :
    Record.Through (Record.BodyOK Cat leg K Dc Bc Lc) (entranceWithForms C x wt ops B banks) ∧
      Record.FormShape Cat c (entranceWithForms C x wt ops B banks) := by
  set E := entranceWithForms C x wt ops B banks
  set fs := facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)
  have hF₀ : Record.FormShape Cat c (entranceBase C x wt K banks) := fun g hg => by simp [entranceBase] at hg
  obtain ⟨-, -, hg, hc⟩ := facesStep_bodies (Cat := Cat) (leg := leg) C x wt ops B banks hD hB hL true
    (faceStarts x) (entranceBase C x wt K banks) hF₀
  have hEx : fs.1.Extends E := ⟨⟨[], by simp [E, fs, entranceWithForms]⟩, ⟨[], by simp [E, fs, entranceWithForms]⟩⟩
  have hEx' : E.Extends fs.1 := ⟨⟨[], by simp [E, fs, entranceWithForms]⟩, ⟨[], by simp [E, fs, entranceWithForms]⟩⟩
  refine ⟨fun Rf hR => ?_, fun g hgm => (hg g (by simpa [E, fs, entranceWithForms] using hgm)).extend hEx⟩
  have hc' := hc Rf (extends_trans hEx hR)
  have main : ∀ j, j < E.exprs.length → Record.BodyOK Cat leg K Dc Bc Lc Rf j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      obtain ⟨e, he⟩ : ∃ e, Rf.exprs[j]? = some e :=
        ⟨_, (extends_getElem? hR hj).trans (List.getElem?_eq_getElem hj)⟩
      have hlt : ∀ i, i < j → Record.BodyOK Cat leg K Dc Bc Lc Rf i := fun i hi => ih i hi (by omega)
      by_cases hce : ENode.BCritical e
      · exact hc' j (by simp [entranceBase]) (by simpa [E, fs, entranceWithForms] using hj) hlt e he hce
      · exact bodyOK_of_not_critical hD2 hW hDW hBW he hce hlt
  exact fun j hj => main j hj

end Through

section Node0

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

/-- **The first node of the record of `D₀` with forms** is the completed map of a box, a node with one disc. -/
theorem entranceWithForms_node0 (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q) :
    Record.Node0 (entranceWithForms C x wt ops B banks) := by
  set E := entranceWithForms C x wt ops B banks
  set base := entranceBase C x wt K banks
  have hEp : E.program = base.program := by
    rw [entranceWithForms_program C x wt K ops B banks]; rfl
  obtain ⟨d₀, ds, hS⟩ := faceStarts_cons x
  -- the first face, and the face after it
  set rf := scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d₀ base)
  have hEe : E.exprs = (facesStep C x wt ops B banks false ds rf.1).1.exprs := by
    show (facesStep C x wt ops B banks true (faceStarts x) base).1.exprs = _
    rw [hS]; rfl
  have hEp' : E.program = (facesStep C x wt ops B banks false ds rf.1).1.program := by
    show (facesStep C x wt ops B banks true (faceStarts x) base).1.program = _
    rw [hS]; rfl
  have e₃ : rf.1.Extends E := by
    obtain ⟨⟨m, hm⟩, ⟨nw, hnw⟩⟩ := (facesStep_critOK (N := 0) C x wt ops B banks hrot false ds rf.1).1
    exact ⟨⟨m, by rw [hEp', hm]⟩, ⟨nw, by rw [hEe, hnw]⟩⟩
  have e₂ : (faceStep C x wt ops B banks d₀ base).1.Extends rf.1 :=
    (ePGrow_scalarsStep (K := K) (N := 0) C x wt banks _ _).ext
  -- the first box of the face
  have hb := entrance_hbank C x wt (K := K) banks
  have hl := entrance_hlen C x wt (K := K) banks
  obtain ⟨t, Rw, Lw, g, bx, e₁, hbox⟩ : ∃ t Rw Lw g, ∃ bx : Record × BVForm, bx.1.Extends (faceStep C x wt ops B banks d₀ base).1 ∧
      bx.1.exprs[0]? = some (.fixedMap t (bankNodes banks (bankBase C x wt) Rw Lw) g) := by
    unfold faceStep
    split
    · next dR dL l _ =>
      set bx := boxStep banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] base
      refine ⟨B.eTag, B.eR, B.eL, [dartKeep x dR, dartKeep x dL], bx, ?_,
        by simp [bx, boxStep, Record.pushExprs_exprs, base, entranceBase]⟩
      have p₁ := (eBGrow_pairStep (N := 0) C x wt ops B banks hrot dR dL base).ext
      have hpr := (ePGrow_pairsRest (N := 0) C x wt ops B banks hrot l (Section14Record.pairStep C x wt ops B banks dR dL base)).ext
      refine extends_trans ?_ hpr
      unfold Section14Record.pairStep
      dsimp only
      have a₁ := (pGrow_rotStep (K := K) ops hrot (dartKeepDual x dR) 1 bx).ext
      have a₂ := (eBGrow_dartStep (N := 0) C x wt ops B banks hrot dR (rotStep ops (dartKeepDual x dR) 1 bx).1).ext
      have a₃ := (juxtStep_grow (N := 0) (ws := base.program) hb hl ops (rotStep ops (dartKeepDual x dR) 1 bx).2
        (dartStep C x wt ops B banks dR (rotStep ops (dartKeepDual x dR) 1 bx).1)).1
      have a₄ := (pGrow_closeStep (K := K) 1 (dartKeep x dR) (juxtStep banks (bankBase C x wt) ops
        (rotStep ops (dartKeepDual x dR) 1 bx).2
        (dartStep C x wt ops B banks dR (rotStep ops (dartKeepDual x dR) 1 bx).1))).ext
      set c₁ := closeStep 1 (dartKeep x dR) (juxtStep banks (bankBase C x wt) ops
        (rotStep ops (dartKeepDual x dR) 1 bx).2 (dartStep C x wt ops B banks dR (rotStep ops (dartKeepDual x dR) 1 bx).1))
      have a₅ := (pGrow_rotStep (K := K) ops hrot (dartKeepDual x dL) 1 c₁).ext
      have a₆ := (eBGrow_dartStep (N := 0) C x wt ops B banks hrot dL (rotStep ops (dartKeepDual x dL) 1 c₁).1).ext
      have a₇ := (juxtStep_grow (N := 0) (ws := base.program) hb hl ops (rotStep ops (dartKeepDual x dL) 1 c₁).2
        (dartStep C x wt ops B banks dL (rotStep ops (dartKeepDual x dL) 1 c₁).1)).1
      have a₈ := (pGrow_closeStep (K := K) (dartItems x dR).length (dartKeep x dL) (juxtStep banks (bankBase C x wt) ops
        (rotStep ops (dartKeepDual x dL) 1 c₁).2 (dartStep C x wt ops B banks dL (rotStep ops (dartKeepDual x dL) 1 c₁).1))).ext
      exact extends_trans a₁ (extends_trans a₂ (extends_trans a₃ (extends_trans a₄
        (extends_trans a₅ (extends_trans a₆ (extends_trans a₇ a₈))))))
    · exact ⟨0, none, none, [], _, extends_refl _, by simp [boxStep, Record.pushExprs_exprs, base, entranceBase]⟩
  have hE1 := extends_trans (extends_trans e₁ e₂) e₃
  exact ⟨_, (extends_getElem? hE1 (lt_of_getElem?_some hbox)).trans hbox, trivial⟩

end Node0

end SymPlGH.Paper.Section14Composite
