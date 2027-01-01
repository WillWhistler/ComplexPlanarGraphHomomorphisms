module

public import SymPlGH.Paper.Section14CompositeSourcesEntrance
public import SymPlGH.Paper.Section14RecordEntranceFormsFaces

/-!
# The record of `D₀` has its nodes checked (Lemma 14.15; Section 14.10, Lemma 14.43, 'A port is bounded')

The sectors, the pairs of sectors, the contents of the faces and the fixed scalars of the entrance write the nodes of
the record of `D₀` by steps that grow a node with its form (`eBGrow_sectorStep`, `eBGrow_pairStep`,
`eBGrow_faceStep`). So, read in every final record whose items of the first nodes lie in the program of `D₀`, the new
critical nodes are checked (`facesStep_critOK`), and the record of `D₀` with forms has its nodes checked in every
record that extends it (`entranceWithForms_through`), when it is typed and its maps of rotations read their sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)
  {N : ℕ} (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)

theorem entrance_hbank : ∀ b ∈ banks, (entranceBase C x wt K banks).program.word (bankNode banks (bankBase C x wt) b) = [K.wire b] :=
  fun _ hb => baseWord_bank (C := C) (x := x) (wt := wt) (K := K) (banks := banks) hb

theorem entrance_hlen : (entranceBase C x wt K banks).program.length ≤ bankBase C x wt + banks.length := by
  simp [entranceBase, bankBase]

include hrot

theorem eBGrow_sectorStep (s : Bool) (key m o k : ℕ) (r : Record) :
    EBGrow K (entranceBase C x wt K banks).program N r (sectorStep C x wt ops B banks s key m o k r) := by
  have hb := entrance_hbank C x wt (K := K) banks
  have hl := entrance_hlen C x wt (K := K) banks
  unfold sectorStep
  split_ifs
  · exact eBGrow_boxStep hb hl _ _ _ _ _ r
  · exact eBGrow_cupStep _ r
  · exact (eBGrow_boxStep hb hl _ _ _ _ _ r).then (EPGrow.ofP (pGrow_rotStep ops hrot _ _ _))
  · exact (eBGrow_juxt hb hl ops ((eBGrow_boxStep hb hl _ _ _ _ _ r).then (EPGrow.ofP (pGrow_rotStep ops hrot _ _ _)))
      (eBGrow_boxStep hb hl _ _ _ _ _ _)).then (EPGrow.ofP (pGrow_closeStep _ _ _))

theorem eBGrow_dartStep (d : Fin (board D x).dartCount) (r : Record) :
    EBGrow K (entranceBase C x wt K banks).program N r (dartStep C x wt ops B banks d r) :=
  eBGrow_sectorStep C x wt ops B banks hrot _ _ _ _ _ r

theorem eBGrow_pairStep (dR dL : Fin (board D x).dartCount) (r : Record) :
    EBGrow K (entranceBase C x wt K banks).program N r (pairStep C x wt ops B banks dR dL r) := by
  have hb := entrance_hbank C x wt (K := K) banks
  have hl := entrance_hlen C x wt (K := K) banks
  unfold Section14Record.pairStep
  dsimp only
  have he := (eBGrow_boxStep (N := N) hb hl B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r).then
    (EPGrow.ofP (pGrow_rotStep ops hrot (dartKeepDual x dR) 1 _))
  have hc₁ := (eBGrow_juxt hb hl ops he (eBGrow_dartStep C x wt ops B banks hrot dR _)).then
    (EPGrow.ofP (pGrow_closeStep 1 (dartKeep x dR) _))
  have hr₁ := hc₁.then (EPGrow.ofP (pGrow_rotStep ops hrot (dartKeepDual x dL) 1 _))
  exact (eBGrow_juxt hb hl ops hr₁ (eBGrow_dartStep C x wt ops B banks hrot dL _)).then
    (EPGrow.ofP (pGrow_closeStep _ _ _))

theorem ePGrow_pairsRest : ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm),
    EPGrow K (entranceBase C x wt K banks).program N rf (pairsRest C x wt ops B banks l rf)
  | dR :: dL :: l, rf => by
      have hb := entrance_hbank C x wt (K := K) banks
      have hl := entrance_hlen C x wt (K := K) banks
      show EPGrow K (entranceBase C x wt K banks).program N rf (pairsRest C x wt ops B banks l
        (juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1)))
      exact (ePGrow_juxt hb hl ops (eBGrow_pairStep C x wt ops B banks hrot dR dL rf.1)).trans
        (ePGrow_pairsRest l _)
  | [], rf => by simp only [pairsRest]; exact EPGrow.ofP (PGrow.refl rf)
  | [_], rf => by simp only [pairsRest]; exact EPGrow.ofP (PGrow.refl rf)

theorem eBGrow_faceStep (d : Fin (board D x).dartCount) (r : Record) :
    EBGrow K (entranceBase C x wt K banks).program N r (faceStep C x wt ops B banks d r) := by
  have hb := entrance_hbank C x wt (K := K) banks
  have hl := entrance_hlen C x wt (K := K) banks
  unfold faceStep
  split
  · exact (eBGrow_pairStep C x wt ops B banks hrot _ _ r).then (ePGrow_pairsRest C x wt ops B banks hrot _ _)
  · exact eBGrow_boxStep hb hl _ _ _ _ _ r

omit hrot in
theorem ePGrow_scalarsStep : ∀ (cs : List ℕ) (rf : Record × BVForm), EPGrow K (entranceBase C x wt K banks).program N rf (scalarsStep cs rf)
  | [], rf => EPGrow.ofP (PGrow.refl rf)
  | c :: cs, rf => by
      show EPGrow K (entranceBase C x wt K banks).program N rf (scalarsStep cs (scalarStep c rf))
      exact (EPGrow.ofP (pGrow_scalarStep c rf)).trans (ePGrow_scalarsStep cs _)

/-- **The faces of `D₀` with their forms**: the new critical nodes are checked. -/
theorem facesStep_critOK : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    r.Extends (facesStep C x wt ops B banks first ds r).1 ∧
      ∀ Rf, (facesStep C x wt ops B banks first ds r).1.Extends Rf →
        (facesStep C x wt ops B banks first ds r).1.exprs.length ≤ N → EFrame K (entranceBase C x wt K banks).program N Rf →
        (∀ i, i < (facesStep C x wt ops B banks first ds r).1.exprs.length → RotAt Rf i) →
        CritOK K Rf r (facesStep C x wt ops B banks first ds r).1
  | _, [], r => ⟨extends_refl r, fun _ _ _ _ _ j h1 h2 => absurd h2 (by simp [facesStep]; omega)⟩
  | first, d :: ds, r => by
      have hF : EBGrow K (entranceBase C x wt K banks).program N r (if first then scalarsStep (entranceScalars C x wt)
          (faceStep C x wt ops B banks d r) else faceStep C x wt ops B banks d r) := by
        split
        · exact (eBGrow_faceStep C x wt ops B banks hrot d r).then (ePGrow_scalarsStep C x wt banks _ _)
        · exact eBGrow_faceStep C x wt ops B banks hrot d r
      set rf := if first then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
        else faceStep C x wt ops B banks d r
      obtain ⟨he, hc⟩ := facesStep_critOK false ds rf.1
      have e : (facesStep C x wt ops B banks first (d :: ds) r).1 = (facesStep C x wt ops B banks false ds rf.1).1 := rfl
      rw [e]
      refine ⟨extends_trans hF.ext he, fun Rf hR hN hΦ hrot' => ?_⟩
      have hl := he.length_le
      obtain ⟨-, hc₁⟩ := hF.step Rf (extends_trans he hR) (by omega) hΦ (fun i hi => hrot' i (by omega))
      exact critOK_trans hl hc₁ (hc Rf hR hN hΦ hrot')

end Instance

/-! ## The record of `D₀` with forms -/

section Through

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

/-- **The record of `D₀` with forms has its nodes checked** in every record that extends it, when it is typed, its
program refers backwards and its maps of rotations read their sides. -/
theorem entranceWithForms_through (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)
    (hdet : ∀ t ws w, (K.detached t ws w).src = [K.wire w]) (hK : K.DetachedLocal)
    (hT : (entranceWithForms C x wt ops B banks).WellTyped K)
    (hB : Backward (entranceWithForms C x wt ops B banks).program)
    (hbelow : ∀ e ∈ (entranceWithForms C x wt ops B banks).exprs,
      e.NodesBelow (entranceWithForms C x wt ops B banks).program.length)
    (hRS : (entranceWithForms C x wt ops B banks).RotSides) :
    Record.Through (Record.SrcOK K) (entranceWithForms C x wt ops B banks) := by
  set E := entranceWithForms C x wt ops B banks
  have hEp : E.program = (entranceBase C x wt K banks).program := by
    rw [entranceWithForms_program C x wt K ops B banks]; rfl
  obtain ⟨hext, hcrit⟩ := facesStep_critOK (N := E.exprs.length) C x wt ops B banks hrot true (faceStarts x)
    (entranceBase C x wt K banks)
  have hEe : E.exprs = (facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).1.exprs := rfl
  have hEpr : E.program = (facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).1.program :=
    rfl
  intro Rf hR
  have hR' : (facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).1.Extends Rf := by
    obtain ⟨⟨m, hm⟩, ⟨nw, hnw⟩⟩ := hR
    exact ⟨⟨m, by rw [hm, hEpr]⟩, ⟨nw, by rw [hnw, hEe]⟩⟩
  have hΦ : EFrame K (entranceBase C x wt K banks).program E.exprs.length Rf := by
    refine ⟨fun p hp => by rw [extends_word hR (by rw [hEp]; exact hp), hEp], fun j S T hj hL it hit => ?_⟩
    rw [exprLegs_extend hK hR hB hbelow (itemsOn_of_wellTyped hT) j hj] at hL
    obtain ⟨src, tgt, he, -, -, hon⟩ := hT j hj
    rw [hL] at he; cases he
    have := hon it (List.mem_append_left _ hit)
    rw [hEp] at this; exact this
  have hrotA : ∀ i, i < E.exprs.length → RotAt Rf i := rotAt_of_rotSides hRS hR
  have hc := hcrit Rf hR' (by rw [← hEe]) hΦ (fun i hi => hrotA i (by rw [hEe]; exact hi))
  have main : ∀ j, j < E.exprs.length → Record.SrcOK K Rf j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      obtain ⟨e, he⟩ : ∃ e, Rf.exprs[j]? = some e :=
        ⟨_, (extends_getElem? hR hj).trans (List.getElem?_eq_getElem hj)⟩
      by_cases hce : ENode.Critical e
      · exact hc j (by simp [entranceBase]) (by rw [← hEe]; exact hj) e he hce
      · refine srcOK_of_not_critical hrot hdet he hce (fun tR tL m k em => ?_) (fun i hi => ih i hi (by omega))
        subst em
        exact hrotA j hj tR tL m k he
  exact fun j hj => main j hj


/-- **The first node of the record of `D₀` with forms** is the completed map of a box, on the leaves of at most two
bank wires, so it has a source of at most two displacement wires in every record that extends it. -/
theorem entranceWithForms_base0 (hK : K.DetachedLocal)
    (hT : (entranceWithForms C x wt ops B banks).WellTyped K)
    (hB : Backward (entranceWithForms C x wt ops B banks).program)
    (hbelow : ∀ e ∈ (entranceWithForms C x wt ops B banks).exprs,
      e.NodesBelow (entranceWithForms C x wt ops B banks).program.length)
    (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q) :
    Record.Base0 K (entranceWithForms C x wt ops B banks) := by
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
  have hb0 : 0 < bx.1.exprs.length := lt_of_getElem?_some hbox
  have hlt : 0 < E.exprs.length := lt_of_lt_of_le hb0 hE1.length_le
  intro Rf hR
  have h0 : Rf.exprs[0]? = some (.fixedMap t (bankNodes banks (bankBase C x wt) Rw Lw) g) := by
    rw [extends_getElem? hR hlt, extends_getElem? hE1 hb0, hbox]
  have hΦ : EFrame K base.program E.exprs.length Rf := by
    refine ⟨fun p hp => by rw [extends_word hR (by rw [hEp]; exact hp), hEp], fun j S T hj hL it hit => ?_⟩
    rw [exprLegs_extend hK hR hB hbelow (itemsOn_of_wellTyped hT) j hj] at hL
    obtain ⟨src, tgt, he, -, -, hon⟩ := hT j hj
    rw [hL] at he; cases he
    have := hon it (List.mem_append_left _ hit)
    rw [hEp] at this; exact this
  exact mapW_bankNodes hb hl hΦ (j := 0) hlt h0

end Through

end SymPlGH.Paper.Section14Composite
