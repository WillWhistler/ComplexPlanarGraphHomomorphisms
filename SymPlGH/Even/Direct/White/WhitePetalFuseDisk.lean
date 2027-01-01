module

public import SymPlGH.Even.Direct.White.WhitePetalFuseSpec
public import SymPlGH.Even.Direct.White.WhitePetalInteriorNatural
public import SymPlGH.Even.Direct.White.WhitePetalNextWritten

/-!
# The fused disk is plane, and so is the written drawing

Lemma 14.23 (every writer replaces a region by a plane gadget). A disk
`O` on the ribbons of its boundary ports `Bd` (`DiskOn`: its label rows reduce to one row reading the boundary in order),
closed by the outer row reading the other ends of `Bd` in reverse order, is plane (`planarRows_of_diskOn`), the
hypothesis of the fusion writer: the boundary row and the closing row reduce to the empty row by a contraction and loops
(`closeSteps_row`). The drawing written by the fusion writer is plane when the drawing is
(`ReplayTable.FoldedExtraction.fuseWrite_isPlanar`): the disk and the fused owner on `Bd` reduce to the same row.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Rows

/-- The other end of a port is its flipped label. -/
theorem mate_eq_flipEnd' : (Direct.mate : ℕ × Bool → ℕ × Bool) = flipEnd' := funext fun _ => rfl

/-- **Plane label rows are plane rows of ports.** -/
theorem planarRows_of_rowsPlanar {rows : List (List (ℕ × Bool))} (h : RowsPlanar flipEnd' rows) : PlanarRows rows := by
  obtain ⟨M,ℓ,crows,planar,inj,pair,hr,rfl⟩ := h
  refine ⟨M,ℓ,planar,inj,fun a => by rw [pair]; rfl,fun r hr' q hq => ?_,?_⟩
  · obtain ⟨cr,_,rfl⟩ := List.mem_map.mp hr'
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hq
    exact ⟨a,rfl⟩
  · have e : (crows.map (List.map ℓ)).map (dartsOf ℓ) = crows := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id crows]
      exact List.map_congr_left fun cr _ => dartsOf_map inj cr
    rw [e]
    exact hr

/-- Plane rows stay plane with an empty last row. -/
theorem PlanarRows.add_nil {rows : List (List (ℕ × Bool))} (h : PlanarRows rows) : PlanarRows (rows ++ [[]]) := by
  obtain ⟨code,port,plane,inj,pair,inRange,hr⟩ := h
  refine ⟨code,port,plane,inj,pair,fun r hr' q hq => ?_,?_⟩
  · rcases List.mem_append.mp hr' with h1 | h1
    · exact inRange r h1 q hq
    · rw [List.mem_singleton.mp h1] at hq; simp at hq
  · have e : (rows ++ [[]]).map (dartsOf port) = rows.map (dartsOf port) ++ [[]] := by simp [dartsOf]
    rw [e]
    exact ⟨by simpa using hr.nodup,fun d => by simpa using hr.covers d,fun row hrow d hd => by
      rcases List.mem_append.mp hrow with h1 | h1
      · exact hr.follows row h1 d hd
      · rw [List.mem_singleton.mp h1] at hd; simp at hd⟩

/-- A row followed by the other ends of its labels in reverse order reduces to the empty row. -/
theorem loopSteps_row (B : List (ℕ × Bool)) : LabelSteps flipEnd' [B ++ (B.map flipEnd').reverse] [[]] := by
  induction B using List.reverseRecOn with
  | nil => exact LabelSteps.refl _
  | append_singleton B y ih =>
    have e : (B ++ [y]) ++ ((B ++ [y]).map flipEnd').reverse =
        B ++ y :: flipEnd' y :: (B.map flipEnd').reverse := by simp
    rw [e]
    refine LabelSteps.rotate _ (y :: flipEnd' y :: ((B.map flipEnd').reverse ++ B)) [] _
      ⟨B.length,by rw [List.rotate_append_length_eq]; rfl⟩ ?_
    refine LabelSteps.loop y _ [] _ ?_
    exact LabelSteps.rotate _ (B ++ (B.map flipEnd').reverse) [] _
      ⟨(B.map flipEnd').reverse.length,List.rotate_append_length_eq _ _⟩ ih

/-- **A boundary row closed by the other ends of its labels in reverse order reduces to the empty row.** -/
theorem closeSteps_row (x : ℕ × Bool) (B : List (ℕ × Bool)) :
    LabelSteps flipEnd' [x :: B,((x :: B).map flipEnd').reverse] [[]] := by
  refine LabelSteps.rotate_second (row' := flipEnd' x :: (B.map flipEnd').reverse)
    ⟨(B.map flipEnd').reverse.length,?_⟩ ?_
  · rw [List.map_cons,List.reverse_cons,List.rotate_append_length_eq,List.singleton_append]
  · exact LabelSteps.contract x B ((B.map flipEnd').reverse) [] [[]] (loopSteps_row B)

/-- The ports of a disk on its internal ribbons and its boundary ports are distinct. -/
theorem diskPorts_nodup {O : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)}
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO)
    (bdNd : (Bd.map Prod.fst).Nodup) : (O.flatMap Prod.snd).Nodup := by
  refine ports.nodup_iff.mpr (List.nodup_append.mpr ⟨nodup_bothEnds nd,List.Nodup.of_map Prod.fst bdNd,?_⟩)
  intro a ha c hc e
  subst e
  exact bd_out a hc (mem_bothEnds.mp ha)

/-- A port of a disk on the ribbon of a boundary port is that boundary port. -/
theorem diskPort_boundary {O : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)}
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO)
    (bdNd : (Bd.map Prod.fst).Nodup) {x q : ℕ × Bool} (hx : x ∈ O.flatMap Prod.snd) (hq : q ∈ Bd) (e : x.1 = q.1) :
    x = q := by
  rcases List.mem_append.mp (ports.subset hx) with h1 | h1
  · exact absurd (e ▸ mem_bothEnds.mp h1) (bd_out q hq)
  · exact List.inj_on_of_nodup_map bdNd h1 hq e

/-- **A disk on its boundary ports, closed by their other ends, is plane** (Section 14): the nodes of a disk whose ports
are the two ends of the internal ribbons `IO` and the boundary ports `Bd`, a disk on the ribbons of `Bd` in order, with
the outer row reading the other ends of `Bd` in reverse order, are plane rows. -/
theorem planarRows_of_diskOn {O : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)}
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO)
    (bdNd : (Bd.map Prod.fst).Nodup) (disk : DiskOn O (Bd.map Prod.fst)) :
    PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse]) := by
  have ndP := diskPorts_nodup ports nd bd_out bdNd
  have ndO : (O.map Prod.snd).flatten.Nodup := by rw [flatten_map_snd]; exact ndP
  obtain ⟨BO,hBO,BOsub,steps⟩ := disk (O.map Prod.snd) (by simp [List.map_map,Function.comp_def]) ndO
  -- the boundary row of the disk reads the boundary ports
  have hBd : BO = Bd := by
    have hlen : BO.length = Bd.length := by rw [← List.length_map (f := Prod.fst),hBO,List.length_map]
    refine List.ext_getElem hlen fun i h1 h2 => ?_
    have e : BO[i].1 = Bd[i].1 := by
      have := congrArg (fun l => l[i]?) hBO
      simpa [List.getElem?_map,h1,h2] using this
    exact diskPort_boundary ports bd_out bdNd (by rw [← flatten_map_snd]; exact BOsub _ (List.getElem_mem h1))
      (List.getElem_mem h2) e
  subst hBd
  rw [mate_eq_flipEnd']
  rcases BO with _ | ⟨x,B⟩
  · have planeO : RowsPlanar flipEnd' (O.map Prod.snd) := rowsPlanar_of_labelSteps steps ndO (fun r b h => by
      rw [flatten_map_snd] at h ⊢
      rcases List.mem_append.mp (ports.subset h) with h1 | h1
      · exact ports.symm.subset (List.mem_append_left _ ((mem_bothEnds (p := (r,!b))).mpr ((mem_bothEnds (p := (r,b))).mp h1)))
      · simp at h1) rowsPlanar_empty
    exact (planarRows_of_rowsPlanar planeO).add_nil
  · have all := (steps.append_rows [((x :: B).map flipEnd').reverse]).trans (closeSteps_row x B)
    have flat : (O.map Prod.snd ++ [((x :: B).map flipEnd').reverse]).flatten =
        O.flatMap Prod.snd ++ ((x :: B).map flipEnd').reverse := by simp [List.flatMap]
    refine planarRows_of_rowsPlanar (rowsPlanar_of_labelSteps all ?_ ?_ rowsPlanar_empty)
    · rw [flat]
      refine List.nodup_append.mpr ⟨ndP,?_,fun a ha c hc e => ?_⟩
      · refine List.nodup_reverse.mpr (List.Nodup.map (fun u v e => ?_) (List.Nodup.of_map Prod.fst bdNd))
        rw [← mate_mate_port u]; rw [← mate_mate_port v]; exact congrArg flipEnd' e
      · subst e
        simp only [List.mem_reverse,List.mem_map] at hc
        obtain ⟨q,hq,rfl⟩ := hc
        have := diskPort_boundary ports bd_out bdNd ha hq rfl
        exact absurd this (by obtain ⟨n,bb⟩ := q; cases bb <;> simp [flipEnd'])
    · intro r b h
      rw [flat] at h ⊢
      rcases List.mem_append.mp h with h1 | h1
      · rcases List.mem_append.mp (ports.subset h1) with h2 | h2
        · exact List.mem_append_left _ (ports.symm.subset (List.mem_append_left _ ((mem_bothEnds (p := (r,!b))).mpr ((mem_bothEnds (p := (r,b))).mp h2))))
        · refine List.mem_append_right _ ?_
          simp only [List.mem_reverse,List.mem_map]
          exact ⟨(r,b),h2,rfl⟩
      · simp only [List.mem_reverse,List.mem_map] at h1
        obtain ⟨q,hq,e⟩ := h1
        have hq' : (r,!b) = q := by
          obtain ⟨n,bb⟩ := q
          simp only [flipEnd',Prod.mk.injEq] at e
          obtain ⟨rfl,rfl⟩ := e
          simp
        exact List.mem_append_left _ (ports.symm.subset (List.mem_append_right _ (hq' ▸ hq)))

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **The drawing written by the fusion writer is plane** (Lemma 14.23): when the drawing is plane
and the disk is a disk on
the ribbons of its boundary ports in order, the written drawing, the fused owner on the boundary ports, is plane. -/
theorem fuseWrite_isPlanar (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO)
    (bdNd : (Bd.map Prod.fst).Nodup) (rowEq : (X.fusedNode m O IO Bd).1 = Bd)
    (disk : DiskOn O (Bd.map Prod.fst)) (planar : m.toMap.IsPlanar) :
    (X.fuseWrite m O IO Bd).toMap.IsPlanar := by
  classical
  have wf₁ : (m.extendWords (X.fuseMoreOf m O IO Bd)).WellFormed := m.wellFormed_extendWords wf _
  have hn₁ : (m.extendWords (X.fuseMoreOf m O IO Bd)).2.2.Perm (O ++ Z) := hn
  have hn' : (X.fuseWrite m O IO Bd).2.2.Perm ([X.fusedOwner m O IO Bd] ++ Z) := by
    show (eraseAll m.2.2 O ++ [X.fusedOwner m O IO Bd]).Perm _
    have := eraseAll_perm O hn
    rw [eraseAll_append_left] at this
    exact (this.append_right _).trans List.perm_append_comm
  have portsO := portList_of_ports ports
  refine Macro.isPlanar_of_regionSteps (m.extendWords (X.fuseMoreOf m O IO Bd)) _ wf₁ O
    [X.fusedOwner m O IO Bd] Z hn₁ hn' ?_ planar
  intro labR labX hR hX ndL mateL
  have ndR : labR.flatten.Nodup := by
    have := ndL
    rw [List.flatten_append] at this
    exact (List.nodup_append.mp this).1
  obtain ⟨BO,hBO,BOsub,steps⟩ := disk labR hR ndR
  have ndBO : BO.Nodup := List.Nodup.of_map Prod.fst (by rw [hBO]; exact bdNd)
  have names := names_flatten hR
  have namesX := names_flatten hX
  -- the labels of the disk off its boundary row
  have permR : labR.flatten.Perm (BO ++ labR.flatten.filter (fun x => !decide (x ∈ BO))) := by
    have h1 := List.filter_append_perm (fun x => decide (x ∈ BO)) labR.flatten
    have h2 : (labR.flatten.filter (fun x => decide (x ∈ BO))).Perm BO := by
      refine (List.perm_ext_iff_of_nodup (ndR.filter _) ndBO).mpr fun x => ?_
      simp only [List.mem_filter,decide_eq_true_eq]
      exact ⟨fun h => h.2,fun h => ⟨BOsub x h,h⟩⟩
    exact h1.symm.trans (h2.append_right _)
  have cInt : ∀ x ∈ labR.flatten.filter (fun x => !decide (x ∈ BO)),
      flipEnd' x ∈ labR.flatten.filter (fun x => !decide (x ∈ BO)) := by
    intro x hx
    simp only [List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not] at hx ⊢
    obtain ⟨hxR,hxB⟩ := hx
    have hxO : x.1 ∈ portList O := by rw [← names]; exact List.mem_map_of_mem hxR
    -- the ribbon of the label is internal
    have hxI : x.1 ∈ IO := by
      rcases List.mem_append.mp (portsO.subset hxO) with h | h
      · exact h
      rcases List.mem_append.mp h with h | h
      · exact h
      exfalso
      obtain ⟨y,hy,hyx⟩ : ∃ y ∈ BO, y.1 = x.1 := by
        have : x.1 ∈ BO.map Prod.fst := by rw [hBO]; exact h
        obtain ⟨y,hy,e⟩ := List.mem_map.mp this
        exact ⟨y,hy,e⟩
      have once : (labR.flatten.map Prod.fst).count x.1 = 1 := by
        rw [names,(portsO).count_eq]
        have xIO : x.1 ∉ IO := by
          obtain ⟨q,hq,e⟩ := List.mem_map.mp h
          rw [← e]; exact bd_out q hq
        simp [List.count_append,List.count_eq_zero_of_not_mem xIO,List.count_eq_one_of_mem bdNd h]
      exact hxB (eq_of_name_once ndR hxR (BOsub y hy) hyx.symm once ▸ hy)
    have two : 2 ≤ (portList O).count x.1 := by
      rw [(portsO).count_eq]
      have xBd : x.1 ∉ Bd.map Prod.fst := fun h => by
        obtain ⟨q,hq,e⟩ := List.mem_map.mp h
        exact bd_out q hq (e ▸ hxI)
      simp [List.count_append,List.count_eq_one_of_mem nd hxI,List.count_eq_zero_of_not_mem xBd]
    have notZ : x.1 ∉ portList Z := not_mem_rest_of_twice wf₁ hn₁ two
    have hm := mateL x.1 x.2 (by rw [List.flatten_append]; exact List.mem_append_left _ hxR)
    rw [List.flatten_append] at hm
    have hmR : flipEnd' x ∈ labR.flatten := by
      rcases List.mem_append.mp hm with h | h
      · exact h
      · exfalso
        apply notZ
        rw [← namesX]
        exact List.mem_map_of_mem (f := Prod.fst) (a := (x.1,!x.2)) h
    refine ⟨hmR,fun hB => ?_⟩
    have : (flipEnd' x).1 ∈ Bd.map Prod.fst := by rw [← hBO]; exact List.mem_map_of_mem hB
    obtain ⟨q,hq,e⟩ := List.mem_map.mp this
    exact bd_out q hq (by rw [e]; exact hxI)
  obtain ⟨ndL',mateL'⟩ := regionLabels_ok labR [BO] labX BO _ [] permR (by simp) ndL mateL cInt (by simp)
    (by simp) (by simp)
  refine ⟨[BO],BO,?_,ndL',mateL',steps,LabelSteps.refl _⟩
  simp [fusedOwner,rowEq,hBO]

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
