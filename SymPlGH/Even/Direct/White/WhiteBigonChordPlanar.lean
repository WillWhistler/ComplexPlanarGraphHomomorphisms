module

public import SymPlGH.Even.Direct.White.WhiteBigonChordLabels

/-!
# The move on a white bigon read as one chord keeps the drawing plane

See Theorem 14.10 and Lemma 14.23. When the legs of the two COPY nodes follow
the rotation at their vertices (the root of the deleted corner followed by the leg of the surviving one), the old region
of the chord, with its interior a disk on the inner sides `u`, `w` of the two strips or two disks, one on each,
contracts to the boundary row, and the written region contracts to the same row, or to the row `[e₁]` and the rest of
it when the interior is two disks: `ReplayTable.tag3WriteChordSeg_isPlanar`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner

/-- Two labels in two different rows of rows with distinct labels are different. -/
theorem ne_of_rows {α : Type} {rows A B C : List (List α)} {r s : List α} (nd : rows.flatten.Nodup)
    (h : rows = A ++ r :: (B ++ s :: C)) {x y : α} (hx : x ∈ r) (hy : y ∈ s) : x ≠ y := by
  subst h
  intro e
  subst e
  simp only [List.flatten_append, List.flatten_cons] at nd
  have h₁ := (List.nodup_append.mp nd).2.1
  exact (List.nodup_append.mp h₁).2.2 x hx x (by simp [hy]) rfl

/-- The labels of one row of rows with distinct labels are distinct. -/
theorem nodup_row {α : Type} {rows A B : List (List α)} {r : List α} (nd : rows.flatten.Nodup)
    (h : rows = A ++ r :: B) : r.Nodup := by
  subst h
  simp only [List.flatten_append, List.flatten_cons] at nd
  exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1

/-- The labels of a block of rows of rows with distinct labels are distinct. -/
theorem nodup_rows {α : Type} {rows A M B : List (List α)} (nd : rows.flatten.Nodup)
    (h : rows = A ++ (M ++ B)) : M.flatten.Nodup := by
  subst h
  simp only [List.flatten_append] at nd
  exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1

/-- The new labels of an unfolded chain come in mated pairs. -/
theorem chordFreshL_mated (ts : List SegTerm) : ∀ x ∈ chordFreshL ts, flipEnd' x ∈ chordFreshL ts := by
  intro x hx
  simp only [chordFreshL, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
  · left; refine ⟨t, ht, ?_⟩
    rcases h with rfl | rfl | rfl | rfl <;> simp [flipEnd']
  · right; refine ⟨t, ht, ?_⟩
    rcases h with rfl | rfl <;> simp [flipEnd']

/-- The new labels of an unfolded chain are distinct when its new names are. -/
theorem chordFreshL_nodup (ts : List SegTerm)
    (nd : (ts.flatMap (fun t => [t.ℓ, t.yo]) ++ ts.dropLast.map SegTerm.y).Nodup) : (chordFreshL ts).Nodup := by
  have e : chordFreshL ts = (ts.flatMap (fun t => [t.ℓ, t.yo]) ++ ts.dropLast.map SegTerm.y).flatMap
      (fun e => [(e, false), (e, true)]) := by
    simp [chordFreshL, List.flatMap_append, List.flatMap_map, List.flatMap_assoc, ← List.map_dropLast]
  rw [e]
  refine List.nodup_flatMap.mpr ⟨fun e _ => by simp, ?_⟩
  refine nd.pairwise_of_forall_ne fun a _ b _ ne => ?_
  simp only [Function.onFun]
  intro x hx hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with h | h <;> exact ne (congrArg Prod.fst h)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The move on a white bigon read as one chord keeps the drawing plane** (Theorem 14.10 and
Lemma 14.23): the legs of the
COPY node of `x` are, up to rotation, the root `rx` of the stem of the deleted `P`, the leg `lx₂` of the surviving `P`
and the others, and so at `y`; the interior is a disk on `u` and `w`, or two disks, one on `u` and one on `w`. -/
theorem tag3WriteChordSeg_isPlanar (m : Macro) (wf : m.WellFormed) (planar : m.toMap.IsPlanar)
    (legsX legsY IO : List ℕ) (Oold : List MacroVertex) (n : ChordNames) (e₀ aW : ℕ) (t₁ : SegTerm)
    (rest : List SegTerm) (r₁ : t₁.r = n.lx₂) (o₁ : t₁.out = n.d) (last : segFinish n.a' (t₁ :: rest) = n.c)
    (sub : (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n).Subperm m.2.2)
    (Oports : (portList Oold).Perm (IO ++ (IO ++ [n.u, n.w])))
    (freshSeg : ∀ t ∈ t₁ :: rest, t.ℓ ∉ m.2.1.map Prod.fst ∧ t.yo ∉ m.2.1.map Prod.fst ∧
      t.y ∉ m.2.1.map Prod.fst)
    (segNd : ((t₁ :: rest).flatMap (fun t => [t.ℓ, t.yo]) ++ (t₁ :: rest).dropLast.map SegTerm.y).Nodup)
    (ndX : legsX.Nodup) {LX : List ℕ} (rotX : legsX.IsRotated (n.rx :: n.lx₂ :: LX))
    (ndY : legsY.Nodup) {LY : List ℕ} (rotY : legsY.IsRotated (n.ry :: n.ly₁ :: LY))
    (uw : n.u ≠ n.w) (uIO : n.u ∉ IO)
    (disk : DiskOn Oold [n.u, n.w] ∨ ∃ Ou Ow, Oold.Perm (Ou ++ Ow) ∧ DiskOn Ou [n.u] ∧ DiskOn Ow [n.w]) :
    (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest m).toMap.IsPlanar := by
  set R := segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n with hRdef
  set R' := T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW (t₁ :: rest) with hR'def
  obtain ⟨l, hl, hsub⟩ := sub
  obtain ⟨X, hX⟩ := hsub.exists_perm_append
  have hn : m.2.2.Perm (R ++ X) := hX.trans (hl.append_right X)
  have hn' : (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest m).2.2.Perm (R' ++ X) :=
    (Macro.replaceRegion_nodes m R R' _ _ X hn).trans List.perm_append_comm
  have countU : (portList Oold).count n.u = 1 := by
    rw [List.perm_iff_count.mp Oports n.u]
    simp [List.count_append, List.count_eq_zero_of_not_mem uIO, uw]
  refine Macro.isPlanar_of_regionSteps_or_split m _ wf R R' X hn hn' ?_ planar
  intro labR labX hR hXl nd mate
  -- the names of all labels are ribbons of the drawing
  have nameIn : ∀ y ∈ (labR ++ labX).flatten, y.1 ∈ m.2.1.map Prod.fst := by
    intro y hy
    have hy' : y.1 ∈ ((labR ++ labX).map (List.map Prod.fst)).flatten := by
      rw [← List.map_flatten]; exact List.mem_map_of_mem hy
    rw [List.map_append, hR, hXl, ← List.map_append] at hy'
    obtain ⟨l', hl', hyl⟩ := List.mem_flatten.mp hy'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨q, hq, e⟩ := List.mem_map.mp hyl
    rw [← e]
    exact wf.ports v (hn.symm.subset hv) q hq
  -- the rows of the old region
  have hR₁ : labR.map (List.map Prod.fst) = (segCorners T.L n.d rest).map (fun v => v.2.map Prod.fst) ++
      (legsX :: legsY :: [n.rx, n.e₁, n.lx₁, n.u] :: [n.ly₂, n.w, n.ry, n.e₃] ::
        (Oold.map (fun v => v.2.map Prod.fst) ++
          [[n.lx₁, n.a, n.h₁], [n.ly₁, n.h₁, n.b], [n.ly₂, n.c, n.h₂], [n.lx₂, n.h₂, n.d]])) := by
    rw [hR]
    simp [hRdef, chordOld, chordFrame, chordCorners, copyNode, stripNode, cornerNode, Function.comp_def]
  obtain ⟨labSeg, l₀, rfl, hSeg, h₀⟩ := List.map_eq_append_iff.mp hR₁
  obtain ⟨rX, l₁, rfl, hrX, h₁⟩ := List.map_eq_cons_iff.mp h₀
  obtain ⟨rY, l₂, rfl, hrY, h₂⟩ := List.map_eq_cons_iff.mp h₁
  obtain ⟨rP, l₃, rfl, hr_p, h₃⟩ := List.map_eq_cons_iff.mp h₂
  obtain ⟨rQ, l₄, rfl, hrQ, h₄⟩ := List.map_eq_cons_iff.mp h₃
  obtain ⟨labO, l₅, rfl, hO, h₅⟩ := List.map_eq_append_iff.mp h₄
  obtain ⟨rA, l₆, rfl, hrA, h₆⟩ := List.map_eq_cons_iff.mp h₅
  obtain ⟨rB, l₇, rfl, hrB, h₇⟩ := List.map_eq_cons_iff.mp h₆
  obtain ⟨rC, l₈, rfl, hrC, h₈⟩ := List.map_eq_cons_iff.mp h₇
  obtain ⟨rD, l₉, rfl, hrD, h₉⟩ := List.map_eq_cons_iff.mp h₈
  obtain rfl : l₉ = [] := List.map_eq_nil_iff.mp h₉
  obtain ⟨s₀, s₁, s₂, s₃, rfl, hs₀, hs₁, hs₂, hs₃⟩ := four_of_map_fst hr_p
  obtain ⟨q₀, q₁, q₂, q₃, rfl, hq₀, hq₁, hq₂, hq₃⟩ := four_of_map_fst hrQ
  obtain ⟨c₀, c₁, c₂, rfl, hc₀, hc₁, hc₂⟩ := three_of_map_fst hrA
  obtain ⟨b₀, b₁, b₂, rfl, hb₀, hb₁, hb₂⟩ := three_of_map_fst hrB
  obtain ⟨d₀, d₁, d₂, rfl, hd₀, hd₁, hd₂⟩ := three_of_map_fst hrC
  obtain ⟨g₀, g₁, g₂, rfl, hg₀, hg₁, hg₂⟩ := three_of_map_fst hrD
  -- the rows with all labels, the region first
  set rows := labSeg ++ (rX :: rY :: [s₀, s₁, s₂, s₃] :: [q₀, q₁, q₂, q₃] ::
    (labO ++ [[c₀, c₁, c₂], [b₀, b₁, b₂], [d₀, d₁, d₂], [g₀, g₁, g₂]])) with hrows
  have ndAll : (rows ++ labX).flatten.Nodup := nd
  have ndR : rows.flatten.Nodup := by
    rw [List.flatten_append] at ndAll; exact (List.nodup_append.mp ndAll).1
  have ndXr : rX.Nodup := nodup_row ndR (A := labSeg) (B := rY :: [s₀, s₁, s₂, s₃] :: [q₀, q₁, q₂, q₃] ::
    (labO ++ [[c₀, c₁, c₂], [b₀, b₁, b₂], [d₀, d₁, d₂], [g₀, g₁, g₂]])) rfl
  have ndYr : rY.Nodup := nodup_row ndR (A := labSeg ++ [rX]) (B := [s₀, s₁, s₂, s₃] :: [q₀, q₁, q₂, q₃] ::
    (labO ++ [[c₀, c₁, c₂], [b₀, b₁, b₂], [d₀, d₁, d₂], [g₀, g₁, g₂]])) (by simp [hrows])
  have ndO : labO.flatten.Nodup := nodup_rows ndR (A := labSeg ++ [rX, rY, [s₀, s₁, s₂, s₃], [q₀, q₁, q₂, q₃]])
    (B := [[c₀, c₁, c₂], [b₀, b₁, b₂], [d₀, d₁, d₂], [g₀, g₁, g₂]]) (by simp [hrows])
  -- the COPY nodes read from the deleted roots
  obtain ⟨xr, xl, XA, hxr, hxl, mxr, mxl, rXrot, rXerase, nXerase⟩ :=
    copyRow_rotated ndXr hrX ndX rotX
  obtain ⟨yr, yl, YA, hyr, hyl, myr, myl, rYrot, rYerase, nYerase⟩ :=
    copyRow_rotated ndYr hrY ndY rotY
  -- the two ends of the ribbons of the region
  have f₁ : s₀ = flipEnd' xr := eq_flipEnd'_of_name (by rw [hs₀, hxr])
    (ne_of_rows ndR (A := labSeg) (r := rX) (B := [rY]) (s := [s₀, s₁, s₂, s₃])
      (C := [q₀, q₁, q₂, q₃] :: (labO ++ [[c₀, c₁, c₂], [b₀, b₁, b₂], [d₀, d₁, d₂], [g₀, g₁, g₂]]))
      (by simp [hrows]) mxr (by simp)).symm
  have f₂ : c₀ = flipEnd' s₂ := eq_flipEnd'_of_name (by rw [hc₀, hs₂])
    (ne_of_rows ndR (A := labSeg ++ [rX, rY]) (r := [s₀, s₁, s₂, s₃])
      (B := [q₀, q₁, q₂, q₃] :: labO) (s := [c₀, c₁, c₂])
      (C := [[b₀, b₁, b₂], [d₀, d₁, d₂], [g₀, g₁, g₂]])
      (by simp [hrows]) (by simp [hrows]) (by simp [hrows])).symm
  have f₃ : q₂ = flipEnd' yr := eq_flipEnd'_of_name (by rw [hq₂, hyr])
    (ne_of_rows ndR (A := labSeg ++ [rX]) (r := rY) (B := [[s₀, s₁, s₂, s₃]]) (s := [q₀, q₁, q₂, q₃])
      (C := labO ++ [[c₀, c₁, c₂], [b₀, b₁, b₂], [d₀, d₁, d₂], [g₀, g₁, g₂]])
      (by simp [hrows]) myr (by simp [hrows])).symm
  have f₄ : d₀ = flipEnd' q₀ := eq_flipEnd'_of_name (by rw [hd₀, hq₀])
    (ne_of_rows ndR (A := labSeg ++ [rX, rY, [s₀, s₁, s₂, s₃]]) (r := [q₀, q₁, q₂, q₃])
      (B := labO ++ [[c₀, c₁, c₂], [b₀, b₁, b₂]]) (s := [d₀, d₁, d₂])
      (C := [[g₀, g₁, g₂]])
      (by simp [hrows]) (by simp [hrows]) (by simp [hrows])).symm
  have f₅ : b₀ = flipEnd' yl := eq_flipEnd'_of_name (by rw [hb₀, hyl])
    (ne_of_rows ndR (A := labSeg ++ [rX]) (r := rY)
      (B := [[s₀, s₁, s₂, s₃], [q₀, q₁, q₂, q₃]] ++ labO ++ [[c₀, c₁, c₂]]) (s := [b₀, b₁, b₂])
      (C := [[d₀, d₁, d₂], [g₀, g₁, g₂]])
      (by simp [hrows]) myl (by simp [hrows])).symm
  have f₆ : b₁ = flipEnd' c₂ := eq_flipEnd'_of_name (by rw [hb₁, hc₂])
    (ne_of_rows ndR (A := labSeg ++ [rX, rY, [s₀, s₁, s₂, s₃], [q₀, q₁, q₂, q₃]] ++ labO) (r := [c₀, c₁, c₂])
      (B := []) (s := [b₀, b₁, b₂])
      (C := [[d₀, d₁, d₂], [g₀, g₁, g₂]])
      (by simp [hrows]) (by simp [hrows]) (by simp [hrows])).symm
  have f₇ : g₀ = flipEnd' xl := eq_flipEnd'_of_name (by rw [hg₀, hxl])
    (ne_of_rows ndR (A := labSeg) (r := rX)
      (B := [rY, [s₀, s₁, s₂, s₃], [q₀, q₁, q₂, q₃]] ++ labO ++ [[c₀, c₁, c₂], [b₀, b₁, b₂], [d₀, d₁, d₂]])
      (s := [g₀, g₁, g₂])
      (C := [])
      (by simp [hrows]) mxl (by simp [hrows])).symm
  have f₈ : g₁ = flipEnd' d₂ := eq_flipEnd'_of_name (by rw [hg₁, hd₂])
    (ne_of_rows ndR (A := labSeg ++ [rX, rY, [s₀, s₁, s₂, s₃], [q₀, q₁, q₂, q₃]] ++ labO
      ++ [[c₀, c₁, c₂], [b₀, b₁, b₂]]) (r := [d₀, d₁, d₂]) (B := []) (s := [g₀, g₁, g₂])
      (C := [])
      (by simp [hrows]) (by simp [hrows]) (by simp [hrows])).symm
  -- the corners of the rest of the segment
  have splitSeg := List.nodup_append.mp (show (labSeg.flatten ++ (rX :: rY :: [s₀, s₁, s₂, s₃] :: [q₀, q₁, q₂, q₃] ::
      (labO ++ [[c₀, c₁, c₂], [b₀, b₁, b₂], [d₀, d₁, d₂], [g₀, g₁, g₂]])).flatten).Nodup by
    simpa [hrows, List.flatten_append] using ndR)
  have g₂Seg : g₂ ∉ labSeg.flatten := fun h => splitSeg.2.2 g₂ h g₂ (by simp) rfl
  obtain ⟨cs, hcs, csR, csO⟩ := segCorners_labels T.L n.d rest labSeg g₂ hSeg hg₂
    (List.nodup_cons.mpr ⟨g₂Seg, splitSeg.1⟩)
  have scons : ∀ (s : ℕ) (t : SegTerm) (l : List SegTerm), segFinish s (t :: l) = segFinish t.out l := by
    intro s t l
    cases l with
    | nil => rfl
    | cons t' ts => exact segFinish_cons_cons s t t' ts
  have finish : segFinish n.d rest = n.c := by rw [← o₁, ← scons n.a' t₁ rest]; exact last
  have lastEq : (cs.getLast?.map Prod.snd).getD g₂ = flipEnd' d₁ := by
    have hname : ((cs.getLast?.map Prod.snd).getD g₂).1 = d₁.1 := by
      rw [cornerLast_name csO hg₂, finish, hd₁]
    refine eq_flipEnd'_of_name hname fun e => ?_
    cases hc : cs.getLast? with
    | none =>
        rw [hc] at e
        exact ne_of_rows ndR (A := labSeg ++ [rX, rY, [s₀, s₁, s₂, s₃], [q₀, q₁, q₂, q₃]] ++ labO ++
          [[c₀, c₁, c₂], [b₀, b₁, b₂]]) (B := []) (C := []) (by simp [hrows]) (show d₁ ∈ [d₀, d₁, d₂] by simp)
          (show g₂ ∈ [g₀, g₁, g₂] by simp) (by simpa using e.symm)
    | some c =>
        rw [hc] at e
        simp only [Option.map_some, Option.getD_some] at e
        have cm : c.2 ∈ labSeg.flatten := by
          rw [hcs]; exact mem_cornerRows_snd flipEnd' g₂ cs c (List.mem_of_getLast? hc)
        exact splitSeg.2.2 c.2 cm d₁ (by simp) e
  -- the interior: one disk on `u`, `w` or two disks
  have hp : Function.Involutive flipEnd' := flipEnd'_flipEnd'
  obtain ⟨ou, ow, hou, how, mou, mow, DR⟩ : ∃ ou ow : ℕ × Bool, ou.1 = n.u ∧ ow.1 = n.w ∧ ou ∈ labO.flatten ∧
      ow ∈ labO.flatten ∧ (LabelSteps flipEnd' labO [[ou, ow]] ∨ ∃ U W : List (List (ℕ × Bool)),
        labO.Perm (U ++ W) ∧ LabelSteps flipEnd' U [[ou]] ∧ LabelSteps flipEnd' W [[ow]]) := by
    rcases disk with dk | ⟨Ou, Ow, hOuw, dU, dW⟩
    · obtain ⟨BO, hBO, BOsub, stepsO⟩ := dk labO hO ndO
      obtain ⟨ou, ow, rfl, hou, how⟩ := two_of_map_fst hBO
      exact ⟨ou, ow, hou, how, BOsub ou (by simp), BOsub ow (by simp), Or.inl stepsO⟩
    · have fO := rowNames_forall₂_of_map_eq (List.map Prod.fst) (fun v : MacroVertex => v.2.map Prod.fst) labO Oold hO
      obtain ⟨lab', f', hperm⟩ := List.perm_comp_forall₂ hOuw.symm fO
      have names' := rowNames_map_eq_of_forall₂ (List.map Prod.fst) (fun v : MacroVertex => v.2.map Prod.fst) _ lab' f'
      rw [List.map_append] at names'
      obtain ⟨U, W, rfl, hU, hW⟩ := List.map_eq_append_iff.mp names'
      have ndUW : (U ++ W).flatten.Nodup := hperm.flatten.nodup_iff.mpr ndO
      rw [List.flatten_append] at ndUW
      obtain ⟨BU, hBU, BUsub, sU⟩ := dU U hU (List.nodup_append.mp ndUW).1
      obtain ⟨BW, hBW, BWsub, sW⟩ := dW W hW (List.nodup_append.mp ndUW).2.1
      obtain ⟨ou, rfl, hou'⟩ := List.map_eq_singleton_iff.mp hBU
      obtain ⟨ow, rfl, how'⟩ := List.map_eq_singleton_iff.mp hBW
      have memUW : ∀ z ∈ (U ++ W).flatten, z ∈ labO.flatten := fun z hz => hperm.flatten.subset hz
      refine ⟨ou, ow, hou', how', memUW ou ?_, memUW ow ?_, Or.inr ⟨U, W, hperm.symm, sU, sW⟩⟩
      · rw [List.flatten_append]; exact List.mem_append_left _ (BUsub ou (by simp))
      · rw [List.flatten_append]; exact List.mem_append_right _ (BWsub ow (by simp))
  -- the interior reads the mates of the inner sides of the strips
  have rowOf : ∀ z ∈ labO.flatten, ∃ O₁ O₂ row, labO = O₁ ++ row :: O₂ ∧ z ∈ row := by
    intro z hz
    obtain ⟨row, hrow, hzr⟩ := List.mem_flatten.mp hz
    obtain ⟨O₁, O₂, rfl⟩ := List.append_of_mem hrow
    exact ⟨O₁, O₂, row, rfl, hzr⟩
  have fu : ou = flipEnd' s₃ := by
    obtain ⟨O₁, O₂, row, hO₁, hz⟩ := rowOf ou mou
    refine eq_flipEnd'_of_name (by rw [hou, hs₃]) fun e => ?_
    exact ne_of_rows ndR (A := labSeg ++ [rX, rY]) (B := [q₀, q₁, q₂, q₃] :: O₁) (r := [s₀, s₁, s₂, s₃]) (s := row)
      (C := O₂ ++ [[c₀, c₁, c₂], [b₀, b₁, b₂], [d₀, d₁, d₂], [g₀, g₁, g₂]]) (by simp [hrows, hO₁]) (by simp) hz e.symm
  have fw : ow = flipEnd' q₁ := by
    obtain ⟨O₁, O₂, row, hO₁, hz⟩ := rowOf ow mow
    refine eq_flipEnd'_of_name (by rw [how, hq₁]) fun e => ?_
    exact ne_of_rows ndR (A := labSeg ++ [rX, rY, [s₀, s₁, s₂, s₃]]) (B := O₁) (r := [q₀, q₁, q₂, q₃]) (s := row)
      (C := O₂ ++ [[c₀, c₁, c₂], [b₀, b₁, b₂], [d₀, d₁, d₂], [g₀, g₁, g₂]]) (by simp [hrows, hO₁]) (by simp) hz e.symm
  -- the interior writing `e₁` in place of `u`
  have countO : (labO.flatten.map Prod.fst).count ou.1 = 1 := by rw [names_flatten hO, hou]; exact countU
  have onlyU : ∀ z ∈ labO.flatten, z ≠ ou → z.1 ≠ n.u := fun z hz hne e =>
    hne (eq_of_name_once ndO hz mou (by rw [e, hou]) (by rw [e, ← hou]; exact countO))
  set gr := renameLabel n.u n.e₁ (xor ou.2 s₁.2) with hgr
  have gou : gr ou = s₁ := renameLabel_self n.u n.e₁ ou s₁ hou hs₁
  have gow : gr ow = ow := renameLabel_off n.u n.e₁ _ ow (by rw [how]; exact Ne.symm uw)
  set E := labO.flatten.erase ou with hE
  have permO : labO.flatten.Perm (ou :: E) := List.perm_cons_erase mou
  have fixE : E.map gr = E := by
    conv_rhs => rw [← List.map_id E]
    refine List.map_congr_left fun z hz => ?_
    obtain ⟨hne, hmem⟩ := (List.Nodup.mem_erase_iff ndO).mp hz
    exact renameLabel_off n.u n.e₁ _ z (onlyU z hmem hne)
  set labO' := labO.map (List.map gr) with hlabO'
  have permO' : labO'.flatten.Perm (s₁ :: E) := by
    rw [hlabO', ← List.map_flatten]
    have := permO.map gr
    rwa [List.map_cons, gou, fixE] at this
  -- the labels of the unfolded segment
  have csLen : cs.length = rest.length := by
    have := congrArg List.length csR; simpa using this
  obtain ⟨y₁L, tsR, tsL_eq, lastX, last_y, tsR_fst⟩ : ∃ (y₁L : ℕ × Bool)
      (tsR : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))),
      chordTermsL q₃ ((t₁ :: rest).map SegTerm.xOut) (flipEnd' xl :: cs.map Prod.fst) (g₂ :: cs.map Prod.snd) =
        (flipEnd' xl, (t₁.ℓ, false), (t₁.yo, false), y₁L, g₂) :: tsR ∧
      termsLastX g₂ tsR = flipEnd' d₁ ∧ termsLastY y₁L tsR = q₃ ∧ tsR.map (·.1) = cs.map Prod.fst := by
    cases rest with
    | nil =>
        obtain rfl : cs = [] := List.length_eq_zero_iff.mp csLen
        refine ⟨q₃, [], rfl, ?_, rfl, rfl⟩
        simpa [termsLastX] using lastEq
    | cons t₂ rest' =>
        obtain ⟨c, cs', rfl⟩ : ∃ c cs', cs = c :: cs' := by
          match cs, csLen with
          | c :: cs', _ => exact ⟨c, cs', rfl⟩
        have hr : ((c :: cs').map Prod.fst).length = ((t₂ :: rest').map SegTerm.xOut).length := by simpa using csLen
        have ho : ((c :: cs').map Prod.snd).length = ((t₂ :: rest').map SegTerm.xOut).length := by simpa using csLen
        have gl := chordTermsL_getLast q₃ ((t₂ :: rest').map SegTerm.xOut) _ _ (by simp) hr ho
        refine ⟨(t₁.y, false), chordTermsL q₃ ((t₂ :: rest').map SegTerm.xOut) ((c :: cs').map Prod.fst)
          ((c :: cs').map Prod.snd), by simp [chordTermsL, SegTerm.xOut], ?_, ?_,
          chordTermsL_fst q₃ _ _ _ hr ho⟩
        · rw [← lastEq]
          unfold termsLastX
          rw [List.getLast?_map] at gl
          cases h : (chordTermsL q₃ ((t₂ :: rest').map SegTerm.xOut) ((c :: cs').map Prod.fst)
            ((c :: cs').map Prod.snd)).getLast? with
          | none => rw [h] at gl; simp at gl
          | some w =>
              rw [h] at gl
              simp only [Option.map_some, Option.getD_some]
              cases h' : (c :: cs').getLast? with
              | none => simp at h'
              | some c' =>
                  rw [h'] at gl
                  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at gl
                  simp [gl.2]
        · unfold termsLastY
          rw [List.getLast?_map] at gl
          cases h : (chordTermsL q₃ ((t₂ :: rest').map SegTerm.xOut) ((c :: cs').map Prod.fst)
            ((c :: cs').map Prod.snd)).getLast? with
          | none => rw [h] at gl; simp at gl
          | some w =>
              rw [h] at gl
              cases h' : (c :: cs').getLast? with
              | none => simp at h'
              | some c' =>
                  rw [h'] at gl
                  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at gl
                  simp [gl.1]
  -- the new labels of the region
  set unf := termRows flipEnd' (flipEnd' c₁) (flipEnd' q₁)
    (chordTermsL q₃ ((t₁ :: rest).map SegTerm.xOut) (flipEnd' xl :: cs.map Prod.fst) (g₂ :: cs.map Prod.snd))
    with hunf
  set labR' := [rX.erase xr, rY.erase yr] ++ labO' ++ ([flipEnd' yl, d₁, b₂] :: unf) with hlabR'
  have lastOut : ((t₁ :: rest).map SegTerm.xOut).getLast?.map SegTerm.x = some n.c := by
    rw [List.getLast?_map, Option.map_map]
    have hl : ((t₁ :: rest).getLast?.map SegTerm.out).getD n.a' = n.c := last
    obtain ⟨t, ht⟩ : ∃ t, (t₁ :: rest).getLast? = some t :=
      ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil t₁ rest)⟩
    rw [ht] at hl ⊢
    simpa [SegTerm.xOut] using hl
  have nUnf : unf.map (List.map Prod.fst) =
      (T.unfoldNodes e₀ aW n.a n.w n.c n.e₃ ((t₁ :: rest).map SegTerm.xOut)).map (fun v => v.2.map Prod.fst) := by
    rw [← hq₃]
    refine (T.unfoldNodes_labelNames e₀ aW q₃ ((t₁ :: rest).map SegTerm.xOut) n.a n.w n.c _ _ (flipEnd' c₁)
      (flipEnd' q₁) (by simp [flipEnd', hc₁]) (by simp [flipEnd', hq₁]) ?_ ?_ lastOut).symm
    · simp only [List.map_cons, List.map_map]
      refine congrArg₂ List.cons (by simp [flipEnd', hxl, r₁, SegTerm.xOut]) ?_
      rw [← List.map_map]
      have := csR
      simp only [List.map_map] at this ⊢
      rw [show (Prod.fst ∘ Prod.fst : (ℕ × Bool) × (ℕ × Bool) → ℕ) = fun c => c.1.1 from rfl, this]
      simp [Function.comp_def, SegTerm.xOut]
    · simp only [List.map_cons, List.map_map]
      refine congrArg₂ List.cons (by simp [hg₂, o₁, SegTerm.xOut]) ?_
      have := csO
      rw [show (Prod.fst ∘ Prod.snd : (ℕ × Bool) × (ℕ × Bool) → ℕ) = fun c => c.2.1 from rfl, this]
      simp [Function.comp_def, SegTerm.xOut]
  have nO' : labO'.map (List.map Prod.fst) = (chordInterior n Oold).map (fun v => v.2.map Prod.fst) := by
    have e₁ : (chordInterior n Oold).map (fun v => v.2.map Prod.fst) =
        (Oold.map (fun v => v.2.map Prod.fst)).map (List.map (ReplayTable.loopRename n.u n.e₁)) := by
      simp [chordInterior, renameNode, List.map_map, Function.comp_def, ReplayTable.loopRename]
    have e₂ : labO'.map (List.map Prod.fst) =
        (labO.map (List.map Prod.fst)).map (List.map (ReplayTable.loopRename n.u n.e₁)) := by
      simp only [hlabO', List.map_map]
      refine List.map_congr_left fun l _ => ?_
      simp only [Function.comp_apply, List.map_map]
      refine List.map_congr_left fun z _ => ?_
      simp only [Function.comp_apply, hgr]
      exact renameLabel_fst n.u n.e₁ _ z
    rw [e₂, hO, ← e₁]
  have nR' : labR'.map (List.map Prod.fst) = R'.map (fun v => v.2.map Prod.fst) := by
    simp only [hlabR', hR'def, chordUnfolded, List.map_append, List.map_cons, List.map_nil]
    rw [nO', nUnf, nXerase, nYerase]
    simp [copyNode, cornerNode, flipEnd', hyl, hd₁, hb₂, Function.comp_def]
  -- the labels kept, dropped and written
  set segL := cs.map Prod.fst ++ cs.map Prod.snd ++ (g₂ :: cs.map Prod.snd).dropLast.map flipEnd' with hsegL
  set Common := XA ++ YA ++ [xl, flipEnd' xl, yl, flipEnd' yl, s₁, q₁, q₃, c₁, b₂, d₁, g₂] ++ E ++ segL with hCommon
  set Int := [xr, flipEnd' xr, yr, flipEnd' yr, s₂, flipEnd' s₂, q₀, flipEnd' q₀, c₂, flipEnd' c₂, d₂, flipEnd' d₂,
    s₃, flipEnd' s₃] with hInt
  have pR : rows.flatten.Perm (Common ++ Int) := by
    rw [List.perm_iff_count]; intro z
    have k₁ := rXrot.perm.count_eq z
    have k₂ := rYrot.perm.count_eq z
    have k₃ := permO.count_eq z
    have k₄ := (cornerRows_flatten flipEnd' g₂ cs).count_eq z
    rw [← hcs] at k₄
    rw [fu] at k₃
    simp only [hrows, hCommon, hInt, hsegL, List.flatten_append, List.flatten_cons, List.flatten_nil, List.count_append,
      List.count_cons, List.count_nil, List.append_nil, List.cons_append, List.nil_append, f₁, f₂, f₃, f₄, f₅, f₆, f₇,
      f₈] at k₁ k₂ k₃ k₄ ⊢
    omega
  have pR' : labR'.flatten.Perm (Common ++ chordFreshL ((t₁ :: rest).map SegTerm.xOut)) := by
    rw [List.perm_iff_count]; intro z
    have k₁ := rXerase.perm.count_eq z
    have k₂ := rYerase.perm.count_eq z
    have k₃ := permO'.count_eq z
    have k₄ := (termRows_chordTermsL_flatten q₃ ((t₁ :: rest).map SegTerm.xOut) (flipEnd' xl :: cs.map Prod.fst)
      (g₂ :: cs.map Prod.snd) (flipEnd' c₁) (flipEnd' q₁) (by simp) (by simp [csLen]) (by simp [csLen])).count_eq z
    rw [← hunf] at k₄
    simp only [hCommon, hsegL, hlabR', List.flatten_append, List.flatten_cons, List.flatten_nil, List.count_append,
      List.count_cons, List.count_nil, List.append_nil, List.cons_append, List.nil_append, List.dropLast_cons_cons,
      List.map_cons, flipEnd'_flipEnd'] at k₁ k₂ k₃ k₄ ⊢
    omega
  have cInt : ∀ x ∈ Int, flipEnd' x ∈ Int := by
    intro x hx
    simp only [hInt, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [flipEnd'_flipEnd']
  have ndFresh : (chordFreshL ((t₁ :: rest).map SegTerm.xOut)).Nodup := by
    refine chordFreshL_nodup _ ?_
    simpa [List.flatMap_map, List.map_dropLast, Function.comp_def, SegTerm.xOut] using segNd
  have freshNames : ∀ x ∈ chordFreshL ((t₁ :: rest).map SegTerm.xOut), ∀ y ∈ (rows ++ labX).flatten, x.1 ≠ y.1 := by
    intro x hx y hy e
    have yN := nameIn y hy
    rw [← e] at yN
    simp only [chordFreshL, List.mem_append, List.mem_flatMap, List.map_map] at hx
    rcases hx with ⟨t, ht, hxt⟩ | ⟨t, ht, hxt⟩
    · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      obtain ⟨fℓ, fyo, -⟩ := freshSeg t₀ ht₀
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxt
      rcases hxt with rfl | rfl | rfl | rfl
      · exact fℓ yN
      · exact fℓ yN
      · exact fyo yN
      · exact fyo yN
    · rw [← List.map_dropLast] at ht
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      obtain ⟨-, -, fy⟩ := freshSeg t₀ (List.dropLast_subset _ ht₀)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxt
      rcases hxt with rfl | rfl
      · exact fy yN
      · exact fy yN
  obtain ⟨nd', mate'⟩ := regionLabels_ok rows labR' labX Common Int _ pR pR' nd mate cInt
    (chordFreshL_mated _) ndFresh freshNames
  -- the two regions contract
  have oldRows : LabelSteps flipEnd' rows ((rX :: rY :: [flipEnd' xr, s₁, s₂, s₃] :: [q₀, q₁, flipEnd' yr, q₃] ::
      [flipEnd' s₂, c₁, c₂] :: [flipEnd' yl, flipEnd' c₂, b₂] :: [flipEnd' q₀, d₁, d₂] ::
      [flipEnd' xl, flipEnd' d₂, g₂] :: (labO ++ cornerRows flipEnd' g₂ cs))) := by
    refine .perm _ _ _ ?_ (.refl _)
    rw [hrows, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, hcs]
    rw [List.perm_iff_count]; intro z
    simp only [List.count_cons, List.count_append, List.count_nil]
    omega
  have newRows : LabelSteps flipEnd' labR' ((rX.erase xr) :: (rY.erase yr) ::
      [flipEnd' xl, q₁, (t₁.ℓ, false), (t₁.yo, false)] :: [flipEnd' (t₁.yo, false), y₁L] ::
      [flipEnd' (t₁.ℓ, false), c₁, g₂] :: [flipEnd' yl, d₁, b₂] ::
      (labO' ++ termRows flipEnd' g₂ y₁L tsR)) := by
    refine .perm _ _ _ ?_ (.refl _)
    rw [hlabR', hunf, tsL_eq]
    simp only [termRows, flipEnd'_flipEnd']
    rw [List.perm_iff_count]; intro z
    simp only [List.count_cons, List.count_append, List.count_nil, List.nil_append, List.cons_append,
      List.singleton_append]
    omega
  have B_eq : chordBoundary ((tsR.map (·.1)).reverse) XA s₁ c₁ b₂ YA q₃ =
      chordBoundary ((cs.map Prod.fst).reverse) XA s₁ c₁ b₂ YA q₃ := by rw [tsR_fst]
  rcases DR with stepsO | ⟨U, W, hUW, sU, sW⟩
  · -- one disk: both regions contract to the boundary row
    have stepsO' : LabelSteps flipEnd' labO' [[s₁, ow]] := by
      have := stepsO.relabel gr (fun z => renameLabel_flip n.u n.e₁ _ z)
      simpa [hlabO', gou, gow] using this
    rw [fu, fw] at stepsO
    rw [fw] at stepsO'
    refine ⟨labR', [], chordBoundary ((cs.map Prod.fst).reverse) XA s₁ c₁ b₂ YA q₃, nR', nd', mate', ?_, Or.inl ?_⟩
    · simp only [List.nil_append]
      refine oldRows.trans (.rotate _ (xr :: xl :: XA) _ _ rXrot (LabelSteps.rotate_second rYrot ?_))
      exact chordOld_steps_one flipEnd' hp cs lastEq labO stepsO
    · simp only [List.nil_append]
      refine newRows.trans (.rotate _ (xl :: XA) _ _ rXerase (LabelSteps.rotate_second rYerase ?_))
      rw [← B_eq]
      exact chordNew_steps_one flipEnd' tsR lastX last_y labO' stepsO'
  · -- two disks: the new region contracts to `[e₁]` and the rest of the boundary row
    have sU' : LabelSteps flipEnd' (U.map (List.map gr)) [[s₁]] := by
      simpa [gou] using sU.relabel gr (fun z => renameLabel_flip n.u n.e₁ _ z)
    have sW' : LabelSteps flipEnd' (W.map (List.map gr)) [[ow]] := by
      simpa [gow] using sW.relabel gr (fun z => renameLabel_flip n.u n.e₁ _ z)
    have hUW' : labO'.Perm (U.map (List.map gr) ++ W.map (List.map gr)) := by
      rw [hlabO', ← List.map_append]; exact hUW.map _
    rw [fu] at sU
    rw [fw] at sW sW'
    refine ⟨labR', [s₁], [c₁, b₂] ++ YA ++ [q₃] ++ (cs.map Prod.fst).reverse ++ XA, nR', nd', mate', ?_,
      Or.inr ⟨List.cons_ne_nil _ _, by simp, ?_⟩⟩
    · refine oldRows.trans (.rotate _ (xr :: xl :: XA) _ _ rXrot (LabelSteps.rotate_second rYrot ?_))
      refine .perm _ ((xr :: xl :: XA) :: (yr :: yl :: YA) :: [flipEnd' xr, s₁, s₂, s₃] :: [q₀, q₁, flipEnd' yr, q₃] ::
        [flipEnd' s₂, c₁, c₂] :: [flipEnd' yl, flipEnd' c₂, b₂] :: [flipEnd' q₀, d₁, d₂] ::
        [flipEnd' xl, flipEnd' d₂, g₂] :: ((U ++ W) ++ cornerRows flipEnd' g₂ cs)) _
        (by
          exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
            (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (hUW.append_right _))))))))) ?_
      refine (chordOld_steps_two flipEnd' hp cs lastEq U W sU sW).trans (.rotate _ _ [] _ ?_ (.refl _))
      simpa [chordBoundary, List.append_assoc] using
        isRotated_swap_append ((cs.map Prod.fst).reverse ++ XA) ([s₁, c₁, b₂] ++ YA ++ [q₃])
    · refine newRows.trans (.rotate _ (xl :: XA) _ _ rXerase (LabelSteps.rotate_second rYerase ?_))
      refine .perm _ ((xl :: XA) :: (yl :: YA) :: [flipEnd' xl, q₁, (t₁.ℓ, false), (t₁.yo, false)] ::
        [flipEnd' (t₁.yo, false), y₁L] :: [flipEnd' (t₁.ℓ, false), c₁, g₂] :: [flipEnd' yl, d₁, b₂] ::
        ((U.map (List.map gr) ++ W.map (List.map gr)) ++ termRows flipEnd' g₂ y₁L tsR)) _
        (by
          exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
            (List.Perm.cons _ (hUW'.append_right _))))))) ?_
      rw [← tsR_fst]
      exact chordNew_steps_two flipEnd' tsR lastX last_y _ _ sU' sW'



end ReplayTable

end SymPlGH.Record.Direct
