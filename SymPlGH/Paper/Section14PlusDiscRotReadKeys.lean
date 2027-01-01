module

public import SymPlGH.Paper.Section14PlusDiscRotReadHeads

/-!
# The key of the reader of a segment of the current of a side (Section 14.10, Lemma 14.47)

In the disc of the map of a rotated form with the seams, the reader at the target of the image of the segment `u` of the
current of a side `s` that is a map (`u` a port of the dual string) is the reader at the source of the inclusion of the
side (`u = 0`) or of the seam `u`; its first variable, counted in the disc, is where the keys `rotDiscKeysS` list
`.trans i s u` (`rotRead_key`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)

variable (Cat K r) in
/-- **The seams have the shapes of their sides**, and each is a map exactly where its side is. -/
def SeamsShape (i : ℕ) (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P))) : Prop :=
  ∀ x ∈ ss, SidePieceShape Cat K r i 0 3 x.1 ∧ x.1.isSome = oR.isSome ∧
    SidePieceShape Cat K r i 1 2 x.2 ∧ x.2.isSome = oL.isSome

theorem seamsShape_of_seamsOf {cands : Bool → List Letter} {i : ℕ} {oR oL : Option (RotSide P)}
    {D : List (ℕ × Bool)} {m k : ℕ} {ss : List (Option (RotSide P) × Option (RotSide P))}
    (h : seamsOf Cat r.program (Record.discLeg Cat K r) cands i oR oL D m k = some ss) :
    SeamsShape Cat K r i oR oL ss := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨hR, hL⟩ := (seamsOf_specS m k h).2 t ss[t] (List.getElem?_eq_getElem ht)
  obtain ⟨sR, eR⟩ := sidePieceShape_of_seamSide hR
  obtain ⟨sL, eL⟩ := sidePieceShape_of_seamSide hL
  exact ⟨sR, eR, sL, eL⟩

variable {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
include hi

theorem seamLeavesOne_length {oR oL : Option (RotSide P)} {x : Option (RotSide P) × Option (RotSide P)}
    (h : SidePieceShape Cat K r i 0 3 x.1 ∧ x.1.isSome = oR.isSome ∧
      SidePieceShape Cat K r i 1 2 x.2 ∧ x.2.isSome = oL.isSome) :
    (seamLeavesOne x).length = (if oL.isSome then 3 else 0) + (if oR.isSome then 3 else 0) := by
  obtain ⟨sR, eR, sL, eL⟩ := h
  simp only [seamLeavesOne, List.length_append, sR.incl_len hi (by decide), sR.adj_len hi (by decide),
    sL.incl_len hi (by decide), sL.adj_len hi (by decide), eR, eL]
  cases oL.isSome <;> cases oR.isSome <;> rfl

theorem seamsLeavesS_take_length {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
    (h : SeamsShape Cat K r i oR oL ss) (t : ℕ) (ht : t ≤ ss.length) :
    (seamsLeavesS (ss.take t)).length = t * ((if oL.isSome then 3 else 0) + (if oR.isSome then 3 else 0)) := by
  rw [show seamsLeavesS (ss.take t) = (ss.take t).flatMap seamLeavesOne from by
    unfold seamsLeavesS; rfl]
  rw [length_flatMap_block seamLeavesOne _ (ss.take t)
    (fun x hx => seamLeavesOne_length hi (h x (List.mem_of_mem_take hx)))]
  simp [Nat.min_eq_left ht]

omit hi in
theorem getElem?_six_mid {α : Type} (A B C D E F : List α) {j : ℕ} {x : α} (h : C[j]? = some x) :
    (A ++ B ++ C ++ D ++ E ++ F)[A.length + B.length + j]? = some x := by
  have hj : j < C.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp),
    List.length_append, show A.length + B.length + j - (A.length + B.length) = j by omega, h]

omit hi in
theorem getElem?_six_snd0 {α : Type} (A B C D E F : List α) {x : α} (h : B[0]? = some x) :
    (A ++ B ++ C ++ D ++ E ++ F)[A.length]? = some x := by
  have h' := getElem?_six_mid [] A B (C ++ D) E F (j := 0) h
  simpa [List.append_assoc] using h'

omit hi in
theorem getElem?_six_snd {α : Type} (A B C D E F : List α) {j : ℕ} {x : α} (h : B[j]? = some x) :
    (A ++ B ++ C ++ D ++ E ++ F)[A.length + j]? = some x := by
  have h' := getElem?_six_mid [] A B (C ++ D) E F (j := j) h
  simpa [List.append_assoc] using h'

omit hi in
theorem getElem?_six_fst {α : Type} (A B C D E F : List α) {j : ℕ} {x : α} (h : A[j]? = some x) :
    (A ++ B ++ C ++ D ++ E ++ F)[j]? = some x := by
  have h' := getElem?_six_mid [] [] A (B ++ C ++ D) E F (j := j) h
  simpa [List.append_assoc] using h'

variable {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))} {c₁ c₂ : List Item}
  {dJ : Disc Letter (Section14Composite.Piece P)}

/-- **The target of the image of the segment `u` of the current of the side `s`.** -/
def rotSideSI (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P))) (n : ℕ) (s : Bool)
    (u : ℕ) : DiscTarget :=
  if s then rotSideSIR oR oL ss n u else rotSideSIL oR oL ss n u

/-- **The keys of the disc of a map of a rotated form with the seams, given its sides.** -/
def rotKeysS (i n n' : ℕ) (oR oL : Option (RotSide P)) (dk : List PlusVarKey) : List PlusVarKey :=
  rotSideInclKeys (Record.discLeg Cat K r) i 0 true n oR ++ rotSideInclKeys (Record.discLeg Cat K r) i 1 false n oL ++
    (seamOrder n' oR.isSome oL.isSome).flatMap
      (fun sm => seamKeys i sm.1 sm.2 (seamCtrA sm.1 sm.2) (seamCtrI sm.1 sm.2)) ++
    rotSideAdjKeys (Record.discLeg Cat K r) i 2 oL ++ rotSideAdjKeys (Record.discLeg Cat K r) i 3 oR ++ dk

/-- **The key of the reader of a segment of the current of a side**: the first variable of the target of the image of
the segment `u` of the current of a present side `s` in the disc of the map of a rotated form with the seams carries the
key `.trans i s u`. -/
theorem rotRead_key (hR : SidePieceShape Cat K r i 0 3 oR) (hL : SidePieceShape Cat K r i 1 2 oL)
    (hS : SeamsShape Cat K r i oR oL ss) (hss : ss.length + 1 = (rotPorts Cat r.program c₁).length)
    (hn : dualPorts (Cat.ports r.program c₁) ≠ []) (s : Bool) {u : ℕ}
    (hu : u < (dualPorts (Cat.ports r.program c₁)).length) (hside : (if s then oR else oL).isSome = true)
    (dk : List PlusVarKey) :
    (rotKeysS (Cat := Cat) (K := K) (r := r) i (Cat.ports r.program c₁).length (rotPorts Cat r.program c₁).length
      oR oL dk)[wireBaseV (𝐅 (rotDisc' Cat r.program oR oL ss c₁ c₂ dJ))
        (rotSideSI oR oL ss (dualPorts (Cat.ports r.program c₁)).length s u).1 0]? = some (.trans i s u) := by
  have hlen : (dualPorts (Cat.ports r.program c₁)).length = (Cat.ports r.program c₁).length := by simp [dualPorts]
  have hpos : 0 < (Cat.ports r.program c₁).length := by
    rw [← hlen]; exact List.length_pos_of_ne_nil hn
  have hrp : (rotPorts Cat r.program c₁).length = (dualPorts (Cat.ports r.program c₁)).length := by
    rw [rotPorts_eq_of_ne Cat r.program hn]
  have iR := hR.inclKeys hi (by decide) true hpos
  have iL := hL.inclKeys hi (by decide) false hpos
  have lR := hR.incl_len hi (by decide)
  have lL := hL.incl_len hi (by decide)
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · cases s with
    | true =>
        obtain ⟨sp, rfl⟩ := Option.isSome_iff_exists.mp (by simpa using hside)
        simp only [rotSideSI, ↓reduceIte, rotSideSIR]
        rw [wb_readR0]
        unfold rotKeysS
        apply getElem?_six_fst
        rw [iR]; rfl
    | false =>
        obtain ⟨sp, rfl⟩ := Option.isSome_iff_exists.mp (by simpa using hside)
        simp only [rotSideSI, Bool.false_eq_true, ↓reduceIte, rotSideSIL]
        rw [wb_readL0]
        have hA : (sideLeaves true oR).length =
            (rotSideInclKeys (Record.discLeg Cat K r) i 0 true (Cat.ports r.program c₁).length oR).length := by
          rw [lR, iR]; cases oR.isSome <;> rfl
        rw [hA]
        unfold rotKeysS
        apply getElem?_six_snd0
        rw [iL]; rfl
  · -- a seam
    have ht : u - 1 < ss.length := by omega
    have hx : ss.getD (u - 1) (none, none) ∈ ss := by
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
    obtain ⟨sR, eR, sL, eL⟩ := hS _ hx
    have hsum : (sideLeaves true oR).length + (sideLeaves true oL).length =
        (rotSideInclKeys (Record.discLeg Cat K r) i 0 true (Cat.ports r.program c₁).length oR).length +
          (rotSideInclKeys (Record.discLeg Cat K r) i 1 false (Cat.ports r.program c₁).length oL).length := by
      rw [lR, lL, iR, iL]; cases oR.isSome <;> cases oL.isSome <;> rfl
    have htake := seamsLeavesS_take_length hi hS (u - 1) ht.le
    have hkey := seamKeys_getElem_trans (rotPorts Cat r.program c₁).length oR.isSome oL.isSome i
      (m := u) (by omega) (by omega) s (by cases s <;> simpa using hside)
    have hu1 : u - 1 + 1 < (rotPorts Cat r.program c₁).length := by omega
    cases s with
    | true =>
        obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp (show (ss.getD (u - 1) (none, none)).1.isSome from by
          rw [eR]; simpa using hside)
        have hne : u ≠ 0 := by omega
        have hlt : u < (dualPorts (Cat.ports r.program c₁)).length := hu
        obtain ⟨spR, rfl⟩ := Option.isSome_iff_exists.mp (show oR.isSome from by simpa using hside)
        simp only [rotSideSI, ↓reduceIte, rotSideSIR, hne, hlt, rotSeamPath, rotWrapPath]
        have e := wb_readRm Cat r.program (some spR) oL ss c₁ dJ c₂ hss hu1 sp hsp
        simp only [List.append_assoc] at e ⊢
        rw [e, Nat.add_assoc _ (seamsLeavesS _).length, hsum, htake, Nat.add_assoc, Nat.add_assoc]
        unfold rotKeysS
        apply getElem?_six_mid
        rw [← hkey]
        congr 1
        simp only [sL.adj_len hi (by decide), sL.incl_len hi (by decide), sR.adj_len hi (by decide), eL, eR,
          Option.isSome_some]
        cases oL.isSome <;> simp <;> omega
    | false =>
        obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp (show (ss.getD (u - 1) (none, none)).2.isSome from by
          rw [eL]; simpa using hside)
        have hne : u ≠ 0 := by omega
        have hlt : u < (dualPorts (Cat.ports r.program c₁)).length := hu
        obtain ⟨spL, rfl⟩ := Option.isSome_iff_exists.mp (show oL.isSome from by simpa using hside)
        simp only [rotSideSI, Bool.false_eq_true, ↓reduceIte, rotSideSIL, hne, hlt, rotSeamPath, rotWrapPath]
        have e := wb_readLm Cat r.program oR (some spL) ss c₁ dJ c₂ hss hu1 sp hsp
        simp only [List.append_assoc] at e ⊢
        rw [e, Nat.add_assoc _ (seamsLeavesS _).length, hsum, htake]
        unfold rotKeysS
        apply getElem?_six_mid
        rw [← hkey]
        congr 1
        simp only [sL.adj_len hi (by decide), eL, Option.isSome_some]
        simp

/-- **The inclusion read at the target of the image of a segment of the current of a present side** stands at the start
of the front of the part before the pairing, with its reader on its first leg. -/
theorem rotRead_head (hR : SidePieceShape Cat K r i 0 3 oR) (hL : SidePieceShape Cat K r i 1 2 oL)
    (hS : SeamsShape Cat K r i oR oL ss) (hss : ss.length + 1 = (rotPorts Cat r.program c₁).length)
    (hn : dualPorts (Cat.ports r.program c₁) ≠ []) (s : Bool) {u : ℕ}
    (hu : u < (dualPorts (Cat.ports r.program c₁)).length) (hside : (if s then oR else oL).isSome = true) :
    ∃ (ji : ℕ) (kI : Fin P.R.signature.coupons) (b₀ : Letter) (v : Word), ji < 2 ∧
      ReadHead Cat r.program (rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program c₁) dJ)
        (portLens (Cat.plusProgram r.program) (Cat.ports r.program c₁)).sum
        (rotSideSI oR oL ss (dualPorts (Cat.ports r.program c₁)).length s u).1
        (Cat.wrapOcc r.program (Record.discLeg Cat K r i ji) kI [b₀] v) := by
  have hrp : (rotPorts Cat r.program c₁).length = (dualPorts (Cat.ports r.program c₁)).length := by
    rw [rotPorts_eq_of_ne Cat r.program hn]
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · cases s with
    | true =>
        obtain ⟨sp, rfl⟩ := Option.isSome_iff_exists.mp (by simpa using hside)
        obtain ⟨⟨kI, b₀, v, -, he⟩, -⟩ := hR
        refine ⟨0, kI, b₀, v, by decide, ?_⟩
        simp only [rotSideSI, ↓reduceIte, rotSideSIR]
        rw [← he]
        exact readHead_inclR Cat r.program oL ss c₁ dJ sp
    | false =>
        obtain ⟨sp, rfl⟩ := Option.isSome_iff_exists.mp (by simpa using hside)
        obtain ⟨⟨kI, b₀, v, -, he⟩, -⟩ := hL
        refine ⟨1, kI, b₀, v, by decide, ?_⟩
        simp only [rotSideSI, Bool.false_eq_true, ↓reduceIte, rotSideSIL]
        rw [← he]
        exact readHead_inclL Cat r.program oR ss c₁ dJ sp
  · have ht : u - 1 < ss.length := by omega
    have hx : ss.getD (u - 1) (none, none) ∈ ss := by
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
    obtain ⟨sR, eR, sL, eL⟩ := hS _ hx
    have hne : u ≠ 0 := by omega
    have hu1 : u - 1 + 1 < (dualPorts (Cat.ports r.program c₁)).length := by omega
    cases s with
    | true =>
        obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp (show (ss.getD (u - 1) (none, none)).1.isSome from by
          rw [eR]; simpa using hside)
        obtain ⟨spR, rfl⟩ := Option.isSome_iff_exists.mp (show oR.isSome from by simpa using hside)
        rw [hsp] at sR
        obtain ⟨⟨kI, b₀, v, -, he⟩, -⟩ := sR
        refine ⟨0, kI, b₀, v, by decide, ?_⟩
        simp only [rotSideSI, ↓reduceIte, rotSideSIR, hne, hu, rotSeamPath, rotWrapPath]
        rw [← he]
        have := readHead_seamR Cat r.program (some spR) oL ss c₁ dJ hn hu1 sp hsp
        simpa only [List.append_assoc] using this
    | false =>
        obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp (show (ss.getD (u - 1) (none, none)).2.isSome from by
          rw [eL]; simpa using hside)
        obtain ⟨spL, rfl⟩ := Option.isSome_iff_exists.mp (show oL.isSome from by simpa using hside)
        rw [hsp] at sL
        obtain ⟨⟨kI, b₀, v, -, he⟩, -⟩ := sL
        refine ⟨1, kI, b₀, v, by decide, ?_⟩
        simp only [rotSideSI, Bool.false_eq_true, ↓reduceIte, rotSideSIL, hne, hu, rotSeamPath, rotWrapPath]
        rw [← he]
        have := readHead_seamL Cat r.program oR (some spL) ss c₁ dJ hn hu1 sp hsp
        simpa only [List.append_assoc] using this

/-- **The variables of the disc of the map of the form inside the disc of the node**: past as many variables as the
keys of the node list before the keys of the disc of the map. -/
theorem rotKeysS_pre (hR : SidePieceShape Cat K r i 0 3 oR) (hL : SidePieceShape Cat K r i 1 2 oL)
    (hS : SeamsShape Cat K r i oR oL ss) {n n' : ℕ} (hn : 0 < n) (hss : ss.length + 1 = n') (dk : List PlusVarKey) :
    ∃ pre : List PlusVarKey, rotKeysS (Cat := Cat) (K := K) (r := r) i n n' oR oL dk = pre ++ dk ∧
      pre.length = (sideLeaves true oR).length + (sideLeaves true oL).length + (seamsLeavesS ss).length +
        (sideLeaves false oL).length + (sideLeaves false oR).length := by
  refine ⟨rotSideInclKeys (Record.discLeg Cat K r) i 0 true n oR ++ rotSideInclKeys (Record.discLeg Cat K r) i 1 false n oL ++
    (seamOrder n' oR.isSome oL.isSome).flatMap
      (fun sm => seamKeys i sm.1 sm.2 (seamCtrA sm.1 sm.2) (seamCtrI sm.1 sm.2)) ++
    rotSideAdjKeys (Record.discLeg Cat K r) i 2 oL ++ rotSideAdjKeys (Record.discLeg Cat K r) i 3 oR, rfl, ?_⟩
  have hSK := length_flatMap_block (seamBlock i oR.isSome oL.isSome) _ ((List.range (n' - 1)).map (· + 1))
    (fun a _ => seamBlock_length i oR.isSome oL.isSome a)
  rw [← seamKeys_flat] at hSK
  have hsl := seamsLeavesS_take_length hi hS ss.length le_rfl
  rw [List.take_length] at hsl
  simp only [List.length_append, hSK, List.length_map, List.length_range, hsl,
    hR.inclKeys hi (by decide) true hn, hL.inclKeys hi (by decide) false hn,
    hR.adjKeys_len hi (by decide), hL.adjKeys_len hi (by decide),
    hR.incl_len hi (by decide), hL.incl_len hi (by decide), hR.adj_len hi (by decide), hL.adj_len hi (by decide)]
  have : n' - 1 = ss.length := by omega
  rw [this]
  cases oR.isSome <;> cases oL.isSome <;> simp <;> omega

end SymPlGH.Paper.Section14Record
