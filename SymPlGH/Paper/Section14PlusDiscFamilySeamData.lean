module

public import SymPlGH.Paper.Section14PlusDiscFamilySeamToks
public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapSide

/-!
# The seams of the disc of the map of a rotated form from its symbolic sides (Lemma 14.36)

The inclusions and adjoints at the seams (`seamsOf`) depend on a side only through its side and the current of the wire
of its target; both are read from the symbolic side (`sCur`, the letter of a leaf read back from its address). The
current transported past the ports of `Y^∨` from the `m`-th on is the current carried past the references of the dual
first items from the `m`-th on. So the symbolic data of the disc with the seams is the symbolic data of the disc
(`rotMapData`) with the seams computed seam by seam from it (`rotMapDataS_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

/-! ## All options present -/

section OptAll

variable {α β : Type}

/-- **The values of a list of pairs of options**, where all of them are present. -/
def optAll : List (Option α × Option β) → Option (List (α × β))
  | [] => some []
  | p :: l => p.1.bind fun a => p.2.bind fun b => (optAll l).map fun r => (a, b) :: r

theorem optAll_map {α' β' : Type} (f : α → α') (g : β → β') :
    ∀ l : List (Option α × Option β),
      (optAll l).map (List.map fun p => (f p.1, g p.2)) = optAll (l.map fun p => (p.1.map f, p.2.map g))
  | [] => rfl
  | (a, b) :: l => by
      cases a <;> cases b <;> simp [optAll, ← optAll_map f g l, Option.map_map, Function.comp_def]

end OptAll

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter)

/-! ## The seams from the symbolic sides -/

/-- The letter of the datum whose leaf has the address `n`. -/
def letterAtAddr (n : ℕ) : Letter := Cat.letters.getD (n - (Cat.n0 ws + 1)) (0, false)

/-- **The current of the wire of the target of a symbolic side**, read from the leaf of its first letter. -/
def sCur (sp : SRotSide P) : ℕ := (letterAtAddr Cat ws (sp.adj.tgt.headD (0, false)).1).1

/-- **The seam `m` of one symbolic side**, past the references `us` from the `m`-th on. -/
noncomputable def sSeamSide (i ji ja m : ℕ) (us : List (ℕ × Bool)) : Option (SRotSide P) → Option (Option (SRotSide P))
  | none => some none
  | some sp => (seamAt Cat ws leg cands i ji ja sp.side (Cat.trR ws (us.drop m) (sCur Cat ws sp))).map
      fun o => some (sRotSideOf Cat ws o)

/-- The seams `1, …, n` of the two symbolic sides, each possibly undefined. -/
noncomputable def sSeamsL (i : ℕ) (sR sL : Option (SRotSide P)) (us : List (ℕ × Bool)) (n : ℕ) :
    List (Option (Option (SRotSide P)) × Option (Option (SRotSide P))) :=
  (List.range n).map fun t => (sSeamSide Cat ws leg cands i 0 3 (t + 1) us sR, sSeamSide Cat ws leg cands i 1 2 (t + 1) us sL)

/-- **The symbolic data of the disc with the seams, from the symbolic data of the disc.** -/
noncomputable def rotMapDataS2 (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (i tR tL j k : ℕ) :
    Option (Option (SRotSide P) × Option (SRotSide P) × List (SSeam P) × List Item × List Item) :=
  (rotMapData Cat ws leg K legs tR tL j k i).bind fun d =>
    (optAll (sSeamsL Cat ws leg cands i d.1 d.2.1 (dualPorts (d.2.2.1.map itemRef)) (d.2.2.1.length - 1))).map
      fun ss => (d.1, d.2.1, ss, d.2.2.1, d.2.2.2)

variable {Cat ws leg cands}

theorem seamsOf_optAll (i : ℕ) (oR oL : Option (RotSide P)) (D : List (ℕ × Bool)) :
    ∀ (n m : ℕ), seamsOf Cat ws leg cands i oR oL D m n =
      optAll ((List.range n).map fun t =>
        (seamSide Cat ws leg cands i 0 3 (m + t) D oR, seamSide Cat ws leg cands i 1 2 (m + t) D oL))
  | 0, _ => rfl
  | n + 1, m => by
      rw [seamsOf, List.range_succ_eq_map, List.map_cons, List.map_map, optAll, seamsOf_optAll i oR oL D n (m + 1)]
      simp only [Nat.add_zero, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

theorem letterAtAddr_leafAddr {a : Letter} (ha : a ∈ Cat.letters) : letterAtAddr Cat ws (Cat.leafAddr ws a) = a := by
  unfold letterAtAddr PlusCatalogue.leafAddr
  rw [show Cat.n0 ws + 1 + Cat.letters.idxOf a - (Cat.n0 ws + 1) = Cat.letters.idxOf a by omega,
    List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem ha), List.getElem_idxOf]

/-- **The current read from a symbolic side read from its strings is that of the side.** -/
theorem sCur_of_spec {K : RecordKit} {i ji ja : ℕ} {Yf uS uT : Word} {sp : RotSide P}
    (h : SideSpec Cat ws leg K i ji ja Yf uS uT (some sp)) : sCur Cat ws (sRotSideOf Cat ws sp) = sideCur sp := by
  obtain ⟨a, b, N, x, y, -, -, -, -, -, -, -, hb, -, -, rfl⟩ := h
  have hm : (Cat.trW (WordNode.dualWord Yf) N, true) ∈ Cat.letters := Cat.wl_listed b _ (by rw [hb]; simp)
  simp only [sCur, sRotSideOf, sPieceOf, sideCur, hb, sLets, sLet, List.map_cons, List.map_nil, List.headD_cons]
  rw [letterAtAddr_leafAddr hm]

theorem seamSide_sym {i ji ja m : ℕ} {D us : List (ℕ × Bool)} {o : Option (RotSide P)}
    (hcur : ∀ sp, o = some sp → sCur Cat ws (sRotSideOf Cat ws sp) = sideCur sp)
    (htr : ∀ M, Cat.trF ws (D.drop m) M = Cat.trR ws (us.drop m) M) :
    (seamSide Cat ws leg cands i ji ja m D o).map (Option.map (sRotSideOf Cat ws)) =
      sSeamSide Cat ws leg cands i ji ja m us (o.map (sRotSideOf Cat ws)) := by
  cases o with
  | none => rfl
  | some sp =>
      simp only [seamSide, sSeamSide, Option.map_some, Option.map_map, htr, hcur sp rfl]
      rfl

theorem rotPorts_of_ne (c : List Item) (h : dualPorts (Cat.ports ws c) ≠ []) :
    rotPorts Cat ws c = dualPorts (Cat.ports ws c) := by
  unfold rotPorts; split <;> simp_all

theorem dualPorts_map_flatRef (l : List (ℕ × Bool)) :
    dualPorts (l.map (Cat.flatRef ws)) = (dualPorts l).map (Cat.flatRef ws) := by
  simp [dualPorts, List.map_reverse, PlusCatalogue.flatRef]

/-- **The ports of `Y^∨` from the `m`-th on, `m ≥ 1`, transport as the references of the dual items from the `m`-th
on.** -/
theorem trF_rotPorts_drop (c₁ : List Item) (hc : c₁.all (itemIsNode ws) = true) {m : ℕ} (hm : 1 ≤ m) (M : ℕ) :
    Cat.trF ws ((rotPorts Cat ws c₁).drop m) M = Cat.trR ws ((dualPorts (c₁.map itemRef)).drop m) M := by
  have hv : ∀ a ∈ c₁.map itemRef, a.1 < ws.length := itemRef_lt ws c₁ hc
  have hp : Cat.ports ws c₁ = (c₁.map itemRef).map (Cat.flatRef ws) := ports_eq_flatRef Cat ws c₁ hc
  cases c₁ with
  | nil =>
      have : rotPorts Cat ws [] = [(Cat.emptyAddr ws, false)] := rfl
      rw [this, List.drop_of_length_le (by simp; omega)]
      simp [dualPorts, PlusCatalogue.trF, PlusCatalogue.trR]
  | cons it c =>
      have hne : dualPorts (Cat.ports ws (it :: c)) ≠ [] := by
        rw [hp]; simp [dualPorts]
      have hr : rotPorts Cat ws (it :: c) = (dualPorts ((it :: c).map itemRef)).map (Cat.flatRef ws) := by
        rw [rotPorts_of_ne _ hne, hp, dualPorts_map_flatRef]
      rw [hr, ← List.map_drop]
      refine trF_flatRef Cat ws _ (fun a ha => ?_) M
      obtain ⟨b, hb, he⟩ := mem_dualPorts (List.mem_of_mem_drop ha)
      rw [← he]; exact hv b hb

theorem length_rotPorts (c₁ : List Item) (hc : c₁.all (itemIsNode ws) = true) :
    (rotPorts Cat ws c₁).length - 1 = c₁.length - 1 := by
  have hp : Cat.ports ws c₁ = (c₁.map itemRef).map (Cat.flatRef ws) := ports_eq_flatRef Cat ws c₁ hc
  cases c₁ with
  | nil => rfl
  | cons it c =>
      have hne : dualPorts (Cat.ports ws (it :: c)) ≠ [] := by
        rw [hp]; simp [dualPorts]
      rw [rotPorts_of_ne _ hne, hp]; simp [dualPorts]

/-- **The seams of the symbolic sides are the symbolic seams of the sides.** -/
theorem seamsOf_sym (i : ℕ) (oR oL : Option (RotSide P)) (c₁ : List Item) (hc : c₁.all (itemIsNode ws) = true)
    (hR : ∀ sp, oR = some sp → sCur Cat ws (sRotSideOf Cat ws sp) = sideCur sp)
    (hL : ∀ sp, oL = some sp → sCur Cat ws (sRotSideOf Cat ws sp) = sideCur sp) :
    (seamsOf Cat ws leg cands i oR oL (rotPorts Cat ws c₁) 1 ((rotPorts Cat ws c₁).length - 1)).map
        (List.map (symSeam Cat ws)) =
      optAll (sSeamsL Cat ws leg cands i (oR.map (sRotSideOf Cat ws)) (oL.map (sRotSideOf Cat ws))
        (dualPorts (c₁.map itemRef)) (c₁.length - 1)) := by
  rw [seamsOf_optAll, length_rotPorts c₁ hc]
  have e := optAll_map (Option.map (sRotSideOf Cat ws)) (Option.map (sRotSideOf Cat ws))
    ((List.range (c₁.length - 1)).map fun t =>
      (seamSide Cat ws leg cands i 0 3 (1 + t) (rotPorts Cat ws c₁) oR,
        seamSide Cat ws leg cands i 1 2 (1 + t) (rotPorts Cat ws c₁) oL))
  have hs : (List.map (symSeam Cat ws)) = (List.map fun p : Option (RotSide P) × Option (RotSide P) =>
      (p.1.map (sRotSideOf Cat ws), p.2.map (sRotSideOf Cat ws))) := rfl
  rw [hs, e, sSeamsL, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, Nat.add_comm 1 t]
  rw [seamSide_sym hR (trF_rotPorts_drop c₁ hc (by omega)), seamSide_sym hL (trF_rotPorts_drop c₁ hc (by omega))]

theorem sideCur_of_rotSidePieces {K : RecordKit} {i ji ja : ℕ} {Yf uS uT : Word} {o : Option (RotSide P)}
    (h : rotSidePieces Cat ws leg K i ji ja Yf uS uT = some o) :
    ∀ sp, o = some sp → sCur Cat ws (sRotSideOf Cat ws sp) = sideCur sp := by
  rintro sp rfl
  exact sCur_of_spec (rotSidePieces_spec Cat ws leg h)

/-- **The symbolic data of the disc with the seams is computed from the symbolic data of the disc.** -/
theorem rotMapDataS_eq (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (i tR tL j k : ℕ) :
    rotMapDataS Cat ws leg cands K legs i tR tL j k = rotMapDataS2 Cat ws leg cands K legs i tR tL j k := by
  unfold rotMapDataS rotMapDataS2 rotSeamData rotMapData
  rcases legs tR with _ | lR
  · rfl
  rcases legs tL with _ | lL
  · rfl
  rcases legs j with _ | lJ
  · rfl
  simp only []
  rcases splitItems ws k lJ.2 with _ | cJ <;>
    rcases splitItems ws ((itemsWord ws lR.1).length - k) lR.1 with _ | cR <;>
    rcases splitItems ws ((itemsWord ws lL.1).length - k) lL.1 with _ | cL <;>
    rcases splitItems ws k lL.2 with _ | cLt <;> rcases splitItems ws k lR.2 with _ | cRt <;>
    try rfl
  simp only []
  split_ifs with hc
  · rcases hR : rotSidePieces Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
        (itemsWord ws cR.1) (itemsWord ws cRt.2) with _ | oR <;>
      rcases hL : rotSidePieces Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
        (itemsWord ws cL.1) (itemsWord ws cLt.2) with _ | oL <;> try rfl
    simp only [Option.map_map, Option.bind_some]
    rw [← seamsOf_sym i oR oL cJ.1 hc (sideCur_of_rotSidePieces hR) (sideCur_of_rotSidePieces hL),
      Option.map_map]
    rfl
  · rfl

end SymPlGH.Paper.Section14Record
