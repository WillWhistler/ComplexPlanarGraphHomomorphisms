module

public import SymPlGH.Paper.Section14PlusDiscRotSidesEntries
public import SymPlGH.Paper.Section14PlusDiscFamilyRotPlaced

/-!
# The letter entries of the sides and the seams are placed in the disc (Section 14.10, Lemma 14.47)

Every target of an entry of the sides and the seams of the map of a rotated form (`rotSidesSym`) is a letter of the cup
of a wrap, of the inclusion of a side or of a seam, or of the adjoint of a side; each of these is a part of the term of
the disc with the seams, a map of the kinds. So every entry reads its part (`rotSidesEntries_placed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## The values of the images -/

section Vals

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {α : Type}

/-- A value of the images: a port image or a segment image of one of the two sides. -/
def ImgVal (pI : ℕ → ℕ → α) (sIR sIL : ℕ → α) (v : α) : Prop :=
  (∃ t u, v = pI t u) ∨ (∃ m, v = sIR m) ∨ ∃ m, v = sIL m

variable {pI : ℕ → ℕ → α} {sIR sIL : ℕ → α}

theorem sideTbImg_val (n : ℕ) (sI : ℕ → α) (hs : ∀ m, ImgVal pI sIR sIL (sI m)) (t o : ℕ) (x : ℕ × ℕ) :
    ImgVal pI sIR sIL (sideTbImg n pI sI t o x) := by
  unfold sideTbImg
  split_ifs <;> first | exact Or.inl ⟨_, _, rfl⟩ | exact hs _

theorem sideTfImg_val (sI : ℕ → α) (hs : ∀ m, ImgVal pI sIR sIL (sI m)) :
    ∀ (D : List (ℕ × Bool)) (t o : ℕ) (x : ℕ × ℕ), ImgVal pI sIR sIL (sideTfImg Cat ws pI sI D t o x)
  | [], t, o, x => hs t
  | [a], t, o, x => sideTbImg_val _ sI hs t o x
  | a :: b :: L, t, o, x => by
      unfold sideTfImg
      split_ifs
      · exact Or.inl ⟨_, _, rfl⟩
      · exact sideTfImg_val sI hs (b :: L) _ _ x
      · exact sideTbImg_val _ sI hs _ _ x
      · exact Or.inl ⟨_, _, rfl⟩

theorem sideImgO_val (sI : ℕ → α) (hs : ∀ m, ImgVal pI sIR sIL (sI m)) (D : List (ℕ × Bool)) (o : ℕ) :
    ∀ (s : Option (ℕ × ℕ)) (x : ℕ × ℕ), ImgVal pI sIR sIL (sideImgO Cat ws pI sI D o s x)
  | none, x => Or.inl ⟨_, _, rfl⟩
  | some _, x => by
      simp only [sideImgO, sideImgT]
      split_ifs <;> first | exact Or.inl ⟨_, _, rfl⟩ | exact hs _ | exact sideTfImg_val Cat ws sI hs D _ _ x

/-- **Every image of a letter of the sides is a port image or a segment image.** -/
theorem rotSidesImg_val (D : List (ℕ × Bool)) (sR sL : Option (ℕ × ℕ)) (o oB : ℕ) (x : ℕ × ℕ) :
    ImgVal pI sIR sIL (rotSidesImg Cat ws pI sIR sIL D sR sL o oB x) := by
  have hR : ∀ m, ImgVal pI sIR sIL (sIR m) := fun m => Or.inr (Or.inl ⟨m, rfl⟩)
  have hL : ∀ m, ImgVal pI sIR sIL (sIL m) := fun m => Or.inr (Or.inr ⟨m, rfl⟩)
  unfold rotSidesImg
  split_ifs
  · rw [List.getD_eq_getElem?_getD]
    cases h : (srcWO sIR sR ++ srcWO sIL sL)[x.1 - o]? with
    | none => exact hR 0
    | some v =>
        have hv := List.mem_of_getElem? h
        cases sR <;> cases sL <;> simp [srcWO] at hv <;> (first | (rw [hv]; exact hR 0) | (rw [hv]; exact hL 0) |
          (rcases hv with hv | hv <;> rw [hv] <;> first | exact hR 0 | exact hL 0))
  · unfold layerImg
    split_ifs
    · exact hR 0
    · exact sideImgO_val Cat ws sIL hL D _ sL x
    · exact sideImgO_val Cat ws sIR hR D _ sR x
    · exact hL _

end Vals

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝔻" => Disc Letter (Piece P)
local notation "𝐊" => plusKinds Cat ws

/-! ## The wraps and the seams in the family -/

theorem getD_tail {γ : Type} (l : List γ) (m : ℕ) (d : γ) : l.tail.getD m d = l.getD (m + 1) d := by
  cases l <;> simp

/-- **The wrap `m` with the seam `m + 1` inside it.** -/
theorem rotWraps'_seamAt (oR oL : Option (RotSide P)) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (D : List (ℕ × Bool)) (Δ : 𝔻) (m : ℕ),
      m + 1 < D.length → ∃ q δ, FamDiscAt (rotWraps' Cat ws oR oL ss D Δ) (seamWrapSteps ss m)
        (rotWrap Cat ws oR oL q (seamDisc Cat oR oL (ss.getD m (none, none)) δ))
  | _, [], _, _, h => by simp at h
  | _, [_], _, _, h => by simp at h
  | ss, q :: q' :: rest, Δ, 0, _ => by
      refine ⟨q, rotWraps' Cat ws oR oL ss.tail (q' :: rest) Δ, ?_⟩
      rw [rotWraps', seamWrapSteps]
      cases ss <;> exact .self
  | ss, q :: q' :: rest, Δ, m + 1, h => by
      obtain ⟨q₁, δ, hf⟩ := rotWraps'_seamAt oR oL ss.tail (q' :: rest) Δ m (by simp at h ⊢; omega)
      rw [getD_tail] at hf
      refine ⟨q₁, δ, ?_⟩
      rw [rotWraps', seamWrapSteps, List.append_assoc]
      exact .wrap (rotPlaced_seam Cat oR oL _ hf)

/-- **The disc inside all the wraps.** -/
theorem rotWraps'_inner (oR oL : Option (RotSide P)) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (D : List (ℕ × Bool)) (Δ : 𝔻),
      D ≠ [] → FamDiscAt (rotWraps' Cat ws oR oL ss D Δ) (seamInnerSteps ss D.length) Δ
  | _, [], _, h => absurd rfl h
  | ss, [q], Δ, _ => .wrap .self
  | ss, q :: q' :: rest, Δ, _ => by
      rw [rotWraps', show (q :: q' :: rest).length = rest.length + 2 from rfl, seamInnerSteps, List.append_assoc]
      have ih := rotWraps'_inner oR oL ss.tail (q' :: rest) Δ (by simp)
      exact .wrap (rotPlaced_seam Cat oR oL _ ih)

/-! ## The targets are parts of the disc -/

variable (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P))) (c₁ c₂ : List Item)
  (dJ : 𝔻)

local notation "𝐃" => rotDisc' Cat ws oR oL ss c₁ c₂ dJ

/-- A target at a map of the kinds of the disc. -/
def AtomAt (d : 𝔻) (v : DiscTarget) : Prop := ∃ a, (d.term 𝐊).sub v.1 = some (.atom a)

theorem rotPorts_eq_of_ne {c : List Item} (h : dualPorts (Cat.ports ws c) ≠ []) :
    rotPorts Cat ws c = dualPorts (Cat.ports ws c) := by
  unfold rotPorts; split
  · rename_i h'; exact absurd h' h
  · rfl

theorem atomAt_cup (hn : dualPorts (Cat.ports ws c₁) ≠ []) {t : ℕ} (ht : t < (dualPorts (Cat.ports ws c₁)).length)
    (u : ℕ) : AtomAt Cat ws 𝐃 (rotWrapPath oR oL ss t ++ [Step.compL, Step.tens_r], u, 0) := by
  obtain ⟨q, δ, h⟩ := rotPlaced_path Cat ws oR oL ss c₁ c₂ dJ ht
  exact ⟨_, by rw [Term.sub_append _ _ _ _ (FamDiscAt.sub (K := 𝐊) h)]; rfl⟩

theorem atomAt_PI (hn : dualPorts (Cat.ports ws c₁) ≠ []) (t u : ℕ) :
    AtomAt Cat ws 𝐃 (rotSidesPI oR oL ss (dualPorts (Cat.ports ws c₁)).length t u) := by
  have hlen : 0 < (dualPorts (Cat.ports ws c₁)).length := List.length_pos_of_ne_nil hn
  exact atomAt_cup Cat ws oR oL ss c₁ c₂ dJ hn (by omega) _

/-- **The seams of a side that is a map are maps.** -/
def SeamsShaped (n : ℕ) : Prop :=
  ∀ m, m + 1 < n → (oR.isSome → (ss.getD m (none, none)).1.isSome) ∧ (oL.isSome → (ss.getD m (none, none)).2.isSome)

theorem atomAt_SIR (hn : dualPorts (Cat.ports ws c₁) ≠ [])
    (hss : SeamsShaped oR oL ss (dualPorts (Cat.ports ws c₁)).length) (m : ℕ) :
    AtomAt Cat ws 𝐃 (rotSideSIR oR oL ss (dualPorts (Cat.ports ws c₁)).length m) := by
  have hlen : 0 < (dualPorts (Cat.ports ws c₁)).length := List.length_pos_of_ne_nil hn
  have hrp := rotPorts_eq_of_ne Cat ws hn
  cases oR with
  | none => exact atomAt_cup Cat ws none oL ss c₁ c₂ dJ hn hlen 0
  | some sp =>
      unfold rotSideSIR
      split_ifs with h0 hm
      · cases oL <;> exact ⟨_, rfl⟩
      · -- the inclusion of the right side at the seam `m`
        obtain ⟨hR, -⟩ := hss (m - 1) (by omega)
        obtain ⟨q, δ, hf⟩ := rotWraps'_seamAt Cat ws (some sp) oL ss (rotPorts Cat ws c₁)
          (adjL Cat (some sp) oL (adjR Cat (some sp) oL dJ)) (m - 1) (by rw [hrp]; omega)
        have hf' : FamDiscAt (rotDisc' Cat ws (some sp) oL ss c₁ c₂ dJ) _ _ := FamDiscAt.pairing (rotPlaced_incl Cat (some sp) oL hf)
        generalize hs : ss.getD (m - 1) (none, none) = s at hR hf' ⊢
        obtain ⟨s1, s2⟩ := s
        have hs1 : s1.isSome := hR rfl
        obtain ⟨sp', rfl⟩ := Option.isSome_iff_exists.mp hs1
        refine ⟨sp'.incl, ?_⟩
        simp only [rotSeamPath, rotWrapPath]
        have hsub := FamDiscAt.sub (K := 𝐊) hf'
        rw [show [Step.compL] ++ inclPre (some sp) ++ inclPre oL ++ seamWrapSteps ss (m - 1) ++
            [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ inclPre s2 ++ inclPre s2 ++ inclPre (some sp') ++
            [Step.compL, Step.tens_l] =
          (Step.compL :: (inclPre (some sp) ++ inclPre oL ++ seamWrapSteps ss (m - 1))) ++
            ([Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ inclPre s2 ++ inclPre s2 ++ inclPre (some sp') ++
              [Step.compL, Step.tens_l]) by simp]
        rw [Term.sub_append _ _ _ _ hsub]
        cases s2 <;> rfl
      · -- the adjoint of the right side
        have hf := rotWraps'_inner Cat ws (some sp) oL ss (rotPorts Cat ws c₁)
          (adjL Cat (some sp) oL (adjR Cat (some sp) oL dJ)) (by rw [hrp]; exact hn)
        have hf' : FamDiscAt (rotDisc' Cat ws (some sp) oL ss c₁ c₂ dJ) _ _ := FamDiscAt.pairing (rotPlaced_incl Cat (some sp) oL hf)
        refine ⟨sp.adj, ?_⟩
        have hsub := FamDiscAt.sub (K := 𝐊) hf'
        rw [hrp] at hsub
        simp only [rotBottomPath]
        rw [show [Step.compL] ++ inclPre (some sp) ++ inclPre oL ++ seamInnerSteps ss (dualPorts (Cat.ports ws c₁)).length ++
            inclPre oL ++ [Step.compL, Step.tens_l] =
          (Step.compL :: (inclPre (some sp) ++ inclPre oL ++ seamInnerSteps ss (dualPorts (Cat.ports ws c₁)).length)) ++
            (inclPre oL ++ [Step.compL, Step.tens_l]) by simp]
        rw [Term.sub_append _ _ _ _ hsub]
        cases oL <;> rfl

theorem atomAt_SIL (hn : dualPorts (Cat.ports ws c₁) ≠ [])
    (hss : SeamsShaped oR oL ss (dualPorts (Cat.ports ws c₁)).length) (m : ℕ) :
    AtomAt Cat ws 𝐃 (rotSideSIL oR oL ss (dualPorts (Cat.ports ws c₁)).length m) := by
  have hlen : 0 < (dualPorts (Cat.ports ws c₁)).length := List.length_pos_of_ne_nil hn
  have hrp := rotPorts_eq_of_ne Cat ws hn
  cases oL with
  | none => exact atomAt_cup Cat ws oR none ss c₁ c₂ dJ hn hlen 0
  | some sp =>
      unfold rotSideSIL
      split_ifs with h0 hm
      · cases oR <;> exact ⟨_, rfl⟩
      · obtain ⟨-, hL⟩ := hss (m - 1) (by omega)
        obtain ⟨q, δ, hf⟩ := rotWraps'_seamAt Cat ws oR (some sp) ss (rotPorts Cat ws c₁)
          (adjL Cat oR (some sp) (adjR Cat oR (some sp) dJ)) (m - 1) (by rw [hrp]; omega)
        have hf' : FamDiscAt (rotDisc' Cat ws oR (some sp) ss c₁ c₂ dJ) _ _ := FamDiscAt.pairing (rotPlaced_incl Cat oR (some sp) hf)
        generalize hs : ss.getD (m - 1) (none, none) = s at hL hf' ⊢
        obtain ⟨s1, s2⟩ := s
        have hs2 : s2.isSome := hL rfl
        obtain ⟨sp', rfl⟩ := Option.isSome_iff_exists.mp hs2
        refine ⟨sp'.incl, ?_⟩
        simp only [rotSeamPath, rotWrapPath]
        have hsub := FamDiscAt.sub (K := 𝐊) hf'
        rw [show [Step.compL] ++ inclPre oR ++ inclPre (some sp) ++ seamWrapSteps ss (m - 1) ++
            [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ inclPre (some sp') ++ [Step.compL, Step.tens_r] =
          (Step.compL :: (inclPre oR ++ inclPre (some sp) ++ seamWrapSteps ss (m - 1))) ++
            ([Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ inclPre (some sp') ++ [Step.compL, Step.tens_r]) by
          simp]
        rw [Term.sub_append _ _ _ _ hsub]
        rfl
      · have hf := rotWraps'_inner Cat ws oR (some sp) ss (rotPorts Cat ws c₁)
          (adjL Cat oR (some sp) (adjR Cat oR (some sp) dJ)) (by rw [hrp]; exact hn)
        have hf' : FamDiscAt (rotDisc' Cat ws oR (some sp) ss c₁ c₂ dJ) _ _ := FamDiscAt.pairing (rotPlaced_incl Cat oR (some sp) hf)
        refine ⟨sp.adj, ?_⟩
        have hsub := FamDiscAt.sub (K := 𝐊) hf'
        rw [hrp] at hsub
        simp only [rotBottomPath]
        rw [show [Step.compL] ++ inclPre oR ++ inclPre (some sp) ++ seamInnerSteps ss (dualPorts (Cat.ports ws c₁)).length ++
            [Step.compL, Step.tens_r] =
          (Step.compL :: (inclPre oR ++ inclPre (some sp) ++ seamInnerSteps ss (dualPorts (Cat.ports ws c₁)).length)) ++
            [Step.compL, Step.tens_r] by simp]
        rw [Term.sub_append _ _ _ _ hsub]
        rfl

variable (K : RecordKit) (r : Record) {extOK : ℕ → ℕ → List ℕ → Term Letter (Piece P) → Prop}
  (hext : ∀ o p dl dp a, extOK o rotOneTag [p, dl, dp] (.atom a))

include hext in
/-- **Every entry of the sides and the seams reads its part** of the disc with the seams of the map of a rotated
form. -/
theorem rotSidesEntries_placed (hn : dualPorts (Cat.ports ws c₁) ≠ [])
    (hss : SeamsShaped oR oL ss (dualPorts (Cat.ports ws c₁)).length)
    (cJ cR cL cLt cRt : List Item × List Item) (hcJ : cJ.1 = c₁) (o : ℕ) :
    ∀ e ∈ rotSidesEntries Cat ws oR oL ss cJ cR cL cLt cRt o,
      EntPlaced (𝐊) isDiscL (okD Cat K r extOK) 𝐃 e := by
  have hq : rotQp Cat ws cJ = dualPorts (Cat.ports ws c₁) := by rw [rotQp, hcJ]
  have key : ∀ x : ℕ × ℕ, EntPlaced (𝐊) isDiscL (okD Cat K r extOK) 𝐃
      (partL (rotSidesSym Cat ws oR oL ss cJ o x).1 x.1
        (.ext rotOneTag [x.2, (rotSidesSym Cat ws oR oL ss cJ o x).2.1, (rotSidesSym Cat ws oR oL ss cJ o x).2.2])) := by
    intro x
    have hat : AtomAt Cat ws 𝐃 (rotSidesSym Cat ws oR oL ss cJ o x) := by
      unfold rotSidesSym
      rw [hq]
      rcases rotSidesImg_val Cat ws (pI := rotSidesPI oR oL ss (dualPorts (Cat.ports ws c₁)).length)
          (sIR := rotSideSIR oR oL ss (dualPorts (Cat.ports ws c₁)).length)
          (sIL := rotSideSIL oR oL ss (dualPorts (Cat.ports ws c₁)).length)
          (dualPorts (Cat.ports ws c₁)) (sideCurs oR) (sideCurs oL) o (rotSidesLeafB Cat ws oR oL cJ o) x with
        ⟨t, u, h⟩ | ⟨m, h⟩ | ⟨m, h⟩
      · rw [h]; exact atomAt_PI Cat ws oR oL ss c₁ c₂ dJ hn t u
      · rw [h]; exact atomAt_SIR Cat ws oR oL ss c₁ c₂ dJ hn hss m
      · rw [h]; exact atomAt_SIL Cat ws oR oL ss c₁ c₂ dJ hn hss m
    obtain ⟨a, ha⟩ := hat
    refine ⟨.atom a, ha, ⟨hext _ _ _ _ a, fun _ he => by cases he⟩, Or.inl ?_⟩
    exact Or.inl ⟨a, rfl⟩
  intro e he
  rcases List.mem_append.mp he with h | h
  · obtain ⟨x, -, rfl⟩ := sidePartEntries_one h; exact key x
  · obtain ⟨x, -, rfl⟩ := sidePartEntries_one h; exact key x

end SymPlGH.Paper.Section14Composite
