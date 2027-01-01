module

public import SymPlGH.Paper.Section14PlusDiscRotReadIndex
public import SymPlGH.Paper.Section14PlusDiscFamilyHeadGeom

/-!
# The inclusions of the sides and of the seams at the start of the front (Section 14.10, Lemma 14.47)

The inclusion of a side that is a map stands in the local tensor with a map at the start of the front of the part of
the disc of the map of a rotated form before its pairing (the outermost local tensors), and the inclusion of the seam
`m` of a side in the local tensor with a map at the start of the front inside the wrap by the port `m - 1`
(`ReadHead`). Its place in the original disc is the target of the image of the segment of the current of the side
read there (`rotSideSIR`, `rotSideSIL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)

/-- **A local tensor at the start of a front**: the path `q` of the original disc (below its pairing) goes to the
expression `e` in the map `chi` of a local tensor at the start of the front of the part `G₀` before the pairing, at the
position `i ≤ N` of the front. -/
def ReadHead (G₀ : Disc Letter (Section14Composite.Piece P)) (N : ℕ) (q : List Step) (e : CExpr P.R.signature) :
    Prop :=
  ∃ p₀ t w chi a i, i ≤ N ∧ FrontSeg 𝐊 G₀ p₀ (.local w (some chi) (.disc a .nil)) i ∧
    q = .compL :: (p₀ ++ .compL :: t) ∧ compressedSub (flatten Cat ws chi) t = some e

variable (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
  (c₁ : List Item) (dJ : Disc Letter (Section14Composite.Piece P))

local notation "𝐃" => dualPorts (Cat.ports ws c₁)
local notation "𝐍" => (portLens (Cat.plusProgram ws) (Cat.ports ws c₁)).sum
local notation "𝐆" => rotMidDisc Cat ws oR oL ss (rotPorts Cat ws c₁) dJ
local notation "𝐉" => adjL Cat oR oL (adjR Cat oR oL dJ)

theorem rsHeadWidth : (Cat.pws ws (𝐃)).length = 𝐍 := by
  rw [pws_dualPorts, portLens_sum]
  simp only [WordNode.dualWord, List.length_reverse, List.length_map,
    PlusCatalogue.pws, PlusCatalogue.portsWord]

theorem rsHeadSplit {t : ℕ} (ht : t < (𝐃).length) :
    ∃ pre q suf, (𝐃) = pre ++ q :: suf ∧ pre.length = t ∧
      (Cat.pws ws pre).length + (Cat.pws ws [q]).length ≤ (𝐍) := by
  have hs : (𝐃) = (𝐃).take t ++ (𝐃)[t] :: (𝐃).drop (t+1) := by
    rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
  refine ⟨_, _, _, hs, by simp [Nat.min_eq_left ht.le], ?_⟩
  have hw := rsHeadWidth Cat ws c₁
  rw [hs] at hw
  simp only [PlusCatalogue.pws, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.length_append] at hw ⊢
  omega

/-- The seam inside the wrap by the port `t`, at the start of the front. -/
theorem rsHeadSeam (hn : (𝐃) ≠ []) {t : ℕ} (ht : t + 1 < (𝐃).length) :
    ∃ δ i, i ≤ (𝐍) ∧ FrontSeg (𝐊) (𝐆)
      (inclPre oR ++ inclPre oL ++ seamWrapSteps ss t ++ [.compR,.compR,.tens_r,.tens_l])
      (seamDisc Cat oR oL (ss.getD t (none,none)) δ) i := by
  obtain ⟨pre,q,suf,hs,hlen,hi⟩ := rsHeadSplit Cat ws c₁ (show t < (𝐃).length by omega)
  have h := frontEdge_layout Cat ws oR oL ss dJ ((rotPorts_eq_of_ne Cat ws hn).trans hs)
  have hi' := h.trans (frontMid_wrap Cat ws oR oL q _)
  cases suf with
  | nil => rw [hs,List.length_append,hlen] at ht; simp at ht
  | cons r rs =>
    have he : (ss.drop t).headD (none,none) = ss.getD t (none,none) := by
      simp [List.headD_eq_head?_getD, List.getD_eq_getElem?_getD]
    simp only [rotEdgePath, rotEdgeInside, rotEdgeTail, hlen, he] at hi'
    exact ⟨_,_,hi,hi'⟩

/-- **The inclusion of the right side.** -/
theorem readHead_inclR (sp : RotSide P) :
    ReadHead Cat ws (rotMidDisc Cat ws (some sp) oL ss (rotPorts Cat ws c₁) dJ) 𝐍
      [.compL, .compL, .tens_l] sp.incl.expr :=
  ⟨[], [.tens_l], _, _, _, 0, Nat.zero_le _, .self _, rfl, by simp [flatten, compressedSub]⟩

/-- **The inclusion of the left side.** -/
theorem readHead_inclL (sp : RotSide P) :
    ReadHead Cat ws (rotMidDisc Cat ws oR (some sp) ss (rotPorts Cat ws c₁) dJ) 𝐍
      ([.compL] ++ inclPre oR ++ [.compL, .tens_r]) sp.incl.expr := by
  cases oR with
  | none => exact ⟨[], [.tens_r], _, _, _, 0, Nat.zero_le _, .self _, rfl, by simp [flatten, compressedSub]⟩
  | some sR => exact ⟨[.compR, .tens_l], [.tens_r], _, _, _, 0, Nat.zero_le _, .seam _ _ (.self _), rfl, by simp [flatten, compressedSub]⟩

/-- **The inclusion of the seam of the right side inside the wrap by the port `t`.** -/
theorem readHead_seamR (hn : (𝐃) ≠ []) {t : ℕ} (ht : t + 1 < (𝐃).length) (sp : RotSide P)
    (hx : (ss.getD t (none, none)).1 = some sp) :
    ReadHead Cat ws (𝐆) 𝐍
      ([.compL] ++ inclPre oR ++ inclPre oL ++ seamWrapSteps ss t ++ [.compR, .compR, .tens_r, .tens_l] ++
        inclPre (ss.getD t (none, none)).2 ++ inclPre (ss.getD t (none, none)).2 ++
        inclPre (ss.getD t (none, none)).1 ++ [.compL, .tens_l]) sp.incl.expr := by
  obtain ⟨δ, i, hi, hs⟩ := rsHeadSeam Cat ws oR oL ss c₁ dJ hn ht
  generalize hxe : ss.getD t (none, none) = x at hs hx ⊢
  obtain ⟨x1, x2⟩ := x
  simp only at hx
  subst hx
  cases x2 with
  | none =>
      refine ⟨_, [.tens_l], _, _, _, i, hi, hs.trans (.seam _ _ (.self _)), ?_, by simp [flatten, compressedSub]⟩
      simp [inclPre]
  | some sL =>
      refine ⟨_, [.tens_l], _, _, _, i, hi, hs.trans (.seam _ _ (.seam _ _ (.seam _ _ (.self _)))), ?_, by simp [flatten, compressedSub]⟩
      simp [inclPre]

/-- **The inclusion of the seam of the left side inside the wrap by the port `t`.** -/
theorem readHead_seamL (hn : (𝐃) ≠ []) {t : ℕ} (ht : t + 1 < (𝐃).length) (sp : RotSide P)
    (hx : (ss.getD t (none, none)).2 = some sp) :
    ReadHead Cat ws (𝐆) 𝐍
      ([.compL] ++ inclPre oR ++ inclPre oL ++ seamWrapSteps ss t ++ [.compR, .compR, .tens_r, .tens_l] ++
        inclPre (ss.getD t (none, none)).2 ++ [.compL, .tens_r]) sp.incl.expr := by
  obtain ⟨δ, i, hi, hs⟩ := rsHeadSeam Cat ws oR oL ss c₁ dJ hn ht
  generalize hxe : ss.getD t (none, none) = x at hs hx ⊢
  obtain ⟨x1, x2⟩ := x
  simp only at hx
  subst hx
  refine ⟨_, [.tens_r], _, _, _, i, hi, hs.trans (.seam _ _ (.self _)), ?_, by simp [flatten, compressedSub]⟩
  simp [inclPre]

section Seat

variable {Cat ws}
variable {G₀ G : Disc Letter (Section14Composite.Piece P)} {Y R R' : List Letter} {pp : Section14Composite.Piece P}
  {E₀ E : List LetterEntry} {σ : ℕ → ℕ}

/-- **The reader at the start of a local tensor at the start of the front, at the actual disc**: after cups placed
strictly inside the front of the pairing, the reader on the first leg of the local tensor `e` at the path `q` of the
original disc stands in any expression containing the actual disc at the leaf and from the variable of the original
disc, counted from the place of the actual disc. -/
theorem readSeat {N : ℕ} {q : List Step} {lg : ℕ → Letter → CExpr P.R.signature} {kx : Fin P.R.signature.coupons}
    {b₀ : Letter} {v : Word} {x : CExpr P.R.signature} {c : CExpr P.R.signature} {oD iD vbD : ℕ}
    (h : DiscInnerE 𝐊 isDiscL splitAtL cutAtL (.pairing G₀ [] Y R pp) E₀ (.pairing G [] Y R' pp) E σ)
    (hv : (Disc.pairing G₀ [] Y R pp).Valid 𝐊)
    (hhead : ReadHead Cat ws G₀ N q (Cat.wrapOcc ws lg kx [b₀] v)) (hN : N ≤ 2 * Y.length)
    (hentry : ∃ o k, partL q o k ∈ E₀) (hlg : lg 0 b₀ = x)
    (hp : PosAt c (𝐅 (.pairing G [] Y R' pp)) oD iD vbD) :
    ∃ i', PosAt c x (oD + compressedBase (𝐅 (.pairing G₀ [] Y R pp)) q 0) i'
      (vbD + wireBaseV (𝐅 (.pairing G₀ [] Y R pp)) q 0) := by
  obtain ⟨p₀, t, w, chi, a', i, hi, hs, rfl, hsub⟩ := hhead
  obtain ⟨o, k, hmem⟩ := hentry
  have he : UnderE (.compL :: p₀) (partL (.compL :: t) o k) E₀ :=
    ⟨_, hmem, by simp [partL], rfl, rfl⟩
  obtain ⟨s, hS, hB, hV⟩ := headSeat (t := t) h hv hs (by omega) he (by simp [partL]) [.compL, .tens_l]
  -- the read in the original disc
  have hloc : compressedSub (𝐅 (.pairing G₀ [] Y R pp)) (.compL :: p₀) =
      some (𝐅 (.local w (some chi) (.disc a' .nil))) := by
    show compressedSub (𝐅 G₀) p₀ = _
    exact compressedSub_flatten (FamDiscAt.sub hs.fam)
  have hq : compressedSub (𝐅 (.pairing G₀ [] Y R pp)) (.compL :: (p₀ ++ .compL :: t)) =
      some (Cat.wrapOcc ws lg kx [b₀] v) := by
    rw [show (Step.compL :: (p₀ ++ .compL :: t)) = (.compL :: p₀) ++ (.compL :: t) by simp,
      compressedSub_append _ hloc]
    exact hsub
  have hr : compressedSub (Cat.wrapOcc ws lg kx [b₀] v) [.compL, .tens_l] = some x := by
    simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, compressedSub, hlg]
  have hpath : (Step.compL :: (s ++ .compL :: (t ++ [.compL, .tens_l]))) =
      (Step.compL :: (s ++ .compL :: (t ++ [.compL, .tens_l]))) := rfl
  have hsub' : compressedSub (𝐅 (.pairing G [] Y R' pp)) (.compL :: (s ++ .compL :: (t ++ [.compL, .tens_l]))) =
      some x := by
    rw [hS, show (Step.compL :: (p₀ ++ .compL :: (t ++ [.compL, .tens_l]))) =
      (.compL :: (p₀ ++ .compL :: t)) ++ [.compL, .tens_l] by simp, compressedSub_append _ hq, hr]
  obtain ⟨i', hp'⟩ := posAt_path _ _ _ _ _ _ hp hsub'
  refine ⟨i', ?_⟩
  rw [hB, hV] at hp'
  rw [show (Step.compL :: (p₀ ++ .compL :: (t ++ [.compL, .tens_l]))) =
      (.compL :: (p₀ ++ .compL :: t)) ++ [.compL, .tens_l] by simp,
    compressedBase_append_at _ hq, wireBaseV_append _ hq] at hp'
  have e1 : ∀ o, compressedBase (Cat.wrapOcc ws lg kx [b₀] v) [.compL, .tens_l] o = o := fun o => by
    simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, compressedBase]
  have e2 : ∀ u, wireBaseV (Cat.wrapOcc ws lg kx [b₀] v) [.compL, .tens_l] u = u := fun u => by
    simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, wireBaseV]
  rw [e1, e2] at hp'
  have e3 := compressedBase_add (𝐅 (.pairing G₀ [] Y R pp)) (.compL :: (p₀ ++ .compL :: t)) oD 0
  have e4 := wireBaseV_add (𝐅 (.pairing G₀ [] Y R pp)) (.compL :: (p₀ ++ .compL :: t)) vbD 0
  simp only [Nat.add_zero] at e3 e4
  rw [e3, e4] at hp'
  exact hp'

end Seat

section Bases

local notation "𝐝₀" => rotDisc' Cat ws oR oL ss c₁ c₂ dJ
variable (c₂ : List Item)

theorem wb_rotDisc'_compL (l : List Step) (v : ℕ) :
    wireBaseV (𝐅 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ)) (.compL :: l) v = wireBaseV (𝐅 (𝐆)) l v := rfl

/-- The first variable of the reader of the inclusion of the right side: the first of the disc. -/
theorem wb_readR0 (sp : RotSide P) :
    wireBaseV (𝐅 (rotDisc' Cat ws (some sp) oL ss c₁ c₂ dJ)) [.compL, .compL, .tens_l] 0 = 0 := by
  simp [rotDisc', inclR, Disc.term, flatten, wireBaseV]

/-- The first variable of the reader of the inclusion of the left side: after the variables of the inclusion of the
right side. -/
theorem wb_readL0 (sp : RotSide P) :
    wireBaseV (𝐅 (rotDisc' Cat ws oR (some sp) ss c₁ c₂ dJ)) ([.compL] ++ inclPre oR ++ [.compL, .tens_r]) 0 =
      (sideLeaves true oR).length := by
  rw [List.append_assoc, List.singleton_append, wb_rotDisc'_compL]
  show wireBaseV (𝐅 (inclR oR (some sp) _)) (inclPre oR ++ [.compL, .tens_r]) 0 = _
  rw [wb_inclR]
  simp [inclL, Disc.term, flatten, wireBaseV, nVars_eq_leaves, leaves_idPorts]

/-- The first variable of the reader of the inclusion of the seam of the right side inside the wrap by the port `t`. -/
theorem wb_readRm {t : ℕ} (hss : ss.length + 1 = (rotPorts Cat ws c₁).length) (ht : t + 1 < (rotPorts Cat ws c₁).length)
    (sp : RotSide P) (hx : (ss.getD t (none, none)).1 = some sp) :
    wireBaseV (𝐅 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ))
      ([.compL] ++ inclPre oR ++ inclPre oL ++ seamWrapSteps ss t ++ [.compR, .compR, .tens_r, .tens_l] ++
        inclPre (ss.getD t (none, none)).2 ++ inclPre (ss.getD t (none, none)).2 ++
        inclPre (ss.getD t (none, none)).1 ++ [.compL, .tens_l]) 0 =
      (sideLeaves true oR).length + (sideLeaves true oL).length + (seamsLeavesS (ss.take t)).length +
        (sideLeaves false (ss.getD t (none, none)).2).length + (sideLeaves true (ss.getD t (none, none)).2).length +
        (sideLeaves false (ss.getD t (none, none)).1).length := by
  simp only [List.append_assoc, List.singleton_append, wb_rotDisc'_compL]
  show wireBaseV (𝐅 (inclR oR oL (inclL Cat oR oL _))) _ 0 = _
  simp only [List.append_eq]
  rw [wb_inclR, wb_inclL, ← List.append_assoc, wb_wraps Cat ws oR oL _ t ss _ _ _ hss ht]
  simp only [seamDisc, List.append_assoc, wb_adjL, wb_inclL, wb_seamAdjR]
  rw [hx]
  simp [seamInclR, Disc.term, flatten, wireBaseV]

/-- The first variable of the reader of the inclusion of the seam of the left side inside the wrap by the port `t`. -/
theorem wb_readLm {t : ℕ} (hss : ss.length + 1 = (rotPorts Cat ws c₁).length) (ht : t + 1 < (rotPorts Cat ws c₁).length)
    (sp : RotSide P) (hx : (ss.getD t (none, none)).2 = some sp) :
    wireBaseV (𝐅 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ))
      ([.compL] ++ inclPre oR ++ inclPre oL ++ seamWrapSteps ss t ++ [.compR, .compR, .tens_r, .tens_l] ++
        inclPre (ss.getD t (none, none)).2 ++ [.compL, .tens_r]) 0 =
      (sideLeaves true oR).length + (sideLeaves true oL).length + (seamsLeavesS (ss.take t)).length +
        (sideLeaves false (ss.getD t (none, none)).2).length := by
  simp only [List.append_assoc, List.singleton_append, wb_rotDisc'_compL]
  show wireBaseV (𝐅 (inclR oR oL (inclL Cat oR oL _))) _ 0 = _
  simp only [List.append_eq]
  rw [wb_inclR, wb_inclL, ← List.append_assoc, wb_wraps Cat ws oR oL _ t ss _ _ _ hss ht]
  simp only [seamDisc, List.append_assoc, wb_adjL]
  rw [hx]
  simp [inclL, Disc.term, flatten, wireBaseV, nVars_eq_leaves, leaves_idPorts]

end Bases

end SymPlGH.Paper.Section14Record
