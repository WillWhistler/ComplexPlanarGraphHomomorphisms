module

public import SymPlGH.Paper.Section14PlusDiscRotTransReaders
public import SymPlGH.Paper.Section14PlusDiscFamilyHeadSides
public import SymPlGH.Paper.Section14PlusDiscFamilySyncBase
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapTopInner
public import SymPlGH.Paper.Section14PlusRotSeamDLeaves
public import SymPlGH.Paper.Section14PlusDiscKeySlice
public import SymPlGH.Paper.Section14PlusDiscLetterPlace

/-!
# The readers of the inclusions of the sides and of the seams at the actual disc (Section 14.10, Lemma 14.47)

A local tensor with a map at the start of the front of the disc of a map of a rotated form keeps, after the cups placed
later strictly inside the front, its place: the same subterm at the same leaf and from the same first variable
(`headSeat`). So the reader at the source of an inclusion of a side or of a seam stands in the disc of the root at the
leaf of the original disc and from the variable of the original disc, counted from the place of the actual disc.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

section Paths

variable {n : ℕ} {S : CouponSignature n}

theorem wireBaseV_add (c : CExpr S) (p : List Step) (u v : ℕ) : wireBaseV c p (u + v) = u + wireBaseV c p v := by
  induction p generalizing c v with
  | nil => cases c <;> simp only [wireBaseV]
  | cons s p ih => cases s <;> cases c <;> simp only [wireBaseV, Nat.add_assoc, ih]

/-- **A part at a path of a subterm at a place**: at the leaf `compressedBase` and the first variable `wireBaseV`. -/
theorem posAt_path {c : CExpr S} : ∀ (p : List Step) (c' e : CExpr S) (o i vb : ℕ), PosAt c c' o i vb →
    compressedSub c' p = some e → ∃ i', PosAt c e (compressedBase c' p o) i' (wireBaseV c' p vb)
  | [], c', e, o, i, vb, h, hp => by
      simp only [compressedSub, Option.some.injEq] at hp; subst hp
      exact ⟨i, by simpa [compressedBase, wireBaseV] using h⟩
  | s :: p, c', e, o, i, vb, h, hp => by
      cases s <;> cases c' <;> simp only [compressedSub, reduceCtorEq] at hp
      · exact posAt_path p _ e _ _ _ h.compL hp
      · exact posAt_path p _ e _ _ _ h.compR hp
      · exact posAt_path p _ e _ _ _ h.tens_l hp
      · exact posAt_path p _ e _ _ _ h.tens_r hp

end Paths

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)

variable {π : Type} {isDisc : π → Bool} {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}
  {e : List Step × List Letter × (List Step × ℕ × π)} {E₀ E : List (List Step × List Letter × (List Step × ℕ × π))}
  {σ : ℕ → ℕ} {a G₀ G : Disc Letter (Section14Composite.Piece P)} {w Y R R' : List Letter}
  {chi : Term Letter (Section14Composite.Piece P)} {pp : Section14Composite.Piece P} {p₀ t : List Step} {i : ℕ}

/-- **A local tensor with a map at the start of the front keeps its place**: after cups placed strictly inside the front
of a pairing, the subterms below the map of a local tensor standing at the start of the front are the same, at the same
leaf and from the same first variable. -/
theorem headSeat (h : DiscInnerE 𝐊 isDisc splitAt cutAt (.pairing G₀ [] Y R pp) E₀ (.pairing G [] Y R' pp) E σ)
    (hv : (Disc.pairing G₀ [] Y R pp).Valid 𝐊)
    (hs : FrontSeg 𝐊 G₀ p₀ (.local w (some chi) (.disc a .nil)) i) (hi : i ≤ 2 * Y.length)
    (he : UnderE (.compL :: p₀) e E₀) (hq : e.1 ++ e.2.2.1 = .compL :: t) (r : List Step) :
    ∃ s, compressedSub (𝐅 (.pairing G [] Y R' pp)) (.compL :: (s ++ .compL :: (t ++ r))) =
        compressedSub (𝐅 (.pairing G₀ [] Y R pp)) (.compL :: (p₀ ++ .compL :: (t ++ r))) ∧
      (∀ o, compressedBase (𝐅 (.pairing G [] Y R' pp)) (.compL :: (s ++ .compL :: (t ++ r))) o =
        compressedBase (𝐅 (.pairing G₀ [] Y R pp)) (.compL :: (p₀ ++ .compL :: (t ++ r))) o) ∧
      (∀ v, wireBaseV (𝐅 (.pairing G [] Y R' pp)) (.compL :: (s ++ .compL :: (t ++ r))) v =
        wireBaseV (𝐅 (.pairing G₀ [] Y R pp)) (.compL :: (p₀ ++ .compL :: (t ++ r))) v) := by
  obtain ⟨s, b, hsync, -⟩ := h.local_sync hv hs hi he hq
  have h₀ : compressedSub (𝐅 G₀) p₀ = some (𝐅 (.local w (some chi) (.disc a .nil))) :=
    compressedSub_flatten (FamDiscAt.sub hs.fam)
  have h₁ : compressedSub (𝐅 G) s = some (𝐅 (.local w (some chi) b)) :=
    compressedSub_flatten (FamDiscAt.sub hsync.seg.fam)
  refine ⟨s, ?_, fun o => ?_, fun v => ?_⟩
  · show compressedSub (𝐅 G) (s ++ .compL :: (t ++ r)) = compressedSub (𝐅 G₀) (p₀ ++ .compL :: (t ++ r))
    rw [compressedSub_append _ h₁, compressedSub_append _ h₀]
    rfl
  · show compressedBase (𝐅 G) (s ++ .compL :: (t ++ r)) o = compressedBase (𝐅 G₀) (p₀ ++ .compL :: (t ++ r)) o
    rw [compressedBase_append_at _ h₁, compressedBase_append_at _ h₀, hsync.base]
    rfl
  · show wireBaseV (𝐅 G) (s ++ .compL :: (t ++ r)) v = wireBaseV (𝐅 G₀) (p₀ ++ .compL :: (t ++ r)) v
    rw [wireBaseV_append _ h₁, wireBaseV_append _ h₀, hsync.baseV]
    rfl

/-! ## The first variables along the paths of the disc of a map of a rotated form -/

section Bases

variable (Cat ws) (oR oL : Option (RotSide P))

theorem nVars_eq_leaves (c : CExpr P.R.signature) : nVars c = (plusVarLeaves c).length := by
  rw [nVars_eq_plusVarCount, length_plusVarLeaves]

theorem wb_inclR (Δ : Disc Letter (Section14Composite.Piece P)) (q : List Step) (v : ℕ) :
    wireBaseV (𝐅 (inclR oR oL Δ)) (inclPre oR ++ q) v = wireBaseV (𝐅 Δ) q (v + (sideLeaves true oR).length) := by
  cases oR with
  | none => simp [inclR, inclPre, sideLeaves]
  | some sp =>
      simp only [inclR, inclPre, Disc.term, Body.term, flatten, wireBaseV, List.cons_append, List.nil_append,
        nVars_eq_leaves, plusVarLeaves, leaves_idPorts, sideLeaves, ↓reduceIte, List.append_nil]

theorem wb_inclL (Δ : Disc Letter (Section14Composite.Piece P)) (q : List Step) (v : ℕ) :
    wireBaseV (𝐅 (inclL Cat oR oL Δ)) (inclPre oL ++ q) v =
      wireBaseV (𝐅 Δ) q (v + (sideLeaves true oL).length) := by
  cases oL with
  | none => simp [inclL, inclPre, sideLeaves]
  | some sp =>
      simp only [inclL, inclPre, Disc.term, Body.term, flatten, wireBaseV, List.cons_append, List.nil_append,
        nVars_eq_leaves, plusVarLeaves, leaves_idPorts, sideLeaves, ↓reduceIte, List.append_nil, List.nil_append]

theorem wb_adjL (Δ : Disc Letter (Section14Composite.Piece P)) (q : List Step) (v : ℕ) :
    wireBaseV (𝐅 (adjL Cat oR oL Δ)) (inclPre oL ++ q) v =
      wireBaseV (𝐅 Δ) q (v + (sideLeaves false oL).length) := by
  cases oL with
  | none => simp [adjL, inclPre, sideLeaves]
  | some sp =>
      simp only [adjL, inclPre, Disc.term, Body.term, flatten, wireBaseV, List.cons_append, List.nil_append,
        nVars_eq_leaves, plusVarLeaves, leaves_idPorts, sideLeaves, Bool.false_eq_true, ↓reduceIte,
        List.append_nil, List.nil_append]

theorem wb_seamAdjR (sR : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P)) (q : List Step)
    (v : ℕ) :
    wireBaseV (𝐅 (seamAdjR Cat oL sR Δ)) (inclPre sR ++ q) v =
      wireBaseV (𝐅 Δ) q (v + (sideLeaves false sR).length) := by
  cases sR with
  | none => simp [seamAdjR, inclPre, sideLeaves]
  | some sp =>
      simp only [seamAdjR, inclPre, Disc.term, Body.term, flatten, wireBaseV, List.cons_append, List.nil_append,
        nVars_eq_leaves, plusVarLeaves, leaves_idPorts, sideLeaves, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]

theorem wb_seamInclR (sR : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P)) (q : List Step)
    (v : ℕ) :
    wireBaseV (𝐅 (seamInclR Cat oL sR Δ)) (inclPre sR ++ q) v =
      wireBaseV (𝐅 Δ) q (v + (sideLeaves true sR).length) := by
  cases sR with
  | none => simp [seamInclR, inclPre, sideLeaves]
  | some sp =>
      simp only [seamInclR, inclPre, Disc.term, Body.term, flatten, wireBaseV, List.cons_append, List.nil_append,
        nVars_eq_leaves, plusVarLeaves, leaves_idPorts, sideLeaves, ↓reduceIte, List.append_nil]

/-- The variable leaves of one seam, in their order. -/
def seamLeavesOne (x : Option (RotSide P) × Option (RotSide P)) : List (CExpr P.R.signature) :=
  sideLeaves false x.2 ++ sideLeaves true x.2 ++ sideLeaves false x.1 ++ sideLeaves true x.1

theorem wb_seamPre (x : Option (RotSide P) × Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P))
    (q : List Step) (v : ℕ) :
    wireBaseV (𝐅 (seamDisc Cat oR oL x Δ)) (seamPre x ++ q) v =
      wireBaseV (𝐅 Δ) q (v + (seamLeavesOne x).length) := by
  simp only [seamDisc, seamPre, List.append_assoc, wb_adjL, wb_inclL, wb_seamAdjR, wb_seamInclR, seamLeavesOne,
    List.length_append]
  congr 1
  omega

theorem wb_rotWrap (q : ℕ × Bool) (Δ : Disc Letter (Section14Composite.Piece P)) (r : List Step) (v : ℕ) :
    wireBaseV (𝐅 (rotWrap Cat ws oR oL q Δ)) ([.compR, .compR, .tens_r, .tens_l] ++ r) v = wireBaseV (𝐅 Δ) r v := by
  simp only [rotWrap, Disc.term, flatten, wireBaseV, List.cons_append, List.nil_append, nVars_eq_leaves,
    plusVarLeaves, leaves_idPorts, leaves_rotChi, plusKinds, leaves_cupPorts, List.length_nil, List.nil_append,
    List.append_nil, Nat.add_zero]

theorem seamsLeavesS_cons (x : Option (RotSide P) × Option (RotSide P))
    (l : List (Option (RotSide P) × Option (RotSide P))) :
    seamsLeavesS (x :: l) = seamLeavesOne x ++ seamsLeavesS l := by
  simp [seamsLeavesS, seamLeavesOne, List.flatMap_cons]

/-- **The first variable at a seam**: past the wraps and the seams before it, the variables of those seams. -/
theorem wb_wraps (Δ : Disc Letter (Section14Composite.Piece P)) :
    ∀ (t : ℕ) (ss : List (Option (RotSide P) × Option (RotSide P))) (D : List (ℕ × Bool)) (r : List Step) (v : ℕ),
      ss.length + 1 = D.length → t + 1 < D.length →
      wireBaseV (𝐅 (rotWraps' Cat ws oR oL ss D Δ)) (seamWrapSteps ss t ++ [.compR, .compR, .tens_r, .tens_l] ++ r) v =
        wireBaseV (𝐅 (seamDisc Cat oR oL (ss.getD t (none, none))
          (rotWraps' Cat ws oR oL (ss.drop (t + 1)) (D.drop (t + 1)) Δ))) r (v + (seamsLeavesS (ss.take t)).length)
  | t, [], D, r, v, h1, h2 => by simp at h1; omega
  | _, _ :: _, [], r, v, h1, h2 => by simp at h2
  | _, _ :: _, [_], r, v, h1, h2 => by simp at h1
  | 0, s0 :: ss', q0 :: q1 :: rest, r, v, h1, h2 => by
      simp only [rotWraps', List.headD_cons, List.tail_cons, seamWrapSteps, List.nil_append, wb_rotWrap,
        List.getD_cons_zero, List.drop_one, List.tail_cons, List.take_zero, seamsLeavesS, List.flatMap_nil,
        List.length_nil, Nat.add_zero]
      rfl
  | t + 1, s0 :: ss', q0 :: q1 :: rest, r, v, h1, h2 => by
      have ih := wb_wraps Δ t ss' (q1 :: rest) r (v + (seamLeavesOne s0).length) (by simpa using h1)
        (by simpa using h2)
      simp only [rotWraps', List.headD_cons, List.tail_cons, seamWrapSteps, List.append_assoc, wb_rotWrap,
        wb_seamPre] at ih ⊢
      rw [ih]
      simp only [List.getD_cons_succ, List.drop_succ_cons, List.take_succ_cons, seamsLeavesS_cons,
        List.length_append, Nat.add_assoc]

theorem wb_adjR (Δ : Disc Letter (Section14Composite.Piece P)) (q : List Step) (v : ℕ) :
    wireBaseV (𝐅 (adjR Cat oR oL Δ)) (inclPre oR ++ q) v =
      wireBaseV (𝐅 Δ) q (v + (sideLeaves false oR).length) := by
  cases oR with
  | none => simp [adjR, inclPre, sideLeaves]
  | some sp =>
      simp only [adjR, inclPre, Disc.term, Body.term, flatten, wireBaseV, List.cons_append, List.nil_append,
        nVars_eq_leaves, plusVarLeaves, leaves_idPorts, sideLeaves, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]

/-- **The first variable of the disc inside the wraps**: past the variables of all the seams. -/
theorem wb_wrapsInner (Δ : Disc Letter (Section14Composite.Piece P)) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (D : List (ℕ × Bool)) (r : List Step) (v : ℕ),
      ss.length + 1 = D.length →
      wireBaseV (𝐅 (rotWraps' Cat ws oR oL ss D Δ)) (seamInnerSteps ss D.length ++ r) v =
        wireBaseV (𝐅 Δ) r (v + (seamsLeavesS ss).length)
  | ss, [], r, v, h => by simp at h
  | ss, [q], r, v, h => by
      have : ss = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      subst this
      simp only [rotWraps', List.length_singleton, seamInnerSteps, wb_rotWrap, seamsLeavesS, List.flatMap_nil,
        List.length_nil, Nat.add_zero]
  | [], q :: q' :: rest, r, v, h => by simp at h
  | s0 :: ss', q :: q' :: rest, r, v, h => by
      have h' : ss'.length + 1 = (q' :: rest).length := by simpa using h
      have ih := wb_wrapsInner Δ ss' (q' :: rest) r (v + (seamLeavesOne s0).length) h'
      simp only [List.length_cons] at ih ⊢
      simp only [rotWraps', List.headD_cons, List.tail_cons, seamInnerSteps, List.append_assoc, wb_rotWrap,
        wb_seamPre]
      rw [ih, seamsLeavesS_cons, List.length_append, Nat.add_assoc]

/-- **The first variable of the disc of the map of the form inside the part before the pairing.** -/
theorem wb_rotMid (ss : List (Option (RotSide P) × Option (RotSide P))) (D : List (ℕ × Bool))
    (dJ : Disc Letter (Section14Composite.Piece P)) (hss : ss.length + 1 = D.length) (v : ℕ) :
    wireBaseV (𝐅 (rotMidDisc Cat ws oR oL ss D dJ)) (rotMidPath oR oL ss D) v =
      v + (sideLeaves true oR).length + (sideLeaves true oL).length + (seamsLeavesS ss).length +
        (sideLeaves false oL).length + (sideLeaves false oR).length := by
  simp only [rotMidDisc, rotMidPath, List.append_assoc, wb_inclR, wb_inclL, wb_wrapsInner Cat ws oR oL _ ss D _ _ hss,
    wb_adjL]
  rw [show inclPre oR = inclPre oR ++ [] from (List.append_nil _).symm, wb_adjR]
  generalize 𝐅 dJ = c
  cases c <;> simp only [wireBaseV] <;> omega

end Bases

end SymPlGH.Paper.Section14Record
