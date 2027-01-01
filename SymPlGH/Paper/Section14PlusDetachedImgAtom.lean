module

public import SymPlGH.Paper.Section14PlusDetachedLetterImg

/-!
# The letters of a detached tree are read at local tensors of its disc (Section 14.10, Lemma 14.47)

Every letter of the expansion of a subtree of a detached tree read at the disc of the subtree (`detTreeImg`) lies at a
local tensor of the disc (`detTreeImg_atom`): at a crossing, the cup of a wrap by a block or a letter of the disc
inside the wraps; at a listed readout, its local tensor; at an equality tensor, the equality tensor with the cup or a
letter of a further subtree. The counters of the expansion and of the disc play no part.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat ws

/-- **The letters read by `f` lie at local tensors of the disc `D` at the path `pre`.** -/
def ImgAtoms (D : Disc Letter (Piece P)) (pre : List Step) (f : ℕ × ℕ → Option DImg) : Prop :=
  ∀ x dI, f x = some dI → ∃ p a, dI.1 = pre ++ p ∧ (D.term 𝐊).sub p = some (.atom a)

/-- The cup of the wrap by the block `b` and the disc inside all the wraps. -/
theorem detCrossWraps_sub (s : Bool) : ∀ (rs : List (ℕ × Bool)) (Dc : Disc Letter (Piece P)),
    ((crossWraps Cat ws s rs Dc).term 𝐊).sub (p36WrapSteps rs.length) = some (Dc.term 𝐊) ∧
    ∀ b < rs.length, ∃ a, ((crossWraps Cat ws s rs Dc).term 𝐊).sub (p36WrapSteps b ++ [Step.compL, Step.tens_r]) =
      some (.atom a)
  | [], Dc => ⟨by simp [crossWraps, p36WrapSteps, Term.sub], fun b hb => by simp at hb⟩
  | r :: rs, Dc => by
      obtain ⟨h1, h2⟩ := detCrossWraps_sub s rs Dc
      have hw : crossWraps Cat ws s (r :: rs) Dc =
          crossWrap Cat ws s [(Cat.flatAddr ws r.1, r.2)] (crossWraps Cat ws s rs Dc) := rfl
      refine ⟨?_, ?_⟩
      · rw [hw]
        simpa [crossWrap, Disc.term, p36WrapSteps, Term.sub] using h1
      · intro b hb
        rcases b with _ | b
        · rw [hw]; simp [crossWrap, Disc.term, p36WrapSteps, Term.sub]
        · obtain ⟨a, ha⟩ := h2 b (by simpa using hb)
          exact ⟨a, by rw [hw]; simpa [crossWrap, Disc.term, p36WrapSteps, Term.sub] using ha⟩

/-- **The letters of a crossing lie at local tensors of its wraps.** -/
theorem detCrossImg_atom (s : Bool) (Y : ℕ × Bool) (rs : List (ℕ × Bool)) (pre : List Step) (o nc : ℕ)
    (inner : ℕ × ℕ → Option DImg) (Dc : Disc Letter (Piece P))
    (hin : ImgAtoms Cat ws Dc (pre ++ p36WrapSteps rs.length) inner) :
    ImgAtoms Cat ws (crossWraps Cat ws s rs Dc) pre (detCrossImg Cat ws s Y rs pre o nc inner) := by
  obtain ⟨h1, h2⟩ := detCrossWraps_sub Cat ws s rs Dc
  have hblk : ∀ (after : Bool) (u : ℕ) dI, crossBlockImg Cat ws s rs pre after u = some dI →
      ∃ p a, dI.1 = pre ++ p ∧ ((crossWraps Cat ws s rs Dc).term 𝐊).sub p = some (.atom a) := by
    intro after u dI h
    simp only [crossBlockImg] at h
    by_cases hb : (lensSplit (blockLens Cat ws rs) u).1 < rs.length
    · rw [if_pos hb, Option.some.injEq] at h
      subst h
      obtain ⟨a, ha⟩ := h2 _ hb
      exact ⟨_, a, by simp, ha⟩
    · rw [if_neg hb] at h; cases h
  intro x dI h
  unfold detCrossImg at h
  dsimp only at h
  split_ifs at h
  all_goals first
    | (cases h)
    | exact hblk _ _ _ h
    | (obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp h; exact hblk _ _ _ hu)
    | (obtain ⟨p, a, hp, ha⟩ := hin x dI h
       exact ⟨p36WrapSteps rs.length ++ p, a, by rw [hp, List.append_assoc],
        by rw [Term.sub_append _ _ _ _ h1]; exact ha⟩)

variable (tl leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The letters of a listed readout lie at local tensors of its disc**, whatever the counters. -/
theorem detReadImg_atom (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j j' o : ℕ) (G : List ℕ) (pre : List Step) (D : Disc Letter (Piece P)),
      detRead Cat ws leg i s k d p j G = some D →
      ImgAtoms Cat ws D pre (detReadImg Cat ws tl i s k d p j' o G pre)
  | 0, p, j, j', o, G, pre, D, hD => by
      simp only [detRead, Option.map_eq_some_iff] at hD
      obtain ⟨e, _, rfl⟩ := hD
      intro x dI h
      unfold detReadImg at h
      split at h
      · split_ifs at h
        cases h
        exact ⟨[Step.compL], readCapPiece Cat ws s k p e, rfl, by simp [readDisc0, Disc.term, Term.sub]⟩
      · cases h
  | d + 1, p, j, j', o, G, pre, D, hD => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨xz, hxz, D0, hD0, rfl⟩ := hD
      intro x dI h
      unfold detReadImg at h
      rw [hxz] at h
      exact detCrossImg_atom Cat ws s _ _ pre o _ _ D0
        (detReadImg_atom i s k d xz.2 j j' (o + 16) _ _ D0 hD0) x dI h

mutual
/-- **The letters of a subtree lie at local tensors of its disc**, whatever the counters. -/
theorem detTreeImg_atom (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j j' o : ℕ) (G : List ℕ) (pre : List Step) (D : Disc Letter (Piece P)) (jd : ℕ),
      detTree Cat ws leg i s t j G = some (D, jd) →
      ImgAtoms Cat ws D pre (detTreeImg Cat ws tl i s t j' o G pre)
  | .equality cs, j, j', o, G, pre, D, jd, hD => by
      simp only [detTree] at hD
      intro x dI h
      simp only [detTreeImg] at h
      exact detForestImg_atom i s cs j j' o G pre D jd hD x dI h
  | .crossing _ p inv c, j, j', o, G, pre, D, jd, hD => by
      simp only [detTree, Option.map_eq_some_iff] at hD
      obtain ⟨⟨Dc, jc⟩, hDc, hE⟩ := hD
      simp only [Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      intro x dI h
      simp only [detTreeImg] at h
      exact detCrossImg_atom Cat ws s _ _ pre o _ _ Dc
        (detTreeImg_atom i s c j j' (o + 16) _ _ Dc jc hDc) x dI h
  | .readout _ k p d, j, j', o, G, pre, D, jd, hD => by
      simp only [detTree, Option.map_eq_some_iff] at hD
      obtain ⟨D0, hD0, hE⟩ := hD
      simp only [Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      intro x dI h
      simp only [detTreeImg] at h
      exact detReadImg_atom Cat ws tl leg i s k d p j j' o G pre D0 hD0 x dI h
  | .corner _, _, _, _, _, _, _, _, hD => by simp [detTree] at hD

/-- The same for the further subtrees at an equality tensor. -/
theorem detForestImg_atom (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j j' o : ℕ) (G : List ℕ) (pre : List Step) (D : Disc Letter (Piece P)) (jd : ℕ),
      detForest Cat ws leg i s cs j G = some (D, jd) →
      ImgAtoms Cat ws D pre (detForestImg Cat ws tl i s cs j' o G pre)
  | .nil, _, _, _, _, _, _, _, hD => by simp [detForest] at hD
  | .cons t .nil, j, j', o, G, pre, D, jd, hD => by
      simp only [detForest] at hD
      intro x dI h
      simp only [detForestImg] at h
      exact detTreeImg_atom i s t j j' o G pre D jd hD x dI h
  | .cons t (.cons t' rest), j, j', o, G, pre, D, jd, hD => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨dup, _, ⟨Dt, jt⟩, hDt, ⟨Dr, jr⟩, hDr, hE⟩ := hD
      simp only [Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      intro x dI h
      simp only [detForestImg] at h
      split_ifs at h
      · cases h
        exact ⟨[Step.compL, Step.tens_r, Step.tens_l], dupCupPiece Cat ws s dup, rfl,
          by simp [eqDisc, Disc.term, Term.sub]⟩
      · obtain ⟨p, a, hp, ha⟩ := detForestImg_atom i s (.cons t' rest) jt _ _ G _ Dr jr hDr x dI h
        exact ⟨[Step.compR, Step.tens_l] ++ p, a, by rw [hp, List.append_assoc],
          by simpa [eqDisc, Disc.term, Body.term, Term.sub] using ha⟩
      · obtain ⟨p, a, hp, ha⟩ := detTreeImg_atom i s t (j + 1) _ _ _ _ Dt jt hDt x dI h
        exact ⟨[Step.compR, Step.tens_r, Step.tens_l] ++ p, a, by rw [hp, List.append_assoc],
          by simpa [eqDisc, Disc.term, Body.term, Term.sub] using ha⟩
end

end SymPlGH.Paper.Section14Composite
