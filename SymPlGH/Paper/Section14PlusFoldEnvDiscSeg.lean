module

public import SymPlGH.Paper.Section14PlusDiscPrograms
public import SymPlGH.Paper.Section14PlusFoldEnvSgD

/-!
# The part of the discs of the list of the fold at the layout (proof of Lemma 14.36)

The part of the discs printed from the entries (`discBlocks`) placed at the start `discBase` of the third part of the
layout denotes the relations of the layout there (`plusDiscSeg_denotesAt`), when the set of every key of the discs is
the set of the tuples of the domain at which the value of its entry does not vanish, the direction map of the layout is
the code of the values, and the entries have the facts of `discBlocks_denotesAt_code`. Its unions, the sets `R`, are
preserved where the sets of the keys are (`plusDiscSeg_closed`), its fibres are taken of label congruences where the
direction maps are congruences on the sets of the keys (`plusDiscSeg_cong`), and it prints the blocks of its entries
(`plusDiscSeg_blocks`): the inputs `hden`, `hclosedD`, `hcongD` and `hlD` of the assembly.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Summation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Core (LabelCongruence)

variable {d r : ℕ} {Context : Type} (bits : BitEncoding Context) (Ly : PlusFoldLayout Context) {arity : Context → ℕ}
  (dom : (x : Context) → (Fin (arity x) → Fin d) → Prop)
  (labMap dirMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r)
  (clsSet : (x : Context) → Ly.ClsKey → (Fin (arity x) → Fin d) → Prop)
  (discSet : (x : Context) → Ly.DiscKey → (Fin (arity x) → Fin d) → Prop)
  {K V : Type} [Field K] [AddCommGroup V] [Module K V] (Sh : DiscShapes K V r) (dir : Fin r → V)
  (ents : Context → List (FoldDiscEntry Sh.count))

set_option hygiene false in
/-- The family of the members of the list at the layout. -/
local notation "𝐑" => Ly.layoutRel r dom labMap clsSet discSet dirMap

/-- **The part of the discs denotes the relations of the layout at the start of the third part** (the input `hden`),
from the facts of `discBlocks_denotesAt_code` at the relations of the layout, when the keys of the discs are the
entries, the set of the key `t` is the set of the tuples of the domain at which the value of its entry does not
vanish, and on it the direction map of the layout at `t` is the code of the value. -/
theorem plusDiscSeg_denotesAt [NeZero r] (hdir : Ly.nDir = r) (x : Context) (choice : ℕ → (Fin (arity x) → Fin d) → Fin r)
    (val : ℕ → (Fin (arity x) → Fin d) → V) (code : ℕ → (Fin (arity x) → Fin d) → Fin r)
    (hlenK : (Ly.discKeys x).length = (ents x).length)
    (hrow : ∀ t (ht : t < (ents x).length) (v : ℕ), ∀ p ∈ (ents x)[t].row v, p < t)
    (hloc : ∀ t (ht : t < (ents x).length), (ents x)[t].2.2.2 = none → ∀ v < r,
      (ents x)[t].2.1 + v < Ly.discBase r x)
    (hlen : ∀ t (ht : t < (ents x).length), (ents x)[t].2.2.2 = none → ∀ v : Fin r,
      ((ents x)[t].row v).length = Sh.holes (ents x)[t].1 v)
    (hval : ∀ t (ht : t < (ents x).length), (ents x)[t].2.2.2 = none → ∀ z, dom x z → ∃ c : K, c ≠ 0 ∧
      val t z = c • Sh.map (ents x)[t].1 (choice t z) (fun j => val (((ents x)[t].row (choice t z)).getD j 0) z))
    (hcode : ∀ t < (ents x).length, ∀ z, dom x z → val t z ≠ 0 → ∃ c : K, c ≠ 0 ∧ val t z = c • dir (code t z))
    (hchoice : ∀ t (ht : t < (ents x).length), (ents x)[t].2.2.2 = none → ∀ (v : Fin r) z,
      𝐑 x ((ents x)[t].2.1 + v) z ↔ dom x z ∧ choice t z = v)
    (hgiven : ∀ t (ht : t < (ents x).length) pcs, (ents x)[t].2.2.2 = some pcs →
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r) (Ly.discBase r x) t) ∧
        ∀ z, (dom x z ∧ val t z ≠ 0) ↔ dom x z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, 𝐑 x j z)
    (hset : ∀ t (ht : t < (Ly.discKeys x).length) z, discSet x (Ly.discKeys x)[t] z ↔ dom x z ∧ val t z ≠ 0)
    (hdirmap : ∀ t < (ents x).length, ∀ z, dom x z → val t z ≠ 0 → dirMap x t z = code t z) :
    DenotesAt (dom x) (PlusFoldLayout.layoutLab r labMap dirMap x) (Ly.discBase r x)
      (discBlocks Sh dir (ents x) (Ly.discBase r x)) (𝐑 x) := by
  refine discBlocks_denotesAt_code Sh dir (ents x) (Ly.discBase r x) choice val hrow hloc hlen hval code hcode hchoice
    hgiven (fun t ht z hz hv => ?_) (fun t ht z => ?_) (fun t ht k z => ?_)
  · have e : PlusFoldLayout.layoutLab r labMap dirMap x (2 * t + 1) = dirMap x t := by
      funext w
      have h1 : (2 * t + 1) % 2 ≠ 0 := by omega
      simp only [PlusFoldLayout.layoutLab, h1, ↓reduceIte, show (2 * t + 1) / 2 = t by omega]
    rw [e]
    exact hdirmap t ht z hz hv
  · have htK : t < (Ly.discKeys x).length := hlenK ▸ ht
    rw [show plusDiscIdx (r := r) (Ly.discBase r x) t = Ly.discIdx r x t by
        simp only [plusDiscIdx, PlusFoldLayout.discIdx, hdir],
      Ly.layoutRel_disc r x htK]
    exact hset t htK z
  · have htK : t < (Ly.discKeys x).length := hlenK ▸ ht
    rw [show plusDirIdx (Ly.discBase r x) t k = Ly.dirIdx r x t k by
        simp only [plusDirIdx, plusDiscIdx, PlusFoldLayout.dirIdx, PlusFoldLayout.discIdx, hdir],
      Ly.layoutRel_dir r x htK (by rw [hdir]; exact k.isLt)]
    show (discSet x (Ly.discKeys x)[t] z ∧ (dirMap x t z : ℕ) = k) ↔ _
    rw [hset t htK z]
    constructor
    · rintro ⟨⟨hz, hv⟩, hk⟩
      exact ⟨⟨hz, hv⟩, by rw [← hdirmap t ht z hz hv]; exact Fin.ext hk⟩
    · rintro ⟨⟨hz, hv⟩, hk⟩
      exact ⟨⟨hz, hv⟩, by rw [hdirmap t ht z hz hv, hk]⟩

variable (discP : Program (Context × ℕ) (FoldDefs r) (prodBitEncoding bits natBitEncoding) (foldDefsBits r))

/-- **The program of the part of the discs prints the blocks of its entries** (the input `hlD`). -/
theorem plusDiscSeg_blocks (hP : ∀ x B, discP.run (x, B) = discBlocks Sh dir (ents x) B) (x : Context) (B : ℕ) :
    ∃ (pieces : ℕ → List FramePiece) (dl : ℕ → ℕ),
      discP.run (x, B) = plusDiscBlocks (r := r) B (ents x).length pieces dl :=
  ⟨_, _, hP x B⟩

variable {φ : Fin d → Fin d → Fin d → Fin d}

/-- **The unions of the part of the discs are preserved** (the input `hclosedD`) where the sets of the keys of the discs
are. -/
theorem plusDiscSeg_closed (hdir : Ly.nDir = r) (hP : ∀ x B, discP.run (x, B) = discBlocks Sh dir (ents x) B)
    (hlenK : ∀ x, (Ly.discKeys x).length = (ents x).length)
    (hpres : ∀ x t (ht : t < (Ly.discKeys x).length), PreservesRelation φ (discSet x (Ly.discKeys x)[t])) :
    ∀ x B k (h : k < (discP.run (x, B)).length), (discP.run (x, B))[k].2 = none →
      PreservesRelation φ (𝐑 x (Ly.discBase r x + k)) := by
  intro x B k h hn
  have hb := hP x B
  revert h hn
  rw [hb]
  unfold discBlocks
  intro h hn
  obtain ⟨-, ht⟩ := plusDiscBlocks_union_idx B _ _ _ k h hn
  have hb0 : Ly.discBase r x + k = Ly.discIdx r x (k / (r + 1)) + k % (r + 1) := by
    simp only [PlusFoldLayout.discIdx, hdir]
    have := Nat.div_add_mod k (r + 1)
    rw [Nat.mul_comm] at this
    omega
  have hm : k % (r + 1) = 0 := by
    have hg := getElem_plusDiscBlocks B _ _ _ k h
    rw [hg] at hn
    rcases plusBlockDef_cases B _ (fun t => 2 * t + 1) (k / (r + 1)) (k % (r + 1)) (Nat.mod_lt _ (Nat.succ_pos r))
      with ⟨h0, -⟩ | ⟨kk, -, e⟩
    · exact h0
    · rw [e] at hn
      simp at hn
  have htK : k / (r + 1) < (Ly.discKeys x).length := by rw [hlenK x]; exact ht
  rw [hb0, hm, Nat.add_zero, Ly.layoutRel_disc r x htK]
  exact hpres x _ htK

/-- **The fibres of the part of the discs are taken of label congruences** (the input `hcongD`) where the direction
map of every key of the discs is a label congruence on the set of the key. -/
theorem plusDiscSeg_cong (hdir : Ly.nDir = r) (hP : ∀ x B, discP.run (x, B) = discBlocks Sh dir (ents x) B)
    (hlenK : ∀ x, (Ly.discKeys x).length = (ents x).length)
    (hcong : ∀ x t (ht : t < (Ly.discKeys x).length),
      LabelCongruence φ (discSet x (Ly.discKeys x)[t]) (dirMap x t)) :
    ∀ x k (h : k < (discP.run (x, Ly.discBase r x)).length), ∀ ref ∈ (discP.run (x, Ly.discBase r x))[k].2,
      LabelCongruence φ (𝐑 x ref.1) (PlusFoldLayout.layoutLab r labMap dirMap x ref.2.1) := by
  intro x k h ref href
  have hb := hP x (Ly.discBase r x)
  revert h href
  rw [hb]
  intro h href
  obtain ⟨t, ht, e1, e2⟩ := plusDiscBlocks_fibre_ref _ _ _ _ k h ref href
  have htK : t < (Ly.discKeys x).length := by rw [hlenK x]; exact ht
  have e3 : PlusFoldLayout.layoutLab r labMap dirMap x (2 * t + 1) = dirMap x t := by
    funext w
    have h1 : (2 * t + 1) % 2 ≠ 0 := by omega
    simp only [PlusFoldLayout.layoutLab, h1, ↓reduceIte, show (2 * t + 1) / 2 = t by omega]
  rw [e1, e2, e3, show plusDiscIdx (r := r) (Ly.discBase r x) t = Ly.discIdx r x t by
    simp only [plusDiscIdx, PlusFoldLayout.discIdx, hdir], Ly.layoutRel_disc r x htK]
  exact hcong x t htK

end SymPlGH.Paper.Section14Record
