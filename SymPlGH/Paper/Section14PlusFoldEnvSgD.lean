module

public import SymPlGH.Paper.Section14PlusFoldEnvDiscs
public import SymPlGH.Paper.Section14PlusSupportFoldParts
public import SymPlGH.Paper.Section14PlusFoldLayout

/-!
# A segment placed at a fixed start of the layout, and the segment of the discs (proof of Lemma 14.36)

A program of definitions that, placed at a start `base x` of the layout of the list of the fold, denotes the
relations of the layout there, has its unions preserved and its fibres on label congruences, is a segment of
definitions (`FoldSegment`, `plusLayoutSegment`): it needs the relations of the layout before its start
(`plusLayoutNeed`), and its relations are those of the layout from its start on (`plusLayoutSegment_rel`).

At the start `discBase` of the third part, with `r` direction codes, the relations of the segment at the start of the
block of the key `t` are the set of the key, and after it its direction classes (`plusLayoutSegment_disc`,
`plusLayoutSegment_dir`: the identities `hkD`, `hkDir` of the assembly).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Summation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (finTypeBits)
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Core (LabelCongruence)

variable {d r : ℕ} {Context : Type} (bits : BitEncoding Context) (Ly : PlusFoldLayout Context) {arity : Context → ℕ}
  (φ : Fin d → Fin d → Fin d → Fin d)
  (dom : (x : Context) → (Fin (arity x) → Fin d) → Prop)
  (lab : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r)
  (labMap dirMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r)
  (clsSet : (x : Context) → Ly.ClsKey → (Fin (arity x) → Fin d) → Prop)
  (discSet : (x : Context) → Ly.DiscKey → (Fin (arity x) → Fin d) → Prop)
  (base : Context → ℕ)

set_option hygiene false in
/-- The family of the members of the list at the layout. -/
local notation "𝐑" => Ly.layoutRel r dom labMap clsSet discSet dirMap

/-- **The need of a segment placed at `base x`**: it starts there and the relations before it are those of the
layout. -/
def plusLayoutNeed (x : Context) (B : ℕ) (R : ℕ → (Fin (arity x) → Fin d) → Prop) : Prop :=
  B = base x ∧ ∀ j < B, R j = 𝐑 x j

/-- A segment placed at `base x` has its need at the layout. -/
theorem plusLayoutNeed_layout (x : Context) :
    plusLayoutNeed Ly dom labMap dirMap clsSet discSet base x (base x) (𝐑 x) :=
  ⟨rfl, fun _ _ => rfl⟩

variable (P : Program (Context × ℕ) (FoldDefs r) (prodBitEncoding bits natBitEncoding) (foldDefsBits r))

/-- **A segment placed at a fixed start of the layout** (for Lemma 12.9): a program that at its start denotes the
relations of the layout, whose unions are preserved at every start, and whose fibres are taken of label congruences
of the layout; its relations those of the layout from its start on, no keys. -/
def plusLayoutSegment
    (hden : ∀ x, DenotesAt (dom x) (lab x) (base x) (P.run (x, base x)) (𝐑 x))
    (hclosed : ∀ x B k (h : k < (P.run (x, B)).length), (P.run (x, B))[k].2 = none →
      PreservesRelation φ (𝐑 x (base x + k)))
    (hcong : ∀ x k (h : k < (P.run (x, base x)).length), ∀ ref ∈ (P.run (x, base x))[k].2,
      LabelCongruence φ (𝐑 x ref.1) (lab x ref.2.1)) :
    FoldSegment bits φ arity dom lab (plusLayoutNeed Ly dom labMap dirMap clsSet discSet base) Empty
      (finTypeBits Empty) where
  P := P
  rel x k := 𝐑 x (base x + k)
  denote x B R hN hR := by
    obtain ⟨rfl, hbelow⟩ := hN
    refine DenotesAt.congr_lt (hden x) fun k hk => ?_
    by_cases hkB : k < base x
    · exact hbelow k hkB
    · have e := hR (k - base x) (by omega)
      rw [show base x + (k - base x) = k by omega] at e
      exact e
  closed x B k h hn := hclosed x B k h hn
  cong x B R hN hR k h ref href := by
    obtain ⟨rfl, hbelow⟩ := hN
    have hlt := (hden x).fibreEarlier k h ref href
    have e : R ref.1 = 𝐑 x ref.1 := by
      by_cases hkB : ref.1 < base x
      · exact hbelow _ hkB
      · have e := hR (ref.1 - base x) (by omega)
        rwa [show base x + (ref.1 - base x) = ref.1 by omega] at e
    rw [e]
    exact hcong x k h ref href
  named _ e _ := e.elim
  idxP := constant _ NB 0
  idx_spec _ _ e := e.elim

variable {φ lab P}

theorem plusLayoutSegment_rel
    {hden : ∀ x, DenotesAt (dom x) (lab x) (base x) (P.run (x, base x)) (𝐑 x)}
    {hclosed : ∀ x B k (h : k < (P.run (x, B)).length), (P.run (x, B))[k].2 = none →
      PreservesRelation φ (𝐑 x (base x + k))}
    {hcong : ∀ x k (h : k < (P.run (x, base x)).length), ∀ ref ∈ (P.run (x, base x))[k].2,
      LabelCongruence φ (𝐑 x ref.1) (lab x ref.2.1)} (x : Context) (k : ℕ) :
    (plusLayoutSegment bits Ly φ dom lab labMap dirMap clsSet discSet base P hden hclosed hcong).rel x k =
      𝐑 x (base x + k) := rfl

/-- **At the start of the block of the key `t` of the discs the segment of the discs has the set of the key** (the
identity `hkD`), placed at `discBase` with `r` direction codes. -/
theorem plusLayoutSegment_disc
    {hden : ∀ x, DenotesAt (dom x) (lab x) (Ly.discBase r x) (P.run (x, Ly.discBase r x)) (𝐑 x)}
    {hclosed : ∀ x B k (h : k < (P.run (x, B)).length), (P.run (x, B))[k].2 = none →
      PreservesRelation φ (𝐑 x (Ly.discBase r x + k))}
    {hcong : ∀ x k (h : k < (P.run (x, Ly.discBase r x)).length), ∀ ref ∈ (P.run (x, Ly.discBase r x))[k].2,
      LabelCongruence φ (𝐑 x ref.1) (lab x ref.2.1)} (hdir : Ly.nDir = r)
    (x : Context) (t : ℕ) (ht : t < (Ly.discKeys x).length) :
    (plusLayoutSegment bits Ly φ dom lab labMap dirMap clsSet discSet (fun x => Ly.discBase r x) P hden hclosed
      hcong).rel x (t * (r + 1)) = discSet x (Ly.discKeys x)[t] := by
  show 𝐑 x (Ly.discBase r x + t * (r + 1)) = _
  rw [show Ly.discBase r x + t * (r + 1) = Ly.discIdx r x t by simp only [PlusFoldLayout.discIdx, hdir],
    Ly.layoutRel_disc r x ht]

/-- **After it, the direction classes of the key** (the identity `hkDir`). -/
theorem plusLayoutSegment_dir
    {hden : ∀ x, DenotesAt (dom x) (lab x) (Ly.discBase r x) (P.run (x, Ly.discBase r x)) (𝐑 x)}
    {hclosed : ∀ x B k (h : k < (P.run (x, B)).length), (P.run (x, B))[k].2 = none →
      PreservesRelation φ (𝐑 x (Ly.discBase r x + k))}
    {hcong : ∀ x k (h : k < (P.run (x, Ly.discBase r x)).length), ∀ ref ∈ (P.run (x, Ly.discBase r x))[k].2,
      LabelCongruence φ (𝐑 x ref.1) (lab x ref.2.1)} (hdir : Ly.nDir = r)
    (x : Context) (t : ℕ) (ht : t < (Ly.discKeys x).length) (c : ℕ) (hc : c < r) :
    (plusLayoutSegment bits Ly φ dom lab labMap dirMap clsSet discSet (fun x => Ly.discBase r x) P hden hclosed
      hcong).rel x (t * (r + 1) + 1 + c) = fun z => discSet x (Ly.discKeys x)[t] z ∧ (dirMap x t z : ℕ) = c := by
  show 𝐑 x (Ly.discBase r x + (t * (r + 1) + 1 + c)) = _
  rw [show Ly.discBase r x + (t * (r + 1) + 1 + c) = Ly.dirIdx r x t c by
      simp only [PlusFoldLayout.dirIdx, PlusFoldLayout.discIdx, hdir]; omega,
    Ly.layoutRel_dir r x ht (by rw [hdir]; exact hc)]

end SymPlGH.Paper.Section14Record
