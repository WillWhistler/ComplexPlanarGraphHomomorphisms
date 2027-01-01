module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntCrossTab
public import SymPlGH.Paper.Section14PlusDiscFamilyEntFront
public import SymPlGH.Paper.Section14PlusDiscFamilyEntMarks
public import SymPlGH.Paper.Section14PlusDetachedSimCrossLeft

/-! # Typed entries carried through the crossing from the right -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {Y : List (ℕ × Bool)} {s b : Bool} {l : H} {o j : ℕ} {x : ℕ × ℕ} {a : Fin RT.letters}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐄" => LeafEntry T 𝐢 𝐨 P.X 𝐖
local notation "𝐲" ps:arg => (Cat.pws ws ps).map P.X.letterOf
local notation "𝐪" q:arg => (portWordAt 𝐖 q).map P.X.letterOf
local notation "𝐭" v:arg m:arg => T.word v (leftLift T.σ v m)

private theorem entCL_parts {f g u v : CExpr P.R.signature}
    (he : 𝐄 l (.comp (.tensor f g) (.tensor u v)) o x a) :
    let z := o + leafCount f + leafCount g
    (𝐄 (permLift (𝐨 g) l) f o x a ∨ 𝐄 l g (o + leafCount f) x a) ∨
    (𝐄 (permLift (𝐨 v) l) u z x a ∨ 𝐄 l v (z + leafCount u) x a) := by
  obtain ⟨e, hm, k, hk⟩ := he
  simp only [leafInfo, List.mem_append, leafCount, ← Nat.add_assoc] at hm
  rcases hm with (hm | hm) | (hm | hm)
  · exact .inl (.inl ⟨e, hm, k, hk⟩)
  · exact .inl (.inr ⟨e, hm, k, hk⟩)
  · exact .inr (.inl ⟨e, hm, k, hk⟩)
  · exact .inr (.inr ⟨e, hm, k, hk⟩)

private theorem entCL_word (Y : List (ℕ × Bool)) (q : ℕ × Bool) (l : H) :
    𝐭 (𝐲 (q :: Y).reverse) l =
      𝐭 (𝐲 Y.reverse) (leftLift T.σ (𝐪 q) l) ++ 𝐭 (𝐪 q) l := by
  have hw : 𝐲 (q :: Y).reverse = 𝐲 Y.reverse ++ 𝐪 q := by
    simp [PlusCatalogue.pws]
  rw [hw, T.word_append, wordPerm_mul_leftLift_append, leftLift_append]

variable (hσc : ∀ s b, T.σ (P.X.letterOf (Cat.colourLetter s b)) = 1)
include hσc

private theorem entCrossLeftRev_entry (hq : ∀ q ∈ Y, q.1 < Cat.n1 ws)
    (he : 𝐄 l (Cat.crossLeftRev ws s b Y) o x a)
    (hg : crossLeftIdx Cat ws s b Y o x = some j) :
    (𝐭 (𝐲 Y.reverse) l)[j]? = some a := by
  induction Y generalizing o l with
  | nil => simp [crossLeftIdx] at hg
  | cons q Y ih =>
    have hq' := hq q (by simp)
    have hY : ∀ u ∈ Y, u.1 < Cat.n1 ws := fun u hu => hq u (List.mem_cons_of_mem _ hu)
    have hn : (𝐭 (𝐲 Y.reverse) (leftLift T.σ (𝐪 q) l)).length = (portLens 𝐖 Y.reverse).sum := by
      rw [T.length_word, List.length_map, portLens_sum]
      rfl
    rw [entCL_word]
    have hleft : (𝐭 (𝐲 Y.reverse) (leftLift T.σ (𝐪 q) l))[j]? = some a →
        (𝐭 (𝐲 Y.reverse) (leftLift T.σ (𝐪 q) l) ++ 𝐭 (𝐪 q) l)[j]? = some a :=
      fun hj => (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1).trans hj
    have hright : ∀ k, j = (portLens 𝐖 Y.reverse).sum + k →
        (𝐭 (𝐪 q) l)[k]? = some a →
        (𝐭 (𝐲 Y.reverse) (leftLift T.σ (𝐪 q) l) ++ 𝐭 (𝐪 q) l)[j]? = some a := by
      intro k hj hk
      rw [hj, List.getElem?_append_right (by rw [hn]; omega), hn, Nat.add_sub_cancel_left, hk]
    rw [PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1] at he
    rcases entCL_parts he with (hi | ht) | (hr | hu)
    · obtain ⟨k, hpos, hk⟩ := idPorts_entry Cat ws hi
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hpos
      obtain ⟨hlo, hhi, hid⟩ := idPorts_tgt_idx _ _ _ _ hz
      simp only [crossLeftIdx, ite_eq_right (Nat.not_lt.mpr hlo), ite_eq_left hhi, hid,
        Option.some.injEq] at hg
      rw [entOut_crossTab hσc hq', permLift_wordPerm] at hk
      subst j
      exact hleft hk
    · obtain ⟨hx, hh⟩ := entCrossTab hσc hq' ht
      rw [crossLeftIdx] at hg
      dsimp only at hg
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hx] at hg
      split_ifs at hg with h1 h2
      · exact hright _ (Option.some.inj hg).symm (hh _ (by rw [ite_eq_left h1]))
      · exact hright _ (Option.some.inj hg).symm (hh _ (by rw [ite_eq_right h1, ite_eq_left h2]))
    · obtain ⟨hlo,hhi,-⟩ := entMark_isLetter hr
      rw [crossLeftIdx_rec q Y o x hlo hhi] at hg
      exact hleft (ih hY hr hg)
    · obtain ⟨k,hpos,hk⟩ := idPorts_entry Cat ws (ps := [q]) hu
      change ((lettersAt _ (portWordAt 𝐖 q).length false)[k]?).map Prod.fst = some x at hpos
      obtain ⟨hlt,hx⟩ := lettersAt_place hpos
      have hx' : x.1 = o + leafCount (Cat.idPorts ws Y.reverse) + 1 +
          leafCount (Cat.crossLeftRev ws s b Y) := by rw [hx]; rfl
      have hz : x.2 = k := by rw [hx]
      rw [crossLeftIdx] at hg
      dsimp only at hg
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left hx', hz, ite_eq_left hlt] at hg
      apply hright k (Option.some.inj hg).symm
      simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hk

/-- A successful letter index in a crossing with the colour coming from
the right recovers the very same typed letter in the port word. -/
theorem entCrossLeft_entry (hq : ∀ q ∈ Y.reverse, q.1 < Cat.n1 ws)
    (he : 𝐄 l (Cat.crossLeft ws s false Y) o x a)
    (hg : crossLeftIdx Cat ws s false Y.reverse o x = some j) :
    (𝐭 (𝐲 Y) l)[j]? = some a := by
  simpa only [List.reverse_reverse] using entCrossLeftRev_entry hσc hq he hg


end SymPlGH.Paper.Section14Record
